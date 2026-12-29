import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Finite n=13 leaf closure for Erdos #19. -/

namespace K7Eng
open Finset
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private lemma stM (E : Finset B13) (hE2 : ∀ e∈E,e.card=2) :
    ∀ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f →
      (∀ i : Fin r,i.1+1≤ (E.filter fun e=>f i∈e).card) →
      ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ i : Fin r,∃ e∈M,f i∈e:=by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
    have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0,hM0E,hM0match,hM0cov⟩:=ih f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩
    let A' : B13:=univ.image f'
    have hA'card : A'.card=r:=by rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin]
    let M' : Finset B13:=M0.filter fun e=>(e∩A').Nonempty
    have hM'E : M'⊆E:=(filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁∈M',∀ e₂∈M',e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u∈A',∃ e∈M',u∈e:=fun u hu=>by
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      obtain ⟨e,heM0,hfe⟩:=hM0cov i
      exact ⟨e,mem_filter.mpr ⟨heM0,⟨f' i,mem_inter.mpr ⟨hfe,mem_image_of_mem f' (mem_univ i)⟩⟩⟩,hfe⟩
    let v : Fin 13:=f ⟨r,by omega⟩
    by_cases hvcov : ∃ e∈M',v∈e
    · refine ⟨M',hM'E,hM'match,fun i=>?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
        rw [hfeq];exact hvcov
    · push Not at hvcov
      let badPart (e : B13) : B13:=if e⊆A' then e else e \ A'
      let BAD : B13:=M'.biUnion badPart
      have hbad_le : BAD.card≤ r:=by
        have h1 : BAD.card≤ ∑ e∈M',(badPart e).card:=card_biUnion_le
        have h2 : ∑ e∈M',(badPart e).card=∑ e∈M',(e∩A').card:=by
          refine sum_congr rfl fun e he=>?_
          have he2 : e.card=2:=hE2 e (hM'E he)
          have hpos : 1≤ (e∩A').card:=card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e∩A').card+(e \ A').card=e.card:=card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e∩A').card < 2:=by
              by_contra hge
              have heq : e∩A'=e:=eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set B13).PairwiseDisjoint (fun e=>e∩A'):=fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e=>e∩A')⊆A':=biUnion_subset.mpr fun _ _=>inter_subset_right
        have h3 : ∑ e∈M',(e∩A').card≤ r:=by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev:=E.filter fun e=>v∈e
      let Nv : B13:=Ev.biUnion fun e=>e.erase v
      have hNv_card : Nv.card=Ev.card:=by
        have hpw : (Ev : Set B13).PairwiseDisjoint (fun e=>e.erase v):=fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2=>by
            have he1:=hE2 e₁ (mem_filter.mp h1).1
            have he2:=hE2 e₂ (mem_filter.mp h2).1
            have hvw : v≠w:=(mem_erase.mp hw1).1.symm
            have h1eq : e₁={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw,he1])).symm
            have h2eq : e₂={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw,he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e∈Ev,(e.erase v).card
            = ∑ _e∈Ev,1:=sum_congr rfl fun e he=>by
                rw [card_erase_of_mem (mem_filter.mp he).2,hE2 e (mem_filter.mp he).1]
          _=Ev.card:=by simp
      have hNv_ge : r+1≤ Nv.card:=by rw [hNv_card];exact hdeg ⟨r,by omega⟩
      have hex_w : ∃ w∈Nv,w∉BAD:=by
        by_contra hall;push Not at hall
        have:=card_le_card (show Nv⊆BAD from hall);omega
      obtain ⟨w,hwNv,hwnotBAD⟩:=hex_w
      obtain ⟨evw,hevw_Ev,hw_er⟩:=mem_biUnion.mp hwNv
      have hevw_E : evw∈E:=(mem_filter.mp hevw_Ev).1
      have hv_evw : v∈evw:=(mem_filter.mp hevw_Ev).2
      have hvw_ne : v≠w:=(mem_erase.mp hw_er).1.symm
      have hw_evw : w∈evw:=(mem_erase.mp hw_er).2
      have hevw_eq : evw={v,w}:=(eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne,hE2 evw hevw_E])).symm
      have hvw_E : ({v,w} : B13)∈E:=hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0∈M',w∈e0
      · obtain ⟨e0,he0M',hwe0⟩:=hwM'
        have hnot_sub : ¬ (e0⊆A'):=fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by dsimp only [badPart];rw [if_pos hsub];exact hwe0⟩)
        have hwA' : w∈A':=by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by
            dsimp only [badPart];rw [if_neg hnot_sub];exact mem_sdiff.mpr ⟨hwe0,hwnotA'⟩⟩)
        let M : Finset B13:=insert ({v,w} : B13) (M'.erase e0)
        have hME : M⊆E:=insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e∈M'.erase e0,Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · let u:=f' ⟨i.1,hi⟩
          have huA' : u∈A':=mem_image_of_mem f' (mem_univ _)
          by_cases huw : u=w
          · exact ⟨{v,w},mem_insert_self _ _,by change u∈{v,w};rw [huw];simp⟩
          · obtain ⟨e,heM',hue⟩:=hM'cov u huA'
            have hene0 : e≠e0:=fun heq=>by
              subst heq
              have hpair : ({u,w} : B13)⊆e:=insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e={u,w}:=(eq_of_subset_of_card_le hpair (by rw [card_pair huw,hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e,mem_insert_of_mem (mem_erase.mpr ⟨hene0,heM'⟩),hue⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset B13:=insert ({v,w} : B13) M'
        have hME : M⊆E:=insert_subset hvw_E hM'E
        have hdisj_new : ∀ e∈M',Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e,heM',hfe⟩:=hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e,mem_insert_of_mem heM',hfe⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
private lemma star_acyclic (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (T : B13) (s : Fin 13)
    (hstar : ∀ e∈E,e⊆T→ s∈e) :
    ∀ B⊆T,B.Nonempty→ ∃ x∈B,(E.filter fun e=>x∈e∧e⊆B).card≤ 1:=by
  intro B hBT ⟨y,hyB⟩
  by_cases hex : ∃ x∈B,x≠s
  · obtain ⟨x,hxB,hxs⟩:=hex
    refine ⟨x,hxB,?_⟩
    have hsub : (E.filter fun e=>x∈e∧e⊆B)⊆{{x,s}}:=by
      intro e he
      obtain ⟨heE,hxe,heB⟩:=mem_filter.mp he
      have hse : s∈e:=hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs,hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y,hyB,?_⟩
    have hB1 : B.card≤ 1:=(card_le_card (show B⊆{s} from fun z hz=>mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e=>y∈e∧e⊆B).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro e he
      have:=(card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this;omega
    omega
private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k→ ℕ),
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i≤ j→ f (e i)≤ f (e j)
  | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | k+1,f=>by
    obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e',he'⟩:=exists_monotone_perm k (fun i=>f (cmin.succAbove i))
    let toFun : Fin (k+1)→ Fin (k+1):=Fin.cases cmin (fun i=>cmin.succAbove (e' i))
    have hinj : Function.Injective toFun:=fun a b hab=>by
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
    | zero=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_zero];exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero=>exact absurd hij (by simp)
      | succ j'=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_succ];exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
private lemma exists_staircase_enum (At : B13) (score : Fin 13→ ℕ)
    (hcnt : ∀ b : ℕ,(At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,i.1+1≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_contra hlt
  have hle : score (f i)≤ i.1:=by omega
  let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
  have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
    intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card=i.1+1:=by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
      (fun _ _=>mem_univ _)
      (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
      (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
        mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
      (by rw [card_univ,Fintype.card_fin])
  have:=(card_le_card hsub_le).trans (hcnt i.1);omega
set_option maxHeartbeats 800000 in
private lemma cKS1 (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k→ Finset B13)
    (_hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_all : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,v≠s0 →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
  let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧rem0 v=13 - k
  let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
  let IsMatch (Mset : Finset B13) : Prop :=
    Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
  have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
    ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
  have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
    rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
  have hmax : ∃ Mlast,IsMatch Mlast∧∀ M',IsMatch M'→ M'.card≤ Mlast.card:=by
    let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
    have hSne : S.Nonempty:=by
      obtain ⟨m,hm⟩:=hQ_ex
      exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
    obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
    obtain ⟨Mlast,hML,hMcard⟩:=(mem_filter.mp hmmaxS).2
    refine ⟨Mlast,hML,fun M' hM'=>?_⟩
    have hm' : M'.card∈S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
    have:=hmmax_ge _ hm';dsimp only [id] at this;omega
  obtain ⟨Mlast,⟨hMl_sub,hMl_match⟩,hMl_max⟩:=hmax
  let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
  have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
    ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
    constructor
    · rintro ⟨c,hc⟩;split_ifs at hc with hcl
      · exact Or.inr hc
      · exact Or.inl ⟨c,hc⟩
    · rintro (⟨c,hc⟩ | he)
      · by_cases hcl : c=c_last
        · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
        · exact ⟨c,by rw [if_neg hcl];exact hc⟩
      · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
  have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
    intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
    · exact hMl_match e₁ h1 e₂ h2 hne
    · exact hN0_match c e₁ h1 e₂ h2 hne
  have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
    intro A e he;dsimp only [N] at he;split_ifs at he with hcl
    · refine disjoint_right.mpr fun v hve hvA=>?_
      have hvT0 : v∈T0:=(mem_filter.mp (hMl_sub he)).2 hve
      exact (mem_filter.mp hvT0).2.1 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
    · exact hN0_disjB A e he
  obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
  have hM_le0 : ∀ v : Fin 13,
      ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
  · have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1;omega
  · let Tset:=Finset.univ.filter fun v : Fin 13 =>
      k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
    refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
      (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2:=(mem_sdiff.mp he).1
    have henotN:=(mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
    have henotMl : e∉Mlast:=fun h=>henotN (mem_union_right _ h)
    have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
    have he_sub_T0 : e⊆T0:=by
      intro v hve
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have hvs0 : v≠s0:=fun h=>hs0not (h ▸ hve)
      have hrem0_eq : rem0 v=13 - k:=by
        have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1 ⊢;omega
      refine mem_filter.mpr ⟨mem_univ _,?_,hrem0_eq⟩
      intro hvSl
      obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
      have:=hrem_Slast A hAc v hvA hvs0
      change rem0 v≤ 12 - k at this;omega
    have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
    have he_disj_Ml : ∀ e'∈Mlast,Disjoint e e':=by
      intro e' he'
      refine disjoint_left.mpr fun v hve hve'=>?_
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).1
      have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
      have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=by
        intro hh;exact (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ he')
      have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
          ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
        rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
      have hlt:=card_lt_card hssub
      have:=hrem_all v;omega
    have hM' : IsMatch (insert e Mlast):=by
      refine ⟨insert_subset he_av hMl_sub,fun e1 h1 e2 h2 hne=>?_⟩
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact he_disj_Ml e2 h2'
      · exact (he_disj_Ml e1 h1').symm
      · exact hMl_match e1 h1' e2 h2' hne
    have hle:=hMl_max (insert e Mlast) hM'
    rw [card_insert_of_notMem henotMl] at hle;omega
set_option maxHeartbeats 800000 in
private lemma cKSS (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ s∉A.1)
    (hSl_lt : (Finset.univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1).card < 14 - k)
    (N0 : Fin k→ Finset B13)
    (hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_s : ((L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0).card≤ 14 - k)
    (hrem_other : ∀ v : Fin 13,v≠s →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  by_cases hs13 : rem0 s≤ 13 - k
  · exact cKS1 L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by by_cases hvs : v=s;subst hvs;exact hs13;exact hrem_other v hvs)
      (fun A hAc v hv _=>hrem_Slast A hAc v hv)
  · have hs14 : rem0 s=14 - k:=by dsimp only [rem0] at hs13 ⊢;omega
    let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
    have hs_not_Sl : s∉Slast:=fun h=>by
      obtain ⟨A,hAc,hsA⟩:=(mem_filter.mp h).2;exact hs_not A hAc hsA
    let Evs : Finset B13:=(L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0
    have hex_e0 : ∃ e0∈Evs,Disjoint e0 Slast:=by
      by_contra hno
      push Not at hno
      have hhas : ∀ e∈Evs,∃ u∈Slast,u∈e:=fun e he=>by
        obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (hno e he)
        exact ⟨u,hu2,hu1⟩
      have hinj : Set.InjOn (fun e=>if he : e∈Evs then (hhas e he).choose else s) (Evs : Set B13):=by
        intro e1 h1 e2 h2 heq
        have h1' : e1∈Evs:=Finset.mem_coe.mp h1
        have h2' : e2∈Evs:=Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1',dif_pos h2'] at heq
        set u:=(hhas e1 h1').choose
        have huSl : u∈Slast:=(hhas e1 h1').choose_spec.1
        have hu1 : u∈e1:=(hhas e1 h1').choose_spec.2
        have hu2 : u∈e2:=heq ▸ (hhas e2 h2').choose_spec.2
        have hus : u≠s:=fun h=>hs_not_Sl (h ▸ huSl)
        have h1f:=mem_filter.mp (mem_sdiff.mp h1').1
        have h2f:=mem_filter.mp (mem_sdiff.mp h2').1
        have hpair : ∀ e : B13,e.card=2→ s∈e→ u∈e→ e={s,u}:=fun e hec hse hue =>
          eq_of_subset_of_card_le
            (insert_subset hse (singleton_subset_iff.mpr hue))
            (by rw [card_pair hus.symm];omega) |>.symm
        exact (hpair e1 h1f.2.1 h1f.2.2 hu1).trans (hpair e2 h2f.2.1 h2f.2.2 hu2).symm
      have himg : Evs.image (fun e=>if he : e∈Evs then (hhas e he).choose else s)⊆Slast:=by
        intro u hu
        obtain ⟨e,he,rfl⟩:=mem_image.mp hu
        rw [dif_pos he];exact (hhas e he).choose_spec.1
      have hc1:=card_image_of_injOn hinj
      have hc2:=card_le_card himg
      have hEvs : Evs.card=14 - k:=hs14
      change Slast.card < 14 - k at hSl_lt
      omega
    obtain ⟨e0,he0_Evs,he0_disj_Sl⟩:=hex_e0
    have he0_L2 : e0∈L2:=mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he0_Evs).1).1,
      (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.1⟩
    have he0_s : s∈e0:=(mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.2
    have he0_notN0 : e0∉Finset.univ.biUnion N0:=(mem_sdiff.mp he0_Evs).2
    let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧v∉e0∧rem0 v=13 - k
    let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
    let IsMatch (Mset : Finset B13) : Prop :=
      Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
    have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
      ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
    have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
      rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
    have hmax : ∃ Mrest,IsMatch Mrest∧∀ M',IsMatch M'→ M'.card≤ Mrest.card:=by
      let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
      have hSne : S.Nonempty:=by
        obtain ⟨m,hm⟩:=hQ_ex
        exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
      obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
      obtain ⟨Mrest,hMR,_⟩:=(mem_filter.mp hmmaxS).2
      refine ⟨Mrest,hMR,fun M' hM'=>?_⟩
      have hm' : M'.card∈S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
      have:=hmmax_ge _ hm';dsimp only [id] at this;omega
    obtain ⟨Mrest,⟨hMr_sub,hMr_match⟩,hMr_max⟩:=hmax
    have he0_disj_Mr : ∀ e∈Mrest,Disjoint e0 e:=fun e he =>
      disjoint_right.mpr fun v hve hve0=>(mem_filter.mp ((mem_filter.mp (hMr_sub he)).2 hve)).2.2.1 hve0
    let Mlast : Finset B13:=insert e0 Mrest
    let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
    have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
      constructor
      · rintro ⟨c,hc⟩;split_ifs at hc with hcl
        · exact Or.inr hc
        · exact Or.inl ⟨c,hc⟩
      · rintro (⟨c,hc⟩ | he)
        · by_cases hcl : c=c_last
          · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
          · exact ⟨c,by rw [if_neg hcl];exact hc⟩
        · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
    have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
      intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he0_disj_Mr e₂ h2'
        · exact (he0_disj_Mr e₁ h1').symm
        · exact hMr_match e₁ h1' e₂ h2' hne
      · exact hN0_match c e₁ h1 e₂ h2 hne
    have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
      intro A e he;dsimp only [N] at he;split_ifs at he with hcl
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_right.mpr fun v hve0 hvA =>
            disjoint_left.mp he0_disj_Sl hve0 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
        · exact disjoint_right.mpr fun v hve hvA =>
            (mem_filter.mp ((mem_filter.mp (hMr_sub he')).2 hve)).2.1
              (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
      · exact hN0_disjB A e he
    obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
    have hM_le0 : ∀ v : Fin 13,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v∈e0,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card < rem0 v:=by
      intro v hve0
      have hEv_in : e0∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1,(mem_filter.mp he0_L2).2,hve0⟩,he0_notN0⟩
      have hEv_not : e0∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
    · by_cases hvs : v=s
      · rw [hvs];have hlt:=hM_lt_e0 s he0_s;dsimp only [rem0] at hlt;omega
      · have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1;omega
    · let Tset:=Finset.univ.filter fun v : Fin 13 =>
        k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
      refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
        (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2:=(mem_sdiff.mp he).1
      have henotN:=(mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
      have henotMr : e∉Mrest:=fun h=>henotN (mem_union_right _ (mem_insert_of_mem h))
      have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
      have he_sub_T0 : e⊆T0:=by
        intro v hve
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have hrem0_eq : rem0 v=13 - k:=by
          have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1 ⊢;omega
        refine mem_filter.mpr ⟨mem_univ _,?_,?_,hrem0_eq⟩
        · intro hvSl
          obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
          have:=hrem_Slast A hAc v hvA;change rem0 v≤ 12 - k at this;omega
        · intro hve0
          have hlt:=hM_lt_e0 v hve0;omega
      have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
      have he_disj_Mr : ∀ e'∈Mrest,Disjoint e e':=by
        intro e' he'
        refine disjoint_left.mpr fun v hve hve'=>?_
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).1
        have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
        have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
            ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
          rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
        have hlt:=card_lt_card hssub
        have h2:=hrem_other v hvs;omega
      have hM' : IsMatch (insert e Mrest):=by
        refine ⟨insert_subset he_av hMr_sub,fun e1 h1 e2 h2 hne=>?_⟩
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he_disj_Mr e2 h2'
        · exact (he_disj_Mr e1 h1').symm
        · exact hMr_match e1 h1' e2 h2' hne
      have hle:=hMr_max (insert e Mrest) hM'
      rw [card_insert_of_notMem henotMr] at hle;omega
private lemma staircase_matching_even (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (U : B13) (hUeven : U.card % 2=0) (hEU : ∀ e∈E,e⊆U)
    (r : ℕ) (f : Fin r→ Fin 13) (hfinj : Function.Injective f) (hfU : ∀ i,f i∈U)
    (hdeg : ∀ i : Fin r,i.1+1 < U.card→ i.1+1≤ (E.filter fun e=>f i∈e).card) :
    ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
      ∀ i : Fin r,∃ e∈M,f i∈e:=by
  have hr_le : r≤ U.card:=by
    have hsub : Finset.univ.image f⊆U:=image_subset_iff.mpr fun i _=>hfU i
    have hcard:=card_le_card hsub
    rw [card_image_of_injective _ hfinj,card_univ,Fintype.card_fin] at hcard
    exact hcard
  by_cases hlt : r < U.card
  · exact stM E hE2 r f hfinj fun i=>hdeg i (by omega)
  · have hreq : r=U.card:=by omega
    cases r with
    | zero =>
      exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
    | succ q =>
      let f' : Fin q→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
      have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M,hME,hMmatch,hMcov⟩ :=
        stM E hE2 q f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩ (show i.1+1 < U.card by have:=i.2;omega)
      have hM_sub_U : M.biUnion id⊆U:=biUnion_subset.mpr fun e he=>hEU e (hME he)
      have hpw : (M : Set B13).PairwiseDisjoint id:=fun e₁ h1 e₂ h2 hne=>hMmatch e₁ h1 e₂ h2 hne
      have hM_card : (M.biUnion id).card=2*M.card:=by
        rw [card_biUnion hpw]
        calc ∑ e∈M,e.card=∑ _e∈M,2:=sum_congr rfl fun e he=>hE2 e (hME he)
          _=2*M.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      have himg_sub : Finset.univ.image f'⊆M.biUnion id:=by
        intro v hv
        obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        obtain ⟨e,heM,hfe⟩:=hMcov i
        exact mem_biUnion.mpr ⟨e,heM,hfe⟩
      have hq_le : q≤ (M.biUnion id).card:=by
        have hc:=card_le_card himg_sub
        rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin] at hc
        exact hc
      have hle_U : (M.biUnion id).card≤ U.card:=card_le_card hM_sub_U
      have heq_card : (M.biUnion id).card=U.card:=by omega
      have heq_U : M.biUnion id=U:=eq_of_subset_of_card_le hM_sub_U (le_of_eq heq_card.symm)
      refine ⟨M,hME,hMmatch,fun i=>?_⟩
      have hmem : f i∈M.biUnion id:=heq_U.symm ▸ hfU i
      obtain ⟨e,heM,hfe⟩:=mem_biUnion.mp hmem
      exact ⟨e,heM,hfe⟩
private lemma exists_staircase_enum_even (At U : B13) (score : Fin 13→ ℕ)
    (hAtU : At⊆U) (hUeven : U.card % 2=0)
    (hcnt : ∀ b : ℕ,b+1 < U.card→ (At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,min (i.1+1) (U.card - 1)≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card≤ U.card:=card_le_card hAtU
  have hstep : ∀ i : Fin At.card,i.1+1 < U.card→ i.1+1≤ score (f i):=fun i hiU=>by
    by_contra hlt
    have hle : score (f i)≤ i.1:=by omega
    let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
    have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
      intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
    have hcard_sub : sub.card=i.1+1:=by
      rw [card_image_of_injective _ hf_inj]
      refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
        (fun _ _=>mem_univ _)
        (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
        (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
          mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
        (by rw [card_univ,Fintype.card_fin])
    have:=(card_le_card hsub_le).trans (hcnt i.1 hiU);omega
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_cases hiU : i.1+1 < U.card
  · have:=hstep i hiU;omega
  · have hi_eq : i.1+1=U.card:=by have:=i.2;omega
    have hU2 : 2≤ U.card:=by omega
    let i' : Fin At.card:=⟨U.card - 2,by have:=i.2;omega⟩
    have hle_i : i'≤ i:=show i'.1≤ i.1 by dsimp only [i'];omega
    have h1 : score (f i')≤ score (f i):=hmono i' i hle_i
    have h2 : i'.1+1≤ score (f i'):=hstep i' (by dsimp only [i'];omega)
    dsimp only [i'] at h1 h2;omega
private lemma bPDFE (L : Finset B13)
    {k m : ℕ} (S : Fin k→ B13)
    (cols : Fin m→ Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13→ ℕ)
    (A : Fin m→ B13)
    (hA_disj : ∀ t : Fin m,Disjoint (A t) (S (cols t)))
    (hneed : ∀ v : Fin 13,need v≤ (Finset.univ.filter fun t : Fin m=>v∈A t).card)
    (hstair : ∀ t : Fin m,∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧A t=Finset.univ.image f∧
      ∀ i : Fin r,
        (if (Finset.univ \ S (cols t)).card % 2=0
          then min (i.1+1) ((Finset.univ \ S (cols t)).card - 1)
          else i.1+1)+min
          (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧f i∉S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧f i∈A t').card) ≤
          ((L.filter fun e=>e.card=2∧f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k→ Finset B13,
      (∀ c,N0 c⊆L.filter fun e=>e.card=2)∧
      (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)∧
      (∀ c,∀ e∈N0 c,Disjoint e (S c))∧
      (∀ c₁ c₂,c₁≠c₂→ Disjoint (N0 c₁) (N0 c₂))∧
      (∀ c,(∀ i,cols i≠c)→ N0 c=∅)∧
      (∀ v : Fin 13,need v ≤
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card):=by
  let L2:=L.filter fun e=>e.card=2
  suffices hstep : ∀ (s : ℕ) (hs : s≤ m),
      ∃ M : Fin s→ Finset B13,
        (∀ i : Fin s,M i⊆L2)∧
        (∀ i : Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ i : Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩)))∧
        (∀ i j : Fin s,i≠j→ Disjoint (M i) (M j))∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card ≤
          ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion M).card) by
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=hstep m le_rfl
    let N0 : Fin k→ Finset B13:=fun c =>
      if h : ∃ i : Fin m,cols i=c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m,N0 (cols i)=M i:=fun i=>by
      have hex : ∃ j : Fin m,cols j=cols i:=⟨i,rfl⟩
      simp only [N0,dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0=Finset.univ.biUnion M:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨c,hc⟩;dsimp only [N0] at hc;split_ifs at hc with hex
        · exact ⟨hex.choose,hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i,hi⟩;exact ⟨cols i,by rw [hN0_eq i];exact hi⟩
    refine ⟨N0,?_,?_,?_,?_,?_,?_⟩
    · intro c;dsimp only [N0];split_ifs with hex;exact hsub hex.choose;exact empty_subset _
    · intro c;dsimp only [N0];split_ifs with hex;exact hmatch hex.choose;exact fun _ h=>absurd h (notMem_empty _)
    · intro c e he;dsimp only [N0] at he;split_ifs at he with hex
      · rw [← hex.choose_spec];exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne;dsimp only [N0];split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq=>hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro c hc;dsimp only [N0];rw [dif_neg (fun ⟨i,hi⟩=>hc i hi)]
    · intro v;rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m=>m≤ t'.1∧v∈A t').card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro t ht;have:=(mem_filter.mp ht).2.1;omega
      have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m=>0≤ t'.1∧v∈A t') =
        (Finset.univ.filter fun t' : Fin m=>v∈A t'):=by ext t';simp
    rw [hfilt];have:=hneed v;omega
  | succ s ih =>
    intro hsm
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
    let t : Fin m:=⟨s,hsm⟩
    let U : B13:=Finset.univ \ S (cols t)
    let usedE : Finset B13:=Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e)∩usedE).card
    let fut (v : Fin 13) : ℕ:=(Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t').card
    let Eavail : Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
    have hEavail2 : ∀ e∈Eavail,e.card=2:=fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e∈Eavail,e⊆U:=fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v≤ (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')).card:=by
      intro v
      let Ev:=(L.filter fun e=>e.card=2∧v∈e)∩usedE
      let Tv:=Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')
      have hex_col : ∀ e∈Ev,∃ i : Fin s,e∈M i:=fun e he=>by
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp (mem_inter.mp he).2;exact ⟨i,hi⟩
      let g : B13→ Fin m:=fun e =>
        if h : e∈Ev then ⟨(hex_col e h).choose.1,by omega⟩ else t
      have hg_maps : ∀ e∈Ev,g e∈Tv:=fun e he=>by
        simp only [g,dif_pos he,Tv,mem_filter,mem_univ,true_and]
        refine ⟨(hex_col e he).choose.2,fun hvS=>?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec)
          (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev:=fun e₁ h1 e₂ h2 hge=>by
        dsimp only [g] at hge;rw [dif_pos (mem_coe.mp h1),dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose=(hex_col e₂ (mem_coe.mp h2)).choose :=
          Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj:=hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂
          (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2
          (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r,f,hfinj,hAf,hfdeg⟩:=hstair t
    have hfU : ∀ i : Fin r,f i∈U:=fun i =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (hA_disj t) (hAf ▸ mem_image_of_mem f (mem_univ i))⟩
    let Iact : Finset (Fin r):=Finset.univ.filter fun i : Fin r=>mdegPrev (f i)+fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r:=Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card→ Fin 13:=fun j=>f (emb j)
    have hfAct_inj : Function.Injective fAct:=hfinj.comp emb.injective
    have hfAct_U : ∀ j : Fin Iact.card,fAct j∈U:=fun j=>hfU (emb j)
    have hdeg_core : ∀ j : Fin Iact.card,
        (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) ≤
        (Eavail.filter fun e=>fAct j∈e).card:=by
      intro j
      have hmemI : emb j∈Iact:=orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j))+fut (f (emb j)) < need (f (emb j)):=(mem_filter.mp hmemI).2
      have hle_pf:=hmdeg_le_pf (f (emb j))
      have hdeg_all:=hfdeg (emb j)
      let v:=f (emb j)
      let AllAvail:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)⊆Eavail.filter fun e=>v∈e:=by
        intro e he
        obtain ⟨heA,henotU⟩:=mem_sdiff.mp he
        obtain ⟨he2v,hdj⟩:=mem_filter.mp heA
        obtain ⟨heL,hec2,hve⟩:=mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL,hec2⟩,
          fun hu=>henotU (mem_inter.mpr ⟨he2v,hu⟩)⟩,hdj⟩,hve⟩
      have hc1 : AllAvail.card≤ (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card+mdegPrev v:=by
        have hsu : AllAvail⊆(AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)) ∪
            ((L.filter fun e=>e.card=2∧v∈e)∩usedE):=fun e he=>by
          by_cases h : e∈(L.filter fun e=>e.card=2∧v∈e)∩usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card ≤
          (Eavail.filter fun e=>fAct j∈e).card:=by
        convert card_le_card hsub_av using 2
      change (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) +
        min _ (need v - 1 - fut v)≤ AllAvail.card at hdeg_all
      change mdegPrev v+fut v < need v at hact
      change mdegPrev v≤ _ at hle_pf
      omega
    have hj_le_emb : ∀ j : Fin Iact.card,j.1≤ (emb j).1:=by
      have hmono : ∀ n : ℕ,∀ (a : Fin Iact.card),a.1=n→ a.1≤ (emb a).1:=by
        intro n
        induction n with
        | zero=>intro a ha;omega
        | succ n ihn =>
          intro a ha
          let a' : Fin Iact.card:=⟨n,by omega⟩
          have h1:=ihn a' rfl
          have h2 : emb a' < emb a:=emb.strictMono (by change n < a.1;omega)
          change n≤ (emb a').1 at h1;change (emb a').1 < (emb a).1 at h2;omega
      exact fun j=>hmono j.1 j rfl
    have hex_Mnew : ∃ Mnew⊆Eavail,
        (∀ e₁∈Mnew,∀ e₂∈Mnew,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ j : Fin Iact.card,∃ e∈Mnew,fAct j∈e:=by
      by_cases hUeven : U.card % 2=0
      · refine staircase_matching_even Eavail hEavail2 U hUeven hEavailU Iact.card fAct hfAct_inj hfAct_U fun j hjU=>?_
        have h1:=hdeg_core j
        rw [if_pos hUeven] at h1
        have h2:=hj_le_emb j
        omega
      · refine stM Eavail hEavail2 Iact.card fAct hfAct_inj fun j=>?_
        have h1:=hdeg_core j
        rw [if_neg hUeven] at h1
        have h2:=hj_le_emb j
        omega
    obtain ⟨Mnew,hMnewE,hMnew_match,hMnew_cov⟩:=hex_Mnew
    let M' : Fin (s+1)→ Finset B13:=fun i =>
      if h : i.1 < s then M ⟨i.1,h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M'=usedE∪Mnew:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,usedE]
      constructor
      · rintro ⟨i,hi⟩;dsimp only [M'] at hi;split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1,h⟩,hi⟩
        · exact Or.inr hi
      · rintro (⟨i,hi⟩ | hi)
        · exact ⟨⟨i.1,by omega⟩,by simp [M',i.2,hi]⟩
        · exact ⟨⟨s,by omega⟩,by simp [M',hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE:=disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M',?_,?_,?_,?_,?_⟩
    · intro i;dsimp only [M'];split_ifs with h
      · exact hsub ⟨i.1,h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i;dsimp only [M'];split_ifs with h
      · exact hmatch ⟨i.1,h⟩
      · exact hMnew_match
    · intro i e he;dsimp only [M'] at he;split_ifs at he with h
      · exact hdisjS ⟨i.1,h⟩ e he
      · have hti : (⟨i.1,lt_of_lt_of_le i.2 hsm⟩ : Fin m)=t:=Fin.ext (by have:=i.2;change i.1=s;omega)
        rw [hti];exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij;dsimp only [M'];split_ifs with hi hj hj
      · exact hpdisj ⟨i.1,hi⟩ ⟨j.1,hj⟩ (fun h=>hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1,hi⟩,mem_univ _,h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1,hj⟩,mem_univ _,h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card =
          (if v∈A t then 1 else 0)+fut v:=by
        have hdisj_f : Disjoint (if v∈A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2=>?_
            rw [mem_singleton.mp h1] at h2;have:=(mem_filter.mp h2).2.1;omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t') =
            (if v∈A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          ext t';simp only [mem_filter,mem_univ,true_and,mem_union]
          by_cases ht' : t'=t
          · subst ht';split_ifs with hv <;> simp [t,hv]
          · have hne : t'.1≠s:=fun h=>ht' (Fin.ext h)
            split_ifs <;> simp [t,ht'] <;> omega
        rw [hun,card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev:=hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m=>s+1≤ t'.1∧v∈A t').card=fut v:=rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v≤ ((L.filter fun e=>e.card=2∧v∈e)∩(usedE∪Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v∈A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v+fut v < need v
        · obtain ⟨i,_,rfl⟩:=mem_image.mp (hAf ▸ hvA)
          have hiI : i∈Iact:=mem_filter.mpr ⟨mem_univ i,hact⟩
          have hex_j : ∃ j : Fin Iact.card,emb j=i:=by
            have:=Finset.range_orderEmbOfFin Iact rfl
            have hm : i∈Set.range emb:=by rw [this];exact hiI
            exact hm
          obtain ⟨j,hj⟩:=hex_j
          obtain ⟨e,heMnew,hve⟩:=hMnew_cov j
          dsimp only [fAct] at hve;rw [hj] at hve
          have heL2v : e∈L.filter fun e=>e.card=2∧f i∈e:=by
            have heL2:=(mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1,(mem_filter.mp heL2).2,hve⟩
          have he_not_prev : e∉(L.filter fun e=>e.card=2∧f i∈e)∩usedE:=fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e=>e.card=2∧f i∈e)∩usedE) ⊆
              (L.filter fun e=>e.card=2∧f i∈e)∩(usedE∪Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v,mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc:=card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i)+1≤ _ at hinc
          change need (f i) - fut (f i)≤ _
          change need (f i) - (1+fut (f i))≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0+fut v)≤ mdegPrev v at hcov_prev
        omega
private def cumCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) : ℕ :=
  b+if 0 < evenFree c∧evenFree c≤ b then 1 else 0
private def nL2R (L : Finset B13) (v w : Fin 13) : Prop :=
  v≠w∧∀ e∈L,e.card=2→ ¬(v∈e∧w∈e)
private lemma nonL2Rel_iff_exists_L3 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    {v w : Fin 13} :
    nL2R L v w↔ v≠w∧∃ b∈L.filter fun b=>3≤ b.card,v∈b∧w∈b:=by
  constructor
  · rintro ⟨hne,hno2⟩
    refine ⟨hne,?_⟩
    obtain ⟨b,hbL,hvb,hwb⟩:=hcov v w hne
    have hge2:=hsize b hbL
    have hne2 : b.card≠2:=fun h2=>hno2 b hbL h2 ⟨hvb,hwb⟩
    exact ⟨b,mem_filter.mpr ⟨hbL,by omega⟩,hvb,hwb⟩
  · rintro ⟨hne,b,hb3,hvb,hwb⟩
    refine ⟨hne,fun e heL he2 ⟨hve,hwe⟩=>?_⟩
    obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
    have hne_be : b≠e:=fun h=>by subst h;omega
    have hsub : ({v,w} : B13)⊆b∩e:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hvb,hve⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb,hwe⟩
    have hc:=card_le_card hsub
    rw [card_pair hne] at hc
    have:=hlin b hbL e heL hne_be
    omega
private lemma card_nonL2Rel_from (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (v : Fin 13) :
    (Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let Bv:=L3.filter fun b=>v∈b
  have hEq : (Finset.univ.filter fun w : Fin 13=>nL2R L v w)=Bv.biUnion (fun b=>b.erase v):=by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_erase,Bv,L3]
    rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
    constructor
    · rintro ⟨hne,b,hb3,hvb,hwb⟩
      exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb⟩
    · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb⟩
      exact ⟨hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
  rw [hEq,card_biUnion]
  · have hsum : ∑ b∈Bv,(b.erase v).card=∑ b∈Bv,(2+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
      have hle4:=hb4 b hbL
      rw [card_erase_of_mem hvb]
      split_ifs <;> omega
    rw [hsum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : (Bv.filter fun b=>b.card=4)=L4.filter fun b=>v∈b:=by
      ext b;simp only [Bv,L3,L4,mem_filter]
      constructor
      · rintro ⟨⟨⟨hbL,_⟩,hvb⟩,h4⟩;exact ⟨⟨hbL,h4⟩,hvb⟩
      · rintro ⟨⟨hbL,h4⟩,hvb⟩;exact ⟨⟨⟨hbL,by omega⟩,hvb⟩,h4⟩
    rw [hf];rfl
  · intro b1 h1 b2 h2 hne
    refine disjoint_left.mpr fun w hw1 hw2=>?_
    obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
    obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
    obtain ⟨hwne,hwb1⟩:=mem_erase.mp hw1
    obtain ⟨_,hwb2⟩:=mem_erase.mp hw2
    have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hv1,hv2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
    have hc:=card_le_card hsub
    rw [card_pair hwne.symm] at hc
    have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
    omega
private lemma sum_nonL2Rel_all (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) :
    ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      6*(L.filter fun b=>3≤ b.card).card+6*(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  have h1 : ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*(∑ v : Fin 13,(L3.filter fun b=>v∈b).card) +
      ∑ v : Fin 13,(L4.filter fun b=>v∈b).card:=by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  rw [h1]
  have hsum_deg : ∀ S : Finset B13,∑ v : Fin 13,(S.filter fun b=>v∈b).card=∑ b∈S,b.card:=fun S=>by
    calc ∑ v : Fin 13,(S.filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈S,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈S,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈S,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
  rw [hsum_deg L3,hsum_deg L4]
  have hL3_sum : ∑ b∈L3,b.card=3*L3.card+L4.card:=by
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hL4_sum : ∑ b∈L4,b.card=4*L4.card:=by
    calc ∑ b∈L4,b.card=∑ _b∈L4,4:=sum_congr rfl fun b hb=>(mem_filter.mp hb).2
      _=4*L4.card:=by rw [sum_const,smul_eq_mul,mul_comm]
  rw [hL3_sum,hL4_sum];dsimp only [L3,L4];omega
private theorem bc_pen_ordered_pairs_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card+(6*L3.card+6*L4.card) ≤
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card) +
        H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hsym : ∀ v w : Fin 13,nL2R L v w↔ nL2R L w v:=fun v w=>by
    constructor <;> rintro ⟨hne,h⟩ <;> exact ⟨hne.symm,fun e heL he2 ⟨h1,h2⟩=>h e heL he2 ⟨h2,h1⟩⟩
  let P_AA:=∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card
  let P_AH:=∑ v∈Vact,(Hset.filter fun w=>nL2R L v w).card
  let P_HA:=∑ v∈Hset,(Vact.filter fun w=>nL2R L v w).card
  let P_HH:=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
  have hpart_w : ∀ v : Fin 13,
      (Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      (Vact.filter fun w=>nL2R L v w).card+(Hset.filter fun w=>nL2R L v w).card:=fun v=>by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [hu,filter_union,card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
  have htot : P_AA+P_AH+P_HA+P_HH=6*L3.card+6*L4.card:=by
    have h1:=sum_nonL2Rel_all L hsize hlin hcov hb4
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    have h1' : (∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card) +
        (∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card) =
        6*L3.card+6*L4.card:=by
      rw [← sum_union hdj,← hu];exact h1
    have hA : ∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card=P_AA+P_AH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    have hH : ∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card=P_HA+P_HH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    omega
  have hAH_eq : P_AH=P_HA:=by
    calc P_AH=∑ v∈Vact,∑ w∈Hset,(if nL2R L v w then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L v w then 1 else 0):=Finset.sum_comm
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L w v then 1 else 0) :=
            sum_congr rfl fun w _=>sum_congr rfl fun v _=>by simp [hsym v w]
      _=P_HA:=sum_congr rfl fun w _=>by rw [sum_boole];rfl
  have hsumA : P_AA+P_AH =
      ∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card):=by
    calc P_AA+P_AH=∑ v∈Vact,(Finset.univ.filter fun w=>nL2R L v w).card:=by
            rw [← sum_add_distrib];exact sum_congr rfl fun v _=>(hpart_w v).symm
      _=∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card) :=
            sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  have hHH_le : P_HH≤ H*(H - 1):=by
    calc P_HH=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card:=rfl
      _≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  have h2sum : 2*(P_AA+P_AH) =
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card):=by
    rw [hsumA,mul_sum];exact sum_congr rfl fun v _=>by omega
  change P_AA+(6*L3.card+6*L4.card)≤ _
  omega
private def sDot (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) : ℤ :=
  lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) 0
private lemma sparseDot_foldl_shift (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) (init : ℤ) :
    lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) init=init+sDot lam f:=by
  induction lam generalizing init with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [List.foldl_cons,sDot]
    rw [ih,ih (0+(p.2 : ℤ)*f p.1)]
    ring
private lemma sparseDot_sum {α : Type*} (S : Finset α) (lam : List (ℕ × ℕ)) (g : ℕ→ α→ ℤ) :
    ∑ x∈S,sDot lam (fun r=>g r x)=sDot lam (fun r=>∑ x∈S,g r x):=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hL : ∀ x∈S,rs.foldl (fun acc q=>acc+(q.2 : ℤ)*g q.1 x) ((p.2 : ℤ)*g p.1 x) =
        (p.2 : ℤ)*g p.1 x+sDot rs (fun r=>g r x):=fun x _ =>
      sparseDot_foldl_shift rs (fun r=>g r x) ((p.2 : ℤ)*g p.1 x)
    rw [sum_congr rfl hL,sum_add_distrib,← mul_sum,ih]
    rw [sparseDot_foldl_shift rs (fun r=>∑ x∈S,g r x) ((p.2 : ℤ)*∑ x∈S,g p.1 x)]
private lemma sparseDot_le (lam : List (ℕ × ℕ)) (f g : ℕ→ ℤ) (h : ∀ r,f r≤ g r) :
    sDot lam f≤ sDot lam g:=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift,sparseDot_foldl_shift]
    have hp : (p.2 : ℤ)*f p.1≤ (p.2 : ℤ)*g p.1 :=
      mul_le_mul_of_nonneg_left (h p.1) (Int.natCast_nonneg p.2)
    linarith
private theorem farkas_direct_bcpen_cap
    (Vact Ac : B13) (hAc_sub : Ac⊆Vact)
    (ty : Fin 13→ ℕ)
    (X : ℕ→ ℕ) (df : ℕ→ ℕ) (d3v d4v : ℕ→ ℕ)
    (D b L3c L4c H : ℕ)
    (hPAA : ∑ v∈Ac,df (ty v)+(6*L3c+6*L4c) ≤
      ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1))
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (S_lam mu : ℕ) (hS : 0 < S_lam) (lam : List (ℕ × ℕ))
    (hcol_in : ∀ v∈Ac,
      ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) +
        (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hcol_out : ∀ v∈Vact,v∉Ac →
      (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB+(mu : ℤ)*((H*(H - 1) : ℕ) : ℤ) ≤
      ((S_lam*D*b : ℕ) : ℤ)+(mu : ℤ)*((6*L3c+6*L4c : ℕ) : ℤ)) :
    ∑ v∈Ac,X (ty v)≤ D*b:=by
  suffices hmul : S_lam*∑ v∈Ac,X (ty v)≤ S_lam*(D*b) from
    Nat.le_of_mul_le_mul_left hmul hS
  have h1 : S_lam*∑ v∈Ac,X (ty v) ≤
      (∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)))+mu*∑ v∈Ac,df (ty v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v _=>by omega
  have h2 : ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) ≤
      sDot lam rowB:=by
    have hsplit : ∑ v∈Vact,((if v∈Ac then (S_lam*X (ty v) - mu*df (ty v) : ℕ) else 0 : ℤ) +
          (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ)) ≤
        ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=by
      refine sum_le_sum fun v hv=>?_
      by_cases hva : v∈Ac
      · simp only [if_pos hva];exact hcol_in v hva
      · simp only [if_neg hva,zero_add];exact hcol_out v hv hva
    have hA_eq : ∑ v∈Vact,(if v∈Ac then ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) else 0) =
        ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ):=by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hAc_sub,Nat.cast_sum]
    have hM_eq : ∑ v∈Vact,(mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) =
        (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ):=by
      rw [← mul_sum,← Nat.cast_sum]
    rw [sum_add_distrib,hA_eq,hM_eq] at hsplit
    calc _≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=hsplit
      _=sDot lam (fun r=>∑ v∈Vact,rowA r (ty v)):=sparseDot_sum Vact lam (fun r v=>rowA r (ty v))
      _≤ sDot lam rowB:=sparseDot_le lam _ _ hrows
  have hPAA_z : ((∑ v∈Ac,df (ty v) : ℕ) : ℤ)+((6*L3c+6*L4c : ℕ) : ℤ) ≤
      ((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ)+((H*(H - 1) : ℕ) : ℤ):=by
    exact_mod_cast hPAA
  have h1_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ) ≤
      ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Ac,df (ty v) : ℕ) : ℤ):=by
    exact_mod_cast h1
  have hmu_nn : (0 : ℤ)≤ (mu : ℤ):=Int.natCast_nonneg mu
  have hPAA_mul:=mul_le_mul_of_nonneg_left hPAA_z hmu_nn
  have hfin_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ)≤ ((S_lam*(D*b) : ℕ) : ℤ):=by
    have hcast : ((S_lam*D*b : ℕ) : ℤ)=((S_lam*(D*b) : ℕ) : ℤ):=by
      rw [Nat.mul_assoc]
    linarith
  exact_mod_cast hfin_z
private theorem hrow_L3_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    4*L3.card+2*L4.card ≤
      2*∑ v∈Vact,(L3.filter fun b=>v∈b).card+H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot_d3 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card +
      ∑ v∈Hset,(L3.filter fun b=>v∈b).card=3*L3.card+L4.card:=by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [← sum_union hdj,← hu]
    have hsum_deg : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [hsum_deg]
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hH_d3 : ∑ v∈Hset,(L3.filter fun b=>v∈b).card=∑ b∈L3,(b∩Hset).card:=by
    calc ∑ v∈Hset,(L3.filter fun b=>v∈b).card
        = ∑ v∈Hset,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L3,∑ v∈Hset,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈L3,(b∩Hset).card:=sum_congr rfl fun b _=>by
            rw [sum_boole]
            have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
            rw [hf];rfl
  have hquad : 2*∑ b∈L3,(b∩Hset).card ≤
      2*L3.card+∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
    have h2L3 : 2*L3.card=∑ _b∈L3,2:=by rw [sum_const,smul_eq_mul,mul_comm]
    rw [mul_sum,h2L3,← sum_add_distrib]
    refine sum_le_sum fun b _=>?_
    rcases (b∩Hset).card with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel];nlinarith
  have hP_HH : ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1)≤ H*(H - 1):=by
    have hper_v : ∀ v∈Hset,
        (Hset.filter fun w=>nL2R L v w).card =
          ∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0):=fun v hvH=>by
      let Bv:=L3.filter fun b=>v∈b
      have hEq : (Hset.filter fun w=>nL2R L v w)=Bv.biUnion (fun b=>(b∩Hset).erase v):=by
        ext w
        simp only [mem_filter,mem_biUnion,mem_erase,mem_inter,Bv,L3]
        rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
        constructor
        · rintro ⟨hwH,hne,b,hb3,hvb,hwb⟩
          exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb,hwH⟩
        · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb,hwH⟩
          exact ⟨hwH,hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
      rw [hEq,card_biUnion]
      · rw [← sum_filter]
        refine sum_congr rfl fun b hb=>?_
        exact card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2,hvH⟩)
      · intro b1 h1 b2 h2 hne
        refine disjoint_left.mpr fun w hw1 hw2=>?_
        obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
        obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
        obtain ⟨hwne,hwb1'⟩:=mem_erase.mp hw1
        have hwb1 : w∈b1:=(mem_inter.mp hwb1').1
        obtain ⟨_,hwb2'⟩:=mem_erase.mp hw2
        have hwb2 : w∈b2:=(mem_inter.mp hwb2').1
        have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hv1,hv2⟩
          · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
        have hc:=card_le_card hsub
        rw [card_pair hwne.symm] at hc
        have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
        omega
    have hsum_eq : ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card =
        ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
      calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
          = ∑ v∈Hset,∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0) :=
              sum_congr rfl fun v hv=>hper_v v hv
        _=∑ b∈L3,∑ v∈Hset,(if v∈b then (b∩Hset).card - 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=sum_congr rfl fun b _=>by
              rw [← sum_filter,sum_const,smul_eq_mul]
              have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
              rw [hf]
    rw [← hsum_eq]
    calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
        ≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  omega
private theorem farkas_direct_infeas
    (Vact : B13) (ty : Fin 13→ ℕ)
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (lam : List (ℕ × ℕ))
    (hcol : ∀ v∈Vact,0≤ sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB < 0) :
    False:=by
  have h1 : (0 : ℤ)≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)) :=
    sum_nonneg fun v hv=>hcol v hv
  have h2 : ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v))≤ sDot lam rowB:=by
    rw [sparseDot_sum Vact lam (fun r v=>rowA r (ty v))]
    exact sparseDot_le lam _ _ hrows
  linarith
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  Finset.univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔ ∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
private def sumNat (n : ℕ) (f : ℕ→ ℕ) : ℕ :=
  (List.range n).foldl (fun acc j=>acc+f j) 0
private lemma sNEq (n : ℕ) (f : ℕ→ ℕ) :
    sumNat n f=∑ i : Fin n,f i.1:=by
  induction n with
  | zero=>simp [sumNat]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih]
    unfold sumNat
    rw [List.range_succ,List.foldl_append]
    simp
private def pairGPrevNat (allowB pairGB : ℕ→ Bool) (c : ℕ) : ℕ :=
  let bef:=sumNat c fun j=>if allowB j then 1 else 0
  let befPG:=sumNat c fun j=>if allowB j&&pairGB j then 1 else 0
  if pairGB c then bef - befPG else (bef - befPG)+min 1 befPG
private def pairGPrevBound {m : ℕ} (allow pairG : Finset (Fin m)) (c : Fin m) : ℕ :=
  let bef:=(allow.filter fun j=>j.1 < c.1).card
  let befPG:=(allow.filter fun j=>j.1 < c.1∧j∈pairG).card
  if c∈pairG then bef - befPG else (bef - befPG)+min 1 befPG
private lemma future_slack_pairgroup {m : ℕ} (Sch allow pairG : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hcard : Sch.card=nd) (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card≤ min (nd - 1) (pairGPrevBound allow pairG c):=by
  let Slt:=Sch.filter fun j=>j.1 < c.1
  let Sgt:=Sch.filter fun j=>c.1 < j.1
  have hpart_Sch : Slt.card+1+Sgt.card=Sch.card:=by
    have hdj1 : Disjoint Slt {c}:=disjoint_left.mpr fun j h1 h2=>by
      have:=(mem_filter.mp h1).2;rw [mem_singleton.mp h2] at this;omega
    have hdj2 : Disjoint (Slt∪{c}) Sgt:=disjoint_left.mpr fun j h1 h2=>by
      have hgt:=(mem_filter.mp h2).2
      rcases mem_union.mp h1 with hlt | heq
      · have:=(mem_filter.mp hlt).2;omega
      · rw [mem_singleton.mp heq] at hgt;omega
    have hu : (Slt∪{c})∪Sgt=Sch:=by
      ext j;simp only [Slt,Sgt,mem_union,mem_filter,mem_singleton]
      constructor
      · rintro ((⟨hj,_⟩ | rfl) | ⟨hj,_⟩);exact hj;exact hc;exact hj
      · intro hj
        rcases lt_trichotomy j.1 c.1 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hj,h1⟩)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr ⟨hj,h3⟩
    rw [← hu,card_union_of_disjoint hdj2,card_union_of_disjoint hdj1,card_singleton]
  have hSlt_eq : nd - 1 - Sgt.card=Slt.card:=by omega
  rw [hSlt_eq]
  refine le_min (by omega) ?_
  have hpart_lt : (Slt \ pairG).card+(Slt∩pairG).card=Slt.card:=by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hA_part : (allow.filter fun j=>j.1 < c.1∧j∉pairG).card +
      (allow.filter fun j=>j.1 < c.1∧j∈pairG).card =
      (allow.filter fun j=>j.1 < c.1).card:=by
    have hd : Disjoint (allow.filter fun j=>j.1 < c.1∧j∉pairG)
        (allow.filter fun j=>j.1 < c.1∧j∈pairG) :=
      disjoint_left.mpr fun j h1 h2=>(mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← card_union_of_disjoint hd];congr 1
    ext j;simp only [mem_union,mem_filter];tauto
  have h1 : (Slt \ pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∉pairG).card :=
    card_le_card fun j hj=>by
      have hjS:=(mem_sdiff.mp hj).1;have hjnp:=(mem_sdiff.mp hj).2
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hjS).1,(mem_filter.mp hjS).2,hjnp⟩
  dsimp only [pairGPrevBound]
  split_ifs with hcpg
  · have h2 : (Slt∩pairG).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro j hj
      have hjlt : j.1 < c.1:=(mem_filter.mp (mem_inter.mp hj).1).2
      have hne : j≠c:=fun h=>by rw [h] at hjlt;omega
      have hsub2 : ({j,c} : Finset (Fin m))⊆Sch∩pairG :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,hcpg⟩))
      have:=(card_pair hne).symm ▸ card_le_card hsub2;omega
    omega
  · have h2a : (Slt∩pairG).card≤ 1 :=
      (card_le_card fun j hj=>mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩).trans hpg
    have h2b : (Slt∩pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∈pairG).card :=
      card_le_card fun j hj=>mem_filter.mpr ⟨hsub (mem_filter.mp (mem_inter.mp hj).1).1,
        (mem_filter.mp (mem_inter.mp hj).1).2,(mem_inter.mp hj).2⟩
    omega
private def extRowA (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c : ℕ) (r i : ℕ) : ℤ :=
  if r < nR0 then baseA r i
  else if r=nR0 then 1
  else if r=nR0+1 then -1
  else if r=nR0+2 then -2*(d3v i : ℤ)
  else if r=nR0+3 then if inCB i c then 0 else 1
  else if r=nR0+4 then if inCB i c then 0 else -1
  else 0
private def extRowB (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (r : ℕ) : ℤ :=
  if r < nR0 then baseB r
  else if r=nR0 then ((13 - H : ℕ) : ℤ)
  else if r=nR0+1 then -((13 - H : ℕ) : ℤ)
  else if r=nR0+2 then ((H*(H - 1) : ℕ) : ℤ) - ((4*L3c+2*n4 : ℕ) : ℤ)
  else if r=nR0+3 then (uc : ℤ)
  else if r=nR0+4 then -(uc : ℤ)
  else 0
private def ResEdge {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v∨0 < f v u
private def netFlow {N : ℕ} (f : Fin N→ Fin N→ ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N,(f x y : ℤ)) - (∑ y : Fin N,(f y x : ℤ))
private noncomputable def augOne {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) :
    Fin N→ Fin N→ ℕ :=
  if f u v < cap u v then
    fun a b=>if a=u∧b=v then f a b+1 else f a b
  else
    fun a b=>if a=v∧b=u then f a b - 1 else f a b
private lemma augOne_le {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (hcap : ∀ a b,f a b≤ cap a b)
    (u v : Fin N) (a b : Fin N) : augOne cap f u v a b≤ cap a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];split_ifs with h2
    · rcases h2 with ⟨rfl,rfl⟩;omega
    · exact hcap a b
  · rw [if_neg hlt];split_ifs
    · have:=hcap a b;omega
    · exact hcap a b
private lemma augOne_eq_other {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v a b : Fin N)
    (h1 : ¬ (a=u∧b=v)) (h2 : ¬ (a=v∧b=u)) :
    augOne cap f u v a b=f a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];rw [if_neg h1]
  · rw [if_neg hlt];rw [if_neg h2]
private lemma augOne_netFlow {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (huv : ResEdge cap f u v) (x : Fin N) :
    netFlow (augOne cap f u v) x =
      netFlow f x+(if x=u then (1 : ℤ) else 0) - (if x=v then (1 : ℤ) else 0):=by
  dsimp only [augOne,netFlow]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have hsum1 : ∑ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ))+(if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ)+(if x=u∧y=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ))+(if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ)+(if y=u∧x=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    rw [hsum1,hsum2];ring
  · rw [if_neg hlt]
    have hpos : 0 < f v u:=huv.resolve_left hlt
    have hsum1 : ∑ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ)) - (if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) - (if x=v∧y=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    have hsum2 : ∑ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ)) - (if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) - (if y=v∧x=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    rw [hsum1,hsum2];ring
private noncomputable def augPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) :
    List (Fin N)→ (Fin N→ Fin N→ ℕ)
  | []=>f
  | [_]=>f
  | u :: v :: rest=>augPath cap (augOne cap f u v) (v :: rest)
private def IsResPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) : List (Fin N)→ Prop
  | []=>False
  | [_]=>True
  | u :: v :: rest=>ResEdge cap f u v∧IsResPath cap f (v :: rest)
private lemma isResPath_augOne_tail {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (rest : List (Fin N)) (hnd : (u :: v :: rest).Nodup)
    (hp : IsResPath cap f (v :: rest)) :
    IsResPath cap (augOne cap f u v) (v :: rest):=by
  have hu_notin : u∉v :: rest:=(List.nodup_cons.mp hnd).1
  suffices h : ∀ (l : List (Fin N)),u∉l→ IsResPath cap f l→ IsResPath cap (augOne cap f u v) l from
    h (v :: rest) hu_notin hp
  intro l
  induction l with
  | nil=>intro _ h;exact h
  | cons a t ih =>
    cases t with
    | nil=>intro _ _;trivial
    | cons b t' =>
      intro hnu ⟨hab,hrest⟩
      have hau : a≠u:=fun h=>hnu (h ▸ List.mem_cons_self)
      have hbu : b≠u:=fun h=>hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have hab' : ResEdge cap (augOne cap f u v) a b:=by
        dsimp only [ResEdge] at hab ⊢
        rw [augOne_eq_other cap f u v a b (fun h=>hau h.1) (fun h=>hbu h.2),
            augOne_eq_other cap f u v b a (fun h=>hbu h.1) (fun h=>hau h.2)]
        exact hab
      exact ⟨hab',ih (fun h=>hnu (List.mem_cons_of_mem _ h)) hrest⟩
private lemma augPath_spec {N : ℕ} (cap : Fin N→ Fin N→ ℕ) :
    ∀ (p : List (Fin N)) (f : Fin N→ Fin N→ ℕ) (a b : Fin N),
      (∀ x y,f x y≤ cap x y) →
      p.Nodup→ IsResPath cap f p→ p.head?=some a→ p.getLast?=some b →
      (∀ x y,augPath cap f p x y≤ cap x y)∧
      ∀ x : Fin N,netFlow (augPath cap f p) x =
        netFlow f x+(if x=a then (1 : ℤ) else 0) - (if x=b then (1 : ℤ) else 0):=by
  intro p
  induction p with
  | nil=>intro _ _ _ _ _ hp;cases hp
  | cons u t ih =>
    cases t with
    | nil =>
      intro f a b hcap _ _ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      simp only [List.getLast?_singleton,Option.some.injEq] at hlt
      subst hhd;subst hlt
      exact ⟨hcap,fun x=>by dsimp only [augPath];ring⟩
    | cons v rest =>
      intro f a b hcap hnd ⟨huv,hrest⟩ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      subst hhd
      have hlt' : (v :: rest).getLast?=some b:=by simpa [List.getLast?_cons_cons] using hlt
      have hcap1:=augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup:=(List.nodup_cons.mp hnd).2
      have hrest1:=isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2,hnet2⟩:=ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2,fun x=>?_⟩
      dsimp only [augPath];rw [hnet2 x,augOne_netFlow cap f u v huv x];ring
private lemma exists_nodup_resPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (a b : Fin N)
    (hex : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some a∧p.getLast?=some b) :
    ∃ p : List (Fin N),p.Nodup∧IsResPath cap f p∧p.head?=some a∧p.getLast?=some b:=by
  have hexn : ∃ n : ℕ,∃ p : List (Fin N),p.length=n∧IsResPath cap f p∧
      p.head?=some a∧p.getLast?=some b :=
    let ⟨p,hp⟩:=hex;⟨p.length,p,rfl,hp⟩
  obtain ⟨p,hlen,hres,hhd,hlt⟩:=Nat.find_spec hexn
  refine ⟨p,?_,hres,hhd,hlt⟩
  by_contra hdup
  have hsplit : ∃ (l₁ l₂ l₃ : List (Fin N)) (x : Fin N),p=l₁ ++ x :: l₂ ++ x :: l₃:=by
    clear hlen hres hhd hlt hex hexn
    induction p with
    | nil=>exact absurd List.nodup_nil hdup
    | cons y ys ih =>
      rw [List.nodup_cons] at hdup;push Not at hdup
      by_cases hy : y∈ys
      · obtain ⟨l₂,l₃,rfl⟩:=List.append_of_mem hy;exact ⟨[],l₂,l₃,y,rfl⟩
      · obtain ⟨l₁,l₂,l₃,x,rfl⟩:=ih (hdup hy);exact ⟨y :: l₁,l₂,l₃,x,rfl⟩
  obtain ⟨l₁,l₂,l₃,x,rfl⟩:=hsplit
  let p':=l₁ ++ x :: l₃
  have hlen_lt : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length:=by
    simp only [p',List.length_append,List.length_cons];omega
  have hres_app : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ z :: v)→ IsResPath cap f (u ++ [z])∧IsResPath cap f (z :: v):=by
    intro u
    induction u with
    | nil=>intro v z h;exact ⟨trivial,h⟩
    | cons w ws ih =>
      intro v z h
      cases ws with
      | nil=>rcases h with ⟨hwz,hzv⟩;exact ⟨⟨hwz,trivial⟩,hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2,hrest⟩
        obtain ⟨h1,h2⟩:=ih v z hrest;exact ⟨⟨hww2,h1⟩,h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ [z])→ IsResPath cap f (z :: v)→ IsResPath cap f (u ++ z :: v):=by
    intro u
    induction u with
    | nil=>intro v z _ h;exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil=>rcases h1 with ⟨hwz,_⟩;exact ⟨hwz,h2⟩
      | cons w2 ws2=>rcases h1 with ⟨hww2,h1'⟩;exact ⟨hww2,ih v z h1' h2⟩
  have h12:=hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3:=(hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IsResPath cap f p':=hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head?=some a:=by
    cases l₁ with
    | nil=>simp only [p',List.nil_append,List.head?_cons] at hhd ⊢;exact hhd
    | cons w ws=>simp only [p',List.cons_append,List.head?_cons] at hhd ⊢;exact hhd
  have hlt' : p'.getLast?=some b:=by
    have hne1 : (x :: l₃)≠[]:=List.cons_ne_nil _ _
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast?=(x :: l₃).getLast?:=by
      rw [show l₁ ++ x :: l₂ ++ x :: l₃=(l₁ ++ x :: l₂) ++ x :: l₃ by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hne1]
    rw [List.getLast?_append_of_ne_nil _ hne1,← h1,hlt]
  have hmin:=Nat.find_min' hexn ⟨p',rfl,hres',hhd',hlt'⟩
  omega
private lemma ford_fulkerson_flow_or_cut {N : ℕ} (cap : Fin N→ Fin N→ ℕ)
    (src sink : Fin N) (hne : src≠sink) (T : ℕ) :
    (∃ f : Fin N→ Fin N→ ℕ,
      (∀ u v,f u v≤ cap u v)∧
      (∀ x,x≠src→ x≠sink→ netFlow f x=0)∧
      (T : ℤ)≤ netFlow f src)∨
    (∃ S : Finset (Fin N),src∈S∧sink∉S∧
      ∑ u∈S,∑ v∈Finset.univ \ S,cap u v < T):=by
  let Valid (f : Fin N→ Fin N→ ℕ) : Prop :=
    (∀ u v,f u v≤ cap u v)∧(∀ x,x≠src→ x≠sink→ netFlow f x=0)
  let M : ℕ:=∑ y : Fin N,cap src y
  have hval_le : ∀ f,Valid f→ netFlow f src≤ (M : ℤ):=fun f ⟨hcap,_⟩=>by
    have h1 : ∑ y : Fin N,(f src y : ℤ)≤ ∑ y : Fin N,(cap src y : ℤ) :=
      sum_le_sum fun y _=>Int.ofNat_le.mpr (hcap src y)
    have h2 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
    dsimp only [netFlow,M];push_cast;omega
  have h0 : Valid (fun _ _=>0) :=
    ⟨fun _ _=>Nat.zero_le _,fun _ _ _=>by simp [netFlow]⟩
  have hdef_ex : ∃ d : ℕ,∃ f,Valid f∧(M : ℤ) - netFlow f src=(d : ℤ) :=
    ⟨M,fun _ _=>0,h0,by simp [netFlow]⟩
  obtain ⟨f,hVf,hf_min⟩:=Nat.find_spec hdef_ex
  by_cases hreach : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some sink
  · exfalso
    obtain ⟨p,hnd,hres,hhd,hlt⟩:=exists_nodup_resPath cap f src sink hreach
    obtain ⟨hcap',hnet'⟩:=augPath_spec cap p f src sink hVf.1 hnd hres hhd hlt
    have hVf' : Valid (augPath cap f p):=⟨hcap',fun x hxs hxt=>by
      rw [hnet' x,if_neg hxs,if_neg hxt,hVf.2 x hxs hxt];ring⟩
    have hsrc' : netFlow (augPath cap f p) src=netFlow f src+1:=by
      rw [hnet' src,if_pos rfl,if_neg hne];ring
    have hleM:=hval_le _ hVf'
    have hd'_eq : (M : ℤ) - netFlow (augPath cap f p) src=((Nat.find hdef_ex - 1 : ℕ) : ℤ):=by
      have hpos : 1≤ Nat.find hdef_ex:=by omega
      omega
    have hmin:=Nat.find_min' hdef_ex ⟨augPath cap f p,hVf',hd'_eq⟩
    omega
  · let S : Finset (Fin N):=Finset.univ.filter fun x =>
      ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some x
    have hsrcS : src∈S:=mem_filter.mpr ⟨mem_univ _,[src],trivial,rfl,rfl⟩
    have hsinkS : sink∉S:=fun hs=>hreach (mem_filter.mp hs).2
    have hcut_eq : ∀ u∈S,∀ v∈Finset.univ \ S,f u v=cap u v∧f v u=0:=fun u hu v hv=>by
      have hv_not : v∉S:=(mem_sdiff.mp hv).2
      have hno : ¬ ResEdge cap f u v:=fun huv=>by
        obtain ⟨p,hres,hhd,hlt⟩:=(mem_filter.mp hu).2
        have hres_ext : ∀ (l : List (Fin N)),IsResPath cap f l→ l.getLast?=some u →
            IsResPath cap f (l ++ [v]):=by
          intro l
          induction l with
          | nil=>intro h;cases h
          | cons a t ih =>
            cases t with
            | nil =>
              intro _ hl;simp only [List.getLast?_singleton,Option.some.injEq] at hl
              subst hl;exact ⟨huv,trivial⟩
            | cons b t' =>
              intro ⟨hab,ht⟩ hl
              exact ⟨hab,ih ht (by simpa [List.getLast?_cons_cons] using hl)⟩
        have hhd_ext : (p ++ [v]).head?=some src:=by
          cases p with
          | nil=>cases hres
          | cons a t=>simpa using hhd
        have hlt_ext : (p ++ [v]).getLast?=some v:=by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)];rfl
        exact hv_not (mem_filter.mpr ⟨mem_univ _,p ++ [v],hres_ext p hres hlt,hhd_ext,hlt_ext⟩)
      dsimp only [ResEdge] at hno;push Not at hno
      have hle:=hVf.1 u v;omega
    have hsum_lhs : ∑ x∈S,netFlow f x=netFlow f src:=by
      rw [← add_sum_erase S (netFlow f) hsrcS]
      have h0s : ∑ x∈S.erase src,netFlow f x=0 :=
        sum_eq_zero fun x hx=>hVf.2 x (mem_erase.mp hx).1 (fun h=>hsinkS (h ▸ (mem_erase.mp hx).2))
      rw [h0s,add_zero]
    have hsum_rhs : ∑ x∈S,netFlow f x =
        ∑ u∈S,∑ v∈Finset.univ \ S,(cap u v : ℤ):=by
      have h1 : ∑ x∈S,netFlow f x =
          (∑ x∈S,∑ y∈S,(f x y : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ)) -
          (∑ x∈S,∑ y∈S,(f y x : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)):=by
        dsimp only [netFlow];rw [sum_sub_distrib];congr 1
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
      have hswap : ∑ x∈S,∑ y∈S,(f y x : ℤ)=∑ x∈S,∑ y∈S,(f x y : ℤ):=Finset.sum_comm
      rw [h1,hswap]
      have hzero : ∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)=0 :=
        sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>by rw [(hcut_eq x hx y hy).2];rfl
      have hcap_s : ∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ) =
          ∑ x∈S,∑ y∈Finset.univ \ S,(cap x y : ℤ) :=
        sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>by rw [(hcut_eq x hx y hy).1]
      rw [hzero,hcap_s];ring
    by_cases hT : (T : ℤ)≤ netFlow f src
    · exact Or.inl ⟨f,hVf.1,hVf.2,hT⟩
    · refine Or.inr ⟨S,hsrcS,hsinkS,?_⟩
      have hcast : ((∑ u∈S,∑ v∈Finset.univ \ S,cap u v : ℕ) : ℤ)=netFlow f src:=by
        push_cast;rw [← hsum_rhs,hsum_lhs]
      omega
private def sinkCapGen {m : ℕ} (capC : Fin m→ ℕ→ ℕ) (c : Fin m) (k : Fin 13) : ℕ :=
  capC c (k.1+1) - capC c k.1
private lemma sum_sinkCapGen_eq {m : ℕ} (capC : Fin m→ ℕ→ ℕ)
    (h0 : ∀ c,capC c 0=0)
    (hmono : ∀ c k,k < 13→ capC c k≤ capC c (k+1))
    (c : Fin m) (b : ℕ) (hb : b≤ 13) :
    ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCapGen capC c k=capC c b:=by
  induction b with
  | zero =>
    have hemp : Finset.univ.filter (fun k : Fin 13=>k.1 < 0)=∅:=by ext k;simp
    rw [hemp,sum_empty,h0 c]
  | succ b ih =>
    let kb : Fin 13:=⟨b,by omega⟩
    have hsplit : Finset.univ.filter (fun k : Fin 13=>k.1 < b+1) =
        insert kb (Finset.univ.filter (fun k : Fin 13=>k.1 < b)):=by
      ext k;simp only [mem_filter,mem_univ,true_and,mem_insert,kb,Fin.ext_iff];omega
    have hnot : kb∉Finset.univ.filter (fun k : Fin 13=>k.1 < b):=by
      simp [kb]
    rw [hsplit,sum_insert hnot,ih (by omega)]
    dsimp only [sinkCapGen,kb]
    have hm:=hmono c b (by omega)
    omega
set_option maxHeartbeats 800000 in
private lemma eSSPG {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (capC : Fin m→ ℕ→ ℕ)
    (hcap0 : ∀ c,capC c 0=0)
    (hcap_mono : ∀ c k,k < 13→ capC c k≤ capC c (k+1))
    (hcut : ∀ b : Fin m→ ℕ,(∀ c,b c≤ 13) →
      ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,capC c (b c)) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,b≤ 13 →
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b).card ≤
          capC c b):=by
  let N:=28+13*m
  let src : Fin N:=⟨0,by omega⟩
  let sink : Fin N:=⟨1,by omega⟩
  let vNode (v : Fin 13) : Fin N:=⟨2+v.1,by omega⟩
  let gNode (v : Fin 13) : Fin N:=⟨15+v.1,by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N:=⟨28+13*c.1+k.1,by
    have:=c.2;have:=k.2;dsimp only [N];nlinarith⟩
  let T : ℕ:=∑ v : Fin 13,need v
  let cap' : Fin N→ Fin N→ ℕ:=fun x y =>
    if h0 : x.1=0∧2≤ y.1∧y.1 < 15 then
      need ⟨y.1 - 2,by have:=h0.2.2;omega⟩
    else if hvg : 2≤ x.1∧x.1 < 15∧y.1=x.1+13 then
      1
    else if h1 : 2≤ x.1∧x.1 < 15∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 2,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h1.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∉pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if h2 : 15≤ x.1∧x.1 < 28∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 15,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h2.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∈pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if 28≤ x.1∧28≤ y.1∧(x.1 - 28) / 13=(y.1 - 28) / 13∧x.1=y.1+1 then
      T+1
    else if hcs : 28≤ x.1∧y.1=1 then
      let c : Fin m:=⟨(x.1 - 28) / 13,by
        have hx:=x.2;have hx28:=hcs.1;dsimp only [N] at hx
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : Fin 13:=⟨(x.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩
      sinkCapGen capC c k
    else 0
  have hcap_src_v : ∀ v : Fin 13,cap' src (vNode v)=need v:=fun v=>by
    dsimp only [cap',src,vNode];rw [dif_pos (by omega)];congr 1;apply Fin.ext;simp
  have hcap_src_other : ∀ y : Fin N,(∀ v : Fin 13,y≠vNode v)→ cap' src y=0:=fun y hy=>by
    dsimp only [cap',src]
    by_cases h0 : 0=0∧2≤ y.1∧y.1 < 15
    · exfalso;exact hy ⟨y.1 - 2,by omega⟩ (Fin.ext (by dsimp only [vNode];omega))
    · rw [dif_neg h0,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  have hcap_vg : ∀ v : Fin 13,cap' (vNode v) (gNode v)=1:=fun v=>by
    dsimp only [cap',vNode,gNode];rw [dif_neg (by omega),dif_pos (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) =
        if c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',vNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2+v.1 - 2,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_gc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (gNode v) (cNode c k) =
        if c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',gNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨15+v.1 - 15,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
      cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩)=T+1:=fun c k hk=>by
    dsimp only [cap',cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_pos]
    have h1 : (28+13*c.1+(k+1) - 28) / 13=c.1:=by
      have : 28+13*c.1+(k+1) - 28=(k+1)+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk,zero_add]
    have h2 : (28+13*c.1+k - 28) / 13=c.1:=by
      have : 28+13*c.1+k - 28=k+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    exact ⟨by omega,by omega,h1.trans h2.symm,by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13),cap' (cNode c k) sink=sinkCapGen capC c k:=fun c k=>by
    dsimp only [cap',cNode,sink]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    have hk_eq : (⟨(28+13*c.1+k.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩ : Fin 13)=k:=Fin.ext hmod
    simp only [hc_eq,hk_eq]
  have hvNode_inj : Function.Injective vNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [vNode] at this;omega)
  have hgNode_inj : Function.Injective gNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [gNode] at this;omega)
  have hcNode_inj : ∀ c1 k1 c2 k2,cNode c1 k1=cNode c2 k2→ c1=c2∧k1=k2:=fun c1 k1 c2 k2 h=>by
    have hv:=congrArg Fin.val h;dsimp only [cNode] at hv
    have h1 : 13*c1.1+k1.1=13*c2.1+k2.1:=by omega
    have hc : c1.1=c2.1:=by
      have:=congrArg (· / 13) h1
      rw [show 13*c1.1+k1.1=k1.1+13*c1.1 by omega,
          show 13*c2.1+k2.1=k2.1+13*c2.1 by omega,
          Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k1.2,Nat.div_eq_of_lt k2.2] at this;omega
    exact ⟨Fin.ext hc,Fin.ext (by omega)⟩
  have hne_ss : src≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [src,sink] at this;omega
  rcases ford_fulkerson_flow_or_cut cap' src sink hne_ss T with ⟨f,hf_cap,hf_cons,hf_val⟩ | ⟨S,hsrcS,hsinkS,hcut_lt⟩
  ·
    have hsum_src : ∑ y : Fin N,cap' src y=T:=by
      let Vset : Finset (Fin N):=Finset.univ.image vNode
      rw [← sum_subset (subset_univ Vset) (fun y _ hy=>hcap_src_other y fun v hv=>hy (mem_image.mpr ⟨v,mem_univ v,hv.symm⟩))]
      rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
      exact sum_congr rfl fun v _=>hcap_src_v v
    have hsrc_f : ∀ v : Fin 13,f src (vNode v)=need v:=fun v=>by
      have h1 : ∑ y : Fin N,f src y≤ T:=(sum_le_sum fun y _=>hf_cap src y).trans hsum_src.le
      have h2 : (T : ℤ)≤ ∑ y : Fin N,(f src y : ℤ):=by
        have h3 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
        dsimp only [netFlow] at hf_val;omega
      have hsum_eq : ∑ y : Fin N,f src y=∑ y : Fin N,cap' src y:=by
        have h2' : T≤ ∑ y : Fin N,f src y:=by exact_mod_cast h2
        omega
      by_contra hne
      have hlt : f src (vNode v) < cap' src (vNode v):=by
        have:=hf_cap src (vNode v);rw [hcap_src_v v] at this ⊢;omega
      have hstrict : ∑ y : Fin N,f src y < ∑ y : Fin N,cap' src y :=
        sum_lt_sum (fun y _=>hf_cap src y) ⟨vNode v,mem_univ _,hlt⟩
      omega
    have hvin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠src→ f x (vNode v)=0:=fun v x hxs=>by
      have hc0 : cap' x (vNode v)=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · exfalso;exact hxs (Fin.ext h1.1)
        all_goals omega
      have:=hf_cap x (vNode v);omega
    have hgin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠vNode v→ f x (gNode v)=0:=fun v x hxv=>by
      have hc0 : cap' x (gNode v)=0:=by
        dsimp only [cap',gNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hxv (Fin.ext (by dsimp only [vNode];omega))
        all_goals omega
      have:=hf_cap x (gNode v);omega
    have hvout_zero : ∀ v : Fin 13,∀ y : Fin N,y≠gNode v→ y.1 < 28→ f (vNode v) y=0:=fun v y hyg hy=>by
      have hc0 : cap' (vNode v) y=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hyg (Fin.ext (by dsimp only [gNode];omega))
        all_goals omega
      have:=hf_cap (vNode v) y;omega
    have hgout_zero : ∀ v : Fin 13,∀ y : Fin N,y.1 < 28→ f (gNode v) y=0:=fun v y hy=>by
      have hc0 : cap' (gNode v) y=0:=by dsimp only [cap',gNode];split_ifs <;> omega
      have:=hf_cap (gNode v) y;omega
    let SchV (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (vNode v) (cNode c k)=1
    let SchG (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (gNode v) (cNode c k)=1
    let Sch (v : Fin 13) : Finset (Fin m):=SchV v∪SchG v
    have hf_vc_le1 : ∀ v c k,f (vNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this <;> omega
    have hf_gc_le1 : ∀ v c k,f (gNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k,f (vNode v) (cNode c k)=1 →
        c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hf_gc_uniq : ∀ v c k,f (gNode v) (cNode c k)=1 →
        c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hdisj_VG : ∀ v,Disjoint (SchV v) (SchG v):=fun v=>disjoint_left.mpr fun c h1 h2=>by
      obtain ⟨k1,hk1⟩:=(mem_filter.mp h1).2
      obtain ⟨k2,hk2⟩:=(mem_filter.mp h2).2
      exact (hf_vc_uniq v c k1 hk1).1 (hf_gc_uniq v c k2 hk2).1
    have hSch_disj : ∀ v,Disjoint (Sch v) (forb v):=fun v=>disjoint_left.mpr fun c hc=>by
      rcases mem_union.mp hc with h1 | h2
      · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact (hf_vc_uniq v c k hk).2.1
      · obtain ⟨k,hk⟩:=(mem_filter.mp h2).2;exact (hf_gc_uniq v c k hk).2.1
    have hSch_inter_pair : ∀ v,Sch v∩pairG v=SchG v:=fun v=>by
      ext c;simp only [Sch,mem_inter,mem_union]
      constructor
      · rintro ⟨h1 | h2,hp⟩
        · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact absurd hp (hf_vc_uniq v c k hk).1
        · exact h2
      · intro h2;obtain ⟨k,hk⟩:=(mem_filter.mp h2).2
        exact ⟨Or.inr h2,(hf_gc_uniq v c k hk).1⟩
    let Cset : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m=>Finset.univ.image (cNode c)
    have hCset_mem : ∀ y : Fin N,28≤ y.1→ y∈Cset:=fun y hy =>
      mem_biUnion.mpr ⟨⟨(y.1 - 28) / 13,by
          have:=y.2;dsimp only [N] at this;exact Nat.div_lt_of_lt_mul (by omega)⟩,
        mem_univ _,mem_image.mpr ⟨⟨(y.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩,mem_univ _,
        Fin.ext (by dsimp only [cNode];have:=Nat.div_add_mod (y.1 - 28) 13;omega)⟩⟩
    have hCset_disj : ∀ c1 c2 : Fin m,c1≠c2 →
        Disjoint (Finset.univ.image (cNode c1)) (Finset.univ.image (cNode c2)):=fun c1 c2 hne =>
      disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm
    have hG_eq_fvg : ∀ v : Fin 13,(SchG v).card=f (vNode v) (gNode v):=fun v=>by
      have hg_ne1 : gNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,src] at this;omega
      have hg_ne2 : gNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,sink] at this;omega
      have hcons:=hf_cons (gNode v) hg_ne1 hg_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (gNode v)=f (vNode v) (gNode v):=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (gNode v)) (mem_univ (vNode v))]
        have h0 : ∑ y∈Finset.univ.erase (vNode v),f y (gNode v)=0 :=
          sum_eq_zero fun y hy=>hgin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hout : ∑ y : Fin N,f (gNode v) y=(SchG v).card:=by
        rw [← sum_subset (subset_univ Cset) (fun y _ hy=>hgout_zero v y (by
          by_contra hge;push Not at hge;exact hy (hCset_mem y hge)))]
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (gNode v) y =
            if c∈SchG v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchG v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (gNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (gNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_gc_le1 v c k;by_contra hnz
                have h1 : f (gNode v) (cNode c k)=1:=by omega
                have:=(hf_gc_uniq v c k h1).2.2.2;have:=(hf_gc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_gc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (gNode v) y=∑ y : Fin N,f y (gNode v):=by
        have h1 : ((∑ y : Fin N,f (gNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (gNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      omega
    have hSch_pair : ∀ v : Fin 13,(Sch v∩pairG v).card≤ 1:=fun v=>by
      rw [hSch_inter_pair v,hG_eq_fvg v]
      have:=hf_cap (vNode v) (gNode v);rw [hcap_vg v] at this;exact this
    have hSch_card : ∀ v : Fin 13,(Sch v).card=need v:=fun v=>by
      have hv_ne1 : vNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,src] at this;omega
      have hv_ne2 : vNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,sink] at this;omega
      have hcons:=hf_cons (vNode v) hv_ne1 hv_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (vNode v)=need v:=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (vNode v)) (mem_univ src),hsrc_f v]
        have h0 : ∑ y∈Finset.univ.erase src,f y (vNode v)=0 :=
          sum_eq_zero fun y hy=>hvin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hg_not_C : gNode v∉Cset:=fun h=>by
        obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
        have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
      have hout : ∑ y : Fin N,f (vNode v) y=(SchV v).card+f (vNode v) (gNode v):=by
        let Uv : Finset (Fin N):=insert (gNode v) Cset
        rw [← sum_subset (subset_univ Uv) (fun y _ hy=>hvout_zero v y
          (fun h=>hy (h ▸ mem_insert_self _ _))
          (by by_contra hge;push Not at hge;exact hy (mem_insert_of_mem (hCset_mem y hge))))]
        rw [sum_insert hg_not_C,add_comm]
        congr 1
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (vNode v) y =
            if c∈SchV v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchV v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (vNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (vNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_vc_le1 v c k;by_contra hnz
                have h1 : f (vNode v) (cNode c k)=1:=by omega
                have:=(hf_vc_uniq v c k h1).2.2.2;have:=(hf_vc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_vc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (vNode v) y=∑ y : Fin N,f y (vNode v):=by
        have h1 : ((∑ y : Fin N,f (vNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (vNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      rw [card_union_of_disjoint (hdisj_VG v),hG_eq_fvg v];omega
    have hstair : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b).card ≤
          capC c b:=by
      intro c b hb
      · let B : Finset (Fin N):=(Finset.univ.filter fun k : Fin 13=>k.1 < b).image (cNode c)
        have hB_cons : ∑ x∈B,netFlow f x=0:=sum_eq_zero fun x hx=>by
          obtain ⟨k,_,rfl⟩:=mem_image.mp hx
          exact hf_cons (cNode c k)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,src] at this;omega)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,sink] at this;omega)
        have hB_bal : ∑ x∈B,∑ y∈Finset.univ \ B,f x y=∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          have h1 : (0 : ℤ)=(∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
              (∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
            rw [← hB_cons]
            have hsp : ∑ x∈B,netFlow f x =
                (∑ x∈B,∑ y∈B,(f x y : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
                (∑ x∈B,∑ y∈B,(f y x : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
              dsimp only [netFlow];rw [sum_sub_distrib];congr 1
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
            have hsw : ∑ x∈B,∑ y∈B,(f y x : ℤ)=∑ x∈B,∑ y∈B,(f x y : ℤ):=Finset.sum_comm
            rw [hsp,hsw];ring
          have h2 : ((∑ x∈B,∑ y∈Finset.univ \ B,f x y : ℕ) : ℤ) =
              ((∑ x∈B,∑ y∈Finset.univ \ B,f y x : ℕ) : ℤ):=by push_cast;omega
          exact_mod_cast h2
        have hBout_le : ∑ x∈B,∑ y∈Finset.univ \ B,f x y≤ capC c b:=by
          have hper_x : ∀ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),
              ∑ y∈Finset.univ \ B,f (cNode c k) y≤ sinkCapGen capC c k:=fun k hk=>by
            have hkb : k.1 < b:=(mem_filter.mp hk).2
            have hsink_in : sink∈Finset.univ \ B:=mem_sdiff.mpr ⟨mem_univ _,fun hs=>by
              obtain ⟨k',_,heq⟩:=mem_image.mp hs
              have:=congrArg Fin.val heq;dsimp only [cNode,sink] at this;omega⟩
            rw [← add_sum_erase _ _ hsink_in]
            have h0 : ∑ y∈(Finset.univ \ B).erase sink,f (cNode c k) y=0 :=
              sum_eq_zero fun y hy=>by
                have hy_ns : y≠sink:=(mem_erase.mp hy).1
                have hy_nB : y∉B:=(mem_sdiff.mp (mem_erase.mp hy).2).2
                have hc0 : cap' (cNode c k) y=0:=by
                  dsimp only [cap',cNode]
                  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
                      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
                      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
                    have hy28 : 28≤ y.1:=h3.2.1
                    have hydiv : (y.1 - 28) / 13=c.1:=h3.2.2.1.symm.trans hdiv
                    have hysucc : 28+13*c.1+k.1=y.1+1:=h3.2.2.2
                    have hymod:=Nat.div_add_mod (y.1 - 28) 13
                    have hk_pos : 0 < k.1:=by omega
                    exact hy_nB (mem_image.mpr ⟨⟨k.1 - 1,by omega⟩,
                      mem_filter.mpr ⟨mem_univ _,by show k.1 - 1 < b;omega⟩,
                      Fin.ext (by dsimp only [cNode];omega)⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have:=hf_cap (cNode c k) y;omega
            rw [h0,add_zero]
            have:=hf_cap (cNode c k) sink;rw [hcap_csink] at this;exact this
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          calc ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),∑ y∈Finset.univ \ B,f (cNode c k) y
              ≤ ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCapGen capC c k:=sum_le_sum hper_x
            _=capC c b:=sum_sinkCapGen_eq capC hcap0 hcap_mono c b hb
        let Good:=(Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b
        let GoodV:=Good.filter fun v=>c∈SchV v
        let GoodG:=Good.filter fun v=>c∈SchG v
        have hdisj_gvg : Disjoint GoodV GoodG:=disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hdisj_VG v) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hunion_gvg : GoodV∪GoodG=Good:=by
          ext v;simp only [GoodV,GoodG,mem_union,mem_filter]
          constructor
          · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
          · intro h
            rcases mem_union.mp (mem_filter.mp (mem_filter.mp h).1).2 with h1 | h2
            · exact Or.inl ⟨h,h1⟩
            · exact Or.inr ⟨h,h2⟩
        have hBin_ge : Good.card≤ ∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          rw [Finset.sum_comm,← hunion_gvg,card_union_of_disjoint hdisj_gvg]
          have hsubV : GoodV.image vNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega⟩
          have hsubG : GoodG.image gNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega⟩
          have hdisj_img : Disjoint (GoodV.image vNode) (GoodG.image gNode) :=
            disjoint_left.mpr fun y h1 h2=>by
              obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
              have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
          have h1 : (∑ y∈GoodV.image vNode,∑ x∈B,f y x)+(∑ y∈GoodG.image gNode,∑ x∈B,f y x) ≤
              ∑ y∈Finset.univ \ B,∑ x∈B,f y x:=by
            rw [← sum_union hdisj_img]
            exact sum_le_sum_of_subset (union_subset hsubV hsubG)
          have h2V : GoodV.card≤ ∑ y∈GoodV.image vNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
            calc GoodV.card=∑ _v∈GoodV,1:=by simp
              _≤ ∑ v∈GoodV,∑ x∈B,f (vNode v) x:=sum_le_sum fun v hv=>by
                have hscb : min 13 (sc v c)≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_vc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (vNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (vNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          have h2G : GoodG.card≤ ∑ y∈GoodG.image gNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hgNode_inj h)]
            calc GoodG.card=∑ _v∈GoodG,1:=by simp
              _≤ ∑ v∈GoodG,∑ x∈B,f (gNode v) x:=sum_le_sum fun v hv=>by
                have hscb : min 13 (sc v c)≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_gc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (gNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (gNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          omega
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch,hSch_card,hSch_disj,hSch_pair,hstair⟩
  ·
    exfalso
    have hdown : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
        cNode c ⟨k+1,hk⟩∈S→ cNode c ⟨k,by omega⟩∈S:=fun c k hk hmem=>by
      by_contra hnot
      have hcross : T+1≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
        calc T+1=cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩):=(hcap_chain c k hk).symm
          _≤ ∑ v∈Finset.univ \ S,cap' (cNode c ⟨k+1,hk⟩) v :=
              single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hnot⟩)
          _≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v :=
              single_le_sum (f:=fun u=>∑ v∈Finset.univ \ S,cap' u v) (fun _ _=>Nat.zero_le _) hmem
      omega
    have hprefix : ∀ (c : Fin m) (k1 k2 : Fin 13),k1.1≤ k2.1→ cNode c k2∈S→ cNode c k1∈S:=by
      intro c k1 k2 hle h2
      obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hle
      induction d generalizing k1 k2 with
      | zero=>have : k1=k2:=Fin.ext (by omega);subst this;exact h2
      | succ d ih =>
        have hk' : k1.1+d+1 < 13:=by omega
        have hstep : cNode c ⟨k1.1+d,by omega⟩∈S :=
          hdown c (k1.1+d) hk' (by convert h2 using 2;apply Fin.ext;simp;omega)
        exact ih k1 ⟨k1.1+d,by omega⟩ (by simp) hstep (by simp)
    let b (c : Fin m) : ℕ:=(Finset.univ.filter fun k : Fin 13=>cNode c k∈S).card
    have hb_le13 : ∀ c,b c≤ 13:=fun c=>(card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb_iff : ∀ (c : Fin m) (k : Fin 13),cNode c k∈S↔ k.1 < b c:=fun c k=>by
      constructor
      · intro hmem
        have hsub : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1) ⊆
            Finset.univ.filter fun j : Fin 13=>cNode c j∈S:=fun j hj =>
          mem_filter.mpr ⟨mem_univ _,hprefix c j k (mem_filter.mp hj).2 hmem⟩
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).card=k.1+1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).image Fin.val=Finset.range (k.1+1):=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,by simp;omega,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b];omega
      · intro hlt
        by_contra hnot
        have hsub : (Finset.univ.filter fun j : Fin 13=>cNode c j∈S) ⊆
            Finset.univ.filter fun j : Fin 13=>j.1 < k.1:=fun j hj=>by
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          by_contra hge
          exact hnot (hprefix c k j (by omega) (mem_filter.mp hj).2)
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).card=k.1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).image Fin.val=Finset.range k.1:=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b] at hlt;omega
    let X : Finset (Fin 13):=Finset.univ.filter fun v : Fin 13=>vNode v∈S
    let XG : Finset (Fin 13):=X.filter fun v : Fin 13=>gNode v∈S
    let S_src : Finset (Fin N):={src}
    let S_v : Finset (Fin N):=X.image vNode
    let S_g : Finset (Fin N):=XG.image gNode
    let S_c : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m =>
      (Finset.univ.filter fun k : Fin 13=>cNode c k∈S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,vNode] at this;omega
    have hdisj_sg : Disjoint S_src S_g:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,gNode] at this;omega
    have hdisj_sc : Disjoint S_src S_c:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [src,cNode] at this;omega
    have hdisj_vg : Disjoint S_v S_g:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
      have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
    have hdisj_vc : Disjoint S_v S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega
    have hdisj_gc : Disjoint S_g S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
    have hsubS : S_src∪S_v∪S_g∪S_c⊆S :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (biUnion_subset.mpr fun c _ x hx=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u∈S_src,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_v,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_g,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_c,∑ v∈Finset.univ \ S,cap' u v)≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
      rw [← sum_union hdisj_sv,← sum_union (disjoint_union_left.mpr ⟨hdisj_sg,hdisj_vg⟩),
          ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sc,hdisj_vc⟩,hdisj_gc⟩)]
      exact sum_le_sum_of_subset hsubS
    have hT1 : ∑ v∈Finset.univ \ X,need v≤ ∑ u∈S_src,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_singleton]
      have hsub : (Finset.univ \ X).image vNode⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _,fun hs=>(mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
      calc ∑ v∈Finset.univ \ X,need v
          = ∑ y∈(Finset.univ \ X).image vNode,cap' src y:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)];exact sum_congr rfl fun v _=>(hcap_src_v v).symm
        _≤ ∑ y∈Finset.univ \ S,cap' src y:=sum_le_sum_of_subset hsub
    have hT2 : ∑ v∈X,
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card) ≤
        (∑ u∈S_v,∑ y∈Finset.univ \ S,cap' u y)+(∑ u∈S_g,∑ y∈Finset.univ \ S,cap' u y):=by
      rw [sum_image (fun a _ b _ h=>hvNode_inj h),sum_image (fun a _ b _ h=>hgNode_inj h)]
      have hXg_rewrite : ∑ v∈XG,∑ y∈Finset.univ \ S,cap' (gNode v) y =
          ∑ v∈X,if gNode v∈S then ∑ y∈Finset.univ \ S,cap' (gNode v) y else 0:=by
        dsimp only [XG];rw [sum_filter]
      rw [hXg_rewrite,← sum_add_distrib]
      refine sum_le_sum fun v _=>?_
      let Cv0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let Cv1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1≤ sc v c then cNode c ⟨min 13 (sc v c) - 1,by omega⟩ else src
      have hfk_inj0 : Set.InjOn f_k (Cv0 : Set (Fin m)):=fun c1 h1 c2 h2 heq=>by
        have h1' : 1≤ sc v c1:=by have:=(mem_filter.mp (mem_coe.mp h1)).2.2.2;omega
        have h2' : 1≤ sc v c2:=by have:=(mem_filter.mp (mem_coe.mp h2)).2.2.2;omega
        dsimp only [f_k] at heq;rw [dif_pos h1',dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub0 : Cv0.image f_k⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
        have hlt:=(mem_filter.mp hc).2.2.2
        have h1 : 1≤ sc v c:=by omega
        dsimp only [f_k];rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
        have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
        simp at this;omega
      have hV0_le : Cv0.card≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
        rw [← card_image_of_injOn hfk_inj0]
        calc (Cv0.image f_k).card=∑ _y∈Cv0.image f_k,1:=by simp
          _≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=sum_le_sum fun y hy=>by
              obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
              have ⟨hnp,hnf,hlt⟩:=(mem_filter.mp hc).2
              have h1 : 1≤ sc v c:=by omega
              dsimp only [f_k];rw [dif_pos h1,hcap_vc,if_pos ⟨hnp,hnf,h1,by simp;omega⟩]
      by_cases hgS : gNode v∈S
      · rw [if_pos hgS]
        have hv_part : Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y :=
          hV0_le.trans (sum_le_sum_of_subset hfk_sub0)
        have hg_part : min 1 Cv1.card≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
          by_cases hne1 : Cv1.Nonempty
          · obtain ⟨c,hc⟩:=hne1
            have ⟨hp,hnf,hlt⟩:=(mem_filter.mp hc).2
            have h1 : 1≤ sc v c:=by omega
            have hmem_sdiff : f_k c∈Finset.univ \ S:=by
              dsimp only [f_k];rw [dif_pos h1]
              refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
              have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
              simp at this;omega
            have hcap1 : cap' (gNode v) (f_k c)=1:=by
              dsimp only [f_k];rw [dif_pos h1,hcap_gc,if_pos ⟨hp,hnf,h1,by simp;omega⟩]
            have hle : 1≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
              rw [← hcap1];exact single_le_sum (fun _ _=>Nat.zero_le _) hmem_sdiff
            omega
          · rw [not_nonempty_iff_eq_empty.mp hne1];simp
        dsimp only [Cv0,Cv1] at hv_part hg_part;omega
      · rw [if_neg hgS,add_zero]
        have hg_not_img : gNode v∉Cv0.image f_k:=fun h=>by
          obtain ⟨c,hc,heq⟩:=mem_image.mp h
          have h1 : 1≤ sc v c:=by have:=(mem_filter.mp hc).2.2.2;omega
          dsimp only [f_k] at heq;rw [dif_pos h1] at heq
          have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
        have hsub_ins : insert (gNode v) (Cv0.image f_k)⊆Finset.univ \ S :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _,hgS⟩) hfk_sub0
        have hsum_ins : 1+Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=by
          calc 1+Cv0.card
              ≤ cap' (vNode v) (gNode v)+∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
                rw [hcap_vg v];omega
            _=∑ y∈insert (gNode v) (Cv0.image f_k),cap' (vNode v) y:=(sum_insert hg_not_img).symm
            _≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=sum_le_sum_of_subset hsub_ins
        dsimp only [Cv0] at hsum_ins;omega
    have hT3 : ∑ c : Fin m,capC c (b c)≤ ∑ u∈S_c,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_biUnion (fun c1 _ c2 _ hne=>disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _=>?_
      rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
      have hfilt_eq : (Finset.univ.filter fun k : Fin 13=>cNode c k∈S) =
          (Finset.univ.filter fun k : Fin 13=>k.1 < b c):=by
        ext k;simp only [mem_filter,mem_univ,true_and];exact hb_iff c k
      rw [hfilt_eq,← sum_sinkCapGen_eq capC hcap0 hcap_mono c (b c) (hb_le13 c)]
      refine sum_le_sum fun k _=>?_
      calc sinkCapGen capC c k=cap' (cNode c k) sink:=(hcap_csink c k).symm
        _≤ ∑ y∈Finset.univ \ S,cap' (cNode c k) y :=
            single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hsinkS⟩)
    have hT_split : ∑ v∈Finset.univ \ X,need v+∑ v∈X,need v=T:=by
      dsimp only [T];rw [← sum_union disjoint_sdiff.symm,union_comm,union_sdiff_of_subset (subset_univ X)]
    have hcut_b:=hcut b hb_le13
    have hX_le : ∑ v∈X,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
        ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v∈X,need v ≤
        ∑ v∈X,(need v -
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) +
        ∑ v∈X,
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card):=by
      rw [← sum_add_distrib];exact sum_le_sum fun v _=>by omega
    omega
private def envCapAux (f : ℕ→ ℕ) : ℕ→ ℕ
  | 0=>f 13
  | d+1=>min (f (13 - (d+1))) (envCapAux f d)
private def envCap (f : ℕ→ ℕ) (b : ℕ) : ℕ:=envCapAux f (13 - b)
private lemma envCap_le (f : ℕ→ ℕ) (b : ℕ) (hb : b≤ 13) : envCap f b≤ f b:=by
  unfold envCap
  cases h : 13 - b with
  | zero =>
    have hb13 : b=13:=by omega
    subst hb13;simp [envCapAux]
  | succ d =>
    have hEq : 13 - (d+1)=b:=by omega
    simp only [envCapAux,hEq]
    exact Nat.min_le_left _ _
private lemma envCap_mono (f : ℕ→ ℕ) (b : ℕ) (hb : b < 13) : envCap f b≤ envCap f (b+1):=by
  unfold envCap
  have hEq : 13 - b=(13 - (b+1))+1:=by omega
  rw [hEq]
  exact Nat.min_le_right _ _
private lemma envCap_exists (f : ℕ→ ℕ) :
    ∀ d : ℕ,d≤ 13→ ∃ b',13 - d≤ b'∧b'≤ 13∧envCapAux f d=f b'
  | 0,_=>⟨13,by omega,le_rfl,rfl⟩
  | d+1,hd=>by
    obtain ⟨b',hb1,hb2,hbe⟩:=envCap_exists f d (by omega)
    dsimp only [envCapAux]
    by_cases hle : f (13 - (d+1))≤ envCapAux f d
    · exact ⟨13 - (d+1),le_rfl,by omega,Nat.min_eq_left hle⟩
    · exact ⟨b',by omega,hb2,(Nat.min_eq_right (Nat.le_of_not_le hle)).trans hbe⟩
private lemma eSSPF {m : ℕ} (need : Fin 13→ ℕ)
    (forb pairG forced : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (hF_disj_forb : ∀ v,Disjoint (forced v) (forb v))
    (hF_disj_pg : ∀ v,Disjoint (forced v) (pairG v))
    (hF_card : ∀ v,(forced v).card≤ need v)
    (hF_sc_pos : ∀ v c,c∈forced v→ 1≤ sc v c)
    (D : ℕ) (hD : 0 < D) (X : Fin 13→ Fin m→ ℕ)
    (hX_le : ∀ v c,X v c≤ D)
    (hX_forb : ∀ v c,c∈forb v→ X v c=0)
    (hX_forced : ∀ v c,c∈forced v→ X v c=D)
    (hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D)
    (hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c)
    (hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c≤ D*cumCap evenFree c b) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,forced v⊆Sch v)∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  let need' (v : Fin 13) : ℕ:=need v - (forced v).card
  let forb' (v : Fin 13) : Finset (Fin m):=forb v∪forced v
  let X' (v : Fin 13) (c : Fin m) : ℕ:=if c∈forced v then 0 else X v c
  let Fcnt (c : Fin m) (b : ℕ) : ℕ :=
    (Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b).card
  let capC (c : Fin m) (b : ℕ) : ℕ:=envCap (fun b'=>cumCap evenFree c b' - Fcnt c b') b
  have hFcnt_le : ∀ c b,b≤ 13→ Fcnt c b≤ cumCap evenFree c b:=fun c b hb=>by
    suffices hmul : D*Fcnt c b≤ D*cumCap evenFree c b from Nat.le_of_mul_le_mul_left hmul hD
    let FS:=Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b
    have hsub : FS⊆Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b):=fun v hv =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
    calc D*Fcnt c b=∑ _v∈FS,D:=by dsimp only [Fcnt,FS];rw [sum_const,smul_eq_mul,mul_comm]
      _=∑ v∈FS,X v c:=sum_congr rfl fun v hv=>(hX_forced v c (mem_filter.mp hv).2.1).symm
      _≤ ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c:=sum_le_sum_of_subset hsub
      _≤ D*cumCap evenFree c b:=hX_cap c b hb
  have hcap0 : ∀ c,capC c 0=0:=fun c=>by
    have hle:=envCap_le (fun b'=>cumCap evenFree c b' - Fcnt c b') 0 (by omega)
    have hc0 : cumCap evenFree c 0=0:=by dsimp only [cumCap];split_ifs <;> omega
    dsimp only [capC];omega
  have hcap_mono : ∀ c k,k < 13→ capC c k≤ capC c (k+1):=fun c k hk =>
    envCap_mono (fun b'=>cumCap evenFree c b' - Fcnt c b') k hk
  have hX'_cap : ∀ c b,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X' v c≤ D*capC c b:=fun c b hb=>by
    obtain ⟨b',hb1,hb2,hbe⟩:=envCap_exists (fun b'=>cumCap evenFree c b' - Fcnt c b') (13 - b) (by omega)
    have hbb' : b≤ b':=by omega
    have hcapEq : capC c b=cumCap evenFree c b' - Fcnt c b':=hbe
    rw [hcapEq]
    let Sb:=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Sb':=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b'
    let FS':=Sb'.filter fun v : Fin 13=>c∈forced v
    have hsub_bb' : Sb⊆Sb':=fun v hv =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans hbb'⟩
    have hFS'_card : FS'.card=Fcnt c b':=by
      dsimp only [FS',Sb',Fcnt];congr 1;ext v;simp only [mem_filter,mem_univ,true_and];tauto
    have hsum_split : (∑ v∈Sb',X' v c)+D*Fcnt c b'=∑ v∈Sb',X v c:=by
      rw [← sum_filter_add_sum_filter_not Sb' (fun v=>c∈forced v) (fun v=>X v c)]
      have h1 : ∑ v∈Sb',X' v c=∑ v∈Sb'.filter (fun v=>¬ c∈forced v),X v c:=by
        rw [← sum_filter_add_sum_filter_not Sb' (fun v=>c∈forced v) (fun v=>X' v c)]
        have hz : ∑ v∈Sb'.filter (fun v=>c∈forced v),X' v c=0 :=
          sum_eq_zero fun v hv=>by dsimp only [X'];rw [if_pos (mem_filter.mp hv).2]
        rw [hz,zero_add]
        exact sum_congr rfl fun v hv=>by dsimp only [X'];rw [if_neg (mem_filter.mp hv).2]
      have h2 : ∑ v∈Sb'.filter (fun v=>c∈forced v),X v c=D*Fcnt c b':=by
        rw [← hFS'_card]
        calc ∑ v∈FS',X v c=∑ _v∈FS',D:=sum_congr rfl fun v hv=>hX_forced v c (mem_filter.mp hv).2
          _=D*FS'.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      rw [h1,h2,add_comm]
    have hle1 : ∑ v∈Sb,X' v c≤ ∑ v∈Sb',X' v c:=sum_le_sum_of_subset hsub_bb'
    have hle2:=hX_cap c b' hb2
    have hle3:=hFcnt_le c b' hb2
    rw [Nat.mul_sub_left_distrib]
    dsimp only [Sb,Sb'] at hsum_split hle1
    omega
  have hX'_dem : ∀ v,D*need' v≤ ∑ c : Fin m,X' v c:=fun v=>by
    have hsp : (∑ c : Fin m,X' v c)+D*(forced v).card=∑ c : Fin m,X v c:=by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>c∈forced v) (fun c=>X v c)]
      have h1 : ∑ c : Fin m,X' v c=∑ c∈Finset.univ.filter (fun c : Fin m=>¬ c∈forced v),X v c:=by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>c∈forced v) (fun c=>X' v c)]
        have hz : ∑ c∈Finset.univ.filter (fun c : Fin m=>c∈forced v),X' v c=0 :=
          sum_eq_zero fun c hc=>by dsimp only [X'];rw [if_pos (mem_filter.mp hc).2]
        rw [hz,zero_add]
        exact sum_congr rfl fun c hc=>by dsimp only [X'];rw [if_neg (mem_filter.mp hc).2]
      have h2 : ∑ c∈Finset.univ.filter (fun c : Fin m=>c∈forced v),X v c=D*(forced v).card:=by
        have hfeq : Finset.univ.filter (fun c : Fin m=>c∈forced v)=forced v:=by ext c;simp
        rw [hfeq]
        calc ∑ c∈forced v,X v c=∑ _c∈forced v,D:=sum_congr rfl fun c hc=>hX_forced v c hc
          _=D*(forced v).card:=by rw [sum_const,smul_eq_mul,mul_comm]
      rw [h1,h2,add_comm]
    have hdm:=hX_dem v
    have hfc:=hF_card v
    dsimp only [need'];rw [Nat.mul_sub_left_distrib];omega
  have hX'_forb : ∀ v c,c∈forb' v→ X' v c=0:=fun v c hc=>by
    dsimp only [X']
    rcases mem_union.mp hc with h1 | h2
    · split_ifs;rfl;exact hX_forb v c h1
    · rw [if_pos h2]
  have hX'_le : ∀ v c,X' v c≤ D:=fun v c=>by
    dsimp only [X'];split_ifs;exact Nat.zero_le _;exact hX_le v c
  have hX'_pair : ∀ v,∑ c∈pairG v,X' v c≤ D:=fun v =>
    (sum_le_sum fun c _=>by dsimp only [X'];split_ifs;exact Nat.zero_le _;exact le_rfl).trans (hX_pair v)
  obtain ⟨Sch',hSch'_card,hSch'_disj,hSch'_pg,hSch'_cap⟩ :=
    eSSPG need' forb' pairG sc capC hcap0 hcap_mono fun b hb=>by
      suffices hmul : D*∑ v : Fin 13,(need' v -
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card)) ≤
          D*∑ c : Fin m,capC c (b c) from Nat.le_of_mul_le_mul_left hmul hD
      rw [mul_sum,mul_sum]
      have hper_v : ∀ v : Fin 13,
          D*(need' v -
            ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
             min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card)) ≤
          ∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=fun v=>by
        let G0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)
        let G1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)
        have hdisj : Disjoint G0 G1:=disjoint_left.mpr fun c h0 h1=>(mem_filter.mp h0).2.1 (mem_filter.mp h1).2.1
        have hsplit : ∑ c : Fin m,X' v c ≤
            (∑ c∈G0,X' v c)+(∑ c∈G1,X' v c)+∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=by
          rw [← sum_union hdisj,← sum_filter,
              ← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>min 13 (sc v c)≤ b c) (fun c=>X' v c),
              add_comm]
          refine Nat.add_le_add_right ?_ _
          calc ∑ c∈Finset.univ.filter (fun c : Fin m=>¬ min 13 (sc v c)≤ b c),X' v c
              = ∑ c∈G0∪G1,X' v c:=by
                symm;refine sum_subset ?_ ?_
                · intro c hc
                  rcases mem_union.mp hc with h0 | h1
                  · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h0).2.2.2⟩
                  · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h1).2.2.2⟩
                · intro c hc hng
                  have hlt : b c < min 13 (sc v c):=Nat.lt_of_not_ge (mem_filter.mp hc).2
                  by_contra hne
                  have hcf : c∉forb' v:=fun h=>hne (hX'_forb v c h)
                  by_cases hp : c∈pairG v
                  · exact hng (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
                  · exact hng (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
            _≤ ∑ c∈G0∪G1,X' v c:=le_rfl
        have hG0_le : ∑ c∈G0,X' v c≤ D*G0.card:=by
          calc ∑ c∈G0,X' v c≤ ∑ _c∈G0,D:=sum_le_sum fun c _=>hX'_le v c
            _=D*G0.card:=by rw [sum_const,smul_eq_mul,mul_comm]
        have hG1_le : ∑ c∈G1,X' v c≤ D*min 1 G1.card:=by
          by_cases hne : G1.Nonempty
          · have hpos : 1≤ G1.card:=card_pos.mpr hne
            rw [min_eq_left hpos,mul_one]
            exact (sum_le_sum_of_subset fun c hc=>(mem_filter.mp hc).2.1).trans (hX'_pair v)
          · rw [not_nonempty_iff_eq_empty.mp hne];simp
        have hdem:=hX'_dem v
        rw [Nat.mul_sub_left_distrib,mul_add]
        dsimp only [G0,G1] at hG0_le hG1_le hsplit
        omega
      calc ∑ v : Fin 13,D*(need' v -
            ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
             min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card))
          ≤ ∑ v : Fin 13,∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=sum_le_sum fun v _=>hper_v v
        _=∑ c : Fin m,∑ v : Fin 13,(if min 13 (sc v c)≤ b c then X' v c else 0):=Finset.sum_comm
        _≤ ∑ c : Fin m,D*capC c (b c):=sum_le_sum fun c _=>by
            rw [← sum_filter];exact hX'_cap c (b c) (hb c)
  let Sch (v : Fin 13) : Finset (Fin m):=Sch' v∪forced v
  have hdisj_SF : ∀ v,Disjoint (Sch' v) (forced v):=fun v =>
    (hSch'_disj v).mono_right subset_union_right
  refine ⟨Sch,?_,?_,?_,?_,?_⟩
  · intro v
    rw [card_union_of_disjoint (hdisj_SF v),hSch'_card v]
    have:=hF_card v;dsimp only [need'];omega
  · intro v
    exact disjoint_union_left.mpr ⟨(hSch'_disj v).mono_right subset_union_left,hF_disj_forb v⟩
  · intro v;exact subset_union_right
  · intro v
    have hEq : Sch v∩pairG v=Sch' v∩pairG v:=by
      dsimp only [Sch];rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hF_disj_pg v),union_empty]
    rw [hEq];exact hSch'_pg v
  · intro c b
    by_cases hb13 : 13≤ b
    · have hle13 : ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card≤ 13 :=
        (card_le_univ _).trans (by rw [Fintype.card_fin])
      dsimp only [cumCap];omega
    · have hb : b≤ 13:=by omega
      have hsub : (Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter (fun v=>sc v c≤ b) ⊆
          ((Finset.univ.filter fun v : Fin 13=>c∈Sch' v).filter fun v=>min 13 (sc v c)≤ b) ∪
          (Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b):=by
        intro v hv
        obtain ⟨hvS,hscb⟩:=mem_filter.mp hv
        have hmle : min 13 (sc v c)≤ b:=(min_le_right _ _).trans hscb
        rcases mem_union.mp (mem_filter.mp hvS).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,hmle⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h2,hmle⟩)
      have h1:=(card_le_card hsub).trans (card_union_le _ _)
      have h2:=hSch'_cap c b hb
      have h3:=envCap_le (fun b'=>cumCap evenFree c b' - Fcnt c b') b hb
      have h4:=hFcnt_le c b hb
      dsimp only [capC,Fcnt] at h2 h3 h4
      omega
private lemma future_slack_pairgroup_forced {m : ℕ} (Sch allow pairG forced : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hFsub : forced⊆Sch) (hcard : Sch.card=nd)
    (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card ≤
      min (nd - 1 - (forced.filter fun j=>c.1 < j.1).card) (pairGPrevBound allow pairG c):=by
  have h1:=future_slack_pairgroup Sch allow pairG nd c hsub hcard hpg hc
  have h2 : (forced.filter fun j=>c.1 < j.1).card≤ (Sch.filter fun j=>c.1 < j.1).card :=
    card_le_card fun j hj=>mem_filter.mpr ⟨hFsub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  omega
private def checkFlowTableForced (m nTF D : ℕ) (ndv : ℕ→ ℕ)
    (allowB pairGB forcedB : ℕ→ ℕ→ Bool) (avfT prevT scT XT : ℕ→ ℕ→ ℕ) : Bool :=
  Nat.blt 0 D &&
  (List.range nTF).all fun i =>
    Nat.ble (D*ndv i) (sumNat m (fun c=>XT i c)) &&
    Nat.ble (sumNat m (fun c=>if pairGB i c then XT i c else 0)) D &&
    Nat.ble (sumNat m (fun c=>if forcedB i c then 1 else 0)) (ndv i) &&
    (List.range m).all fun c =>
      Nat.ble (XT i c) D &&
      (if forcedB i c then allowB i c&&!pairGB i c&&Nat.beq (XT i c) D else true) &&
      if allowB i c then
        Nat.blt 0 (scT i c) &&
        Nat.ble (scT i c+prevT i c) (avfT i c) &&
        Nat.beq (prevT i c)
          (min (ndv i - 1 - sumNat m (fun j=>if Nat.blt c j&&forcedB i j then 1 else 0))
            (pairGPrevNat (allowB i) (pairGB i) c))
      else
        Nat.beq (XT i c) 0&&Nat.beq (scT i c) 0&&!forcedB i c
set_option maxHeartbeats 800000 in
private theorem cDSF (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    {m : ℕ} (hm : m≤ 11)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin (m+1))
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin (m+1))
    (cAct : Fin m→ Fin (m+1))
    (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i : Fin m,cAct i≠c_last)
    (ws : Fin m→ ℕ)
    (hws : ∀ i : Fin m,(cS c3 (cAct i)).card=ws i)
    (hSl_lt : (cS c3 c_last).card < 13 - m)
    (vstar : Option (Fin 13))
    (Vact : B13)
    (nTF D : ℕ) (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < nTF)
    (ndv : ℕ→ ℕ)
    (allowB pairGB forcedB : ℕ→ ℕ→ Bool)
    (avfT prevT scT XT : ℕ→ ℕ→ ℕ)
    (hFlow : checkFlowTableForced m nTF D ndv allowB pairGB forcedB avfT prevT scT XT=true)
    (hnd_Vact : ∀ v∈Vact,
      (L.filter fun e=>e.card=2∧v∈e).card - ndv (ty v) ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true→ v∉cS c3 (cAct c))
    (havf : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true →
      avfT (ty v) c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (hcap : ∀ c : Fin m,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>allowB (ty v) c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          prevT (ty v) c.1≤ b),
        XT (ty v) c.1≤ D*b) :
    False:=by
  let Slast : B13:=cS c3 c_last
  let d2 (v : Fin 13) : ℕ:=(L.filter fun e=>e.card=2∧v∈e).card
  let avail (v : Fin 13) (c : Fin m) : ℕ :=
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card
  unfold checkFlowTableForced at hFlow
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow
  obtain ⟨hDpos,hFlow_i⟩:=hFlow
  let need (v : Fin 13) : ℕ:=if v∈Vact then ndv (ty v) else 0
  let allow (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧allowB (ty v) c.1=true
  let forb (v : Fin 13) : Finset (Fin m):=Finset.univ \ allow v
  let pairG (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧pairGB (ty v) c.1=true
  let forced (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧forcedB (ty v) c.1=true
  let sc (v : Fin 13) (c : Fin m) : ℕ :=
    if v∈Vact∧allowB (ty v) c.1=true then avail v c - prevT (ty v) c.1 else 0
  let X (v : Fin 13) (c : Fin m) : ℕ:=if v∈Vact then XT (ty v) c.1 else 0
  let evenFree (c : Fin m) : ℕ:=if (13 - ws c) % 2=0 then 13 - ws c - 1 else 0
  have hF_prop : ∀ v∈Vact,∀ c : Fin m,forcedB (ty v) c.1=true →
      allowB (ty v) c.1=true∧pairGB (ty v) c.1=false∧XT (ty v) c.1=D:=fun v hv c hf=>by
    have h1:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1.2
    rw [if_pos hf] at h1
    simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h1
    exact ⟨h1.1.1,h1.1.2,h1.2⟩
  have hF_disj_forb : ∀ v,Disjoint (forced v) (forb v):=fun v=>disjoint_left.mpr fun c hcF hcForb=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hcF).2
    exact (mem_sdiff.mp hcForb).2 (mem_filter.mpr ⟨mem_univ _,hv,(hF_prop v hv c hf).1⟩)
  have hF_disj_pg : ∀ v,Disjoint (forced v) (pairG v):=fun v=>disjoint_left.mpr fun c hcF hcP=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hcF).2
    have hpg:=(mem_filter.mp hcP).2.2
    have:=(hF_prop v hv c hf).2.1
    simp [this] at hpg
  have hF_card : ∀ v,(forced v).card≤ need v:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.2
      rw [sNEq] at h1
      have hEq : (forced v).card=∑ c : Fin m,if forcedB (ty v) c.1=true then 1 else 0:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one];congr 1;ext c;simp [forced,hv]
      dsimp only [need];rw [if_pos hv,hEq];exact h1
    · have hemp : forced v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,card_empty];exact Nat.zero_le _
  have hF_sc_pos : ∀ v c,c∈forced v→ 1≤ sc v c:=fun v c hc=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hc).2
    have hal:=(hF_prop v hv c hf).1
    have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
    rw [hal] at hc0
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
    have hav:=havf v hv c hal
    dsimp only [sc,avail];rw [if_pos ⟨hv,hal⟩];omega
  have hX_le : ∀ v c,X v c≤ D:=fun v c=>by
    dsimp only [X];split_ifs with hv
    · exact ((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1.1
    · omega
  have hX_forb : ∀ v c,c∈forb v→ X v c=0:=fun v c hc=>by
    dsimp only [X];split_ifs with hv
    · have hna : allowB (ty v) c.1=false:=by
        have hnot : c∉allow v:=(mem_sdiff.mp hc).2
        cases h : allowB (ty v) c.1
        · rfl
        · exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,hv,h⟩)
      have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
      rw [hna] at hc0
      simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
      exact hc0.1.1
    · rfl
  have hX_forced : ∀ v c,c∈forced v→ X v c=D:=fun v c hc=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hc).2
    dsimp only [X];rw [if_pos hv];exact (hF_prop v hv c hf).2.2
  have hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1.2
      rw [sNEq] at h1
      have hEq : ∑ c∈pairG v,X v c=∑ c : Fin m,if pairGB (ty v) c.1=true then XT (ty v) c.1 else 0:=by
        symm;rw [← sum_filter];refine sum_congr ?_ fun c _=>by dsimp only [X];rw [if_pos hv]
        ext c;simp [pairG,hv]
      rw [hEq];exact h1
    · have hemp : pairG v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,sum_empty];omega
  have hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1.1
      rw [sNEq] at h1
      dsimp only [need,X];rw [if_pos hv];simpa [hv] using h1
    · dsimp only [need];rw [if_neg hv,mul_zero];exact Nat.zero_le _
  have hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c ≤
        D*cumCap evenFree c b:=fun c b hb13=>by
    let Fset:=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Fsub:=Vact.filter fun v : Fin 13=>allowB (ty v) c.1=true∧min 13 (avail v c - prevT (ty v) c.1)≤ b
    have hsum_eq : ∑ v∈Fset,X v c=∑ v∈Fsub,XT (ty v) c.1:=by
      have h1 : ∑ v∈Fset,X v c=∑ v∈Fset.filter (fun v=>v∈Vact∧allowB (ty v) c.1=true),X v c:=by
        symm;refine sum_subset (filter_subset _ _) fun v hvF hnot=>?_
        by_cases hv : v∈Vact
        · have hna : allowB (ty v) c.1=false:=by
            cases h : allowB (ty v) c.1;rfl;exact absurd (mem_filter.mpr ⟨hvF,hv,h⟩) hnot
          have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
          rw [hna] at hc0
          simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
          dsimp only [X];rw [if_pos hv];exact hc0.1.1
        · dsimp only [X];rw [if_neg hv]
      rw [h1]
      refine sum_congr ?_ fun v hv=>by dsimp only [X];rw [if_pos (mem_filter.mp hv).1]
      ext v;simp only [Fset,Fsub,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hsc,hv,hal⟩;refine ⟨hv,hal,?_⟩;dsimp only [sc] at hsc;rw [if_pos ⟨hv,hal⟩] at hsc;exact hsc
      · rintro ⟨hv,hal,hsc⟩;refine ⟨?_,hv,hal⟩;dsimp only [sc];rw [if_pos ⟨hv,hal⟩];exact hsc
    rw [hsum_eq]
    by_cases hb0 : b=0
    · subst hb0
      have hemp : Fsub=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
        obtain ⟨hvA,hal,hle0⟩:=mem_filter.mp hv
        have hc0:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
        rw [hal] at hc0
        simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
        have hav:=havf v hvA c hal
        dsimp only [avail] at hle0;omega
      rw [hemp,sum_empty];exact Nat.zero_le _
    · have hb_ge1 : 1≤ b:=Nat.pos_of_ne_zero hb0
      have hcard_Fsub : Fsub.card≤ 13 - ws c:=by
        have hsub : Fsub⊆Finset.univ \ cS c3 (cAct c):=fun v hv=>by
          obtain ⟨hvA,hal,_⟩:=mem_filter.mp hv
          exact mem_sdiff.mpr ⟨mem_univ _,hallow_disj v hvA c hal⟩
        calc Fsub.card≤ (Finset.univ \ cS c3 (cAct c)).card:=card_le_card hsub
          _=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have htriv : ∑ v∈Fsub,XT (ty v) c.1≤ D*(13 - ws c):=by
        calc ∑ v∈Fsub,XT (ty v) c.1
            ≤ ∑ _v∈Fsub,D:=sum_le_sum fun v hv=>((hFlow_i (ty v) (hty_lt v (mem_filter.mp hv).1)).2 c.1 c.2).1.1
          _=D*Fsub.card:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ D*(13 - ws c):=Nat.mul_le_mul_left D hcard_Fsub
      by_cases hge : 13 - ws c≤ b
      · have hcc : 13 - ws c≤ cumCap evenFree c b:=by dsimp only [cumCap];omega
        exact htriv.trans (Nat.mul_le_mul_left D hcc)
      · have hlt : b < 13 - ws c:=by omega
        by_cases hev_skip : (13 - ws c) % 2=0∧b=13 - ws c - 1
        · have hcc : cumCap evenFree c b=13 - ws c:=by
            have h1:=hev_skip.1;have h2:=hev_skip.2
            dsimp only [cumCap,evenFree];split_ifs <;> omega
          rw [hcc];exact htriv
        · have hcc : b≤ cumCap evenFree c b:=by dsimp only [cumCap];split_ifs <;> omega
          have hFsub_eq : Fsub=Vact.filter (fun v=>allowB (ty v) c.1=true∧avail v c - prevT (ty v) c.1≤ b):=by
            ext v;simp only [Fsub,mem_filter]
            exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩,fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩⟩
          rw [hFsub_eq]
          exact (hcap c b hb_ge1 hlt hev_skip).trans (Nat.mul_le_mul_left D hcc)
  obtain ⟨Sch,hSch_card,hSch_disj,hSch_forced,hSch_pg,hSch_cap⟩ :=
    eSSPF need forb pairG forced sc evenFree
      hF_disj_forb hF_disj_pg hF_card hF_sc_pos D hDpos X
      hX_le hX_forb hX_forced hX_pair hX_dem hX_cap
  have hSch_allow : ∀ v,Sch v⊆allow v:=fun v c hc=>by
    have hnf : c∉forb v:=disjoint_left.mp (hSch_disj v) hc
    by_contra hna;exact hnf (mem_sdiff.mpr ⟨mem_univ _,hna⟩)
  let A (c : Fin m) : B13:=Finset.univ.filter fun v : Fin 13=>c∈Sch v
  have hsc_le_dyn : ∀ (c : Fin m) (v : Fin 13),c∈Sch v →
      0 < sc v c∧
      sc v c≤ avail v c - min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card):=fun c v hcSch=>by
    have hcal : c∈allow v:=hSch_allow v hcSch
    have hvA : v∈Vact:=(mem_filter.mp hcal).2.1
    have halc : allowB (ty v) c.1=true:=(mem_filter.mp hcal).2.2
    have hfc:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
    rw [halc] at hfc
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hfc
    obtain ⟨⟨hsc_pos,hsc_prev_le⟩,hprev_eq⟩:=hfc
    have hsc_val : sc v c=avail v c - prevT (ty v) c.1:=by dsimp only [sc];rw [if_pos ⟨hvA,halc⟩]
    have hav:=havf v hvA c halc
    refine ⟨by rw [hsc_val];dsimp only [avail];omega,?_⟩
    have hfut:=future_slack_pairgroup_forced (Sch v) (allow v) (pairG v) (forced v) (need v) c
      (hSch_allow v) (hSch_forced v) (hSch_card v) (hSch_pg v) hcSch
    have hfut_eq : (Sch v).filter (fun j : Fin m=>c.1 < j.1) =
        Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t':=by
      ext j;simp only [A,mem_filter,mem_univ,true_and,and_comm]
    rw [hfut_eq] at hfut
    have hma_eq : ((forced v).filter fun j : Fin m=>c.1 < j.1).card =
        sumNat m fun j=>if Nat.blt c.1 j&&forcedB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1;ext j
      simp only [forced,mem_filter,mem_univ,true_and,Bool.and_eq_true,Nat.blt_eq,hvA]
      tauto
    have hbef_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1).card =
        sumNat c.1 fun j=>if allowB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj;exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,(mem_filter.mp hj).2⟩,j.2⟩,Fin.ext rfl⟩
    have hbefPG_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1∧j∈pairG v).card =
        sumNat c.1 fun j=>if allowB (ty v) j&&pairGB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2.1⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2,(mem_filter.mp (mem_filter.mp hj).2.2).2.2⟩⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hba:=Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,hba.1⟩,j.2,mem_filter.mpr ⟨mem_univ _,hvA,hba.2⟩⟩,Fin.ext rfl⟩
    have hpg_iff : c∈pairG v↔ pairGB (ty v) c.1=true:=by simp [pairG,hvA]
    have hprev_match : prevT (ty v) c.1 =
        min (need v - 1 - ((forced v).filter fun j : Fin m=>c.1 < j.1).card) (pairGPrevBound (allow v) (pairG v) c):=by
      rw [hprev_eq,hma_eq]
      dsimp only [need,pairGPrevNat,pairGPrevBound]
      rw [if_pos hvA,hbef_eq,hbefPG_eq]
      simp only [Bool.and_eq_true,Nat.blt_eq]
      by_cases hpg : pairGB (ty v) c.1=true
      · rw [if_pos hpg,if_pos (hpg_iff.mpr hpg)]
      · rw [if_neg hpg,if_neg (fun h=>hpg (hpg_iff.mp h))]
    have hmin_le : min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card) ≤
        prevT (ty v) c.1:=by
      rw [hprev_match];exact (min_le_right _ _).trans hfut
    rw [hsc_val];dsimp only [avail] at hav ⊢;omega
  have hprec:=bPDFE L (cS c3) cAct hcAct_inj need A
    (fun c=>disjoint_left.mpr fun v hvA hvS=>by
      have hcal:=hSch_allow v (mem_filter.mp hvA).2
      exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS)
    (fun v=>by
      have : (Finset.univ.filter fun c : Fin m=>v∈A c)=Sch v:=by ext c;simp [A]
      rw [this,hSch_card v])
    (fun c=>by
      let U:=Finset.univ \ cS c3 (cAct c)
      have hU_card : U.card=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have hAU : A c⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
        have hcal:=hSch_allow v (mem_filter.mp hv).2
        exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS⟩
      by_cases hUev : U.card % 2=0
      · refine exists_staircase_enum_even (A c) U (fun v=>sc v c) hAU hUev (fun b hb=>by
          have h1:=hSch_cap c b
          have hblt : b < 13 - ws c - 1:=by rw [hU_card] at hb;omega
          have hev_c : (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hev_c,ite_true] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨hpos,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_pos hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            have hmin_pos : 0 < min (j.1+1) (U.card - 1):=by
              have hUpos : 2≤ U.card:=by have:=card_pos.mpr ⟨f j,hAU hfjA⟩;omega
              omega
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ hmin_pos hle_sub⟩
      · refine exists_staircase_enum (A c) (fun v=>sc v c) (fun b=>by
          have h1:=hSch_cap c b
          have hnev_c : ¬ (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hnev_c,ite_false] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨_,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_neg hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ (Nat.succ_pos j.1) hle_sub⟩)
  obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
  have hN0_last : N0 c_last=∅:=hN0_empty c_last fun i=>hcAct_ne i
  have hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e:=fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx=>mcS.mpr ⟨A,rfl,hx⟩)
  have hrem_le : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v:=fun v=>by
    have hc:=hN0_cov v
    have hpart : ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card=d2 v:=by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
    omega
  have hrem_bound : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      if vstar=some v then
        (if v∈Slast then 12 - m else 13 - m)
      else
        (if v∈Slast then 11 - m else 12 - m):=fun v=>by
    have h1:=hrem_le v
    by_cases hvA : v∈Vact
    · have h2:=hnd_Vact v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_pos hvA] at h1
      exact h1.trans h2
    · have h2:=hnd_out v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_neg hvA,Nat.sub_zero] at h1
      exact h1.trans h2
  cases hvs : vstar with
  | none =>
    exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last (0 : Fin 13) N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by
        have h:=hrem_bound v;rw [hvs,if_neg (by simp)] at h
        split_ifs at h <;> omega)
      (fun A hAc v hv _=>by
        have h:=hrem_bound v
        have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
        rw [hvs,if_neg (by simp),if_pos hsl] at h;omega)
  | some s =>
    by_cases hsSl : s∈Slast
    · exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last s N0
        hN0_sub hN0_match hN0_disjB hN0_last
        (fun v=>by
          have h:=hrem_bound v;rw [hvs] at h
          by_cases hvs' : v=s
          · subst hvs';rw [if_pos rfl,if_pos hsSl] at h;omega
          · rw [if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
        (fun A hAc v hv hvs'=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
    · exact cKSS L hMcore (m+1) (by omega) c3 hc3 c_last s
        (fun A hAc hsA=>hsSl (mcS.mpr ⟨A,hAc,hsA⟩))
        (by
          have heq : (Finset.univ.filter fun v : Fin 13 =>
              ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1)=Slast:=by
            ext v;simp only [mem_filter,mem_univ,true_and,Slast,mcS]
          rw [heq];dsimp only [Slast];omega)
        N0 hN0_sub hN0_match hN0_disjB hN0_last
        (by
          have h:=hrem_bound s;rw [hvs,if_pos rfl,if_neg hsSl] at h;omega)
        (fun v hvs'=>by
          have h:=hrem_bound v;rw [hvs,if_neg (by simp [Ne.symm hvs'])] at h
          split_ifs at h <;> omega)
        (fun A hAc v hv=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          have hvs' : v≠s:=fun h=>hsSl (h ▸ hsl)
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
private lemma avail_ge_d2_add_hits_sub_ws (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (S : B13) (v : Fin 13) (hvS : v∉S)
    (Fhit : Finset B13)
    (hFsub : Fhit⊆(L.filter fun b=>3≤ b.card).filter fun b=>v∈b)
    (hFint : ∀ b∈Fhit,(b∩S).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fhit.card - S.card ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e S).card:=by
  let E2v:=L.filter fun e=>e.card=2∧v∈e
  let Edisj:=E2v.filter fun e=>Disjoint e S
  let Ehit:=E2v.filter fun e=>¬ Disjoint e S
  have hpart : Edisj.card+Ehit.card=E2v.card:=card_filter_add_card_filter_not _
  have hEdisj_eq : Edisj=L.filter fun e=>e.card=2∧v∈e∧Disjoint e S:=by
    ext e;simp only [Edisj,E2v,mem_filter,and_assoc]
  have hdisj_EF : Disjoint Ehit Fhit:=disjoint_left.mpr fun b h1 h2=>by
    have hc2 : b.card=2:=(mem_filter.mp (mem_filter.mp h1).1).2.1
    have hc3 : 3≤ b.card:=(mem_filter.mp (mem_filter.mp (hFsub h2)).1).2
    omega
  let All:=Ehit∪Fhit
  have hAll_hit : ∀ b∈All,(b∩S).Nonempty:=fun b hb=>by
    rcases mem_union.mp hb with h1 | h2
    · obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (mem_filter.mp h1).2
      exact ⟨u,mem_inter.mpr ⟨hu1,hu2⟩⟩
    · exact hFint b h2
  have hAll_L : ∀ b∈All,b∈L∧v∈b:=fun b hb=>by
    rcases mem_union.mp hb with h1 | h2
    · have hf:=mem_filter.mp (mem_filter.mp h1).1;exact ⟨hf.1,hf.2.2⟩
    · have hf:=mem_filter.mp (hFsub h2);exact ⟨(mem_filter.mp hf.1).1,hf.2⟩
  let pick (b : B13) : Fin 13:=if h : b∈All then (hAll_hit b h).choose else v
  have hpick_mem : ∀ b∈All,pick b∈b∩S:=fun b hb=>by
    dsimp only [pick];rw [dif_pos hb];exact (hAll_hit b hb).choose_spec
  have hpick_inj : Set.InjOn pick (All : Set B13):=by
    intro b1 h1 b2 h2 heq
    have h1' : b1∈All:=Finset.mem_coe.mp h1
    have h2' : b2∈All:=Finset.mem_coe.mp h2
    by_contra hne
    set u:=pick b1
    have hu1 : u∈b1∧u∈S:=mem_inter.mp (hpick_mem b1 h1')
    have hu2 : u∈b2:=(mem_inter.mp (heq ▸ hpick_mem b2 h2')).1
    have huv : u≠v:=fun h=>hvS (h ▸ hu1.2)
    have hsub : ({v,u} : B13)⊆b1∩b2 :=
      insert_subset (mem_inter.mpr ⟨(hAll_L b1 h1').2,(hAll_L b2 h2').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1.1,hu2⟩))
    have hc:=card_le_card hsub
    rw [card_pair huv.symm] at hc
    have:=hlin b1 (hAll_L b1 h1').1 b2 (hAll_L b2 h2').1 hne
    omega
  have hAll_le_S : All.card≤ S.card:=by
    have himg : All.image pick⊆S:=fun u hu=>by
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hu
      exact (mem_inter.mp (hpick_mem b hb)).2
    rw [← card_image_of_injOn hpick_inj]
    exact card_le_card himg
  rw [card_union_of_disjoint hdisj_EF] at hAll_le_S
  rw [← hEdisj_eq]
  change E2v.card+Fhit.card - S.card≤ Edisj.card
  omega
private lemma inter_colorSupp_le_mul_sz (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (c1 c2 : Fin k) (hne : c1≠c2) :
    (cS c3 c1∩cS c3 c2).card ≤
      (Finset.univ.filter fun A=>c3 A=c1).card *
      (Finset.univ.filter fun B=>c3 B=c2).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let C1:=Finset.univ.filter fun A : ↑L3=>c3 A=c1
  let C2:=Finset.univ.filter fun B : ↑L3=>c3 B=c2
  have hsub : cS c3 c1∩cS c3 c2 ⊆
      (C1 ×ˢ C2).biUnion fun p=>p.1.1∩p.2.1:=fun v hv=>by
    obtain ⟨h1,h2⟩:=mem_inter.mp hv
    obtain ⟨A,hA1,hvA⟩:=mcS.mp h1
    obtain ⟨B,hB2,hvB⟩:=mcS.mp h2
    exact mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hA1⟩,
      mem_filter.mpr ⟨mem_univ _,hB2⟩⟩,mem_inter.mpr ⟨hvA,hvB⟩⟩
  calc (cS c3 c1∩cS c3 c2).card
      ≤ ((C1 ×ˢ C2).biUnion fun p=>p.1.1∩p.2.1).card:=card_le_card hsub
    _≤ ∑ p∈C1 ×ˢ C2,(p.1.1∩p.2.1).card:=card_biUnion_le
    _≤ ∑ _p∈C1 ×ˢ C2,1:=sum_le_sum fun p hp=>by
        obtain ⟨h1,h2⟩:=mem_product.mp hp
        have hneAB : p.1.1≠p.2.1:=fun heq=>hne
          (((mem_filter.mp h1).2.symm.trans (congrArg c3 (Subtype.ext heq))).trans (mem_filter.mp h2).2)
        exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
    _=C1.card*C2.card:=by rw [sum_const,smul_eq_mul,mul_one,card_product]
private lemma miss_colorSupp_card (S1 S2 : B13) :
    ((Finset.univ \ S1)∩(Finset.univ \ S2)).card+S1.card+S2.card =
      13+(S1∩S2).card:=by
  have h1 : (Finset.univ \ S1)∩(Finset.univ \ S2)=Finset.univ \ (S1∪S2):=by
    ext x;simp [not_or]
  rw [h1,card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hu:=card_union_add_card_inter S1 S2
  have hle13 : (S1∪S2).card≤ 13:=(card_le_univ _).trans (by rw [Fintype.card_fin])
  omega
private lemma deg_identity_12 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (v : Fin 13) :
    (L.filter fun e=>e.card=2∧v∈e).card +
    2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
    ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
  let Lv:=L.filter fun b=>v∈b
  have hpart : Finset.univ.erase v=Lv.biUnion fun b=>b.erase v:=by
    ext u
    simp only [mem_erase,mem_univ,and_true,mem_biUnion,Lv,mem_filter]
    constructor
    · intro huv
      obtain ⟨e,heL,hve,hue⟩:=hcov v u huv.symm
      exact ⟨e,⟨heL,hve⟩,huv,hue⟩
    · rintro ⟨e,_,huv,_⟩;exact huv
  have hdisj : (Lv : Set B13).PairwiseDisjoint (fun b=>b.erase v):=by
    intro a ha b hb hab
    show Disjoint _ _;rw [Finset.disjoint_left]
    intro u hua hub
    have huv : u≠v:=(mem_erase.mp hua).1
    have hsub : ({v,u} : B13)⊆a∩b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2,(mem_erase.mp hub).2⟩))
    have hc:=card_le_card hsub;rw [card_pair huv.symm] at hc
    have:=hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsum12 : ∑ b∈Lv,(b.card - 1)=12:=by
    have h1:=congrArg Finset.card hpart
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,card_biUnion hdisj] at h1
    rw [show (12 : ℕ)=13 - 1 by rfl,h1]
    exact sum_congr rfl fun b hb=>(card_erase_of_mem (mem_filter.mp hb).2).symm
  have hsplit : ∑ b∈Lv,(b.card - 1) =
      (Lv.filter fun b=>b.card=2).card +
      2*(Lv.filter fun b=>3≤ b.card).card +
      (Lv.filter fun b=>b.card=4).card:=by
    have hpt : ∀ b∈Lv,b.card - 1 =
        (if b.card=2 then 1 else 0) +
        (if 3≤ b.card then 2 else 0) +
        (if b.card=4 then 1 else 0):=fun b hb=>by
      have h2:=hsize b (mem_filter.mp hb).1
      have h4:=hb4 b (mem_filter.mp hb).1
      split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib]
    have h1 : ∑ b∈Lv,(if b.card=2 then 1 else 0)=(Lv.filter fun b=>b.card=2).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have h2 : ∑ b∈Lv,(if 3≤ b.card then 2 else 0)=2*(Lv.filter fun b=>3≤ b.card).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    have h3 : ∑ b∈Lv,(if b.card=4 then 1 else 0)=(Lv.filter fun b=>b.card=4).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [h1,h2,h3]
  have heq2 : Lv.filter (fun b=>b.card=2)=L.filter fun e=>e.card=2∧v∈e:=by
    ext b;simp [Lv];tauto
  have heq3 : Lv.filter (fun b=>3≤ b.card)=(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  have heq4 : Lv.filter (fun b=>b.card=4)=(L.filter fun b=>b.card=4).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  rw [heq2,heq3,heq4] at hsplit
  omega
private lemma wSI {L3 : Finset B13} {k : ℕ}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin k)
    (hne_all : ∀ c : Fin k,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin k,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c1 : Fin k) (A : ↑L3)
    (huniq : (Finset.univ.filter fun B : ↑L3=>c3 B=c1)={A})
    (c2 : Fin k) (hne : c1≠c2) :
    ∃ B : ↑L3,c3 B=c2∧(A.1∩B.1).Nonempty:=by
  have hc1A : c3 A=c1:=by
    have : A∈Finset.univ.filter fun B=>c3 B=c1:=by rw [huniq];exact mem_singleton_self A
    exact (mem_filter.mp this).2
  have hS1 : cS c3 c1=A.1:=by
    ext v;simp only [mcS]
    constructor
    · rintro ⟨B,hBc,hvB⟩
      have : B∈Finset.univ.filter fun X=>c3 X=c1:=mem_filter.mpr ⟨mem_univ _,hBc⟩
      rw [huniq,mem_singleton] at this
      exact this ▸ hvB
    · intro hvA;exact ⟨A,hc1A,hvA⟩
  obtain ⟨B2,hB2⟩:=hne_all c2
  have hS2_ge3 : 3≤ (cS c3 c2).card:=by
    have hsub : B2.1⊆cS c3 c2:=fun v hv=>mcS.mpr ⟨B2,hB2,hv⟩
    exact (hL3_ge3 B2.1 B2.2).trans (card_le_card hsub)
  refine hwsq c1 c2 hne A hc1A ?_
  rw [hS1];omega
private lemma wsq_singleton_d3_sum {L3 : Finset B13} {k : ℕ}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin k)
    (hne_all : ∀ c : Fin k,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin k,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c1 : Fin k) (A : ↑L3)
    (huniq : (Finset.univ.filter fun B : ↑L3=>c3 B=c1)={A}) :
    k - 1≤ ∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=by
  let H:=(L3.erase A.1).filter fun B=>(A.1∩B).Nonempty
  have hH_ge : k - 1≤ H.card:=by
    let pick (c : Fin k) : B13 :=
      if h : c1≠c then (wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c h).choose.1 else A.1
    have hmem : ∀ c∈Finset.univ.erase c1,pick c∈H:=fun c hc=>by
      have hne : c1≠c:=(mem_erase.mp hc).1.symm
      dsimp only [pick];rw [dif_pos hne]
      set B:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c hne).choose
      have hBsp:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c hne).choose_spec
      have hc1A : c3 A=c1:=by
        have : A∈Finset.univ.filter fun X=>c3 X=c1:=by rw [huniq];exact mem_singleton_self A
        exact (mem_filter.mp this).2
      have hBA : B.1≠A.1:=fun heq=>hne (hc1A.symm.trans ((congrArg c3 (Subtype.ext heq.symm)).trans hBsp.1))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBA,B.2⟩,hBsp.2⟩
    have hinj : Set.InjOn pick ((Finset.univ.erase c1 : Finset (Fin k)) : Set (Fin k)):=by
      intro x hx y hy heq
      have hnx : c1≠x:=(mem_erase.mp (Finset.mem_coe.mp hx)).1.symm
      have hny : c1≠y:=(mem_erase.mp (Finset.mem_coe.mp hy)).1.symm
      dsimp only [pick] at heq;rw [dif_pos hnx,dif_pos hny] at heq
      have hBx:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq x hnx).choose_spec.1
      have hBy:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq y hny).choose_spec.1
      exact hBx.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hBy)
    have hle:=card_le_card (show (Finset.univ.erase c1).image pick⊆H from fun b hb=>by
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hb;exact hmem c hc)
    rw [card_image_of_injOn hinj,card_erase_of_mem (mem_univ c1),card_univ,Fintype.card_fin] at hle
    exact hle
  have hH_le : H.card≤ ∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=by
    have hsub : H⊆A.1.biUnion fun v=>(L3.erase A.1).filter fun b=>v∈b:=fun b hb=>by
      obtain ⟨hbE,⟨v,hv⟩⟩:=mem_filter.mp hb
      exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).1,mem_filter.mpr ⟨hbE,(mem_inter.mp hv).2⟩⟩
    calc H.card≤ (A.1.biUnion fun v=>(L3.erase A.1).filter fun b=>v∈b).card:=card_le_card hsub
      _≤ ∑ v∈A.1,((L3.erase A.1).filter fun b=>v∈b).card:=card_biUnion_le
      _=∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=sum_congr rfl fun v hv=>by
          have heq : (L3.erase A.1).filter (fun b=>v∈b)=(L3.filter fun b=>v∈b).erase A.1:=by
            ext b;simp [and_comm,and_left_comm]
          rw [heq,card_erase_of_mem (mem_filter.mpr ⟨A.2,hv⟩)]
  exact hH_ge.trans hH_le
private lemma colorSupp_card_eq_sum_k7 {L3 : Finset B13}
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c : Fin 7) :
    (cS c3 c).card=∑ B∈Finset.univ.filter (fun B : ↑L3=>c3 B=c),B.1.card:=by
  let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=by
    intro B₁ h1 B₂ h2 hne
    show Disjoint B₁.1 B₂.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS c3 c=cls.biUnion fun B=>B.1:=by
    ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj]
private def k7Pair (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5) | 5=>(0,6)
  | 6=>(1,2) | 7=>(1,3) | 8=>(1,4) | 9=>(1,5) | 10=>(1,6)
  | 11=>(2,3) | 12=>(2,4) | 13=>(2,5) | 14=>(2,6)
  | 15=>(3,4) | 16=>(3,5) | 17=>(3,6)
  | 18=>(4,5) | 19=>(4,6)
  | _=>(5,6)
private def k7In7 (inCB : ℕ→ ℕ→ Bool) (slv : ℕ→ ℕ) (i c : ℕ) : Bool :=
  if c < 6 then inCB i c else Nat.beq (slv i) 1
private def k7BaseA3 (useU01 hasStar : Bool) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool) (r i : ℕ) : ℤ :=
  match r with
  | 120=>if useU01&&k7In7 inCB slv i 6&&(!inCB i 0)&&(!inCB i 1) then 1 else 0
  | 121=>if hasStar&&isStarT i then 1 else 0
  | 122=>if hasStar&&isStarT i then -1 else 0
  | _=>0
private def k7BaseB3 (useU01 hasStar : Bool) (r : ℕ) : ℤ :=
  match r with
  | 120=>if useU01 then 1 else 0
  | 121=>if hasStar then 1 else 0
  | 122=>if hasStar then -1 else 0
  | _=>0
private lemma wsq_avail_k7 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (v : Fin 13) (c : Fin 6) (hv_notc : v∉cS c3 (c7 ⟨c.1,by omega⟩))
    (Fcols : Finset (Fin 7))
    (hFcols : ∀ f∈Fcols,v∈cS c3 (c7 f)∧
      (szs7 f.1=1∨ws7 f.1≤ ws7 c.1+2∨
        (ws7 f.1≤ ws7 c.1+3∧∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧A.1.card=4))) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fcols.card - ws7 c.1 ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c7 ⟨c.1,by omega⟩))).card:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  let cF : Fin 7:=⟨c.1,by omega⟩
  have hhit_f : ∀ f∈Fcols,∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧(A.1∩cS c3 (c7 cF)).Nonempty:=by
    intro f hf
    obtain ⟨hvS,hcond⟩:=hFcols f hf
    have hne : c7 f≠c7 cF:=fun heq=>hv_notc (heq ▸ hvS)
    rcases hcond with hsz1 | hw2 | ⟨hw3,A,hAc,hvA,hA4⟩
    · have hcard1 : (Finset.univ.filter fun B : ↑L3=>c3 B=c7 f).card=1:=(hszs7 f).trans hsz1
      obtain ⟨A,hAuniq⟩:=card_eq_one.mp hcard1
      have hcA : c3 A=c7 f:=by
        have : A∈Finset.univ.filter fun B : ↑L3=>c3 B=c7 f:=by rw [hAuniq];exact mem_singleton_self A
        exact (mem_filter.mp this).2
      have hvA : v∈A.1:=by
        obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
        have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 f:=mem_filter.mpr ⟨mem_univ _,hBc⟩
        rw [hAuniq,mem_singleton] at this;exact this ▸ hvB
      obtain ⟨B2,hB2c,hAB2⟩:=wSI hL3_ge3 c3 hne_all hwsq (c7 f) A hAuniq (c7 cF) hne
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hcA,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
    · obtain ⟨A,hAc,hvA⟩:=mcS.mp hvS
      have hA3 : 3≤ A.1.card:=hL3_ge3 A.1 A.2
      obtain ⟨B2,hB2c,hAB2⟩:=hwsq (c7 f) (c7 cF) hne A hAc (by rw [hws7 f,hws7 cF];dsimp only [cF];omega)
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hAc,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
    · obtain ⟨B2,hB2c,hAB2⟩:=hwsq (c7 f) (c7 cF) hne A hAc (by rw [hws7 f,hws7 cF,hA4];dsimp only [cF];omega)
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hAc,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
  let pick (f : Fin 7) : B13:=if h : f∈Fcols then (hhit_f f h).choose.1 else ∅
  have hpick_inj : Set.InjOn pick (Fcols : Set (Fin 7)):=by
    intro f1 h1 f2 h2 heq
    have hf1 : f1∈Fcols:=Finset.mem_coe.mp h1
    have hf2 : f2∈Fcols:=Finset.mem_coe.mp h2
    dsimp only [pick] at heq;rw [dif_pos hf1,dif_pos hf2] at heq
    have h1c:=(hhit_f f1 hf1).choose_spec.1
    have h2c:=(hhit_f f2 hf2).choose_spec.1
    exact hc7_inj (h1c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans h2c))
  let Fhit : Finset B13:=Fcols.image pick
  have hFhit_card : Fhit.card=Fcols.card:=card_image_of_injOn hpick_inj
  have hFsub : Fhit⊆(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=fun b hb=>by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hb
    dsimp only [pick];rw [dif_pos hf]
    exact mem_filter.mpr ⟨hL3_def ▸ (hhit_f f hf).choose.2,(hhit_f f hf).choose_spec.2.1⟩
  have hFint : ∀ b∈Fhit,(b∩cS c3 (c7 cF)).Nonempty:=fun b hb=>by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hb
    dsimp only [pick];rw [dif_pos hf]
    exact (hhit_f f hf).choose_spec.2.2
  have hav:=avail_ge_d2_add_hits_sub_ws L hlin (cS c3 (c7 cF)) v hv_notc Fhit hFsub hFint
  rw [hFhit_card,hws7 cF] at hav
  exact hav
private def pop6 (m6 : ℕ) : ℕ :=
  (List.range 6).countP fun c=>Nat.testBit m6 c
private noncomputable def mask6Of (p : Fin 6→ Prop) : ℕ :=
  ∑ c : Fin 6,if p c then 2 ^ c.1 else 0
private lemma mask6_rec (p : Fin 6→ Prop) :
    mask6Of p =
      (if p 0 then 1 else 0)+2*((if p 1 then 1 else 0)+2*((if p 2 then 1 else 0) +
      2*((if p 3 then 1 else 0)+2*((if p 4 then 1 else 0)+2*(if p 5 then 1 else 0))))):=by
  unfold mask6Of
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  have h3 : (3 : Fin 6).1=3:=rfl
  have h4 : (4 : Fin 6).1=4:=rfl
  have h5 : (5 : Fin 6).1=5:=rfl
  rw [h3,h4,h5]
  split_ifs <;> omega
private lemma mask6Of_lt (p : Fin 6→ Prop) : mask6Of p < 64:=by
  rw [mask6_rec];split_ifs <;> omega
private lemma tbM6 (p : Fin 6→ Prop) (c : Fin 6) :
    Nat.testBit (mask6Of p) c.1=true↔ p c:=by
  rw [mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    fin_cases c <;> simp [h0,h1,h2,h3,h4,h5] <;> decide
private lemma pop6_mask6Of (p : Fin 6→ Prop) :
    pop6 (mask6Of p)=(Finset.univ.filter fun c : Fin 6=>p c).card:=by
  have hcard : (Finset.univ.filter fun c : Fin 6=>p c).card =
      ∑ c : Fin 6,if p c then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hcard,Fin.sum_univ_six,pop6,mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    decide
private lemma d3_eq_color_count {L3 : Finset B13}
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7) (v : Fin 13) :
    (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)).card +
      (if v∈cS c3 (c7 6) then 1 else 0):=by
  have hc7_bij : Function.Bijective c7:=Finite.injective_iff_bijective.mp hc7_inj
  have hcard7 : (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card:=by
    refine Finset.card_bij (fun b hb=>(hc7_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
    · intro b hb
      have hsp:=(hc7_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
      exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,hsp.symm,(mem_filter.mp hb).2⟩⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1:=(hc7_bij.2 (c3 ⟨b₁,(mem_filter.mp hb₁).1⟩)).choose_spec
      have h2:=(hc7_bij.2 (c3 ⟨b₂,(mem_filter.mp hb₂).1⟩)).choose_spec
      have hc_eq : c3 ⟨b₁,(mem_filter.mp hb₁).1⟩=c3 ⟨b₂,(mem_filter.mp hb₂).1⟩:=by
        rw [← h1,← h2,heq]
      by_contra hne
      have hne' : (⟨b₁,(mem_filter.mp hb₁).1⟩ : ↑L3)≠⟨b₂,(mem_filter.mp hb₂).1⟩:=fun h=>hne (congrArg Subtype.val h)
      exact hc3 _ _ hne' ⟨v,mem_inter.mpr ⟨(mem_filter.mp hb₁).2,(mem_filter.mp hb₂).2⟩⟩ hc_eq
    · intro c hc
      obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
      refine ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,?_⟩
      have hsp:=(hc7_bij.2 (c3 B)).choose_spec
      exact hc7_inj (hsp.trans hBc)
  rw [hcard7]
  have hsplit : (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card =
      ∑ c : Fin 7,if v∈cS c3 (c7 c) then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hsplit6 : (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)).card =
      ∑ c : Fin 6,if v∈cS c3 (c7 ⟨c.1,by omega⟩) then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hsplit,hsplit6,Fin.sum_univ_castSucc]
  rfl
private def k7PH (szs7 ws7 : ℕ→ ℕ) (c1 c2 : ℕ) : ℕ :=
  let h12:=if ws7 c1≤ ws7 c2+2 then szs7 c1 else if szs7 c1=1 then 1 else 0
  let h21:=if ws7 c2≤ ws7 c1+2 then szs7 c2 else if szs7 c2=1 then 1 else 0
  max h12 h21
private def k7CntW6 (szs7 ws7 : ℕ→ ℕ) (c0 : ℕ) : ℕ :=
  (List.range 7).countP fun c=>c != c0&&Nat.beq (szs7 c) 2&&Nat.beq (ws7 c) 6
private lemma wsq_pair_inter_ge_one_side {L3 : Finset B13}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (c1 c2 : Fin 7) (hne : c1≠c2) :
    (if ws7 c1.1≤ ws7 c2.1+2 then szs7 c1.1 else if szs7 c1.1=1 then 1 else 0) ≤
      (cS c3 (c7 c1)∩cS c3 (c7 c2)).card:=by
  have hne_c : c7 c1≠c7 c2:=fun h=>hne (hc7_inj h)
  by_cases hw : ws7 c1.1≤ ws7 c2.1+2
  · rw [if_pos hw]
    let cls:=Finset.univ.filter fun A : ↑L3=>c3 A=c7 c1
    have hhit : ∀ A∈cls,(A.1∩cS c3 (c7 c2)).Nonempty:=fun A hA=>by
      have hAc : c3 A=c7 c1:=(mem_filter.mp hA).2
      have hA3 : 3≤ A.1.card:=hL3_ge3 A.1 A.2
      obtain ⟨B,hBc,u,hu⟩:=hwsq (c7 c1) (c7 c2) hne_c A hAc (by rw [hws7 c1,hws7 c2];omega)
      exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B,hBc,(mem_inter.mp hu).2⟩⟩⟩
    let pick (A : ↑L3) : Fin 13:=if h : A∈cls then (hhit A h).choose else 0
    have hmem : ∀ A∈cls,pick A∈cS c3 (c7 c1)∩cS c3 (c7 c2):=fun A hA=>by
      dsimp only [pick];rw [dif_pos hA]
      have hsp:=(hhit A hA).choose_spec
      exact mem_inter.mpr ⟨mcS.mpr ⟨A,(mem_filter.mp hA).2,(mem_inter.mp hsp).1⟩,(mem_inter.mp hsp).2⟩
    have hinj : Set.InjOn pick (cls : Set ↑L3):=by
      intro A₁ h1 A₂ h2 heq
      have h1' : A₁∈cls:=Finset.mem_coe.mp h1
      have h2' : A₂∈cls:=Finset.mem_coe.mp h2
      dsimp only [pick] at heq;rw [dif_pos h1',dif_pos h2'] at heq
      by_contra hneA
      have hu1:=(mem_inter.mp (hhit A₁ h1').choose_spec).1
      have hu2:=(mem_inter.mp (hhit A₂ h2').choose_spec).1
      exact hc3 A₁ A₂ hneA ⟨(hhit A₁ h1').choose,mem_inter.mpr ⟨hu1,heq ▸ hu2⟩⟩
        ((mem_filter.mp h1').2.trans (mem_filter.mp h2').2.symm)
    have hle:=card_le_card (show cls.image pick⊆cS c3 (c7 c1)∩cS c3 (c7 c2) from fun v hv=>by
      obtain ⟨A,hA,rfl⟩:=mem_image.mp hv;exact hmem A hA)
    rw [card_image_of_injOn hinj] at hle
    exact (hszs7 c1) ▸ hle
  · rw [if_neg hw]
    by_cases h1 : szs7 c1.1=1
    · rw [if_pos h1]
      obtain ⟨A,hAuniq⟩:=card_eq_one.mp ((hszs7 c1).trans h1)
      have hAc : c3 A=c7 c1:=by
        have : A∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 c1:=by rw [hAuniq];exact mem_singleton_self A
        exact (mem_filter.mp this).2
      obtain ⟨B,hBc,u,hu⟩:=wSI hL3_ge3 c3 hne_all hwsq (c7 c1) A hAuniq (c7 c2) hne_c
      exact card_pos.mpr ⟨u,mem_inter.mpr ⟨mcS.mpr ⟨A,hAc,(mem_inter.mp hu).1⟩,
        mcS.mpr ⟨B,hBc,(mem_inter.mp hu).2⟩⟩⟩
    · rw [if_neg h1];exact Nat.zero_le _
private lemma wsq_pair_inter_ge_hit {L3 : Finset B13}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (c1 c2 : Fin 7) (hne : c1≠c2) :
    k7PH szs7 ws7 c1.1 c2.1≤ (cS c3 (c7 c1)∩cS c3 (c7 c2)).card:=by
  unfold k7PH
  refine max_le ?_ ?_
  · exact wsq_pair_inter_ge_one_side hL3_ge3 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 c1 c2 hne
  · rw [inter_comm]
    exact wsq_pair_inter_ge_one_side hL3_ge3 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 c2 c1 hne.symm
private lemma wsq_sing4_sum_five_sub_d3 {L3 : Finset B13}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (c0 : Fin 7) (hsz0 : szs7 c0.1=1) (hw0 : ws7 c0.1=4) :
    ∑ v∈cS c3 (c7 c0),(5 - (L3.filter fun b=>v∈b).card)≤ 10 - k7CntW6 szs7 ws7 c0.1:=by
  let S0:=cS c3 (c7 c0)
  have hS0_card : S0.card=4:=(hws7 c0).trans hw0
  have hc7_bij : Function.Bijective c7:=Finite.injective_iff_bijective.mp hc7_inj
  have hd3_eq : ∀ v∈S0,(L3.filter fun b=>v∈b).card =
      1+(Finset.univ.filter fun c : Fin 7=>c≠c0∧v∈cS c3 (c7 c)).card:=by
    intro v hv
    have h7:=d3_eq_color_count c3 hc3 c7 hc7_inj v
    have hcard7 : (L3.filter fun b=>v∈b).card =
        (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card:=by
      rw [h7]
      have hpart : (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card =
          ((Finset.univ.filter fun c : Fin 7=>c.1 < 6∧v∈cS c3 (c7 c)).card) +
          (if v∈cS c3 (c7 6) then 1 else 0):=by
        have hdisj : Disjoint (Finset.univ.filter fun c : Fin 7=>c.1 < 6∧v∈cS c3 (c7 c))
            (Finset.univ.filter fun c : Fin 7=>c=6∧v∈cS c3 (c7 c)) :=
          disjoint_left.mpr fun c h1 h2=>by have:=(mem_filter.mp h1).2.1;rw [(mem_filter.mp h2).2.1] at this;omega
        have hu : (Finset.univ.filter fun c : Fin 7=>c.1 < 6∧v∈cS c3 (c7 c)) ∪
            (Finset.univ.filter fun c : Fin 7=>c=6∧v∈cS c3 (c7 c)) =
            Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c):=by
          ext c;simp only [mem_union,mem_filter,mem_univ,true_and];constructor
          · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
          · intro h;by_cases hlt : c.1 < 6;exact Or.inl ⟨hlt,h⟩;exact Or.inr ⟨Fin.ext (by omega),h⟩
        rw [← hu,card_union_of_disjoint hdisj]
        congr 1
        by_cases h6 : v∈cS c3 (c7 6)
        · rw [if_pos h6];have heq : (Finset.univ.filter fun c : Fin 7=>c=6∧v∈cS c3 (c7 c))={6}:=by
            ext c;simp only [mem_filter,mem_univ,true_and,mem_singleton];exact ⟨fun h=>h.1,fun h=>⟨h,h ▸ h6⟩⟩
          rw [heq,card_singleton]
        · rw [if_neg h6];rw [card_eq_zero,eq_empty_iff_forall_notMem]
          intro c hc;exact h6 ((mem_filter.mp hc).2.1 ▸ (mem_filter.mp hc).2.2)
      rw [hpart];congr 1
      refine Finset.card_bij (fun c _=>(⟨c.1,by omega⟩ : Fin 7)) ?_ ?_ ?_
      · intro c hc;exact mem_filter.mpr ⟨mem_univ _,c.2,(mem_filter.mp hc).2⟩
      · intro a _ b _ heq;exact Fin.ext (by have:=congrArg Fin.val heq;dsimp at this;exact this)
      · intro b hb;exact ⟨⟨b.1,(mem_filter.mp hb).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.2⟩,rfl⟩
    rw [hcard7]
    have hmem0 : c0∈Finset.univ.filter (fun c : Fin 7=>v∈cS c3 (c7 c)):=mem_filter.mpr ⟨mem_univ _,hv⟩
    have her:=card_erase_add_one hmem0
    have heq : (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).erase c0 =
        Finset.univ.filter fun c : Fin 7=>c≠c0∧v∈cS c3 (c7 c):=by
      ext c;simp
    rw [heq] at her;omega
  have hsum_d3 : ∑ v∈S0,(L3.filter fun b=>v∈b).card =
      4+∑ c∈Finset.univ.erase c0,(S0∩cS c3 (c7 c)).card:=by
    rw [sum_congr rfl hd3_eq,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hS0_card]
    congr 1
    simp only [card_eq_sum_ones,sum_filter]
    rw [Finset.sum_comm]
    have hsplit : ∑ c : Fin 7,∑ v∈S0,(if c≠c0∧v∈cS c3 (c7 c) then 1 else 0) =
        ∑ c∈Finset.univ.erase c0,∑ v∈S0,(if v∈cS c3 (c7 c) then 1 else 0):=by
      rw [← sum_erase_add _ _ (mem_univ c0)]
      have hz : ∑ v∈S0,(if c0≠c0∧v∈cS c3 (c7 c0) then 1 else 0)=0:=by simp
      rw [hz,add_zero]
      exact sum_congr rfl fun c hc=>sum_congr rfl fun v _=>by
        have hne : c≠c0:=(mem_erase.mp hc).1;simp [hne]
    rw [hsplit]
    exact sum_congr rfl fun c _=>by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← card_eq_sum_ones,filter_mem_eq_inter]
  have hcnt_eq : k7CntW6 szs7 ws7 c0.1 =
      ((Finset.univ.erase c0).filter fun c : Fin 7=>szs7 c.1=2∧ws7 c.1=6).card:=by
    unfold k7CntW6
    rw [List.countP_eq_length_filter]
    have hbij : ((Finset.univ.erase c0).filter fun c : Fin 7=>szs7 c.1=2∧ws7 c.1=6).card =
        ((List.range 7).filter fun c=>c != c0.1&&Nat.beq (szs7 c) 2&&Nat.beq (ws7 c) 6).length:=by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      refine Finset.card_bij (fun c _=>c.1) ?_ ?_ ?_
      · intro c hc
        obtain ⟨hce,h2,h6⟩:=mem_filter.mp hc
        have hne : c.1≠c0.1:=fun h=>(mem_erase.mp hce).1 (Fin.ext h)
        simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,Nat.beq_eq]
        exact ⟨c.2,⟨hne,h2⟩,h6⟩
      · intro a _ b _ heq;exact Fin.ext heq
      · intro n hn
        simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,Nat.beq_eq] at hn
        refine ⟨⟨n,hn.1⟩,mem_filter.mpr ⟨mem_erase.mpr ⟨fun h=>hn.2.1.1 (congrArg Fin.val h),mem_univ _⟩,hn.2.1.2,hn.2.2⟩,rfl⟩
    exact hbij.symm
  have hlb : 6+k7CntW6 szs7 ws7 c0.1≤ ∑ c∈Finset.univ.erase c0,(S0∩cS c3 (c7 c)).card:=by
    rw [hcnt_eq]
    have hpt : ∀ c∈Finset.univ.erase c0,
        1+(if szs7 c.1=2∧ws7 c.1=6 then 1 else 0)≤ (S0∩cS c3 (c7 c)).card:=by
      intro c hc
      have hne : c0≠c:=(mem_erase.mp hc).1.symm
      have hhit:=wsq_pair_inter_ge_hit hL3_ge3 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 c0 c hne
      unfold k7PH at hhit
      split_ifs with hw6
      · obtain ⟨h2,h6⟩:=hw6
        have hle2 : 2≤ max (if ws7 c0.1≤ ws7 c.1+2 then szs7 c0.1 else if szs7 c0.1=1 then 1 else 0)
            (if ws7 c.1≤ ws7 c0.1+2 then szs7 c.1 else if szs7 c.1=1 then 1 else 0):=by
          rw [hw0,h6,h2];simp
        exact hle2.trans hhit
      · have hle1 : 1≤ max (if ws7 c0.1≤ ws7 c.1+2 then szs7 c0.1 else if szs7 c0.1=1 then 1 else 0)
            (if ws7 c.1≤ ws7 c0.1+2 then szs7 c.1 else if szs7 c.1=1 then 1 else 0):=by
          rw [hsz0];split_ifs <;> omega
        exact hle1.trans hhit
    calc 6+((Finset.univ.erase c0).filter fun c : Fin 7=>szs7 c.1=2∧ws7 c.1=6).card
        = ∑ c∈Finset.univ.erase c0,(1+if szs7 c.1=2∧ws7 c.1=6 then 1 else 0):=by
          rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ c0),card_univ,Fintype.card_fin,
            smul_eq_mul,mul_one,← sum_filter,sum_const,smul_eq_mul,mul_one]
      _≤ ∑ c∈Finset.univ.erase c0,(S0∩cS c3 (c7 c)).card:=sum_le_sum hpt
  have htot : ∑ v∈S0,(5 - (L3.filter fun b=>v∈b).card)+∑ v∈S0,(L3.filter fun b=>v∈b).card=20:=by
    rw [← sum_add_distrib]
    calc ∑ v∈S0,((5 - (L3.filter fun b=>v∈b).card)+(L3.filter fun b=>v∈b).card)
        = ∑ _v∈S0,5:=sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
      _=20:=by rw [sum_const,hS0_card,smul_eq_mul]
  change ∑ v∈S0,(5 - (L3.filter fun b=>v∈b).card)≤ 10 - k7CntW6 szs7 ws7 c0.1
  omega
private def k7WL4BaseA0 (d3v d4v slv b4v : ℕ→ ℕ) (r i : ℕ) : ℤ :=
  match r with
  | 0=>1
  | 1=>(d3v i : ℤ)
  | 2=>(d4v i : ℤ)
  | 3=>(5 : ℤ) - (d3v i : ℤ)
  | 4=>if 1≤ b4v i then 1 else 0
  | 5=>(slv i : ℤ)
  | 6=>if b4v i=2 then 1 else 0
  | _=>if slv i=1 then (5 : ℤ) - (d3v i : ℤ) else 0
private def k7WL4BaseB0 (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ) (r : ℕ) : ℤ :=
  match r with
  | 0=>13
  | 1=>3*(L3c : ℤ)+2
  | 2=>8
  | 3=>63 - 3*(L3c : ℤ)
  | 4=>4
  | 5=>4
  | 6=>1
  | _=>(10 : ℤ) - (k7CntW6 szs7 ws7 6 : ℤ)
private def k7WL4BaseA1 (szs7 ws7 : ℕ→ ℕ) (d3v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c1 sub i : ℕ) : ℤ :=
  let b1:=k7In7 inCB slv i c1
  match sub with
  | 0=>if b1 then 1 else 0
  | 1=>if b1 then 0 else 1
  | 2=>if szs7 c1=1&&ws7 c1=3&&b1 then
      if d3v i=1 then 2 else if d3v i=2 then 1 else 0
    else 0
  | _=>if szs7 c1=1&&ws7 c1=4&&b1 then (5 : ℤ) - (d3v i : ℤ) else 0
private def k7WL4BaseB1 (szs7 ws7 : ℕ→ ℕ) (c1 sub : ℕ) : ℤ :=
  match sub with
  | 0=>(ws7 c1 : ℤ)
  | 1=>(13 : ℤ) - (ws7 c1 : ℤ)
  | 2=>if szs7 c1=1&&ws7 c1=3 then 2 else 0
  | _=>if szs7 c1=1&&ws7 c1=4 then 10 else 0
private def k7WL4BaseA2 (szs7 ws7 : ℕ→ ℕ) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (p sub i : ℕ) : ℤ :=
  let (c1,c2):=k7Pair p
  let b1:=k7In7 inCB slv i c1
  let b2:=k7In7 inCB slv i c2
  let hit:=k7PH szs7 ws7 c1 c2
  match sub with
  | 0=>if b1&&b2 then 1 else 0
  | 1=>if (!b1)&&(!b2) then 1 else 0
  | 2=>if 0 < hit&&b1&&(!b2) then 1 else 0
  | _=>if 0 < hit&&b2&&(!b1) then 1 else 0
private def k7WL4BaseB2 (szs7 ws7 : ℕ→ ℕ) (p sub : ℕ) : ℤ :=
  let (c1,c2):=k7Pair p
  let hit:=k7PH szs7 ws7 c1 c2
  match sub with
  | 0=>((szs7 c1*szs7 c2 : ℕ) : ℤ)
  | 1=>(13 : ℤ) - (ws7 c1 : ℤ) - (ws7 c2 : ℤ)+((szs7 c1*szs7 c2 : ℕ) : ℤ)
  | 2=>if 0 < hit then (ws7 c1 : ℤ) - (hit : ℤ) else 0
  | _=>if 0 < hit then (ws7 c2 : ℤ) - (hit : ℤ) else 0
private def k7WL4BaseA (szs7 ws7 : ℕ→ ℕ) (hasStar : Bool)
    (d3v d4v slv b4v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool) (r i : ℕ) : ℤ :=
  if r < 8 then k7WL4BaseA0 d3v d4v slv b4v r i
  else if r < 36 then k7WL4BaseA1 szs7 ws7 d3v slv inCB ((r - 8) / 4) ((r - 8) % 4) i
  else if r < 120 then k7WL4BaseA2 szs7 ws7 slv inCB ((r - 36) / 4) ((r - 36) % 4) i
  else k7BaseA3 false hasStar slv inCB isStarT r i
private def k7WL4BaseB (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ) (hasStar : Bool) (r : ℕ) : ℤ :=
  if r < 8 then k7WL4BaseB0 L3c szs7 ws7 r
  else if r < 36 then k7WL4BaseB1 szs7 ws7 ((r - 8) / 4) ((r - 8) % 4)
  else if r < 120 then k7WL4BaseB2 szs7 ws7 ((r - 36) / 4) ((r - 36) % 4)
  else k7BaseB3 false hasStar r
private def k7WL4ExtBaseA (szs7 ws7 : ℕ→ ℕ) (hasStar : Bool)
    (d3v d4v slv b4v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool) (r i : ℕ) : ℤ :=
  if r < 123 then k7WL4BaseA szs7 ws7 hasStar d3v d4v slv b4v inCB isStarT r i
  else if r=123 then 2*(d3v i : ℤ)+(d4v i : ℤ) - 6 - (slv i : ℤ)
  else if r=124 then if 2*d3v i+d4v i≤ 5 then 2*(d3v i : ℤ)+(d4v i : ℤ) - 6 else 0
  else if r=125 then if 2*d3v i+d4v i≤ 4 then 2*(d3v i : ℤ)+(d4v i : ℤ) - 5 else 0
  else 0
private def k7WL4ExtBaseB (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ) (hasStar : Bool) (r : ℕ) : ℤ :=
  if r < 8 then k7WL4BaseB0 L3c szs7 ws7 r
  else if r < 36 then
    let c1:=(r - 8) / 4;let sub:=(r - 8) % 4
    if sub=3∧c1 < 6∧szs7 c1=1∧ws7 c1=4 then (10 : ℤ) - (k7CntW6 szs7 ws7 c1 : ℤ)
    else k7WL4BaseB1 szs7 ws7 c1 sub
  else if r < 123 then k7WL4BaseB L3c szs7 ws7 hasStar r
  else if r=123 then 6*(L3c : ℤ) - 70
  else if r=124 then 6*(L3c : ℤ) - 66
  else if r=125 then 6*(L3c : ℤ) - 53
  else 0
private lemma sum_two_d3_add_d4_eq (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3) :
    ∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) =
      6*L3.card+12:=by
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hsd3 : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=3*L3.card+2:=by
    have h1 : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by simp
    rw [h1]
    have hb₁3 : b₁∈L3:=hL3_def ▸ mem_filter.mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=hL3_def ▸ mem_filter.mpr ⟨hb₂L,by omega⟩
    have hpt : ∀ b∈L3,b.card=3+(if b=b₁ then 1 else 0)+(if b=b₂ then 1 else 0):=fun b hb=>by
      by_cases e1 : b=b₁
      · subst e1;rw [if_pos rfl,if_neg hne12,hb₁4]
      · by_cases e2 : b=b₂
        · subst e2;rw [if_neg e1,if_pos rfl,hb₂4]
        · have hBL:=mem_filter.mp (hL3_def ▸ hb);have:=hrest3 b hBL.1 e1 e2;rw [if_neg e1,if_neg e2];omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,
        sum_ite_eq' L3 b₁,if_pos hb₁3,sum_ite_eq' L3 b₂,if_pos hb₂3]
  have hsd4 : ∑ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=8:=by
    rw [hL4_eq]
    calc ∑ v : Fin 13,(({b₁,b₂} : Finset B13).filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈({b₁,b₂} : Finset B13),(if v∈b then 1 else 0) :=
          sum_congr rfl fun v _=>by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      _=∑ b∈({b₁,b₂} : Finset B13),∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
      _=b₁.card+b₂.card:=by simp [sum_pair hne12]
      _=8:=by omega
  rw [sum_add_distrib,← mul_sum,hsd3,hsd4]
  omega
private lemma k7_row_T6sl (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 7) (cLast : Fin 7) (L3c wl : ℕ)
    (hL3c : L3.card=L3c) (hwl : (cS c3 cLast).card=wl)
    (Vact : B13)
    (hout : ∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 cLast then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) :
    ∑ v∈Vact,(2*((L3.filter fun b=>v∈b).card : ℤ) +
      (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - 6 -
      ((if v∈cS c3 cLast then 1 else 0 : ℕ) : ℤ))≤ 6*(L3c : ℤ) - 66 - (wl : ℤ):=by
  let f : Fin 13→ ℤ:=fun v =>
    2*((L3.filter fun b=>v∈b).card : ℤ) +
      (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - 6 -
      ((if v∈cS c3 cLast then 1 else 0 : ℕ) : ℤ)
  have hnonneg_out : ∀ v : Fin 13,v∉Vact→ (0 : ℤ)≤ f v:=fun v hv=>by
    have:=hout v hv;dsimp only [f];omega
  have hle_univ : ∑ v∈Vact,f v≤ ∑ v : Fin 13,f v:=by
    rw [← sum_sdiff (subset_univ Vact)]
    have hnn : (0 : ℤ)≤ ∑ v∈Finset.univ \ Vact,f v :=
      sum_nonneg fun v hv=>hnonneg_out v (mem_sdiff.mp hv).2
    linarith
  have huniv : ∑ v : Fin 13,f v=6*(L3c : ℤ) - 66 - (wl : ℤ):=by
    have htot:=sum_two_d3_add_d4_eq L L3 hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
    have htotZ : ∑ v : Fin 13,(2*((L3.filter fun b=>v∈b).card : ℤ) +
        (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ))=6*(L3c : ℤ)+12:=by
      have h1 : ((∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) : ℕ) : ℤ)=((6*L3c+12 : ℕ) : ℤ):=by
        exact_mod_cast (hL3c ▸ htot)
      simpa [Nat.cast_sum] using h1
    have hwlZ : ∑ v : Fin 13,((if v∈cS c3 cLast then 1 else 0 : ℕ) : ℤ)=(wl : ℤ):=by
      have h1 : ∑ v : Fin 13,(if v∈cS c3 cLast then 1 else 0)=wl:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,hwl]
      exact_mod_cast h1
    have h6 : ∑ _v : Fin 13,(6 : ℤ)=78:=by simp
    dsimp only [f]
    simp only [sum_sub_distrib]
    rw [htotZ,h6,hwlZ];omega
  linarith
private lemma k7_row_TK (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (L3c K : ℕ) (hK1 : 1≤ K) (hL3c : L3.card=L3c) (Vact : B13)
    (hK_out : ∀ v : Fin 13,v∉Vact→ K≤ 2*(L3.filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) :
    ∑ v∈Vact,(if 2*(L3.filter fun b=>v∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ K - 1
      then 2*((L3.filter fun b=>v∈b).card : ℤ) +
        (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - (K : ℤ)
      else 0)≤ 6*(L3c : ℤ)+12 - 13*(K : ℤ):=by
  let g : Fin 13→ ℤ:=fun v =>
    2*((L3.filter fun b=>v∈b).card : ℤ) +
      (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - (K : ℤ)
  let S:=Finset.univ.filter fun v : Fin 13 =>
    2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ K - 1
  have hSV : S⊆Vact:=fun v hv=>by
    by_contra hnv
    have h1:=hK_out v hnv
    have h2:=(mem_filter.mp hv).2
    omega
  have h1 : ∑ v∈Vact,(if 2*(L3.filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ K - 1 then g v else 0) ≤
      ∑ v : Fin 13,g v:=by
    have hEq : ∑ v∈Vact,(if 2*(L3.filter fun b=>v∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ K - 1 then g v else 0) =
        ∑ v∈S,g v:=by
      rw [← sum_filter];refine sum_congr ?_ fun _ _=>rfl
      ext v;simp only [S,mem_filter,mem_univ,true_and]
      exact ⟨fun h=>h.2,fun h=>⟨hSV (mem_filter.mpr ⟨mem_univ _,h⟩),h⟩⟩
    rw [hEq,← sum_sdiff (subset_univ S)]
    have hge0 : 0≤ ∑ v∈Finset.univ \ S,g v :=
      sum_nonneg fun v hv=>by
        have hnS : v∉S:=(mem_sdiff.mp hv).2
        simp only [S,mem_filter,mem_univ,true_and] at hnS
        dsimp only [g];omega
    linarith
  have huniv : ∑ v : Fin 13,g v=6*(L3c : ℤ)+12 - 13*(K : ℤ):=by
    have htot:=sum_two_d3_add_d4_eq L L3 hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
    have htotZ : ∑ v : Fin 13,(2*((L3.filter fun b=>v∈b).card : ℤ) +
        (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ))=6*(L3c : ℤ)+12:=by
      have h2 : (∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) : ℤ)=(6*L3c+12 : ℤ):=by
        exact_mod_cast (hL3c ▸ htot)
      push_cast at h2 ⊢;exact h2
    dsimp only [g];rw [sum_sub_distrib,htotZ,sum_const,card_univ,Fintype.card_fin];ring
  linarith
private structure K7TRow where
  (d3 d4 sl nd m6 b4 : ℕ)
  (isS : Bool)
  (al pg : ℕ)
  (av0 pr0 sc0 x0 av1 pr1 sc1 x1 av2 pr2 sc2 x2 av3 pr3 sc3 x3 av4 pr4 sc4 x4 av5 pr5 sc5 x5 : ℕ)
private def K7TRow.cAllow (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.al c
private def K7TRow.cPairG (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.pg c
private def K7TRow.inC (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.m6 c
private def K7TRow.cAvf (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.av0 | 1=>t.av1 | 2=>t.av2 | 3=>t.av3 | 4=>t.av4 | _=>t.av5
private def K7TRow.cPrev (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.pr0 | 1=>t.pr1 | 2=>t.pr2 | 3=>t.pr3 | 4=>t.pr4 | _=>t.pr5
private def K7TRow.cSc (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.sc0 | 1=>t.sc1 | 2=>t.sc2 | 3=>t.sc3 | 4=>t.sc4 | _=>t.sc5
private def K7TRow.cX (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.x0 | 1=>t.x1 | 2=>t.x2 | 3=>t.x3 | 4=>t.x4 | _=>t.x5
private inductive FastCap where
  | univ (s : ℕ) (lam : List (ℕ × ℕ))
  | byHuc (get : ℕ→ ℕ→ ℕ × ℕ × List (ℕ × ℕ))
private def eRAN (nR0 : ℕ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (c : ℕ) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowAN r t
  else match r - nR0 with
    | 0=>(1,0)
    | 1=>(0,1)
    | 2=>(0,2*t.d3)
    | 3=>if t.inC c then (0,0) else (1,0)
    | 4=>if t.inC c then (0,0) else (0,1)
    | _=>(0,0)
private def extRowBNat (nR0 L3c n4 H uc : ℕ) (rowBN : ℕ→ ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowBN r
  else match r - nR0 with
    | 0=>(13 - H,0)
    | 1=>(0,13 - H)
    | 2=>(H*(H - 1),4*L3c+2*n4)
    | 3=>(uc,0)
    | 4=>(0,uc)
    | _=>(0,0)
private def dNL (f : ℕ→ ℕ × ℕ) : List (ℕ × ℕ)→ ℕ→ ℕ→ ℕ × ℕ
  | [],ap,an=>(ap,an)
  | (r,v) :: rest,ap,an =>
    match f r with
    | (p,n)=>dNL f rest (ap+v*p) (an+v*n)
private lemma sparseDot_foldl_shift__d2 (l : List (ℕ × ℕ)) (g : ℕ→ ℤ) (init : ℤ) :
    l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) init =
      init+l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) 0:=by
  induction l generalizing init with
  | nil=>simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih,ih (0+(hd.2 : ℤ)*g hd.1)]
    ring
private lemma dotNatLoop_spec (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) :
    ∀ (lam : List (ℕ × ℕ)) (ap an : ℕ),
      ((dNL f lam ap an).1 : ℤ) - ((dNL f lam ap an).2 : ℤ) =
        ((ap : ℤ) - (an : ℤ))+sDot lam g:=by
  intro lam
  induction lam with
  | nil=>intro ap an;simp [dNL,sDot]
  | cons hd tl ih =>
    intro ap an
    rcases hd with ⟨r,v⟩
    simp only [dNL,sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl g ((v : ℤ)*g r)]
    have h1:=ih (ap+v*(f r).1) (an+v*(f r).2)
    have h2:=hfg r
    rw [h1]
    unfold sDot
    push_cast
    rw [← h2];ring
private lemma dNLeq (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) (lam : List (ℕ × ℕ)) :
    ((dNL f lam 0 0).1 : ℤ) - ((dNL f lam 0 0).2 : ℤ)=sDot lam g:=by
  have h:=dotNatLoop_spec f g hfg lam 0 0
  linarith
private def checkInfeasFast (rows : List K7TRow) (nR0 L3c n4 H uc c : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  match lam with
  | []=>false
  | h :: tl =>
    let lamF:=h :: tl
    match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lamF 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      rows.all fun t =>
        match dNL (fun r=>eRAN nR0 rowAN c r t) lamF 0 0 with
        | (ap,an)=>Nat.ble an ap
private def checkCapFast (rows : List K7TRow) (nR0 L3c n4 D H uc c b s mu : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0 with
  | (bp,bn) =>
    Nat.ble (bp+mu*(H*(H - 1))) (bn+s*D*b+mu*(6*L3c+6*n4)) &&
    rows.all fun t =>
      match dNL (fun r=>eRAN nR0 rowAN c r t) lam 0 0 with
      | (ap,an) =>
        let df:=if Nat.blt 0 mu then uc - 1 - b - t.cPrev c else 0
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c - mu*df else 0
        Nat.ble (termA+mu*(4*t.d3+2*t.d4)+an) ap
private def checkUnivCapFast (rows : List K7TRow) (D c b s : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL rowBN lam 0 0 with
  | (bp,bn) =>
    Nat.ble bp (bn+s*D*b) &&
    rows.all fun t =>
      match dNL (fun r=>rowAN r t) lam 0 0 with
      | (ap,an) =>
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c else 0
        Nat.ble (termA+an) ap
private def checkAllCapFast (rows : List K7TRow) (nR0 L3c n4 D : ℕ) (wsN : ℕ→ ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap) : Bool :=
  ((List.range 14).all fun H =>
    match hInfeas H with
    | []=>true
    | lam =>
      (lam.all fun rv=>Nat.blt rv.1 (nR0+3)) &&
      checkInfeasFast rows nR0 L3c n4 H 0 0 rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range 14).all fun H =>
      match hInfeas H with
      | _ :: _=>true
      | [] =>
        let ucMax:=min (13 - H) ucLim
        (List.range (ucMax+1)).all fun uc =>
          match cHucInfeas c H uc with
          | []=>true
          | lam=>checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range ucLim).all fun b =>
      if Nat.blt 0 b&&!(Nat.beq (ucLim % 2) 0&&Nat.beq b (ucLim - 1)) then
        match capOf c b with
        | FastCap.univ s lam=>checkUnivCapFast rows D c b s rowAN rowBN lam
        | FastCap.byHuc get =>
          (List.range 14).all fun H =>
            match hInfeas H with
            | _ :: _=>true
            | [] =>
              let ucMax:=min (13 - H) ucLim
              (List.range (ucMax+1)).all fun uc =>
                if Nat.blt b uc then
                  match cHucInfeas c H uc with
                  | _ :: _=>true
                  | [] =>
                    match get H uc with
                    | (s,mu,lam) =>
                      if Nat.beq s 0 then
                        checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam
                      else
                        checkCapFast rows nR0 L3c n4 D H uc c b s mu rowAN rowBN lam
                else true
      else true)
private lemma extRowANat_spec (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ)
    (rows : List K7TRow) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c i : ℕ) (hi : i < rows.length)
    (hd3 : (rows.get ⟨i,hi⟩).d3=d3v i)
    (hinC : (rows.get ⟨i,hi⟩).inC c=inCB i c)
    (hrowA : ∀ r < nR0,((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (r : ℕ) :
    ((eRAN nR0 rowAN c r (rows.get ⟨i,hi⟩)).1 : ℤ) -
      ((eRAN nR0 rowAN c r (rows.get ⟨i,hi⟩)).2 : ℤ) =
      extRowA nR0 baseA d3v inCB c r i:=by
  unfold eRAN extRowA
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowA r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hd3 ⊢;simp [hd3]
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma extRowBNat_spec (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowB : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r) (r : ℕ) :
    ((extRowBNat nR0 L3c n4 H uc rowBN r).1 : ℤ) - ((extRowBNat nR0 L3c n4 H uc rowBN r).2 : ℤ) =
      extRowB nR0 L3c n4 H uc baseB r:=by
  unfold extRowBNat extRowB
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowB r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · simp
    · simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma sparseDot_congr {lam : List (ℕ × ℕ)} {f g : ℕ→ ℤ}
    (h : ∀ p∈lam,f p.1=g p.1) : sDot lam f=sDot lam g:=by
  induction lam with
  | nil=>rfl
  | cons hd tl ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl f,sparseDot_foldl_shift__d2 tl g,h hd List.mem_cons_self]
    congr 1
    exact ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
set_option maxHeartbeats 800000 in
private theorem hCapF (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 7)
    (cAct : Fin 6→ Fin 7)
    (ws : Fin 6→ ℕ) (wsN : ℕ→ ℕ)
    (hws : ∀ c : Fin 6,(cS c3 (cAct c)).card=ws c)
    (hwsN : ∀ c : Fin 6,wsN c.1=ws c)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (Vact : B13) (rows : List K7TRow) (nR0 D : ℕ)
    (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < rows.length)
    (rowD : ℕ→ K7TRow) (hrowD : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (cAct c))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (cAct c))
    (hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D)
    (hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true→ (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c)
    (havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (baseA : ℕ→ ℕ→ ℤ) (baseB : ℕ→ ℤ)
    (hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowA_eq : ∀ r < nR0,∀ i (hi : i < rows.length),((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (hrowA_ge : ∀ r≥ nR0,∀ i < rows.length,((rowAN r (rowD i)).1 : ℤ) - ((rowAN r (rowD i)).2 : ℤ)=baseA r i)
    (hrowB_eq : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hrowB_ge : ∀ r≥ nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap)
    (hchk : checkAllCapFast rows nR0 L3c n4 D wsN rowAN rowBN hInfeas cHucInfeas capOf=true) :
    ∀ c : Fin 6,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>(rowD (ty v)).cAllow c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          (rowD (ty v)).cPrev c.1≤ b),
        (rowD (ty v)).cX c.1≤ D*b:=by
  unfold checkAllCapFast at hchk
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hchk
  obtain ⟨⟨hChkH,hChkCHuc⟩,hChkCap⟩:=hchk
  let d3v : ℕ→ ℕ:=fun i=>(rowD i).d3
  let d4v : ℕ→ ℕ:=fun i=>(rowD i).d4
  let inCB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).inC c
  let allowB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).cAllow c
  let prevT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cPrev c
  let scT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cSc c
  let XT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cX c
  have hrowA_all : ∀ i (hi : i < rows.length) (r : ℕ),
      ((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i:=fun i hi r=>by
    by_cases hr : r < nR0
    · exact hrowA_eq r hr i hi
    · rw [← hrowD i hi];exact hrowA_ge r (by omega) i hi
  have hrowB_all : ∀ r : ℕ,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r:=fun r=>by
    by_cases hr : r < nR0
    · exact hrowB_eq r hr
    · exact hrowB_ge r (by omega)
  have hInfeas_sound : ∀ (c : Fin 6) (H uc : ℕ) (lam : List (ℕ × ℕ)),
      (∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v)≤ extRowB nR0 L3c n4 H uc baseB r) →
      checkInfeasFast rows nR0 L3c n4 H uc c.1 rowAN rowBN lam=true→ False:=by
    intro c H uc lam hext hci
    unfold checkInfeasFast at hci
    cases lam with
    | nil=>simp at hci
    | cons hd tl =>
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci
      obtain ⟨hrhs,hcols⟩:=hci
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext (hd :: tl) ?_ ?_
      · intro v hv
        have hi : ty v < rows.length:=hty_lt v hv
        have hmem : rows.get ⟨ty v,hi⟩∈rows:=List.get_mem rows ⟨ty v,hi⟩
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) hmem
        have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
          (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) (hd :: tl)
        omega
  intro c b hb1 hblt hev_skip
  have hcb_ok:=hChkCap c.1 c.2 b (by rw [hwsN c];exact hblt)
  have hcond : Nat.blt 0 b=true∧(!(Nat.beq ((13 - wsN c.1) % 2) 0&&Nat.beq b (13 - wsN c.1 - 1)))=true:=by
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff,Nat.blt_eq,hwsN c]
    refine ⟨by omega,?_⟩
    by_cases h1 : (13 - ws c) % 2=0
    · right;cases hb_eq : Nat.beq b (13 - ws c - 1);rfl
      exact absurd ⟨h1,Nat.beq_eq.mp hb_eq⟩ hev_skip
    · left;cases h1b : Nat.beq ((13 - ws c) % 2) 0;rfl
      exact absurd (Nat.beq_eq.mp h1b) h1
  rw [if_pos hcond] at hcb_ok
  let Ac : B13:=Vact.filter fun v=>allowB (ty v) c.1=true∧
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card - prevT (ty v) c.1≤ b
  have hAc_sub : Ac⊆Vact:=filter_subset _ _
  have hinAc : ∀ v∈Ac,(allowB (ty v) c.1&&Nat.ble (scT (ty v) c.1) b)=true:=by
    intro v hv
    obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
    have hi:=hty_lt v hvV
    have hsc:=hsc_le_avf (ty v) hi c.1 c.2 hal
    have hav:=havf v hvV c hal
    simp only [Bool.and_eq_true,Nat.ble_eq,allowB,scT,prevT] at hsc hav hle ⊢
    exact ⟨hal,by omega⟩
  cases hcap_eq : capOf c.1 b with
  | univ s_lam lam =>
    rw [hcap_eq] at hcb_ok
    unfold checkUnivCapFast at hcb_ok
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hcb_ok
    obtain ⟨hs_pos,hrhs,hcols⟩:=hcb_ok
    refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1) (fun _=>0) d3v d4v
      D b 0 0 0 (by simp) baseA baseB hbase s_lam 0 hs_pos lam ?_ ?_ ?_
    · intro v hvA
      have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hin:=hinAc v hvA
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
        rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
      have hXeq : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
      rw [if_pos hAeq,hXeq] at hcol
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((s_lam*XT (ty v) c.1 : ℕ) : ℤ)+((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by exact_mod_cast hcol
      simp only [zero_mul,Nat.sub_zero,Nat.cast_zero,add_zero]
      push_cast at hcolZ ⊢;linarith
    · intro v hvV _
      have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by
        have : (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 ≤
            (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1:=by omega
        exact_mod_cast this
      simp only [Nat.cast_zero,zero_mul,add_zero];linarith
    · have hdotB:=dNLeq rowBN baseB hrowB_all lam
      have hrhsZ : ((dNL rowBN lam 0 0).1 : ℤ)≤ ((dNL rowBN lam 0 0).2 : ℤ)+((s_lam*D*b : ℕ) : ℤ):=by
        exact_mod_cast hrhs
      push_cast at hrhsZ ⊢;linarith
  | byHuc get =>
    rw [hcap_eq] at hcb_ok
    let H : ℕ:=13 - Vact.card
    let uc : ℕ:=(Vact.filter fun v=>v∉cS c3 (cAct c)).card
    have hVact_le13 : Vact.card≤ 13:=(card_le_card (subset_univ Vact)).trans (by simp)
    have hH_lt14 : H < 14:=by omega
    have huc_le_Vact : uc≤ 13 - H:=by
      have : uc≤ Vact.card:=card_le_card (filter_subset _ _)
      omega
    have huc_le_ws : uc≤ 13 - ws c:=by
      have hsub : Vact.filter (fun v=>v∉cS c3 (cAct c))⊆Finset.univ \ cS c3 (cAct c) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hcard:=card_le_card hsub
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c] at hcard
      exact hcard
    have hAc_sub_uc : Ac⊆Vact.filter (fun v=>v∉cS c3 (cAct c)):=fun v hv=>by
      obtain ⟨hvV,hal,_⟩:=mem_filter.mp hv
      exact mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
    by_cases huc_le_b : uc≤ b
    · calc ∑ v∈Ac,XT (ty v) c.1
          ≤ ∑ _v∈Ac,D:=sum_le_sum fun v hv=>hXT_le (ty v) (hty_lt v (hAc_sub hv)) c.1 c.2
        _=D*Ac.card:=by rw [sum_const,smul_eq_mul,mul_comm]
        _≤ D*uc:=Nat.mul_le_mul_left D (card_le_card hAc_sub_uc)
        _≤ D*b:=Nat.mul_le_mul_left D huc_le_b
    have hb_lt_uc : b < uc:=by omega
    have hext_rows : ∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v) ≤
        extRowB nR0 L3c n4 H uc baseB r:=by
      intro r;unfold extRowA extRowB
      by_cases hr0 : r < nR0
      · simp only [hr0,↓reduceIte];exact hbase r
      simp only [hr0,↓reduceIte]
      by_cases h0 : r=nR0
      · simp only [h0,↓reduceIte,sum_const,nsmul_eq_mul,mul_one];omega
      simp only [h0,↓reduceIte]
      by_cases h1 : r=nR0+1
      · simp only [h1,↓reduceIte,sum_const,nsmul_eq_mul,mul_neg_one];omega
      simp only [h1,↓reduceIte]
      by_cases h2 : r=nR0+2
      · simp only [h2,↓reduceIte]
        have hrb:=hrow_L3_bound L hsize hlin hcov hb4 Vact
        have hVeq : ∑ v∈Vact,(-2*(d3v (ty v) : ℤ)) =
            -2*((∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card : ℕ) : ℤ):=by
          rw [← mul_sum,Nat.cast_sum]
          congr 1;exact sum_congr rfl fun v hv=>by rw [hd3 v hv]
        rw [hVeq]
        dsimp only at hrb;rw [hL3c,hn4] at hrb
        change 4*L3c+2*n4≤ 2*(∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card)+H*(H - 1) at hrb
        omega
      simp only [h2,↓reduceIte]
      have hnotc_card : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)=(uc : ℤ):=by
        have hfilt : Vact.filter (fun v=>¬ inCB (ty v) c.1=true)=Vact.filter (fun v=>v∉cS c3 (cAct c)):=by
          ext v;simp only [mem_filter]
          exact ⟨fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mpr hm)⟩,
                 fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mp hm)⟩⟩
        rw [sum_ite,sum_const_zero,zero_add,hfilt,sum_const,nsmul_eq_mul,mul_one]
      by_cases h3 : r=nR0+3
      · simp only [h3,↓reduceIte,hnotc_card];exact le_rfl
      simp only [h3,↓reduceIte]
      by_cases h4 : r=nR0+4
      · simp only [h4,↓reduceIte]
        have hneg : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else -1) =
            -(∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)):=by
          rw [← sum_neg_distrib];exact sum_congr rfl fun v _=>by split_ifs <;> simp
        rw [hneg,hnotc_card]
      · simp [h4]
    cases hh_eq : hInfeas H with
    | cons hd tl =>
      have hh_ok:=hChkH H hH_lt14
      rw [hh_eq] at hh_ok
      simp only [Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hh_ok
      obtain ⟨hlt3,hci0⟩:=hh_ok
      exfalso
      unfold checkInfeasFast at hci0
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci0
      obtain ⟨hrhs,hcols⟩:=hci0
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext_rows (hd :: tl) ?_ ?_
      · intro v hv
        have hi:=hty_lt v hv
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
        have hdot:=dNLeq (fun r=>eRAN nR0 rowAN 0 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB 0 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        have hcg : sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v)) =
            sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v)) :=
          sparseDot_congr fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowA
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H 0 rowBN)
          (extRowB nR0 L3c n4 H 0 baseB) (extRowBNat_spec nR0 L3c n4 H 0 baseB rowBN hrowB_eq) (hd :: tl)
        have hcg : sDot (hd :: tl) (extRowB nR0 L3c n4 H 0 baseB) =
            sDot (hd :: tl) (extRowB nR0 L3c n4 H uc baseB) :=
          sparseDot_congr fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowB
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
    | nil =>
      have huc_lt : uc < min (13 - H) (13 - wsN c.1)+1:=by rw [hwsN c];omega
      cases hchu_eq : cHucInfeas c.1 H uc with
      | cons hd tl =>
        have hchu_ok:=hChkCHuc c.1 c.2 H hH_lt14
        rw [hh_eq] at hchu_ok
        simp only [List.all_eq_true,List.mem_range] at hchu_ok
        have hchu_uc:=hchu_ok uc huc_lt
        rw [hchu_eq] at hchu_uc
        exact absurd (hInfeas_sound c H uc (hd :: tl) hext_rows hchu_uc) id
      | nil =>
        simp only [List.all_eq_true,List.mem_range] at hcb_ok
        have hslice:=hcb_ok H hH_lt14
        rw [hh_eq] at hslice
        simp only [List.all_eq_true,List.mem_range] at hslice
        have hslice_uc:=hslice uc huc_lt
        rw [if_pos (by simp [Nat.blt_eq,hb_lt_uc]),hchu_eq] at hslice_uc
        rcases hget : get H uc with ⟨s_lam,mu,lam⟩
        rw [hget] at hslice_uc
        by_cases hs0 : s_lam=0
        · rw [if_pos (by simp [Nat.beq_eq,hs0])] at hslice_uc
          exact absurd (hInfeas_sound c H uc lam hext_rows hslice_uc) id
        · rw [if_neg (by simp [Nat.beq_eq,hs0])] at hslice_uc
          unfold checkCapFast at hslice_uc
          simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hslice_uc
          obtain ⟨hs_pos,hrhs,hcols⟩:=hslice_uc
          have hPAA : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1)+(6*L3c+6*n4) ≤
              ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1):=by
            have hbc:=bc_pen_ordered_pairs_bound L hsize hlin hcov hb4 Vact
            dsimp only at hbc;rw [hL3c,hn4] at hbc
            have hsum_d : ∑ v∈Vact,(4*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
                2*((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) =
                ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) :=
              sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
            have hdf_le : ∀ v∈Ac,uc - 1 - b - prevT (ty v) c.1 ≤
                (Vact.filter fun w=>nL2R L v w).card:=by
              intro v hv
              obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
              let U:=Vact.filter fun w=>w∉cS c3 (cAct c)
              have hvU : v∈U:=mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
              have hUe : (U.erase v).card=uc - 1:=card_erase_of_mem hvU
              have hpart : ((U.erase v).filter fun w=>nL2R L v w).card +
                  ((U.erase v).filter fun w=>¬ nL2R L v w).card=uc - 1:=by
                rw [Finset.card_filter_add_card_filter_not,hUe]
              have hsub1 : (U.erase v).filter (fun w=>nL2R L v w)⊆Vact.filter (fun w=>nL2R L v w) :=
                fun w hw=>mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp hw).1).2).1,(mem_filter.mp hw).2⟩
              have hsub2 : ((U.erase v).filter fun w=>¬ nL2R L v w).card ≤
                  (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card:=by
                let f : Fin 13→ B13:=fun w=>{v,w}
                have hinj : Set.InjOn f (((U.erase v).filter fun w=>¬ nL2R L v w : Finset (Fin 13)) : Set (Fin 13)):=by
                  intro w1 hw1 w2 hw2 heq
                  have hne1 : w1≠v:=(mem_erase.mp (mem_filter.mp hw1).1).1
                  have hm : w1∈({v,w2} : B13):=by
                    have h1 : w1∈f w1:=mem_insert_of_mem (mem_singleton_self w1)
                    rw [heq] at h1;exact h1
                  rcases mem_insert.mp hm with rfl | hm2
                  · exact absurd rfl hne1
                  · exact mem_singleton.mp hm2
                have himg : ((U.erase v).filter fun w=>¬ nL2R L v w).image f ⊆
                    L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c)):=by
                  intro e he
                  obtain ⟨w,hw,rfl⟩:=mem_image.mp he
                  obtain ⟨hwUe,hnotR⟩:=mem_filter.mp hw
                  obtain ⟨hwne,hwU⟩:=mem_erase.mp hwUe
                  obtain ⟨_,hw_nc⟩:=mem_filter.mp hwU
                  have hv_nc:=hallow_disj v hvV c hal
                  unfold nL2R at hnotR;push Not at hnotR
                  obtain ⟨e',he'L,he'2,hve',hwe'⟩:=hnotR hwne.symm
                  have heq_e : {v,w}=e':=eq_of_subset_of_card_le
                    (fun x hx=>by rcases mem_insert.mp hx with rfl | hx';exact hve';rw [mem_singleton.mp hx'];exact hwe')
                    (by rw [he'2,card_pair hwne.symm])
                  refine mem_filter.mpr ⟨show ({v,w} : B13)∈L from heq_e.symm ▸ he'L,card_pair hwne.symm,mem_insert_self v {w},
                    disjoint_left.mpr fun x hx hxc=>?_⟩
                  rcases mem_insert.mp hx with rfl | hx'
                  · exact hv_nc hxc
                  · rw [mem_singleton.mp hx'] at hxc;exact hw_nc hxc
                calc ((U.erase v).filter fun w=>¬ nL2R L v w).card
                    = (((U.erase v).filter fun w=>¬ nL2R L v w).image f).card:=(card_image_of_injOn hinj).symm
                  _≤ _:=card_le_card himg
              have h1:=card_le_card hsub1
              omega
            have hsum_le : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1) ≤
                ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card :=
              (sum_le_sum hdf_le).trans (sum_le_sum_of_subset hAc_sub)
            rw [hsum_d] at hbc
            change _+(6*L3c+6*n4)≤ _+H*(H - 1) at hbc
            omega
          refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1)
            (fun i=>uc - 1 - b - prevT i c.1) d3v d4v D b L3c n4 H hPAA
            (extRowA nR0 baseA d3v inCB c.1) (extRowB nR0 L3c n4 H uc baseB) hext_rows
            s_lam mu hs_pos lam ?_ ?_ ?_
          · intro v hvA
            have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hin:=hinAc v hvA
            have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
            have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
              rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            have hXe : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            have hpe : (rows.get ⟨ty v,hi⟩).cPrev c.1=prevT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            rw [if_pos hAeq,hd3e,hd4e,hXe,hpe] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : (s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1)) +
                mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by
              by_cases hmu0 : mu=0
              · subst hmu0;simp at hcol ⊢;omega
              · have hmup : 0 < mu:=by omega
                rw [if_pos hmup] at hcol;exact hcol
            have hcolZ : (((s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1) : ℕ) : ℤ) +
                ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ)) ≤
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · intro v hvV _
            have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            rw [hd3e,hd4e] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by omega
            have hcolZ : ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ) ≤
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
              (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) lam
            have hrhsZ : ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).1 : ℤ) +
                ((mu*(H*(H - 1)) : ℕ) : ℤ) ≤
                ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).2 : ℤ) +
                ((s_lam*D*b : ℕ) : ℤ)+((mu*(6*L3c+6*n4) : ℕ) : ℤ):=by
              exact_mod_cast hrhs
            push_cast at hrhsZ ⊢;linarith
private def k7In7Row (t : K7TRow) (c : ℕ) : Bool :=
  if Nat.blt c 6 then t.inC c else Nat.beq t.sl 1
private def k7WL4RowAN (szs7 ws7 : ℕ→ ℕ) (hasStar useExt : Bool) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  if Nat.blt r 8 then
    match r with
    | 0=>(1,0)
    | 1=>(t.d3,0)
    | 2=>(t.d4,0)
    | 3=>(5,t.d3)
    | 4=>if Nat.ble 1 t.b4 then (1,0) else (0,0)
    | 5=>(t.sl,0)
    | 6=>if Nat.beq t.b4 2 then (1,0) else (0,0)
    | _=>if Nat.beq t.sl 1 then (5,t.d3) else (0,0)
  else if Nat.blt r 36 then
    let c1:=(r - 8) / 4
    let sub:=(r - 8) % 4
    let b1:=k7In7Row t c1
    match sub with
    | 0=>if b1 then (1,0) else (0,0)
    | 1=>if b1 then (0,0) else (1,0)
    | 2=>if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 3&&b1 then
        if Nat.beq t.d3 1 then (2,0) else if Nat.beq t.d3 2 then (1,0) else (0,0)
      else (0,0)
    | _=>if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 4&&b1 then (5,t.d3) else (0,0)
  else if Nat.blt r 120 then
    let p:=(r - 36) / 4
    let sub:=(r - 36) % 4
    let (c1,c2):=k7Pair p
    let b1:=k7In7Row t c1
    let b2:=k7In7Row t c2
    let h:=k7PH szs7 ws7 c1 c2
    match sub with
    | 0=>if b1&&b2 then (1,0) else (0,0)
    | 1=>if (!b1)&&(!b2) then (1,0) else (0,0)
    | 2=>if Nat.blt 0 h&&b1&&(!b2) then (1,0) else (0,0)
    | _=>if Nat.blt 0 h&&b2&&(!b1) then (1,0) else (0,0)
  else if Nat.blt r 123 then
    if Nat.beq r 120 then (0,0)
    else if Nat.beq r 121 then if hasStar&&t.isS then (1,0) else (0,0)
    else if hasStar&&t.isS then (0,1) else (0,0)
  else if !useExt then (0,0)
  else if Nat.beq r 123 then (2*t.d3+t.d4,6+t.sl)
  else if Nat.beq r 124 then if Nat.ble (2*t.d3+t.d4) 5 then (2*t.d3+t.d4,6) else (0,0)
  else if Nat.beq r 125 then if Nat.ble (2*t.d3+t.d4) 4 then (2*t.d3+t.d4,5) else (0,0)
  else (0,0)
private def k7WL4RowBN (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ) (hasStar useExt : Bool) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r 8 then
    match r with
    | 0=>(13,0)
    | 1=>(3*L3c+2,0)
    | 2=>(8,0)
    | 3=>(63,3*L3c)
    | 4=>(4,0)
    | 5=>(4,0)
    | 6=>(1,0)
    | _=>(10,k7CntW6 szs7 ws7 6)
  else if Nat.blt r 36 then
    let c1:=(r - 8) / 4
    let sub:=(r - 8) % 4
    match sub with
    | 0=>(ws7 c1,0)
    | 1=>(13,ws7 c1)
    | 2=>(if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 3 then 2 else 0,0)
    | _ =>
      if useExt&&Nat.blt c1 6&&Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 4 then
        (10,k7CntW6 szs7 ws7 c1)
      else (if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 4 then 10 else 0,0)
  else if Nat.blt r 120 then
    let p:=(r - 36) / 4
    let sub:=(r - 36) % 4
    let (c1,c2):=k7Pair p
    let h:=k7PH szs7 ws7 c1 c2
    match sub with
    | 0=>(szs7 c1*szs7 c2,0)
    | 1=>(13+szs7 c1*szs7 c2,ws7 c1+ws7 c2)
    | 2=>if Nat.blt 0 h then (ws7 c1,h) else (0,0)
    | _=>if Nat.blt 0 h then (ws7 c2,h) else (0,0)
  else if Nat.blt r 123 then
    if Nat.beq r 120 then (0,0)
    else if Nat.beq r 121 then (if hasStar then 1 else 0,0)
    else (0,if hasStar then 1 else 0)
  else if !useExt then (0,0)
  else if Nat.beq r 123 then (6*L3c,70)
  else if Nat.beq r 124 then (6*L3c,66)
  else if Nat.beq r 125 then (6*L3c,53)
  else (0,0)
private lemma k7In7Row_eq' (rowD : ℕ→ K7TRow) (i c : ℕ) :
    k7In7Row (rowD i) c=k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i c:=by
  unfold k7In7Row k7In7;by_cases h : c < 6 <;> simp [Nat.blt_eq,h]
set_option maxHeartbeats 600000 in
private lemma k7WL4RowAN_spec (szs7 ws7 : ℕ→ ℕ) (hasStar useExt : Bool) (rowD : ℕ→ K7TRow) (r i : ℕ) :
    ((k7WL4RowAN szs7 ws7 hasStar useExt r (rowD i)).1 : ℤ) -
      ((k7WL4RowAN szs7 ws7 hasStar useExt r (rowD i)).2 : ℤ) =
      if useExt then
        k7WL4ExtBaseA szs7 ws7 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
          (fun j=>(rowD j).sl) (fun j=>(rowD j).b4) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS) r i
      else
        k7WL4BaseA szs7 ws7 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
          (fun j=>(rowD j).sl) (fun j=>(rowD j).b4) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS) r i:=by
  unfold k7WL4RowAN k7WL4ExtBaseA k7WL4BaseA
  by_cases h8 : r < 8
  · have h123 : r < 123:=by omega
    simp only [Nat.blt_eq,h8,h123,↓reduceIte,ite_self,k7WL4BaseA0]
    match r with
    | 0=>simp
    | 1=>simp
    | 2=>simp
    | 3=>simp
    | 4=>by_cases hb : 1≤ (rowD i).b4 <;> simp [Nat.ble_eq,hb]
    | 5=>simp
    | 6=>by_cases hb : (rowD i).b4=2 <;> simp [Nat.beq_eq,hb]
    | n+7=>by_cases hs : (rowD i).sl=1 <;> simp [Nat.beq_eq,hs]
  · simp only [Nat.blt_eq,h8,↓reduceIte]
    by_cases h36 : r < 36
    · have h123 : r < 123:=by omega
      simp only [h36,h123,↓reduceIte,ite_self,k7WL4BaseA1,k7In7Row_eq']
      match (r - 8) % 4 with
      | 0=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;> simp
      | 1=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;> simp
      | 2 =>
        by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=3 <;>
          cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;>
          by_cases hd1 : (rowD i).d3=1 <;> by_cases hd2 : (rowD i).d3=2 <;>
          simp [Nat.beq_eq,h1,h2,hd1,hd2]
      | n+3 =>
        by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=4 <;>
          cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;>
          simp [Nat.beq_eq,h1,h2]
    · simp only [h36,↓reduceIte]
      by_cases h120 : r < 120
      · have h123 : r < 123:=by omega
        simp only [h120,h123,↓reduceIte,ite_self,k7WL4BaseA2,k7In7Row_eq']
        match (r - 36) % 4 with
        | 0=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;> simp
        | 1=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;> simp
        | 2=>by_cases hh : 0 < k7PH szs7 ws7 (k7Pair ((r - 36) / 4)).1 (k7Pair ((r - 36) / 4)).2 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;>
            simp [hh]
        | n+3=>by_cases hh : 0 < k7PH szs7 ws7 (k7Pair ((r - 36) / 4)).1 (k7Pair ((r - 36) / 4)).2 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;>
            simp [hh]
      · simp only [h120,↓reduceIte]
        by_cases h123 : r < 123
        · simp only [h123,↓reduceIte,ite_self,k7BaseA3]
          have hr : r=120∨r=121∨r=122:=by omega
          rcases hr with rfl | rfl | rfl
          · simp
          · cases hasStar <;> by_cases hs : (rowD i).isS=true <;> simp [hs]
          · cases hasStar <;> by_cases hs : (rowD i).isS=true <;> simp [hs]
        · simp only [h123,↓reduceIte]
          cases useExt
          · simp only [Bool.not_false,↓reduceIte,Bool.false_eq_true,k7BaseA3]
            obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 123≤ r by omega)
            have h120' : 123+k≠120:=by omega
            have h121' : 123+k≠121:=by omega
            have h122' : 123+k≠122:=by omega
            simp [h120',h121',h122']
          · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
            by_cases h123e : r=123
            · subst h123e;simp [Nat.beq_eq];ring
            · simp only [Nat.beq_eq,h123e,↓reduceIte]
              by_cases h124e : r=124
              · subst h124e;by_cases h5 : 2*(rowD i).d3+(rowD i).d4≤ 5 <;> simp [Nat.ble_eq,h5]
              · simp only [h124e,↓reduceIte]
                by_cases h125e : r=125
                · subst h125e;by_cases h4 : 2*(rowD i).d3+(rowD i).d4≤ 4 <;> simp [Nat.ble_eq,h4]
                · simp [h125e]
set_option maxHeartbeats 600000 in
private lemma k7WL4RowBN_spec (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ) (hasStar useExt : Bool) (r : ℕ) :
    ((k7WL4RowBN L3c szs7 ws7 hasStar useExt r).1 : ℤ) -
      ((k7WL4RowBN L3c szs7 ws7 hasStar useExt r).2 : ℤ) =
      if useExt then
        k7WL4ExtBaseB L3c szs7 ws7 hasStar r
      else
        k7WL4BaseB L3c szs7 ws7 hasStar r:=by
  unfold k7WL4RowBN k7WL4ExtBaseB k7WL4BaseB
  by_cases h8 : r < 8
  · simp only [Nat.blt_eq,h8,↓reduceIte,ite_self,k7WL4BaseB0]
    match r with
    | 0=>simp
    | 1=>push_cast;ring
    | 2=>simp
    | 3=>push_cast;ring
    | 4=>simp
    | 5=>simp
    | 6=>simp
    | n+7=>simp
  · simp only [Nat.blt_eq,h8,↓reduceIte]
    by_cases h36 : r < 36
    · simp only [h36,↓reduceIte]
      have hsub:=Nat.mod_lt (r - 8) (show 0 < 4 by decide)
      have hm0123 : (r - 8) % 4=0∨(r - 8) % 4=1∨(r - 8) % 4=2∨(r - 8) % 4=3:=by omega
      cases useExt
      · simp only [Bool.false_eq_true,Bool.false_and,↓reduceIte,k7WL4BaseB1]
        rcases hm0123 with hm | hm | hm | hm <;> rw [hm]
        · simp
        · simp
        · by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=3 <;>
            simp [Nat.beq_eq,h1,h2]
        · by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=4 <;>
            simp [Nat.beq_eq,h1,h2]
      · simp only [Bool.true_and,↓reduceIte,k7WL4BaseB1]
        rcases hm0123 with hm | hm | hm | hm <;> rw [hm]
        · simp only [show ¬ (0=3) by decide,false_and,↓reduceIte];simp
        · simp only [show ¬ (1=3) by decide,false_and,↓reduceIte];simp
        · simp only [show ¬ (2=3) by decide,false_and,↓reduceIte]
          by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=3 <;>
            simp [Nat.beq_eq,h1,h2]
        · by_cases hc : (r - 8) / 4 < 6 <;> by_cases h1 : szs7 ((r - 8) / 4)=1 <;>
            by_cases h2 : ws7 ((r - 8) / 4)=4 <;> simp [Nat.beq_eq,hc,h1,h2]
    · simp only [h36,↓reduceIte]
      by_cases h120 : r < 120
      · have h123 : r < 123:=by omega
        simp only [h120,h123,↓reduceIte,ite_self,k7WL4BaseB2]
        have hm0123 : (r - 36) % 4=0∨(r - 36) % 4=1∨(r - 36) % 4=2∨(r - 36) % 4=3:=by omega
        rcases hm0123 with hm | hm | hm | hm <;> rw [hm]
        · simp
        · push_cast;ring
        · by_cases hh : 0 < k7PH szs7 ws7 (k7Pair ((r - 36) / 4)).1 (k7Pair ((r - 36) / 4)).2 <;> simp [hh]
        · by_cases hh : 0 < k7PH szs7 ws7 (k7Pair ((r - 36) / 4)).1 (k7Pair ((r - 36) / 4)).2 <;> simp [hh]
      · simp only [h120,↓reduceIte]
        by_cases h123 : r < 123
        · simp only [h123,↓reduceIte,ite_self,k7BaseB3]
          have hr : r=120∨r=121∨r=122:=by omega
          rcases hr with rfl | rfl | rfl
          · simp
          · cases hasStar <;> simp
          · cases hasStar <;> simp
        · simp only [h123,↓reduceIte]
          cases useExt
          · simp only [Bool.not_false,↓reduceIte,Bool.false_eq_true,k7BaseB3]
            obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 123≤ r by omega)
            have h120' : 123+k≠120:=by omega
            have h121' : 123+k≠121:=by omega
            have h122' : 123+k≠122:=by omega
            simp [h120',h121',h122']
          · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
            by_cases h123e : r=123
            · subst h123e;simp
            · simp only [Nat.beq_eq,h123e,↓reduceIte]
              by_cases h124e : r=124
              · subst h124e;simp
              · simp only [h124e,↓reduceIte]
                by_cases h125e : r=125
                · subst h125e;simp
                · simp [h125e]
private lemma k7_wl4_rows_0_7 (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (L3c : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hL3c : L3.card=L3c)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz6 : szs7 6=1) (hw6 : ws7 6=4)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (Vact : B13) (ty : Fin 13→ ℕ) (d3v d4v slv b4v : ℕ→ ℕ)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=d3v (ty v))
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=d4v (ty v))
    (hsl : ∀ v∈Vact,slv (ty v)=if v∈cS c3 (c7 6) then 1 else 0)
    (hb4v : ∀ v∈Vact,b4v (ty v)=if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0)
    (r : ℕ) :
    ∑ v∈Vact,k7WL4BaseA0 d3v d4v slv b4v r (ty v)≤ k7WL4BaseB0 L3c szs7 ws7 r:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hsum_d3_univ : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=3*L3c+2:=by
    have h1 : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by simp
    rw [h1]
    have hpt : ∀ b∈L3,b.card=3+(if b=b₁ then 1 else 0)+(if b=b₂ then 1 else 0):=fun b hb=>by
      by_cases e1 : b=b₁;subst e1;rw [if_pos rfl,if_neg hne12,hb₁4]
      by_cases e2 : b=b₂;subst e2;rw [if_neg e1,if_pos rfl,hb₂4]
      have hBL : b∈L∧3≤ b.card:=by rw [hL3_def,mem_filter] at hb;exact hb
      have:=hrest3 b hBL.1 e1 e2;rw [if_neg e1,if_neg e2];omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,
        sum_ite_eq' L3 b₁,if_pos hb₁3,sum_ite_eq' L3 b₂,if_pos hb₂3,hL3c]
  have hsum_d4_univ : ∑ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=8:=by
    rw [hL4_eq]
    calc ∑ v : Fin 13,(({b₁,b₂} : Finset B13).filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈({b₁,b₂} : Finset B13),(if v∈b then 1 else 0) :=
          sum_congr rfl fun v _=>by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      _=∑ b∈({b₁,b₂} : Finset B13),∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
      _=b₁.card+b₂.card:=by simp [sum_pair hne12]
      _=8:=by omega
  unfold k7WL4BaseA0 k7WL4BaseB0
  match r with
  | 0 =>
    simp only []
    have hle : Vact.card≤ 13:=(card_le_univ _).trans (by rw [Fintype.card_fin])
    simp only [sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hle
  | 1 =>
    simp only []
    have hle : ∑ v∈Vact,d3v (ty v)≤ 3*L3c+2:=by
      rw [sum_congr rfl fun v hv=>(hd3 v hv).symm]
      exact (sum_le_sum_of_subset (subset_univ Vact)).trans (le_of_eq hsum_d3_univ)
    rw [← Nat.cast_sum];exact_mod_cast hle
  | 2 =>
    simp only []
    have hle : ∑ v∈Vact,d4v (ty v)≤ 8:=by
      rw [sum_congr rfl fun v hv=>(hd4 v hv).symm]
      exact (sum_le_sum_of_subset (subset_univ Vact)).trans (le_of_eq hsum_d4_univ)
    rw [← Nat.cast_sum];exact_mod_cast hle
  | 3 =>
    simp only []
    have hle : ∑ v∈Vact,(5 - d3v (ty v))≤ 63 - 3*L3c:=by
      have h1 : ∑ v∈Vact,(5 - d3v (ty v))≤ ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card):=by
        rw [sum_congr rfl fun v hv=>by rw [← hd3 v hv]]
        exact sum_le_sum_of_subset (subset_univ Vact)
      have htot : ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card) +
          ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=65:=by
        rw [← sum_add_distrib]
        calc ∑ v : Fin 13,((5 - (L3.filter fun b=>v∈b).card)+(L3.filter fun b=>v∈b).card)
            = ∑ _v : Fin 13,5:=sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
          _=65:=by simp
      omega
    have hEq : ∑ v∈Vact,((5 : ℤ) - (d3v (ty v) : ℤ))=((∑ v∈Vact,(5 - d3v (ty v)) : ℕ) : ℤ):=by
      rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
      have:=hd3_le5 v;rw [hd3 v hv] at this;omega
    have hL3_le : 3*L3c≤ 63:=by
      have:=sum_le_sum (s:=(Finset.univ : Finset (Fin 13))) (fun v _=>hd3_le5 v)
      rw [hsum_d3_univ,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at this;omega
    rw [hEq];omega
  | 4 =>
    simp only []
    have hle : (Vact.filter fun v=>1≤ b4v (ty v)).card≤ 4:=by
      have hsub : Vact.filter (fun v=>1≤ b4v (ty v))⊆b₁:=fun v hv=>by
        obtain ⟨hvV,hb1⟩:=mem_filter.mp hv
        rw [hb4v v hvV] at hb1;split_ifs at hb1 with h12 h1
        · exact h12.1
        · exact h1
        · omega
      exact (card_le_card hsub).trans (le_of_eq hb₁4)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hle
  | 5 =>
    simp only []
    have hle : ∑ v∈Vact,slv (ty v)≤ 4:=by
      rw [sum_congr rfl fun v hv=>hsl v hv,← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (card_le_card fun v hv=>(mem_filter.mp hv).2).trans (le_of_eq ((hws7 6).trans hw6))
    rw [← Nat.cast_sum];exact_mod_cast hle
  | 6 =>
    simp only []
    have hle : (Vact.filter fun v=>b4v (ty v)=2).card≤ 1:=by
      have hsub : Vact.filter (fun v=>b4v (ty v)=2)⊆b₁∩b₂:=fun v hv=>by
        obtain ⟨hvV,hb2⟩:=mem_filter.mp hv
        rw [hb4v v hvV] at hb2;split_ifs at hb2 with h12 h1
        · exact mem_inter.mpr h12
        · omega
      exact (card_le_card hsub).trans (hlin b₁ hb₁L b₂ hb₂L hne12)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hle
  | n+7 =>
    simp only []
    have hbound:=wsq_sing4_sum_five_sub_d3 hL3_ge3 hd3_le5 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 6 hsz6 hw6
    change ∑ v∈cS c3 (c7 6),(5 - (L3.filter fun b=>v∈b).card)≤ 10 - k7CntW6 szs7 ws7 6 at hbound
    have hEq : ∑ v∈Vact,(if slv (ty v)=1 then (5 : ℤ) - (d3v (ty v) : ℤ) else 0) =
        ((∑ v∈Vact∩cS c3 (c7 6),(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
      rw [Nat.cast_sum,← sum_filter]
      refine sum_congr ?_ fun v hv=>?_
      · ext v;simp only [mem_filter,mem_inter];constructor
        · rintro ⟨hvV,hs⟩;rw [hsl v hvV] at hs;split_ifs at hs with hm;exact ⟨hvV,hm⟩
        · rintro ⟨hvV,hm⟩;exact ⟨hvV,by rw [hsl v hvV,if_pos hm]⟩
      · have hvV:=(mem_inter.mp hv).1;have h5:=hd3_le5 v;rw [← hd3 v hvV];omega
    have hsub_le : ∑ v∈Vact∩cS c3 (c7 6),(5 - (L3.filter fun b=>v∈b).card) ≤
        ∑ v∈cS c3 (c7 6),(5 - (L3.filter fun b=>v∈b).card) :=
      sum_le_sum_of_subset inter_subset_right
    have hcnt_le : k7CntW6 szs7 ws7 6≤ 10:=by
      have : k7CntW6 szs7 ws7 6≤ (List.range 7).length:=List.countP_le_length
      simp at this;omega
    rw [hEq];omega
private lemma k7_wl4_rows_8_35 (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (Vact : B13) (ty : Fin 13→ ℕ) (d3v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=d3v (ty v))
    (hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c))
    (useExt : Bool) (c1 : Fin 7) (sub : ℕ) (hsub : sub < 4) :
    ∑ v∈Vact,k7WL4BaseA1 szs7 ws7 d3v slv inCB c1.1 sub (ty v) ≤
      if useExt=true∧sub=3∧c1.1 < 6∧szs7 c1.1=1∧ws7 c1.1=4 then
        (10 : ℤ) - (k7CntW6 szs7 ws7 c1.1 : ℤ)
      else k7WL4BaseB1 szs7 ws7 c1.1 sub:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  unfold k7WL4BaseA1 k7WL4BaseB1
  have hm0123 : sub=0∨sub=1∨sub=2∨sub=3:=by omega
  rcases hm0123 with rfl | rfl | rfl | rfl
  · simp only [show ¬ (0=3) by decide,false_and,and_false,↓reduceIte]
    have hle : (Vact.filter fun v=>k7In7 inCB slv (ty v) c1.1=true).card≤ ws7 c1.1:=by
      rw [← hws7 c1];exact card_le_card fun v hv=>(hin7 v (mem_filter.mp hv).1 c1).mp (mem_filter.mp hv).2
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hle
  · simp only [show ¬ (1=3) by decide,false_and,and_false,↓reduceIte]
    have hle : (Vact.filter fun v=>k7In7 inCB slv (ty v) c1.1=false).card≤ 13 - ws7 c1.1:=by
      have hsub' : Vact.filter (fun v=>k7In7 inCB slv (ty v) c1.1=false)⊆Finset.univ \ cS c3 (c7 c1):=fun v hv =>
        mem_sdiff.mpr ⟨mem_univ _,fun hm'=>by
          have:=(hin7 v (mem_filter.mp hv).1 c1).mpr hm';rw [(mem_filter.mp hv).2] at this;exact absurd this (by decide)⟩
      calc _≤ (Finset.univ \ cS c3 (c7 c1)).card:=card_le_card hsub'
        _=13 - ws7 c1.1:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws7 c1]
    have hw_le : ws7 c1.1≤ 13:=by rw [← hws7 c1];exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    have h1 : ∑ v∈Vact,(if k7In7 inCB slv (ty v) c1.1=true then (0 : ℤ) else 1) =
        ((Vact.filter fun v=>k7In7 inCB slv (ty v) c1.1=false).card : ℤ):=by
      trans ∑ v∈Vact.filter (fun v=>k7In7 inCB slv (ty v) c1.1=false),(1 : ℤ)
      · rw [sum_filter];refine sum_congr rfl fun v _=>by cases k7In7 inCB slv (ty v) c1.1 <;> simp
      · simp
    rw [h1];omega
  · simp only [show ¬ (2=3) by decide,false_and,and_false,↓reduceIte]
    by_cases h13 : szs7 c1.1=1∧ws7 c1.1=3
    · obtain ⟨hsz1,hw3⟩:=h13
      have hbc : (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3))=true:=by simp [hsz1,hw3]
      rw [if_pos hbc]
      obtain ⟨A,hA⟩:=card_eq_one.mp ((hszs7 c1).trans hsz1)
      have hS_eq : cS c3 (c7 c1)=A.1:=by
        ext v;simp only [mcS];constructor
        · rintro ⟨B,hBc,hvB⟩
          have hB : B∈({A} : Finset ↑L3):=by rw [← hA];exact mem_filter.mpr ⟨mem_univ _,hBc⟩
          rw [mem_singleton.mp hB] at hvB;exact hvB
        · intro hv
          have hAm : A∈Finset.univ.filter (fun B : ↑L3=>c3 B=c7 c1):=by rw [hA];exact mem_singleton_self A
          exact ⟨A,(mem_filter.mp hAm).2,hv⟩
      have hA3 : A.1.card=3:=by rw [← hS_eq,hws7 c1,hw3]
      have hds:=wsq_singleton_d3_sum hL3_ge3 c3 hne_all hwsq (c7 c1) A hA
      have hle : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3)&&k7In7 inCB slv (ty v) c1.1)=true then
          if d3v (ty v)=1 then (2 : ℕ) else if d3v (ty v)=2 then 1 else 0 else 0)≤ 2:=by
        have hsub' : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3)&&k7In7 inCB slv (ty v) c1.1)=true then
            if d3v (ty v)=1 then (2 : ℕ) else if d3v (ty v)=2 then 1 else 0 else 0) =
            ∑ v∈Vact∩A.1,(if (L3.filter fun b=>v∈b).card=1 then 2 else if (L3.filter fun b=>v∈b).card=2 then 1 else 0):=by
          rw [← sum_filter];refine sum_congr ?_ fun v hv=>?_
          · ext v;simp only [mem_filter,mem_inter,hbc,Bool.true_and,← hS_eq]
            exact ⟨fun ⟨hvV,h⟩=>⟨hvV,(hin7 v hvV c1).mp h⟩,fun ⟨hvV,h⟩=>⟨hvV,(hin7 v hvV c1).mpr h⟩⟩
          · rw [hd3 v (mem_inter.mp hv).1]
        rw [hsub']
        have h1:=sum_le_sum_of_subset (f:=fun v=>if (L3.filter fun b=>v∈b).card=1 then 2
          else if (L3.filter fun b=>v∈b).card=2 then 1 else 0) (inter_subset_right : Vact∩A.1⊆A.1)
        have hfin : ∑ v∈A.1,(if (L3.filter fun b=>v∈b).card=1 then 2
            else if (L3.filter fun b=>v∈b).card=2 then 1 else 0)≤ 2:=by
          obtain ⟨x,y,z,hxy,hxz,hyz,hAxyz⟩:=Finset.card_eq_three.mp hA3
          rw [hAxyz] at hds ⊢
          rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton] at hds ⊢
          have hx:=hd3_le5 x;have hy:=hd3_le5 y;have hz:=hd3_le5 z
          split_ifs <;> omega
        exact h1.trans hfin
      have hcast : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3)&&k7In7 inCB slv (ty v) c1.1)=true then
          if d3v (ty v)=1 then (2 : ℤ) else if d3v (ty v)=2 then 1 else 0 else 0) =
          ((∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3)&&k7In7 inCB slv (ty v) c1.1)=true then
            if d3v (ty v)=1 then (2 : ℕ) else if d3v (ty v)=2 then 1 else 0 else 0) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v _=>by split_ifs <;> simp
      rw [hcast];exact_mod_cast hle
    · have hbc : ¬ (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3))=true:=by simp;tauto
      rw [if_neg hbc]
      have hz : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=3)&&k7In7 inCB slv (ty v) c1.1)=true then
          if d3v (ty v)=1 then (2 : ℤ) else if d3v (ty v)=2 then 1 else 0 else 0)=0 :=
        sum_eq_zero fun v _=>by rw [if_neg];intro h;rw [Bool.and_eq_true] at h;exact hbc h.1
      rw [hz]
  · simp only []
    by_cases h14 : szs7 c1.1=1∧ws7 c1.1=4
    · obtain ⟨hsz1,hw4⟩:=h14
      have hbound:=wsq_sing4_sum_five_sub_d3 hL3_ge3 hd3_le5 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 c1 hsz1 hw4
      have hbc : (decide (szs7 c1.1=1)&&decide (ws7 c1.1=4))=true:=by simp [hsz1,hw4]
      have hEq : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=4)&&k7In7 inCB slv (ty v) c1.1)=true then
          (5 : ℤ) - (d3v (ty v) : ℤ) else 0) =
          ((∑ v∈Vact∩cS c3 (c7 c1),(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum,← sum_filter];refine sum_congr ?_ fun v hv=>?_
        · ext v;simp only [mem_filter,mem_inter,hbc,Bool.true_and]
          exact ⟨fun ⟨hvV,h⟩=>⟨hvV,(hin7 v hvV c1).mp h⟩,fun ⟨hvV,h⟩=>⟨hvV,(hin7 v hvV c1).mpr h⟩⟩
        · have hvV:=(mem_inter.mp hv).1;have h5:=hd3_le5 v;rw [← hd3 v hvV];omega
      have hsub_le : ∑ v∈Vact∩cS c3 (c7 c1),(5 - (L3.filter fun b=>v∈b).card) ≤
          ∑ v∈cS c3 (c7 c1),(5 - (L3.filter fun b=>v∈b).card) :=
        sum_le_sum_of_subset inter_subset_right
      have hcnt_le : k7CntW6 szs7 ws7 c1.1≤ 10:=by
        have : k7CntW6 szs7 ws7 c1.1≤ (List.range 7).length:=List.countP_le_length
        simp at this;omega
      rw [hEq];split_ifs <;> omega
    · have hbc : ¬ (decide (szs7 c1.1=1)&&decide (ws7 c1.1=4))=true:=by simp;tauto
      have hnt : ¬ (useExt=true∧True∧c1.1 < 6∧szs7 c1.1=1∧ws7 c1.1=4):=fun h=>h14 ⟨h.2.2.2.1,h.2.2.2.2⟩
      rw [if_neg hnt,if_neg hbc]
      have hz : ∑ v∈Vact,(if (decide (szs7 c1.1=1)&&decide (ws7 c1.1=4)&&k7In7 inCB slv (ty v) c1.1)=true then
          (5 : ℤ) - (d3v (ty v) : ℤ) else 0)=0 :=
        sum_eq_zero fun v _=>by rw [if_neg];intro h;rw [Bool.and_eq_true] at h;exact hbc h.1
      rw [hz]
private lemma k7_wl4_rows_36_119 (L L3 : Finset B13)
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (Vact : B13) (ty : Fin 13→ ℕ) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool)
    (hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c))
    (p sub : ℕ) (hp : p < 21) (hsub : sub < 4) :
    ∑ v∈Vact,k7WL4BaseA2 szs7 ws7 slv inCB p sub (ty v)≤ k7WL4BaseB2 szs7 ws7 p sub:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  have hpair_lt : ∀ q < 21,(k7Pair q).1 < (k7Pair q).2∧(k7Pair q).2 < 7:=by decide
  have ⟨h12,h27⟩:=hpair_lt p hp
  let c1 : Fin 7:=⟨(k7Pair p).1,by omega⟩
  let c2 : Fin 7:=⟨(k7Pair p).2,h27⟩
  have hne_c : c1≠c2:=fun h=>by have:=congrArg Fin.val h;dsimp only [c1,c2] at this;omega
  have hint_le : (cS c3 (c7 c1)∩cS c3 (c7 c2)).card≤ szs7 c1.1*szs7 c2.1:=by
    have hne7 : c7 c1≠c7 c2:=fun h=>hne_c (hc7_inj h)
    subst hL3_def
    have h1:=inter_colorSupp_le_mul_sz L hlin c3 (c7 c1) (c7 c2) hne7
    rw [hszs7 c1,hszs7 c2] at h1;exact h1
  have hhit:=wsq_pair_inter_ge_hit hL3_ge3 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 c1 c2 hne_c
  unfold k7WL4BaseA2 k7WL4BaseB2
  have hm0123 : sub=0∨sub=1∨sub=2∨sub=3:=by omega
  rcases hm0123 with rfl | rfl | rfl | rfl
  · have hle : (Vact.filter fun v=>(k7In7 inCB slv (ty v) c1.1&&k7In7 inCB slv (ty v) c2.1)=true).card≤ szs7 c1.1*szs7 c2.1:=by
      refine (card_le_card fun v hv=>?_).trans hint_le
      obtain ⟨hvV,hb⟩:=mem_filter.mp hv;simp only [Bool.and_eq_true] at hb
      exact mem_inter.mpr ⟨(hin7 v hvV c1).mp hb.1,(hin7 v hvV c2).mp hb.2⟩
    change ∑ v∈Vact,(if (k7In7 inCB slv (ty v) c1.1&&k7In7 inCB slv (ty v) c2.1)=true then (1 : ℤ) else 0)≤ _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];push_cast;exact_mod_cast hle
  · have hmiss:=miss_colorSupp_card (cS c3 (c7 c1)) (cS c3 (c7 c2))
    rw [hws7 c1,hws7 c2] at hmiss
    have hle : (Vact.filter fun v=>((!k7In7 inCB slv (ty v) c1.1)&&(!k7In7 inCB slv (ty v) c2.1))=true).card ≤
        ((Finset.univ \ cS c3 (c7 c1))∩(Finset.univ \ cS c3 (c7 c2))).card :=
      card_le_card fun v hv=>by
        obtain ⟨hvV,hb⟩:=mem_filter.mp hv;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hb
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hm1=>by rw [(hin7 v hvV c1).mpr hm1] at hb;exact absurd hb.1 (by decide)⟩,
          mem_sdiff.mpr ⟨mem_univ _,fun hm2=>by rw [(hin7 v hvV c2).mpr hm2] at hb;exact absurd hb.2 (by decide)⟩⟩
    change ∑ v∈Vact,(if ((!k7In7 inCB slv (ty v) c1.1)&&(!k7In7 inCB slv (ty v) c2.1))=true then (1 : ℤ) else 0) ≤
      (13 : ℤ) - (ws7 c1.1 : ℤ) - (ws7 c2.1 : ℤ)+((szs7 c1.1*szs7 c2.1 : ℕ) : ℤ)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];omega
  · change ∑ v∈Vact,(if (decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c1.1&&!k7In7 inCB slv (ty v) c2.1)=true then (1 : ℤ) else 0) ≤
      if 0 < k7PH szs7 ws7 c1.1 c2.1 then (ws7 c1.1 : ℤ) - (k7PH szs7 ws7 c1.1 c2.1 : ℤ) else 0
    by_cases hh : 0 < k7PH szs7 ws7 c1.1 c2.1
    · rw [if_pos hh]
      have hle : (Vact.filter fun v=>(decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c1.1&&!k7In7 inCB slv (ty v) c2.1)=true).card ≤
          (cS c3 (c7 c1) \ cS c3 (c7 c2)).card :=
        card_le_card fun v hv=>by
          obtain ⟨hvV,hb⟩:=mem_filter.mp hv;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hb
          exact mem_sdiff.mpr ⟨(hin7 v hvV c1).mp hb.1.2,fun hm2=>by rw [(hin7 v hvV c2).mpr hm2] at hb;exact absurd hb.2 (by decide)⟩
      have hpart : (cS c3 (c7 c1) \ cS c3 (c7 c2)).card+(cS c3 (c7 c1)∩cS c3 (c7 c2)).card=ws7 c1.1:=by
        rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter,hws7 c1]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];omega
    · rw [if_neg hh]
      have hz : ∑ v∈Vact,(if (decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c1.1&&!k7In7 inCB slv (ty v) c2.1)=true then (1 : ℤ) else 0)=0 :=
        sum_eq_zero fun v _=>by simp [hh]
      rw [hz]
  · change ∑ v∈Vact,(if (decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c2.1&&!k7In7 inCB slv (ty v) c1.1)=true then (1 : ℤ) else 0) ≤
      if 0 < k7PH szs7 ws7 c1.1 c2.1 then (ws7 c2.1 : ℤ) - (k7PH szs7 ws7 c1.1 c2.1 : ℤ) else 0
    by_cases hh : 0 < k7PH szs7 ws7 c1.1 c2.1
    · rw [if_pos hh]
      have hle : (Vact.filter fun v=>(decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c2.1&&!k7In7 inCB slv (ty v) c1.1)=true).card ≤
          (cS c3 (c7 c2) \ cS c3 (c7 c1)).card :=
        card_le_card fun v hv=>by
          obtain ⟨hvV,hb⟩:=mem_filter.mp hv;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hb
          exact mem_sdiff.mpr ⟨(hin7 v hvV c2).mp hb.1.2,fun hm1=>by rw [(hin7 v hvV c1).mpr hm1] at hb;exact absurd hb.2 (by decide)⟩
      have hpart : (cS c3 (c7 c2) \ cS c3 (c7 c1)).card+(cS c3 (c7 c1)∩cS c3 (c7 c2)).card=ws7 c2.1:=by
        rw [inter_comm,← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter,hws7 c2]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];omega
    · rw [if_neg hh]
      have hz : ∑ v∈Vact,(if (decide (0 < k7PH szs7 ws7 c1.1 c2.1)&&k7In7 inCB slv (ty v) c2.1&&!k7In7 inCB slv (ty v) c1.1)=true then (1 : ℤ) else 0)=0 :=
        sum_eq_zero fun v _=>by simp [hh]
      rw [hz]
set_option maxHeartbeats 600000 in
private theorem k7_wl4_rows_sound (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (L3c cb1 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hL3c : L3.card=L3c)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz6 : szs7 6=1) (hw6 : ws7 6=4)
    (hcb1_lt : cb1 < 6) (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,by omega⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 6)
    (Vact : B13)
    (hout_T6sl : ∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)
    (hasStar useExt : Bool)
    (ty : Fin 13→ ℕ) (d3v d4v slv b4v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=d3v (ty v))
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=d4v (ty v))
    (hsl : ∀ v∈Vact,slv (ty v)=if v∈cS c3 (c7 6) then 1 else 0)
    (hb4v : ∀ v∈Vact,b4v (ty v)=if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,inCB (ty v) c.1=true↔ v∈cS c3 (c7 ⟨c.1,by omega⟩))
    (hstar_card : hasStar=true→ (Vact.filter fun v=>isStarT (ty v)=true).card=1) :
    ∀ r : ℕ,∑ v∈Vact,
      (if useExt then k7WL4ExtBaseA szs7 ws7 hasStar d3v d4v slv b4v inCB isStarT r (ty v)
       else k7WL4BaseA szs7 ws7 hasStar d3v d4v slv b4v inCB isStarT r (ty v)) ≤
      (if useExt then k7WL4ExtBaseB L3c szs7 ws7 hasStar r
       else k7WL4BaseB L3c szs7 ws7 hasStar r):=by
  have hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c):=fun v hv c=>by
    unfold k7In7
    by_cases hlt : c.1 < 6
    · rw [if_pos hlt];exact hinCB v hv ⟨c.1,hlt⟩
    · have hc6 : c=6:=Fin.ext (by omega);subst hc6
      rw [if_neg (by decide),Nat.beq_eq,hsl v hv];by_cases hm : v∈cS c3 (c7 6) <;> simp [hm]
  intro r
  by_cases h8 : r < 8
  · have h123 : r < 123:=by omega
    have h0:=k7_wl4_rows_0_7 L L3 hL3_def hlin b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3_le5
      c3 hc3 hne_all hwsq c7 hc7_inj L3c szs7 ws7 hL3c hszs7 hws7 hsz6 hw6 hb₁3 hb₂3 Vact ty d3v d4v slv b4v hd3 hd4 hsl hb4v r
    cases useExt <;> simpa [k7WL4ExtBaseA,k7WL4ExtBaseB,k7WL4BaseA,k7WL4BaseB,h8,h123] using h0
  · by_cases h36 : r < 36
    · have h123 : r < 123:=by omega
      let c1 : Fin 7:=⟨(r - 8) / 4,by omega⟩
      have h1:=k7_wl4_rows_8_35 L L3 hL3_def hd3_le5 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7
        Vact ty d3v slv inCB hd3 hin7 useExt c1 ((r - 8) % 4) (Nat.mod_lt _ (by decide))
      cases useExt
      · simpa [k7WL4BaseA,k7WL4BaseB,h8,h36,c1] using h1
      · simpa [k7WL4ExtBaseA,k7WL4ExtBaseB,k7WL4BaseA,h8,h36,h123,c1] using h1
    · by_cases h120 : r < 120
      · have h123 : r < 123:=by omega
        have h2:=k7_wl4_rows_36_119 L L3 hL3_def hlin c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7
          Vact ty slv inCB hin7 ((r - 36) / 4) ((r - 36) % 4) (by omega) (Nat.mod_lt _ (by decide))
        cases useExt <;> simpa [k7WL4ExtBaseA,k7WL4ExtBaseB,k7WL4BaseA,k7WL4BaseB,h8,h36,h120,h123] using h2
      · by_cases h123 : r < 123
        · have hr : r=120∨r=121∨r=122:=by omega
          have h3 : ∑ v∈Vact,k7BaseA3 false hasStar slv inCB isStarT r (ty v)≤ k7BaseB3 false hasStar r:=by
            unfold k7BaseA3 k7BaseB3
            rcases hr with rfl | rfl | rfl
            · simp
            · cases hasStar
              · simp
              · simp only [Bool.true_and,↓reduceIte,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hstar_card rfl];omega
            · cases hasStar
              · simp
              · simp only [Bool.true_and,↓reduceIte,← sum_filter,sum_const,nsmul_eq_mul,mul_neg,mul_one,hstar_card rfl];omega
          cases useExt <;> simpa [k7WL4ExtBaseA,k7WL4ExtBaseB,k7WL4BaseA,k7WL4BaseB,h8,h36,h120,h123] using h3
        · cases useExt
          · simp only [Bool.false_eq_true,↓reduceIte,k7WL4BaseA,k7WL4BaseB,h8,h36,h120,k7BaseA3,k7BaseB3]
            have h0 : r≠120:=by omega
            have h1 : r≠121:=by omega
            have h2 : r≠122:=by omega
            simp [h0,h1,h2]
          · simp only [↓reduceIte,k7WL4ExtBaseA,k7WL4ExtBaseB,h8,h36,h120,h123]
            by_cases h123e : r=123
            · subst h123e;simp only [↓reduceIte]
              have hcongr : ∑ v∈Vact,(2*(d3v (ty v) : ℤ)+(d4v (ty v) : ℤ) - 6 - (slv (ty v) : ℤ)) =
                  ∑ v∈Vact,(2*((L3.filter fun b=>v∈b).card : ℤ) +
                    (((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - 6 -
                    ((if v∈cS c3 (c7 6) then 1 else 0 : ℕ) : ℤ)) :=
                sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv,hsl v hv]
              rw [hcongr]
              have hT:=k7_row_T6sl L L3 hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 (c7 6) L3c 4 hL3c
                ((hws7 6).trans hw6) Vact hout_T6sl
              norm_num at hT ⊢;linarith
            · simp only [h123e,↓reduceIte]
              by_cases h124e : r=124
              · subst h124e;simp only [↓reduceIte]
                have hcongr : ∑ v∈Vact,(if 2*d3v (ty v)+d4v (ty v)≤ 5 then 2*(d3v (ty v) : ℤ)+(d4v (ty v) : ℤ) - 6 else 0) =
                    ∑ v∈Vact,(if 2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ 5 then
                      2*((L3.filter fun b=>v∈b).card : ℤ)+(((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - 6 else 0) :=
                  sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
                rw [hcongr]
                have hT:=k7_row_TK L L3 hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 L3c 6 (by decide) hL3c Vact
                  (fun v hv=>by have:=hout_T6sl v hv;split_ifs at this <;> omega)
                norm_num at hT ⊢;linarith
              · simp only [h124e,↓reduceIte]
                by_cases h125e : r=125
                · subst h125e;simp only [↓reduceIte]
                  have hcongr : ∑ v∈Vact,(if 2*d3v (ty v)+d4v (ty v)≤ 4 then 2*(d3v (ty v) : ℤ)+(d4v (ty v) : ℤ) - 5 else 0) =
                      ∑ v∈Vact,(if 2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ 4 then
                        2*((L3.filter fun b=>v∈b).card : ℤ)+(((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℤ) - 5 else 0) :=
                    sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
                  rw [hcongr]
                  have hT:=k7_row_TK L L3 hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 L3c 5 (by decide) hL3c Vact
                    (fun v hv=>by have:=hout_T6sl v hv;split_ifs at this <;> omega)
                  norm_num at hT ⊢;linarith
                · simp [h125e]
private def k7WL4RankOf (d2 sl : ℕ) (in0 : Bool) : ℕ :=
  if d2=12 then 0
  else if d2=10&&!in0 then 1
  else if d2=9&&sl=1 then 2
  else if d2=10 then 3
  else if d2=9&&!in0 then 4
  else if d2=9 then 5
  else if d2=8&&!in0 then 6
  else if d2=8 then 7
  else if d2=7&&sl=1 then 8
  else 9
private lemma k7WL4RankOf_le_9 (d2 sl : ℕ) (in0 : Bool) : k7WL4RankOf d2 sl in0≤ 9:=by
  unfold k7WL4RankOf;split_ifs <;> omega
private lemma k7WL4RankOf_eq_0 (d2 sl : ℕ) (in0 : Bool) (h : k7WL4RankOf d2 sl in0=0) : d2=12:=by
  unfold k7WL4RankOf at h;split_ifs at h with c0;· exact c0
  all_goals omega
private lemma k7WL4RankOf_eq_2 (d2 sl : ℕ) (in0 : Bool) (h : k7WL4RankOf d2 sl in0=2) : d2=9∧sl=1:=by
  unfold k7WL4RankOf at h
  split_ifs at h with c0 c1 c2 <;> try omega
  simpa [Bool.and_eq_true,beq_iff_eq] using c2
private def k7WL4Rank (m6 sl b4id : ℕ) : ℕ :=
  let d3:=pop6 m6+sl
  let d4:=if b4id=2 then 2 else if sl=1∨b4id=1 then 1 else 0
  k7WL4RankOf (12 - 2*d3 - d4) sl (Nat.testBit m6 0)
private lemma k7WL4Rank_le_9 (m6 sl b4id : ℕ) : k7WL4Rank m6 sl b4id≤ 9:=k7WL4RankOf_le_9 _ _ _
private def k7ValidSigWL4 (cb1 mode : ℕ) (szs7 ws7 : ℕ→ ℕ) (m6 sl b4id : ℕ) (isS : Bool) : Bool :=
  let b4ok:=if sl=1 then (b4id==0||b4id==2) else (b4id==0||b4id==1)
  let d3:=pop6 m6+sl
  let d4:=if b4id=2 then 2 else if sl=1||b4id=1 then 1 else 0
  let d2:=12 - 2*d3 - d4
  let r:=k7WL4Rank m6 sl b4id
  let active:=Nat.blt (if sl=1 then 5 else 6) d2
  let d3ok:=Nat.ble d3 5
  let colOk :=
    if b4id=0 then
      (List.range 6).all fun c=>!Nat.testBit m6 c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c)
    else
      Nat.testBit m6 cb1 &&
      (List.range 6).all fun c=>c==cb1||!Nat.testBit m6 c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c)
  let b07:=10 - k7CntW6 szs7 ws7 6
  let sl9_uniq:=Nat.ble b07 7
  let sl9_k2:=Nat.ble b07 6
  let modeOk :=
    if mode < 9 then
      if isS then r==mode
      else
        Nat.ble mode r &&
        !(mode==0&&r==0) &&
        !(mode==2&&sl9_uniq&&r==2) &&
        !(mode==2&&sl9_k2&&sl==1&&d3==2)
    else (!isS)&&(r==9)
  b4ok&&active&&d3ok&&colOk&&modeOk
private def k7BonusWL4 (szs7 ws7 : ℕ→ ℕ) (cb1 m6 sl b4id c : ℕ) : ℕ :=
  (List.range 7).countP fun f =>
    f != c &&
    (if f < 6 then Nat.testBit m6 f else Nat.beq sl 1) &&
    (Nat.beq (szs7 f) 1||Nat.ble (ws7 f) (ws7 c+2) ||
      (Nat.ble (ws7 f) (ws7 c+3)&&Nat.ble 1 b4id&&Nat.beq f cb1))
private def checkK7SigTableWL4Fast (rows : List K7TRow) (cb1 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ) : Bool :=
  let nTF:=rows.length
  let rowD (i : ℕ) : K7TRow:=rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  (List.range 64).all fun m6 =>
  (List.range 2).all fun sl =>
  (List.range 3).all fun b4id =>
  [false,true].all fun isS =>
    if validSig m6 sl b4id isS then
      let i:=tyOf m6 sl b4id isS
      let t:=rowD i
      let d3:=pop6 m6+sl
      let d4:=if b4id=2 then 2 else if sl=1||b4id=1 then 1 else 0
      let d2:=12 - 2*d3 - d4
      let rem:=if isS then (if sl=1 then 6 else 7) else (if sl=1 then 5 else 6)
      Nat.blt i nTF &&
      Nat.beq t.d3 d3 &&
      Nat.beq t.d4 d4 &&
      Nat.beq t.sl sl &&
      Nat.beq t.b4 b4id &&
      (t.isS==isS) &&
      Nat.ble (d2 - t.nd) rem &&
      (List.range 6).all fun c =>
        (t.inC c==Nat.testBit m6 c) &&
        (if t.cAllow c then
          (!Nat.testBit m6 c) &&
          Nat.ble (t.cAvf c) (d2+k7BonusWL4 szs7 ws7 cb1 m6 sl b4id c - ws7 c)
        else true)
    else true
set_option maxHeartbeats 800000 in
private theorem k7_max3_wl4_cascade (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hW12 : 12≤ (L3.biUnion id).card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (cb1 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz6 : szs7 6=1) (hw6 : ws7 6=4)
    (hcb1_lt : cb1 < 6) (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,by omega⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 6)
    (hclose : ∀ (m : ℕ),m≤ 9 →
      ∀ (vstar : Option (Fin 13)) (Vact : B13),
        (∀ v : Fin 13,v∉Vact →
          (L.filter fun e=>e.card=2∧v∈e).card ≤
            if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
            else (if v∈cS c3 (c7 6) then 5 else 6)) →
        (∀ v : Fin 13,v∉Vact →
          6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
            2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) →
        (∀ v∈Vact,
          k7ValidSigWL4 cb1 m szs7 ws7
            (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩))
            (if v∈cS c3 (c7 6) then 1 else 0)
            (if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0)
            (decide (vstar=some v))=true) →
        (decide (m < 9)=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1) →
        False) :
    False:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hS6_eq : cS c3 (c7 6)=b₂:=by
    obtain ⟨A,hA⟩:=card_eq_one.mp ((hszs7 6).trans hsz6)
    have hEqA : (⟨b₂,hb₂3⟩ : ↑L3)=A:=mem_singleton.mp (hA ▸ mem_filter.mpr ⟨mem_univ _,hcb2⟩)
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hBc,hvB⟩
      have : B=⟨b₂,hb₂3⟩:=(mem_singleton.mp (hA ▸ mem_filter.mpr ⟨mem_univ _,hBc⟩)).trans hEqA.symm
      rw [this] at hvB;exact hvB
    · intro hv;exact ⟨⟨b₂,hb₂3⟩,hcb2,hv⟩
  let Vact : B13:=Finset.univ.filter fun v : Fin 13 =>
    (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c7 6) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0
  let rk (v : Fin 13) : ℕ:=k7WL4Rank (m6 v) (sl v) (b4id v)
  have hd3_v : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card=pop6 (m6 v)+sl v:=fun v=>by
    rw [d3_eq_color_count c3 hc3 c7 hc7_inj v,pop6_mask6Of];dsimp only [sl];congr 1;congr 1;ext c;simp
  have hd4_v : ∀ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
      if b4id v=2 then 2 else if sl v=1∨b4id v=1 then 1 else 0:=fun v=>by
    rw [hL4_eq];dsimp only [b4id,sl];simp only [hS6_eq]
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁,b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];exact ⟨fun h=>h.1,fun h=>⟨h,h.elim (· ▸ h1) (· ▸ h2)⟩⟩
      rw [hEq,card_pair hne12];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun ⟨h,hv⟩=>h.elim id (fun hb=>absurd (hb ▸ hv) h2),fun h=>⟨Or.inl h,h ▸ h1⟩⟩
      rw [hEq,card_singleton];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun ⟨h,hv⟩=>h.elim (fun hb=>absurd (hb ▸ hv) h1) id,fun h=>⟨Or.inr h,h ▸ h2⟩⟩
      rw [hEq,card_singleton];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
        rintro (rfl | rfl);exact h1;exact h2
      rw [hEq,card_empty];simp [h1,h2]
  have hout_T6sl : ∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=fun v hv=>by
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def] at hdeg
    simp only [Vact,mem_filter,mem_univ,true_and,not_lt] at hv
    split_ifs at hv ⊢ <;> omega
  have hnd_out_gen : ∀ (vstar : Option (Fin 13)) (v : Fin 13),v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
        else (if v∈cS c3 (c7 6) then 5 else 6):=fun vstar v hv=>by
    simp only [Vact,mem_filter,mem_univ,true_and,not_lt] at hv
    split_ifs at hv ⊢ <;> omega
  have hbase_ok : ∀ v∈Vact,
      (if sl v=1 then (b4id v==0||b4id v==2) else (b4id v==0||b4id v==1))=true∧
      Nat.blt (if sl v=1 then 5 else 6)
        (12 - 2*(pop6 (m6 v)+sl v) - if b4id v=2 then 2 else if (sl v=1||b4id v=1)=true then 1 else 0)=true∧
      Nat.ble (pop6 (m6 v)+sl v) 5=true∧
      (if b4id v=0 then
        (List.range 6).all fun c=>!Nat.testBit (m6 v) c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c)
      else
        Nat.testBit (m6 v) cb1 &&
        (List.range 6).all fun c=>c==cb1||!Nat.testBit (m6 v) c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c))=true:=by
    intro v hv
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v,hd4_v v] at hdeg
    have hact : (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card:=(mem_filter.mp hv).2
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [sl,b4id];simp only [hS6_eq];by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂ <;> simp [h1,h2]
    · simp only [Nat.blt_eq]
      have hd4_eq : (if b4id v=2 then 2 else if (sl v=1||b4id v=1)=true then 1 else 0) =
          (if b4id v=2 then 2 else if sl v=1∨b4id v=1 then 1 else 0):=by simp
      rw [hd4_eq]
      have hact' : (if sl v=1 then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card:=by
        dsimp only [sl];by_cases hm : v∈cS c3 (c7 6) <;> simp [hm] at hact ⊢ <;> omega
      omega
    · simp only [Nat.ble_eq];rw [← hd3_v v];exact hd3_le5 v
    · have hnon4_of_not_b1 : ∀ c : Fin 6,v∈cS c3 (c7 ⟨c.1,by omega⟩) →
          (v∈b₁→ c.1≠cb1)→ ws7 c.1 - 3*szs7 c.1 < szs7 c.1:=fun c hvS hnb1=>by
        let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c7 ⟨c.1,by omega⟩
        obtain ⟨A,hAc,hvA⟩:=mcS.mp hvS
        have hA_ne1 : A.1≠b₁:=fun h=>hnb1 (h ▸ hvA) (by
          have h1:=hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb1)
          exact congrArg Fin.val (hc7_inj h1))
        have hA_ne2 : A.1≠b₂:=fun h=>by
          have h1:=hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb2)
          have h2:=congrArg Fin.val (hc7_inj h1);dsimp at h2;omega
        have hAL : A.1∈L∧3≤ A.1.card:=mem_filter.mp (by rw [← hL3_def];exact A.2)
        have hA3 : A.1.card=3:=by have:=hrest3 A.1 hAL.1 hA_ne1 hA_ne2;omega
        have hdisj : (cls : Set ↑L3).PairwiseDisjoint (fun B=>B.1):=fun B1 h1 B2 h2 hne=>by
          show Disjoint B1.1 B2.1;rw [Finset.disjoint_iff_inter_eq_empty];by_contra hne_i
          exact hc3 B1 B2 hne (Finset.nonempty_iff_ne_empty.mpr hne_i) ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
        have hSeq : cS c3 (c7 ⟨c.1,by omega⟩)=cls.biUnion fun B=>B.1:=by
          ext u;simp only [mcS,mem_biUnion,cls,mem_filter,mem_univ,true_and]
        have hwEq : ws7 c.1=∑ B∈cls,B.1.card:=by
          have h1:=hws7 ⟨c.1,by omega⟩;rw [← h1,hSeq,card_biUnion hdisj]
        have hszEq : cls.card=szs7 c.1:=hszs7 ⟨c.1,by omega⟩
        have hlt : ∑ B∈cls,B.1.card < 4*cls.card:=by
          have hle4 : ∀ B∈cls,B.1.card≤ 4:=fun B _ =>
            hb4 B.1 (mem_filter.mp (by rw [← hL3_def];exact B.2)).1
          have h:=Finset.sum_lt_sum hle4 ⟨A,mem_filter.mpr ⟨mem_univ _,hAc⟩,by omega⟩
          rw [sum_const,smul_eq_mul,mul_comm] at h;exact h
        have hge : 3*cls.card≤ ∑ B∈cls,B.1.card:=by
          calc 3*cls.card=∑ _B∈cls,3:=by rw [sum_const,smul_eq_mul,mul_comm]
            _≤ ∑ B∈cls,B.1.card:=sum_le_sum fun B _=>hL3_ge3 B.1 B.2
        omega
      by_cases hb0 : b4id v=0
      · rw [if_pos hb0]
        have hnb1 : v∉b₁:=by dsimp only [b4id] at hb0;by_cases h1 : v∈b₁;by_cases h2 : v∈b₂ <;> simp [h1,h2] at hb0;exact h1
        simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq]
        intro c hc
        by_cases htb : Nat.testBit (m6 v) c=true
        · exact Or.inr (hnon4_of_not_b1 ⟨c,hc⟩ ((tbM6 _ ⟨c,hc⟩).mp htb) (fun h=>absurd h hnb1))
        · exact Or.inl (by cases hh : Nat.testBit (m6 v) c;rfl;exact absurd hh htb)
      · rw [if_neg hb0]
        have hvb1 : v∈b₁:=by dsimp only [b4id] at hb0;by_contra hnb1;simp [hnb1] at hb0
        have hcb1_m : Nat.testBit (m6 v) cb1=true :=
          (tbM6 _ ⟨cb1,hcb1_lt⟩).mpr (mcS.mpr ⟨⟨b₁,hb₁3⟩,hcb1,hvb1⟩)
        simp only [Bool.and_eq_true,hcb1_m,true_and,List.all_eq_true,List.mem_range,Bool.or_eq_true,
          beq_iff_eq,Bool.not_eq_true',Nat.blt_eq]
        intro c hc
        by_cases hcc : c=cb1
        · exact Or.inl (Or.inl hcc)
        · by_cases htb : Nat.testBit (m6 v) c=true
          · exact Or.inr (hnon4_of_not_b1 ⟨c,hc⟩ ((tbM6 _ ⟨c,hc⟩).mp htb) (fun _=>hcc))
          · exact Or.inl (Or.inr (by cases hh : Nat.testBit (m6 v) c;rfl;exact absurd hh htb))
  by_cases hex : ∃ v∈Vact,rk v < 9
  · let Slt:=Vact.filter fun v=>rk v < 9
    have hSlt_ne : Slt.Nonempty:=by obtain ⟨v,hv,hr⟩:=hex;exact ⟨v,mem_filter.mpr ⟨hv,hr⟩⟩
    obtain ⟨vs,hvs_mem,hvs_min⟩:=Finset.exists_min_image Slt rk hSlt_ne
    have hvs_V : vs∈Vact:=(mem_filter.mp hvs_mem).1
    have hvs_lt9 : rk vs < 9:=(mem_filter.mp hvs_mem).2
    let m:=rk vs
    refine hclose m (by omega) (some vs) Vact (hnd_out_gen (some vs)) hout_T6sl ?_ ?_
    · intro v hv
      have ⟨hb4ok,hact,hd3ok,hcolOk⟩:=hbase_ok v hv
      have hrk_ge : m≤ rk v:=by
        by_cases h9 : rk v < 9
        · exact hvs_min v (mem_filter.mpr ⟨hv,h9⟩)
        · omega
      show k7ValidSigWL4 cb1 m szs7 ws7 (m6 v) (sl v) (b4id v) (decide (some vs=some v))=true
      unfold k7ValidSigWL4
      dsimp only
      have hm_lt9 : m < 9:=hvs_lt9
      rw [hb4ok,hact,hd3ok,hcolOk,if_pos hm_lt9]
      simp only [Bool.true_and]
      by_cases hveq : vs=v
      · subst hveq;simp [m,rk]
      · have hdec : decide (some vs=some v)=false:=by simp [hveq]
        rw [hdec];simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true']
        refine ⟨⟨⟨hrk_ge,?_⟩,?_⟩,?_⟩
        · by_contra hne0
          have h0 : m=0∧rk v=0:=by
            have ht : ((m==0)&&(k7WL4Rank (m6 v) (sl v) (b4id v)==0))=true:=by
              cases hh : ((m==0)&&(k7WL4Rank (m6 v) (sl v) (b4id v)==0));exact absurd hh hne0;rfl
            simpa [Bool.and_eq_true,beq_iff_eq,rk] using ht
          have h0_d3 : ∀ u : Fin 13,rk u=0→ u∉L3.biUnion id:=fun u hru hu=>by
            obtain ⟨b,hb3,hub⟩:=mem_biUnion.mp hu
            have hd3_pos : 1≤ (L3.filter fun a=>u∈a).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb3,hub⟩⟩
            have hd2_u:=k7WL4RankOf_eq_0 _ _ _ hru
            rw [← hd3_v u] at hd2_u;omega
          have hsub : ({vs,v} : B13)⊆Finset.univ \ L3.biUnion id :=
            insert_subset (mem_sdiff.mpr ⟨mem_univ _,h0_d3 vs h0.1⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,h0_d3 v h0.2⟩))
          have h2:=(card_pair hveq).symm ▸ card_le_card hsub
          have hc : (Finset.univ \ L3.biUnion id).card=13 - (L3.biUnion id).card:=by
            rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
          omega
        · by_contra hne2
          have h2 : (m=2∧10 - k7CntW6 szs7 ws7 6≤ 7)∧rk v=2:=by
            have ht : ((m==2)&&Nat.ble (10 - k7CntW6 szs7 ws7 6) 7&&(k7WL4Rank (m6 v) (sl v) (b4id v)==2))=true:=by
              cases hh : ((m==2)&&Nat.ble (10 - k7CntW6 szs7 ws7 6) 7&&(k7WL4Rank (m6 v) (sl v) (b4id v)==2))
              · exact absurd hh hne2
              · rfl
            simpa [Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,rk] using ht
          have h2_prop : ∀ u : Fin 13,rk u=2→ u∈cS c3 (c7 6)∧(L3.filter fun b=>u∈b).card=1:=fun u hru=>by
            have h9sl:=k7WL4RankOf_eq_2 _ _ _ hru
            have huS : u∈cS c3 (c7 6):=by
              have h2s:=h9sl.2;dsimp only [sl] at h2s;by_contra hnm;rw [if_neg hnm] at h2s;omega
            have hd4_ge : 1≤ (if b4id u=2 then 2 else if sl u=1∨b4id u=1 then 1 else 0):=by
              split_ifs <;> omega
            exact ⟨huS,by rw [hd3_v u];omega⟩
          have ⟨hvsS,hvs1⟩:=h2_prop vs h2.1.1
          have ⟨hvS,hv1⟩:=h2_prop v h2.2
          have hbound:=wsq_sing4_sum_five_sub_d3 hL3_ge3 hd3_le5 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 6 hsz6 hw6
          change ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card)≤ 10 - k7CntW6 szs7 ws7 6 at hbound
          have hsub : ({vs,v} : B13)⊆cS c3 (c7 6):=insert_subset hvsS (singleton_subset_iff.mpr hvS)
          have hge8 : 8≤ ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card):=by
            calc 8=∑ u∈({vs,v} : B13),(5 - (L3.filter fun b=>u∈b).card):=by rw [sum_pair hveq,hvs1,hv1]
              _≤ ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card):=sum_le_sum_of_subset hsub
          omega
        · by_contra hne2k
          have h2k : ((m=2∧10 - k7CntW6 szs7 ws7 6≤ 6)∧sl v=1)∧pop6 (m6 v)+sl v=2:=by
            have ht : ((m==2)&&Nat.ble (10 - k7CntW6 szs7 ws7 6) 6&&(sl v==1)&&(pop6 (m6 v)+sl v==2))=true:=by
              cases hh : ((m==2)&&Nat.ble (10 - k7CntW6 szs7 ws7 6) 6&&(sl v==1)&&(pop6 (m6 v)+sl v==2))
              · exact absurd hh hne2k
              · rfl
            simpa [Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] using ht
          have hvs_p : vs∈cS c3 (c7 6)∧(L3.filter fun b=>vs∈b).card=1:=by
            have h9sl:=k7WL4RankOf_eq_2 _ _ _ h2k.1.1.1
            have huS : vs∈cS c3 (c7 6):=by
              have h2s:=h9sl.2;dsimp only [sl] at h2s;by_contra hnm;rw [if_neg hnm] at h2s;omega
            have hd4_ge : 1≤ (if b4id vs=2 then 2 else if sl vs=1∨b4id vs=1 then 1 else 0):=by
              split_ifs <;> omega
            exact ⟨huS,by rw [hd3_v vs];omega⟩
          have hvS : v∈cS c3 (c7 6):=by
            have hs1:=h2k.1.2;dsimp only [sl] at hs1;by_contra hnm;rw [if_neg hnm] at hs1;omega
          have hv2 : (L3.filter fun b=>v∈b).card=2:=(hd3_v v).trans h2k.2
          have hbound:=wsq_sing4_sum_five_sub_d3 hL3_ge3 hd3_le5 c3 hc3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 6 hsz6 hw6
          change ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card)≤ 10 - k7CntW6 szs7 ws7 6 at hbound
          have hsub : ({vs,v} : B13)⊆cS c3 (c7 6):=insert_subset hvs_p.1 (singleton_subset_iff.mpr hvS)
          have hge7 : 7≤ ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card):=by
            calc 7=∑ u∈({vs,v} : B13),(5 - (L3.filter fun b=>u∈b).card):=by rw [sum_pair hveq,hvs_p.2,hv2]
              _≤ ∑ u∈cS c3 (c7 6),(5 - (L3.filter fun b=>u∈b).card):=sum_le_sum_of_subset hsub
          omega
    · intro _
      have hEq : Vact.filter (fun v=>decide (some vs=some v)=true)={vs}:=by
        ext v;simp only [mem_filter,mem_singleton,decide_eq_true_eq,Option.some.injEq]
        exact ⟨fun h=>h.2.symm,fun h=>⟨h ▸ hvs_V,h.symm⟩⟩
      rw [hEq,card_singleton]
  · push Not at hex
    refine hclose 9 le_rfl none Vact (hnd_out_gen none) hout_T6sl ?_ (fun h=>absurd h (by decide))
    intro v hv
    have ⟨hb4ok,hact,hd3ok,hcolOk⟩:=hbase_ok v hv
    have hrk9 : rk v=9:=Nat.le_antisymm (k7WL4Rank_le_9 _ _ _) (hex v hv)
    show k7ValidSigWL4 cb1 9 szs7 ws7 (m6 v) (sl v) (b4id v) (decide (none=some v))=true
    unfold k7ValidSigWL4
    dsimp only
    rw [hb4ok,hact,hd3ok,hcolOk]
    simp only [Bool.true_and,show ¬ (9 < 9) by decide,↓reduceIte]
    simpa [rk] using hrk9
set_option maxHeartbeats 800000 in
private theorem close_k7_max3_fast_wl4_mode (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter (fun b=>3≤ b.card),a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (L3c cb1 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hL3c : L3.card=L3c)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz6 : szs7 6=1) (hw6 : ws7 6=4)
    (hcb1_lt : cb1 < 6) (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,by omega⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 6)
    (vstar : Option (Fin 13)) (Vact : B13)
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
        else (if v∈cS c3 (c7 6) then 5 else 6))
    (hout_T6sl : ∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)
    (hasStar useExt : Bool)
    (rows : List K7TRow) (D : ℕ)
    (forcedB : ℕ→ ℕ→ Bool)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ)) (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ)) (capOf : ℕ→ ℕ→ FastCap)
    (hvalid : ∀ v∈Vact,
      validSig (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩))
        (if v∈cS c3 (c7 6) then 1 else 0)
        (if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0)
        (decide (vstar=some v))=true)
    (hstar_card : hasStar=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1)
    (hsig : checkK7SigTableWL4Fast rows cb1 szs7 ws7 validSig tyOf=true)
    (hflow : checkFlowTableForced 6 rows.length D
      (fun i=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).nd)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cAllow c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cPairG c)
      forcedB
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cAvf c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cPrev c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cSc c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cX c)=true)
    (hcap_chk : checkAllCapFast rows (if useExt then 126 else 123) L3c 2 D ws7
      (k7WL4RowAN szs7 ws7 hasStar useExt)
      (k7WL4RowBN L3c szs7 ws7 hasStar useExt)
      hInfeas cHucInfeas capOf=true) :
    False:=by
  let dflt : K7TRow:=⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  let rowD (i : ℕ) : K7TRow:=rows.getD i dflt
  have hrowD_eq : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩:=fun i hi=>by
    dsimp only [rowD];simp [List.getD_eq_getElem?_getD,hi]
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hn4 : (L.filter fun b=>b.card=4).card=2:=by rw [hL4_eq,card_pair hne12]
  have hS6_eq : cS c3 (c7 6)=b₂:=by
    obtain ⟨A,hA⟩:=card_eq_one.mp ((hszs7 6).trans hsz6)
    have hEqA : (⟨b₂,hb₂3⟩ : ↑L3)=A:=mem_singleton.mp (hA ▸ mem_filter.mpr ⟨mem_univ _,hcb2⟩)
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hBc,hvB⟩
      have : B=⟨b₂,hb₂3⟩:=(mem_singleton.mp (hA ▸ mem_filter.mpr ⟨mem_univ _,hBc⟩)).trans hEqA.symm
      rw [this] at hvB;exact hvB
    · intro hv;exact ⟨⟨b₂,hb₂3⟩,hcb2,hv⟩
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c7 6) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0
  let isS (v : Fin 13) : Bool:=decide (vstar=some v)
  let ty (v : Fin 13) : ℕ:=tyOf (m6 v) (sl v) (b4id v) (isS v)
  have hsig_v : ∀ v∈Vact,
      let i:=ty v
      let t:=rowD i
      let d3:=pop6 (m6 v)+sl v
      let d4:=if b4id v=2 then 2 else if (sl v=1||b4id v=1)=true then 1 else 0
      let d2:=12 - 2*d3 - d4
      let rem:=if isS v then (if sl v=1 then 6 else 7) else (if sl v=1 then 5 else 6)
      i < rows.length∧t.d3=d3∧t.d4=d4∧t.sl=sl v∧t.b4=b4id v∧t.isS=isS v∧d2 - t.nd≤ rem∧
      ∀ c : Fin 6,t.inC c.1=Nat.testBit (m6 v) c.1∧
        (t.cAllow c.1=true→ Nat.testBit (m6 v) c.1=false∧
          t.cAvf c.1≤ d2+k7BonusWL4 szs7 ws7 cb1 (m6 v) (sl v) (b4id v) c.1 - ws7 c.1):=by
    intro v hv
    have hm_lt : m6 v < 64:=mask6Of_lt _
    have hsl_lt : sl v < 2:=by dsimp only [sl];split_ifs <;> omega
    have hb4_lt : b4id v < 3:=by dsimp only [b4id];split_ifs <;> omega
    have hval:=hvalid v hv
    have hchk:=hsig
    unfold checkK7SigTableWL4Fast at hchk
    simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hchk
    have h1:=hchk (m6 v) hm_lt (sl v) hsl_lt (b4id v) hb4_lt (isS v) (by cases isS v <;> simp)
    rw [if_pos hval] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,beq_iff_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at h1
    refine ⟨h1.1.1.1.1.1.1.1,h1.1.1.1.1.1.1.2,h1.1.1.1.1.1.2,h1.1.1.1.1.2,h1.1.1.1.2,h1.1.1.2,h1.1.2,fun c=>?_⟩
    have hc:=h1.2 c.1 c.2
    refine ⟨hc.1,fun hal=>?_⟩
    have hc2:=hc.2;rw [if_pos hal] at hc2
    simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq] at hc2
    exact hc2
  have hd3_v : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=pop6 (m6 v)+sl v:=fun v _=>by
    rw [d3_eq_color_count c3 hc3 c7 hc7_inj v,pop6_mask6Of];dsimp only [sl];congr 1;congr 1;ext c;simp
  have hd4_v : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
      if b4id v=2 then 2 else if (sl v=1||b4id v=1)=true then 1 else 0:=fun v _=>by
    rw [hL4_eq];dsimp only [b4id,sl];simp only [hS6_eq]
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁,b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];exact ⟨fun h=>h.1,fun h=>⟨h,h.elim (· ▸ h1) (· ▸ h2)⟩⟩
      rw [hEq,card_pair hne12];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun ⟨h,hv⟩=>h.elim id (fun hb=>absurd (hb ▸ hv) h2),fun h=>⟨Or.inl h,h ▸ h1⟩⟩
      rw [hEq,card_singleton];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun ⟨h,hv⟩=>h.elim (fun hb=>absurd (hb ▸ hv) h1) id,fun h=>⟨Or.inr h,h ▸ h2⟩⟩
      rw [hEq,card_singleton];simp [h1,h2]
    · have hEq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
        rintro (rfl | rfl);exact h1;exact h2
      rw [hEq,card_empty];simp [h1,h2]
  have hd3_eq : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3:=fun v hv =>
    (hd3_v v hv).trans (hsig_v v hv).2.1.symm
  have hd4_eq : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4:=fun v hv =>
    (hd4_v v hv).trans (hsig_v v hv).2.2.1.symm
  have hsl_eq : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c3 (c7 6) then 1 else 0:=fun v hv =>
    (hsig_v v hv).2.2.2.1
  have hb4_eq : ∀ v∈Vact,(rowD (ty v)).b4=if v∈b₁∧v∈b₂ then 2 else if v∈b₁ then 1 else 0:=fun v hv =>
    (hsig_v v hv).2.2.2.2.1
  have hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (c7 ⟨c.1,by omega⟩):=fun v hv c=>by
    rw [((hsig_v v hv).2.2.2.2.2.2.2 c).1,tbM6]
  have hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (c7 ⟨c.1,by omega⟩):=fun v hv c hal hm=>by
    have htb:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).1
    have ht:=(tbM6 (fun c' : Fin 6=>v∈cS c3 (c7 ⟨c'.1,by omega⟩)) c).mpr hm
    rw [ht] at htb;exact absurd htb (by decide)
  have havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c7 ⟨c.1,by omega⟩))).card:=by
    intro v hv c hal
    have hv_notc:=hallow_disj v hv c hal
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    let predN (f : ℕ) : Bool :=
      f != c.1 &&
      (if f < 6 then Nat.testBit (m6 v) f else Nat.beq (sl v) 1) &&
      (Nat.beq (szs7 f) 1||Nat.ble (ws7 f) (ws7 c.1+2) ||
        (Nat.ble (ws7 f) (ws7 c.1+3)&&Nat.ble 1 (b4id v)&&Nat.beq f cb1))
    let Fcols : Finset (Fin 7):=Finset.univ.filter fun f : Fin 7=>predN f.1=true
    have hFcols_card : Fcols.card=k7BonusWL4 szs7 ws7 cb1 (m6 v) (sl v) (b4id v) c.1:=by
      unfold k7BonusWL4
      have h1 : Fcols.card=∑ f : Fin 7,if predN f.1=true then 1 else 0:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have hcp : ∀ (g : ℕ→ Bool),(List.range 7).countP g=∑ f : Fin 7,if g f.1=true then 1 else 0:=fun g=>by
        rw [Fin.sum_univ_seven]
        simp only [List.range_succ,List.range_zero,List.nil_append,List.countP_append,List.countP_cons,
          List.countP_nil,Fin.val_zero,Fin.val_one,Fin.val_two]
        have h3 : (3 : Fin 7).1=3:=rfl;have h4 : (4 : Fin 7).1=4:=rfl
        have h5 : (5 : Fin 7).1=5:=rfl;have h6 : (6 : Fin 7).1=6:=rfl
        rw [h3,h4,h5,h6];simp only [Nat.zero_add]
      exact h1.trans (hcp predN).symm
    have hFcols_ok : ∀ f∈Fcols,v∈cS c3 (c7 f)∧
        (szs7 f.1=1∨ws7 f.1≤ ws7 c.1+2∨
          (ws7 f.1≤ ws7 c.1+3∧∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧A.1.card=4)):=by
      intro f hf
      have hp : predN f.1=true:=(mem_filter.mp hf).2
      dsimp only [predN] at hp
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Nat.beq_eq,Nat.ble_eq] at hp
      have hv_in : v∈cS c3 (c7 f):=by
        by_cases hlt : f.1 < 6
        · rw [if_pos hlt] at hp
          exact (tbM6 (fun c' : Fin 6=>v∈cS c3 (c7 ⟨c'.1,by omega⟩)) ⟨f.1,hlt⟩).mp hp.1.2
        · rw [if_neg hlt] at hp
          have hf6 : f=6:=Fin.ext (by omega);subst hf6
          have hsl1 : sl v=1:=Nat.beq_eq.mp hp.1.2
          dsimp only [sl] at hsl1;by_contra hnm;rw [if_neg hnm] at hsl1;omega
      refine ⟨hv_in,?_⟩
      rcases hp.2 with (hsz1 | hw2) | ⟨⟨hw3,hb1⟩,hf1⟩
      · exact Or.inl hsz1
      · exact Or.inr (Or.inl hw2)
      · refine Or.inr (Or.inr ⟨hw3,?_⟩)
        have hvb1 : v∈b₁:=by dsimp only [b4id] at hb1;split_ifs at hb1 with h12 h1;exact h12.1;exact h1;omega
        have hfeq : f=⟨cb1,by omega⟩:=Fin.ext hf1
        exact ⟨⟨b₁,hb₁3⟩,hfeq ▸ hcb1,hvb1,hb₁4⟩
    have hwsq_av:=wsq_avail_k7 L hL3_def hlin c3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 v c hv_notc Fcols hFcols_ok
    have hav_le:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).2
    rw [← hFcols_card] at hav_le
    omega
  have hnd_Vact : ∀ v∈Vact,(L.filter fun e=>e.card=2∧v∈e).card - (rowD (ty v)).nd ≤
      if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
      else (if v∈cS c3 (c7 6) then 5 else 6):=by
    intro v hv
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hrem:=(hsig_v v hv).2.2.2.2.2.2.1
    dsimp only [isS,sl] at hrem hdeg
    by_cases hvs : vstar=some v <;> by_cases hslm : v∈cS c3 (c7 6) <;>
      simp [hvs,hslm] at hrem hdeg ⊢ <;> omega
  have hFlow_unp:=hflow
  unfold checkFlowTableForced at hFlow_unp
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow_unp
  have hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D:=fun i hi c hc =>
    ((hFlow_unp.2 i hi).2 c hc).1.1
  have hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true →
      (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c:=fun i hi c hc hal=>by
    have h1:=((hFlow_unp.2 i hi).2 c hc).2
    rw [if_pos hal] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h1
    exact h1.1.2
  let baseA : ℕ→ ℕ→ ℤ:=fun r j =>
    if useExt then
      k7WL4ExtBaseA szs7 ws7 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
        (fun j=>(rowD j).sl) (fun j=>(rowD j).b4) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS) r j
    else
      k7WL4BaseA szs7 ws7 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
        (fun j=>(rowD j).sl) (fun j=>(rowD j).b4) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS) r j
  let baseB : ℕ→ ℤ:=fun r =>
    if useExt then k7WL4ExtBaseB L3c szs7 ws7 hasStar r
    else k7WL4BaseB L3c szs7 ws7 hasStar r
  have hstar_card' : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1:=fun hs=>by
    have heq : Vact.filter (fun v=>(rowD (ty v)).isS=true)=Vact.filter (fun v=>decide (vstar=some v)=true):=by
      ext v;simp only [mem_filter]
      exact ⟨fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.2.1).symm.trans h⟩,
        fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.2.1).trans h⟩⟩
    rw [heq];exact hstar_card hs
  have hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r :=
    k7_wl4_rows_sound L hL3_def hlin b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3_le5
      c3 hc3 hne_all hwsq c7 hc7_inj L3c cb1 szs7 ws7 hL3c hszs7 hws7 hsz6 hw6 hcb1_lt hb₁3 hb₂3 hcb1 hcb2
      Vact hout_T6sl hasStar useExt ty (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
      (fun j=>(rowD j).sl) (fun j=>(rowD j).b4) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS)
      hd3_eq hd4_eq hsl_eq hb4_eq hinCB hstar_card'
  subst hL3_def
  have hcap:=hCapF L hsize hlin hcov hb4 c3 (fun c : Fin 6=>c7 ⟨c.1,by omega⟩)
    (fun c : Fin 6=>ws7 c.1) ws7 (fun c=>hws7 ⟨c.1,by omega⟩) (fun _=>rfl)
    L3c 2 hL3c hn4 Vact rows (if useExt then 126 else 123) D ty (fun v hv=>(hsig_v v hv).1)
    rowD hrowD_eq hd3_eq hd4_eq hinCB hallow_disj hXT_le hsc_le_avf havf
    baseA baseB hbase
    (k7WL4RowAN szs7 ws7 hasStar useExt)
    (k7WL4RowBN L3c szs7 ws7 hasStar useExt)
    (fun r _ i hi=>by rw [← hrowD_eq i hi];exact k7WL4RowAN_spec szs7 ws7 hasStar useExt rowD r i)
    (fun r _ i _=>k7WL4RowAN_spec szs7 ws7 hasStar useExt rowD r i)
    (fun r _=>k7WL4RowBN_spec L3c szs7 ws7 hasStar useExt r)
    (fun r _=>k7WL4RowBN_spec L3c szs7 ws7 hasStar useExt r)
    hInfeas cHucInfeas capOf hcap_chk
  exact cDSF L hMcore (m:=6) (by decide)
    c3 hc3 (c7 6) (fun c : Fin 6=>c7 ⟨c.1,by omega⟩)
    (fun a b h=>Fin.ext (by have:=congrArg Fin.val (hc7_inj h);exact this))
    (fun c h=>by have h1:=congrArg Fin.val (hc7_inj h);dsimp only at h1;exact absurd h1 (by have:=c.2;omega))
    (fun c : Fin 6=>ws7 c.1) (fun c=>hws7 ⟨c.1,by omega⟩)
    (by rw [hws7 6];exact show ws7 6 < 13 - 6 by rw [hw6];omega)
    vstar Vact rows.length D ty (fun v hv=>(hsig_v v hv).1)
    (fun i=>(rowD i).nd) (fun i c=>(rowD i).cAllow c) (fun i c=>(rowD i).cPairG c) forcedB
    (fun i c=>(rowD i).cAvf c) (fun i c=>(rowD i).cPrev c) (fun i c=>(rowD i).cSc c) (fun i c=>(rowD i).cX c)
    hflow hnd_Vact hnd_out hallow_disj havf hcap
private def pairsOf : List ℕ→ List (ℕ × ℕ)
  | r :: v :: rest=>(r,v) :: pairsOf rest
  | _=>[]
private abbrev p:=pairsOf
private abbrev Fu:=FastCap.univ
private abbrev Fb:=FastCap.byHuc
end K7Eng

namespace K7Leaf
open Finset K7Eng
open scoped Classical
private abbrev P := List (ℕ × ℕ)
private abbrev T := true
private abbrev F := false
private abbrev rD : K7TRow := ⟨0,0,0,0,0,0,F,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
private def p_sz : ℕ → ℕ | 0=>3 | 1=>1 | 2=>1 | 3=>1 | 4=>1 | 5=>1 | 6=>1 | _=>0
private def p_ws : ℕ → ℕ | 0=>9 | 1=>4 | 2=>3 | 3=>3 | 4=>3 | 5=>3 | 6=>4 | _=>0

private def L3:P:=p [15,1,124,3,126,3]
private def L4:P:=p [37,1,61,1,65,1,69,1,73,1,77,1,122,2,127,4]
private def L5:P:=p [18,1,124,1,126,1]
private def L6:P:=p [22,1,124,1,126,1]
private def L7:P:=p [26,1,124,1,126,1]
private def L8:P:=p [30,1,124,1,126,1]
private def L9:P:=p [3,1]
private def L10:P:=p [7,7]
private def L11:P:=p [7,3,37,28,122,82,126,56]
private def L12:P:=p [7,3,37,28,122,26,126,56]
private def L13:P:=p [3,30,7,39,37,434,126,778]
private def L41:P:=p [3,318,37,46,77,20,125,117]
private def L56:P:=p [26,3,30,3,77,4,122,12,126,36]
private def L108:P:=p [3,1,122,1,124,3]
private def L109:P:=p [18,1,22,1,26,1,30,1,61,1,65,1,69,1,73,1,122,1,127,4]
private def L174:P:=p [3,6664,7,2330,125,2198]
private def L176:P:=p [3,436,61,8,65,8,73,1302,81,8,89,8,101,8,125,333,126,16]
private def L177:P:=p [3,30,61,2,65,88,81,2,109,2,125,23]
private def L178:P:=p [3,168,61,230,65,230,73,230,81,230,89,230,101,230,123,370,125,391,126,460]
private def L179:P:=p [3,76,61,230,65,230,73,230,81,230,89,230,101,230,123,830,125,437,126,460]
private def L184:P:=p [3,15,126,276]
private def L286:P:=p [3,3332,7,1165,125,1099]
private def L355:P:=p [3,560,77,49840,121,17640,126,81480]
private def L427:P:=p [3,5600,37,3360]
private def L428:P:=p [3,32]
private def L441:P:=p [7,2]
private def L460:P:=p [3,4]
private def L461:P:=p [3,14,7,6]
private def L464:P:=p [3,5320,37,420,57,6300]
private def L465:P:=p [3,5,57,3]
private def L484:P:=p [7,2,15,2]
private def L493:P:=p [15,2]

private def m_0_rows : List K7TRow := [
⟨0,0,0,5,0,0,T,63,0,3,0,3,24,8,1,7,24,9,2,7,24,9,3,6,24,9,4,5,10,9,4,5,14⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,4,7,1,6,24,0,0,0,0,8,2,6,23,8,3,5,23,8,3,5,22⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,3,7,1,6,24,8,2,6,24,0,0,0,0,8,3,5,23,8,3,5,22⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,3,7,1,6,24,8,2,6,24,8,3,5,23,0,0,0,0,8,3,5,22⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,2,7,1,6,24,8,2,6,24,8,3,5,23,8,3,5,23,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,6,0,6,23,7,1,6,22,7,2,5,20,7,3,4,16,7,3,4,16⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,1,6,1,5,21,0,0,0,0,0,0,0,0,7,1,6,13,7,1,6,13⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,1,6,1,5,21,0,0,0,0,7,1,6,13,0,0,0,0,7,1,6,13⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,1,6,1,5,21,0,0,0,0,7,1,6,13,7,1,6,13,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,1,6,1,5,21,7,1,6,12,0,0,0,0,0,0,0,0,7,1,6,14⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,1,6,1,5,21,7,1,6,12,0,0,0,0,7,1,6,14,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,1,6,1,5,21,7,1,6,12,7,1,6,14,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,14,0,0,0,0,6,1,5,11,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,14,6,1,5,11,0,0,0,0,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,14,6,1,5,11,6,1,5,12,0,0,0,0,6,1,5,12⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,14,6,1,5,11,6,1,5,12,6,1,5,12,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,1,0,0,0,0,7,1,6,20,7,2,5,17,7,2,5,17,7,2,5,17⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,9,6,0,6,7⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,8,0,0,0,0,6,0,6,7,6,0,6,9⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,7,0,0,0,0,6,0,6,9⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,7,6,0,6,9,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,7,5,0,5,6,5,0,5,6,5,0,5,5⟩,
⟨1,1,1,4,0,0,F,63,0,1,0,1,1,6,1,5,24,7,2,5,21,7,3,4,18,7,3,4,16,7,3,4,16⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,19,0,0,0,0,6,1,5,10,6,1,5,10,6,1,5,10⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,19,6,1,5,10,0,0,0,0,6,1,5,10,6,1,5,9⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,19,6,1,5,11,6,1,5,9,0,0,0,0,6,1,5,9⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,19,6,1,5,10,6,1,5,9,6,1,5,10,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,10,5,1,4,10,5,1,4,9,5,1,4,10,5,1,4,9⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,7,5,0,5,6,5,0,5,6,5,0,5,6⟩
]
private def m_0_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 0,0,0,true=>0| 4,0,0,false=>1| 8,0,0,false=>2| 16,0,0,false=>3| 32,0,0,false=>4| 1,0,0,false=>5| 12,0,0,false=>6| 20,0,0,false=>7| 36,0,0,false=>8| 24,0,0,false=>9| 40,0,0,false=>10| 48,0,0,false=>11| 5,0,0,false=>12| 9,0,0,false=>13| 17,0,0,false=>14| 33,0,0,false=>15| 2,0,1,false=>16| 6,0,1,false=>17| 10,0,1,false=>18| 18,0,1,false=>19| 34,0,1,false=>20| 3,0,1,false=>21| 0,1,0,false=>22| 4,1,0,false=>23| 8,1,0,false=>24| 16,1,0,false=>25| 32,1,0,false=>26| 1,1,0,false=>27| 2,1,2,false=>28| _,_,_,_=>0
private def m_0_hi : ℕ → List (ℕ × ℕ)| 0=>p [3,5,122,10,124,14]| 1=>p [3,1,122,2,124,3]| _=>[]
private def m_0_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,2,6=>p [15,5,124,14,126,14]| 1,2,7=>L3| 1,2,9=>L4| 1,3,6=>L3| 1,3,9=>L4| 1,4,9=>L4| 2,2,7=>L5| 2,2,8=>L5| 2,3,7=>L5| 3,2,6=>L6| 3,2,7=>L6| 3,2,8=>L6| 3,3,6=>L6| 3,3,7=>L6| 3,4,6=>L6| 4,2,6=>L7| 4,2,7=>L7| 4,2,8=>L7| 4,3,6=>L7| 4,3,7=>L7| 4,4,6=>L7| 5,2,6=>L8| 5,2,7=>L8| 5,2,8=>L8| 5,3,6=>L8| 5,3,7=>L8| 5,4,6=>L8| _,_,_=>[]
private def m_0_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 2 L9
 | 0,2=>Fu 1 L9
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 2 L10
 | 1,5=>Fb fun| 2,8=>(4,0,L11)| 3,7=>(4,0,L12)| 3,8=>(4,0,L11)| 4,6=>(62,0,L13)| 4,7=>(4,0,L12)| 4,8=>(4,0,L11)| 5,6=>(62,0,L13)| 5,7=>(4,0,L12)| 5,8=>(4,0,L11)| 6,6=>(62,0,L13)| 6,7=>(4,0,p [7,3,37,28,122,26,123,56])| 7,6=>(62,0,p [3,30,7,39,37,434,123,778])| _,_=>(0,0,[])
 | 1,6=>Fb fun| 2,8=>(60,0,p [3,216,37,420,77,120,122,720,125,162,126,720])| 3,7=>(2,0,p [3,4,37,6,77,4,122,20,125,3,126,32])| 3,8=>(60,0,p [3,216,37,420,77,120,122,1368,125,162,126,720])| 4,7=>(2,0,p [37,2,122,22,123,12,125,3,126,40])| 4,8=>(2,0,p [37,6,77,4,122,50,123,20,125,5,126,32])| 5,7=>(1,0,p [37,1,122,20,126,23])| 5,8=>(6,10,p [37,38,77,2,122,130,123,120,126,46])| 6,7=>(1,0,p [37,1,122,20,126,23])| _,_=>(0,0,[])
 | 1,7=>Fb fun| 2,8=>(60,0,p [3,136,37,180,77,120,125,82,126,880])| 3,8=>(4,0,p [3,12,37,22,77,8,125,9,126,54])| 4,8=>(2,0,p [37,6,77,4,122,2,123,20,125,5,126,32])| 5,8=>(22,5,p [37,150,61,87,65,87,69,87,73,87,77,118,122,148,123,60])| _,_=>(0,0,[])
 | 1,8=>Fu 4 (p [3,10,37,20,61,9,65,9,69,9,73,9,77,16])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 2 L10
 | 2,5=>Fu 12 (p [3,1,7,23,61,75,81,27,85,27,89,27])
 | 2,6=>Fb fun| 2,9=>(60,0,p [3,372,9,60,61,180,77,60,125,174])| 2,10=>(12,6,p [3,76,37,2,41,10,61,40,125,25])| 3,8=>(1,0,p [3,5,37,1,57,1,61,2,77,1,125,3,126,5])| 3,9=>(16,0,p [3,74,9,16,57,16,61,64,93,16,125,51,126,78])| 3,10=>(420,600,p [3,1608,9,1200,57,840,61,1860,81,780,85,780,89,780,122,264,125,6])| 4,7=>(2,0,p [3,8,37,2,57,2,77,2,123,2,125,7,126,22])| 4,8=>(60,0,p [3,132,37,60,57,60,61,120,77,60,123,600,125,264,126,540])| 4,9=>(60,0,p [3,48,9,60,57,60,61,240,93,60,123,1440,125,306])| 5,7=>(2,3,p [9,4,122,8,123,26,126,30])| 5,8=>(2,3,p [9,2,37,2,122,24,123,40,125,3,126,22])| 6,7=>(4,5,p [37,6,57,2,122,24,123,48,126,60])| _,_=>(0,0,[])
 | 2,7=>Fb fun| 2,9=>(60,0,p [3,432,125,144])| 2,10=>(60,0,p [3,432,125,144])| 3,8=>(46,0,L41)| 3,9=>(46,0,L41)| 3,10=>(54,13,p [3,375,37,54,77,28,125,117])| 4,8=>(60,0,p [3,336,37,60,57,60,61,120,77,60,125,162,126,120])| 4,9=>(60,0,p [3,336,41,60,57,60,61,240,93,60,125,162])| 5,8=>(2,3,p [3,3,9,2,37,2,123,19,126,25])| _,_=>(0,0,[])
 | 2,8=>Fu 4 (p [3,15,9,8,61,16,93,12])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 2 (p [7,9])
 | 3,5=>Fb fun| 2,9=>(60,0,p [3,204,9,60,26,60,30,60,65,180,77,60,105,60,122,60,125,168,126,420])| 2,10=>(60,90,p [3,264,9,120,21,120,41,60,65,270,81,60,122,150,125,18])| 3,8=>(60,0,p [3,204,9,60,26,60,30,60,65,180,77,60,105,60,122,312,125,168,126,420])| 3,9=>(60,0,p [3,216,26,60,30,60,45,60,65,240,105,120,122,768,125,162,126,300])| 3,10=>(6,9,p [3,28,41,6,45,12,57,2,65,27,81,6,122,63])| 4,7=>(60,0,p [9,144,57,36,61,84,77,204,93,48,123,588,125,204,126,684])| 4,8=>(2,0,p [9,2,26,2,30,2,65,6,77,2,105,2,122,10,123,34,125,9,126,14])| 4,9=>(6,10,p [45,18,57,10,65,26,81,8,122,52,123,132,125,8])| 5,6=>(2,0,L56)| 5,7=>(6,11,p [37,10,57,8,61,4,122,78,123,102,126,58])| 5,8=>(60,132,p [9,144,26,18,30,18,65,60,122,1140,123,1668])| 6,6=>(2,0,L56)| 6,7=>(2,3,p [26,2,30,2,37,2,122,30,123,52])| 7,6=>(2,0,p [26,3,30,3,77,4,122,12,123,36])| _,_=>(0,0,[])
 | 3,6=>Fb fun| 2,9=>(1,0,p [3,5,37,1,57,1,65,2,77,3,125,2])| 2,10=>(60,72,p [3,348,9,60,26,36,30,36,37,24,65,168,125,24])| 3,8=>(26,0,p [3,110,37,26,57,52,65,52,77,78,125,49,126,48])| 3,9=>(26,0,p [3,110,9,22,37,4,57,52,65,100,77,52,105,26,125,49])| 3,10=>(25,18,p [3,113,9,57,26,9,30,9,57,18,65,114,105,30,125,21])| 4,7=>(60,0,p [3,216,37,60,57,120,65,120,77,180,125,132,126,300])| 4,8=>(60,0,p [3,186,37,60,57,120,65,120,77,180,125,147,126,450])| 4,9=>(2,0,p [3,4,9,3,57,3,65,9,77,3,105,3,123,9,125,6,126,12])| 5,7=>(26,5,p [3,6,9,12,37,46,57,20,77,100,126,416])| 5,8=>(34,61,p [3,8,37,54,57,48,65,28,123,538,126,326])| 6,7=>(38,9,p [3,2,37,76,57,38,77,134,123,46,126,608])| _,_=>(0,0,[])
 | 3,7=>Fu 6 (p [3,11,9,20,65,38,81,2,97,2,101,2,105,32,122,7])
 | 3,8=>Fu 24 (p [3,123,37,60])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 1 (p [61,16,122,16])
 | 4,5=>Fb fun| 2,9=>(60,0,p [3,228,9,60,69,300,77,60,113,60,122,300,125,186,126,360])| 2,10=>(60,90,p [3,264,9,180,69,330,85,60,97,60,109,60,122,330,125,18])| 3,8=>(60,0,p [3,72,9,120,57,300,69,240,77,120,122,156,125,84,126,480])| 3,9=>(60,0,p [3,96,49,120,57,300,69,360,113,120,122,708,125,72,126,240])| 3,10=>(6,9,p [3,1,9,18,57,29,69,33,85,6,97,6,109,6,123,69])| 4,7=>(6,0,p [3,6,37,14,57,28,69,8,77,14,125,8,126,66])| 4,8=>(1,0,p [9,2,57,5,69,4,77,2,122,5,123,6,125,2,126,8])| 4,9=>(1,1,p [49,2,57,5,69,5,122,9,123,14,125,1,126,3])| 5,6=>(62,39,p [3,87,37,243,57,191,77,51,126,749])| 5,7=>(4,3,p [37,12,57,16,77,6,122,10,123,18,126,52])| 5,8=>(60,72,p [37,144,57,276,69,72,122,660,123,1176])| 6,6=>(4,0,p [3,1,37,12,57,16,77,12,126,48])| 6,7=>(4,3,p [37,12,57,16,77,6,122,22,123,70])| 7,6=>(4,0,p [3,1,37,12,57,16,77,12,123,48])| _,_=>(0,0,[])
 | 4,6=>Fu 6 (p [3,8,9,28,57,14,69,36,113,28,122,26])
 | 4,7=>Fu 24 (p [3,99,37,144,57,12])
 | 4,8=>Fu 24 (p [3,123,37,60])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 (p [61,16,122,16])
 | 5,5=>Fb fun| 2,9=>(60,0,p [3,204,9,60,73,240,77,60,117,120,122,120,125,168,126,360])| 2,10=>(420,660,p [3,1860,9,1020,29,1140,73,1500,89,60,101,60,109,60,122,1740])| 3,8=>(420,0,p [3,600,9,960,57,1260,73,840,77,1260,125,690,126,3900])| 3,9=>(2,0,p [3,4,53,4,57,6,73,10,117,6,122,20,125,3,126,8])| 3,10=>(2,3,p [3,2,9,6,57,6,73,9,89,2,101,2,109,2,117,2,123,18])| 4,7=>(60,0,p [3,82,37,150,57,210,77,150,125,79,126,640])| 4,8=>(1,0,p [9,3,57,3,73,2,77,3,122,2,123,5,125,2,126,10])| 4,9=>(2,3,p [53,6,57,6,73,7,122,12,123,34,125,1,126,5])| 5,6=>(60,36,p [3,96,37,150,57,210,77,78,126,642])| 5,7=>(6,5,p [37,15,57,21,77,5,123,35,126,76])| 5,8=>(6,8,p [53,16,57,20,73,14,122,46,123,114])| 6,6=>(2,0,p [3,1,37,5,57,7,77,5,126,23])| 6,7=>(1,1,p [37,2,57,4,122,2,123,20])| 7,6=>(2,0,p [3,1,37,5,57,7,77,5,123,23])| _,_=>(0,0,[])
 | 5,6=>Fu 6 (p [3,8,9,34,57,2,73,30,117,34,122,14])
 | 5,7=>Fu 4 (p [3,17,37,20])
 | 5,8=>Fu 4 (p [3,21,37,4])
 | _,_=>Fu 0 []
private def m_1_rows : List K7TRow := [
⟨1,0,0,3,4,0,T,59,0,2,0,2,7,7,1,6,120,0,0,0,0,8,2,6,89,8,2,6,92,8,2,6,53⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,25,7,1,6,120,0,0,0,0,8,2,6,117,8,3,5,108,8,3,5,110⟩,
⟨1,0,0,3,8,0,T,55,0,2,0,2,7,7,1,6,120,8,2,6,49,0,0,0,0,8,2,6,92,8,2,6,92⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,22,7,1,6,120,8,2,6,120,0,0,0,0,8,3,5,108,8,3,5,110⟩,
⟨1,0,0,3,16,0,T,47,0,2,0,2,7,7,1,6,120,8,2,6,49,8,2,6,92,0,0,0,0,8,2,6,92⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,21,7,1,6,120,8,2,6,120,8,3,5,109,0,0,0,0,8,3,5,110⟩,
⟨1,0,0,3,32,0,T,31,0,2,0,2,7,7,1,6,120,8,2,6,49,8,2,6,92,8,2,6,92,0,0,0,0⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,24,7,1,6,120,8,2,6,120,8,3,5,108,8,3,5,108,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,6,0,6,93,7,1,6,117,7,2,5,102,7,3,4,84,7,3,4,84⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,3,6,1,5,92,0,0,0,0,0,0,0,0,7,1,6,72,7,1,6,73⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,3,6,1,5,92,0,0,0,0,7,1,6,74,0,0,0,0,7,1,6,71⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,3,6,1,5,92,0,0,0,0,7,1,6,74,7,1,6,71,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,3,6,1,5,92,7,1,6,70,0,0,0,0,0,0,0,0,7,1,6,75⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,3,6,1,5,92,7,1,6,70,0,0,0,0,7,1,6,75,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,3,6,1,5,92,7,1,6,70,7,1,6,75,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,65,0,0,0,0,6,1,5,57,6,1,5,59,6,1,5,59⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,65,6,1,5,57,0,0,0,0,6,1,5,59,6,1,5,59⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,65,6,1,5,57,6,1,5,59,0,0,0,0,6,1,5,59⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,65,6,1,5,57,6,1,5,59,6,1,5,59,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,3,0,0,0,0,7,1,6,100,7,2,5,85,7,2,5,85,7,2,5,88⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,51,6,0,6,26,6,0,6,43⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,50,0,0,0,0,6,0,6,30,6,0,6,40⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,36,6,0,6,43,0,0,0,0,6,0,6,41⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,50,6,0,6,29,6,0,6,41,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,36,5,0,5,28,5,0,5,37,5,0,5,20⟩,
⟨1,1,1,4,0,0,F,63,0,1,0,1,7,6,1,5,115,7,2,5,100,7,3,4,91,7,3,4,84,7,3,4,83⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,90,0,0,0,0,6,1,5,46,6,1,5,52,6,1,5,52⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,90,6,1,5,49,0,0,0,0,6,1,5,49,6,1,5,52⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,90,6,1,5,50,6,1,5,48,0,0,0,0,6,1,5,52⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,90,6,1,5,50,6,1,5,48,6,1,5,52,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,59,5,1,4,47,5,1,4,42,5,1,4,46,5,1,4,46⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,33,5,0,5,29,5,0,5,31,5,0,5,27⟩
]
private def m_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 4,0,0,true=>0| 4,0,0,false=>1| 8,0,0,true=>2| 8,0,0,false=>3| 16,0,0,true=>4| 16,0,0,false=>5| 32,0,0,true=>6| 32,0,0,false=>7| 1,0,0,false=>8| 12,0,0,false=>9| 20,0,0,false=>10| 36,0,0,false=>11| 24,0,0,false=>12| 40,0,0,false=>13| 48,0,0,false=>14| 5,0,0,false=>15| 9,0,0,false=>16| 17,0,0,false=>17| 33,0,0,false=>18| 2,0,1,false=>19| 6,0,1,false=>20| 10,0,1,false=>21| 18,0,1,false=>22| 34,0,1,false=>23| 3,0,1,false=>24| 0,1,0,false=>25| 4,1,0,false=>26| 8,1,0,false=>27| 16,1,0,false=>28| 32,1,0,false=>29| 1,1,0,false=>30| 2,1,2,false=>31| _,_,_,_=>0
private def m_1_hi : ℕ → List (ℕ × ℕ)| 0=>L108| 1=>L108| _=>[]
private def m_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,2,7=>L3| 1,2,9=>L109| 1,3,9=>L109| 1,4,9=>L109| 2,2,7=>L5| 2,2,8=>L5| 2,3,7=>L5| 2,3,10=>p [22,1,26,1,30,1,81,1,85,1,89,1,122,1,123,1,127,4]| 3,2,6=>L6| 3,2,7=>L6| 3,2,8=>L6| 3,3,6=>L6| 3,3,7=>L6| 3,3,10=>p [18,1,26,1,30,1,81,1,97,1,101,1,122,1,123,1,127,4]| 3,4,6=>L6| 4,2,5=>L7| 4,2,6=>L7| 4,2,7=>L7| 4,2,8=>L7| 4,3,5=>L7| 4,3,6=>L7| 4,3,7=>L7| 4,3,10=>p [18,1,22,1,30,1,85,1,97,1,109,1,122,1,123,1,127,4]| 4,4,5=>L7| 4,4,6=>L7| 4,5,5=>L7| 5,2,5=>L8| 5,2,6=>L8| 5,2,7=>L8| 5,2,8=>L8| 5,3,5=>L8| 5,3,6=>L8| 5,3,7=>L8| 5,3,10=>p [18,1,22,1,26,1,89,1,101,1,109,1,122,1,123,1,127,4]| 5,4,5=>L8| 5,4,6=>L8| 5,5,5=>L8| _,_,_=>[]
private def m_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [3,1,7,1])
 | 0,2=>Fu 4 (p [3,25])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 6 (p [3,65,7,53])
 | 1,5=>Fu 1 (p [7,22,37,27,77,65,122,91])
 | 1,6=>Fb fun| 2,8=>(60,0,p [3,828,37,1620,77,120,125,426,126,3000])| 3,7=>(2,0,p [3,30,37,54,77,4,125,13,126,88])| 3,8=>(26,0,p [3,302,37,702,77,52,125,213,126,1584])| 4,7=>(60,0,p [3,744,37,1620,77,120,125,468,126,3420])| 4,8=>(60,0,p [3,132,37,1620,77,120,123,2700,125,774,126,3780])| 5,7=>(4,7,p [37,108,77,6,123,84,126,310])| 5,8=>(1260,6776,p [3,924,37,48048,61,7252,65,7252,69,7252,73,7252,123,104804])| 6,7=>(6,7,p [37,162,77,16,123,570])| _,_=>(0,0,[])
 | 1,7=>Fu 1 (p [3,12,37,35,61,8,65,8,69,8,73,8,77,13])
 | 1,8=>Fu 1 (p [3,25,37,15,57,5])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 12 (p [3,149,7,39])
 | 2,5=>Fu 12 (p [3,8,7,93,61,388,81,136,85,136,89,136])
 | 2,6=>Fb fun| 2,9=>(60,0,p [3,1392,9,180,61,1020,77,180,93,1020,125,804,126,840])| 2,10=>(29,225,p [3,680,9,269,17,388,57,138,61,450,81,95,85,95,89,95])| 3,8=>(13,0,p [3,262,57,39,61,221,77,39,93,182,125,194,126,419])| 3,9=>(60,0,p [3,1164,9,180,61,1020,77,180,93,1020,122,1392,125,918,126,1980])| 4,7=>(2,0,p [3,26,9,6,77,40,123,64,125,37,126,100])| 4,8=>(2,0,p [3,6,9,6,61,34,77,6,93,34,123,164,125,47,126,66])| 4,9=>(6,40,p [9,36,57,22,61,80,122,68,123,724,125,90,126,198])| 5,7=>(1,10,p [9,3,122,28,123,97,126,60])| 5,8=>(1,10,p [9,3,122,68,123,167,125,5])| 6,7=>(4,37,p [37,6,57,6,122,136,123,616])| _,_=>(0,0,[])
 | 2,7=>Fb fun| 2,9=>(50,0,p [3,1558,57,150,77,560,125,471])| 2,10=>(60,240,p [3,1908,37,420,77,480,125,186])| 3,8=>(13,0,p [3,382,9,39,77,260,125,134,126,1])| 3,9=>(13,0,p [3,382,57,39,61,40,77,220,93,1,125,134])| 4,8=>(60,0,p [3,1392,9,180,77,1200,125,804,126,1860])| 4,9=>(60,0,p [3,1224,9,180,61,1020,77,180,93,1020,123,1680,125,888])| 5,8=>(17,168,p [3,131,9,51,77,4,123,2133])| _,_=>(0,0,[])
 | 2,8=>Fu 4 (p [3,77,41,12,61,80,93,80,122,100])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 24 (p [3,233,7,313])
 | 3,5=>Fb fun| 2,9=>(60,0,p [3,1062,9,90,26,150,30,120,45,30,65,1020,77,120,105,660,125,819,126,1710])| 2,10=>(24,185,p [3,522,9,144,21,298,26,24,41,140,65,367,81,48,97,24,105,38,122,127])| 3,8=>(4,0,p [3,66,9,20,26,4,61,2,65,68,77,18,91,4,93,2,105,44,122,82,125,55,126,120])| 3,9=>(1,0,p [3,16,9,5,26,1,65,18,77,4,91,1,93,1,105,11,122,49,123,3,125,14,126,29])| 4,7=>(2,0,p [3,8,9,10,26,1,41,2,61,2,65,12,77,32,93,2,123,118,125,39,126,84])| 4,8=>(2,0,p [9,12,26,1,61,2,65,12,77,32,93,2,122,44,123,158,125,43,126,84])| 4,9=>(4,34,p [9,58,26,2,65,58,81,8,122,116,123,422,125,35,126,92])| 5,6=>(6,8,p [9,36,26,3,77,86,122,134,123,44,126,514])| 5,7=>(4,36,p [37,9,41,19,61,11,73,4,122,246,123,353,125,3,126,190])| 5,8=>(4,34,p [9,24,26,2,65,24,122,324,123,590,125,35])| 6,6=>(6,14,p [26,21,30,18,77,38,122,122,123,140,126,490])| 6,7=>(2,17,p [26,1,37,12,122,130,123,272])| 7,6=>(2,0,p [26,7,30,6,122,50,123,50,126,154])| _,_=>(0,0,[])
 | 3,6=>Fb fun| 2,9=>(6,0,p [3,146,37,36,57,54,65,38,77,64,105,38,108,6,125,56])| 2,10=>(6,35,p [3,153,45,71,57,19,65,73,77,30,105,2,108,6])| 3,8=>(13,0,p [3,272,45,91,57,104,65,78,77,234,125,137,126,200])| 3,9=>(13,0,p [3,254,9,127,18,18,57,32,65,296,77,34,105,236,125,128])| 4,7=>(4,0,p [3,62,18,16,37,26,57,2,77,70,125,37,126,164])| 4,8=>(4,0,p [3,51,9,39,18,11,65,24,77,83,125,48,126,193])| 4,9=>(60,0,p [3,456,9,660,18,120,65,1440,77,120,105,1200,123,3360,125,912])| 5,7=>(6,5,p [9,6,18,24,37,36,77,98,123,44,126,490])| 5,8=>(2,17,p [18,8,45,14,65,12,77,2,122,10,123,258])| 6,7=>(6,5,p [18,27,26,3,37,36,77,92,123,540])| _,_=>(0,0,[])
 | 3,7=>Fu 12 (p [3,125,9,136,18,22,65,340,97,52,101,64,105,268,122,192])
 | 3,8=>Fu 12 (p [3,313,18,54,26,6,37,44])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fb fun| 2,9=>(225,1120,L174)| 2,10=>(24,170,p [3,589,7,119])| 3,8=>(29,0,L176)| 3,9=>(2,0,L177)| 4,7=>(25,0,L178)| 4,8=>(25,0,L179)| 4,9=>(60,0,p [3,72,65,2760,123,4200,125,1104])| 5,6=>(1,0,p [26,16,122,24,125,4,126,92])| 5,7=>(1,0,p [61,12,65,12,73,12,122,72,123,72,125,18,126,12])| 5,8=>(1,0,p [61,12,65,12,69,12,73,12,122,72,123,72,125,18])| 6,5=>(4,0,L184)| 6,6=>(1,6,p [37,12,122,48,123,60,126,48])| 6,7=>(1,8,p [7,4,122,84,123,116])| 7,5=>(4,0,L184)| 7,6=>(1,0,p [122,24,123,24,126,60])| 8,5=>(4,0,L184)| _,_=>(0,0,[])
 | 4,5=>Fb fun| 2,9=>(60,0,p [3,972,9,300,18,60,22,60,30,60,69,960,77,300,113,420,122,360,125,804,126,2100])| 2,10=>(420,3270,p [3,9540,9,4080,18,420,22,420,25,2040,30,420,69,7050,85,1500,97,1500,109,1500,122,6750])| 3,8=>(420,0,p [3,3810,9,3870,37,420,57,4620,69,4950,77,4290,113,1170,125,3930,126,18660])| 3,9=>(6,0,p [3,58,9,72,37,6,57,66,69,122,77,10,113,68,122,294,125,46,126,164])| 4,7=>(60,0,p [3,506,37,690,57,750,77,690,125,497,126,3320])| 4,8=>(2,0,p [9,24,37,2,57,22,69,18,77,26,122,16,123,74,125,25,126,100])| 4,9=>(2,13,p [37,2,49,24,57,22,69,31,122,64,123,213,125,12])| 5,6=>(54,210,p [3,493,37,621,57,675,77,201,126,3203])| 5,7=>(6,37,p [9,10,37,64,57,70,123,296,126,356])| 5,8=>(60,456,p [9,912,57,528,69,468,122,2700,123,6396])| 6,6=>(2,0,p [3,4,37,23,57,25,77,23,126,129])| 6,7=>(4,23,p [37,46,57,50,122,56,123,428])| 7,6=>(1,0,p [3,2,57,24,126,76])| _,_=>(0,0,[])
 | 4,6=>Fu 12 (p [3,1,9,188,49,188,69,364,85,88,97,88,109,88,113,376,122,192])
 | 4,7=>Fu 2 (p [3,43,37,44])
 | 4,8=>Fu 2 (p [3,53,37,4])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 2,9=>(225,1120,L174)| 2,10=>(24,170,p [3,589,7,119])| 3,8=>(29,0,p [3,436,61,8,65,8,69,8,73,1294,81,8,85,8,97,8,125,333,126,16])| 3,9=>(2,0,L177)| 4,7=>(200,0,p [3,1306,61,1860,65,1860,69,1860,77,50,81,1860,85,1860,93,50,97,1860,105,50,113,50,123,2540,125,3047,126,3770])| 4,8=>(150,0,p [3,416,61,1405,65,1405,69,1405,73,25,81,1380,85,1380,93,50,97,1380,105,50,113,50,123,4730,125,2567,126,2810])| 4,9=>(60,30,p [3,78,65,2610,81,60,109,60,123,4170,125,1041])| 5,6=>(2,1,p [30,30,122,46,125,5,126,182])| 5,7=>(60,30,p [61,732,65,732,69,732,73,672,122,4308,123,4164,125,966,126,60])| 5,8=>(60,30,p [61,708,65,708,69,708,73,708,122,4332,123,4296,125,984])| 6,5=>(4,0,L184)| 6,6=>(2,11,p [37,20,122,86,123,110,126,102])| 6,7=>(6,43,p [7,20,122,504,123,676])| 7,5=>(4,0,L184)| 7,6=>(1,0,p [122,24,123,24,126,60])| 8,5=>(4,0,L184)| _,_=>(0,0,[])
 | 5,5=>Fb fun| 2,9=>(60,0,p [3,1008,9,360,73,960,77,360,117,420,122,840,125,846,126,2160])| 2,10=>(420,3405,p [3,9720,9,4890,29,2760,73,7185,89,1350,101,1350,109,1350,122,9855])| 3,8=>(4,0,p [3,30,9,50,57,54,73,36,77,52,125,35,126,198])| 3,9=>(6,0,p [3,50,9,72,57,84,73,82,77,50,117,28,122,306,125,50,126,244])| 4,7=>(2,0,p [3,16,37,21,57,31,77,23,125,17,126,115])| 4,8=>(2,0,p [9,26,57,26,73,18,77,26,122,30,123,74,125,25,126,100])| 4,9=>(2,13,p [53,24,57,28,73,31,122,76,123,213,125,12])| 5,6=>(27,93,p [3,211,37,297,57,405,77,111,126,1685])| 5,7=>(4,25,p [9,8,37,38,57,58,122,26,123,204,126,232])| 5,8=>(60,456,p [9,852,57,708,73,408,122,3060,123,6456])| 6,6=>(2,0,p [3,3,37,21,57,31,77,23,126,133])| 6,7=>(4,23,p [37,42,57,62,122,80,123,428])| 7,6=>(2,0,p [3,3,57,52,126,156])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 2,9=>(60,0,p [3,1336,37,360,57,600,73,280,77,680,117,100,125,382])| 2,10=>(6,31,p [3,148,37,5,53,31,57,60,73,80,77,16])| 3,8=>(1,0,p [3,19,53,6,57,14,73,9,77,13,125,6,126,4])| 3,9=>(1,0,p [3,19,37,6,57,14,73,13,77,3,117,10,125,6])| 4,7=>(2,0,p [3,32,37,21,57,31,77,23,125,9,126,35])| 4,8=>(60,0,p [3,858,53,720,57,840,73,540,77,780,125,321,126,930])| 4,9=>(60,0,p [3,828,53,720,57,840,73,1320,117,780,123,300,125,336])| 5,7=>(96,269,p [3,1324,37,1008,57,1488,77,566,126,3278])| 5,8=>(26,107,p [3,222,37,234,53,78,57,364,77,124,123,1600])| 6,7=>(16,0,p [3,131,37,168,57,248,77,184,123,636])| _,_=>(0,0,[])
 | 5,7=>Fu 4 (p [3,85,37,88,57,12])
 | 5,8=>Fu 4 (p [3,105,37,20])
 | _,_=>Fu 0 []
private def m_2_rows : List K7TRow := [
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,6,0,6,56,7,1,6,53,7,2,5,47,7,3,4,42,7,3,4,42⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,0,6,1,5,25,0,0,0,0,0,0,0,0,7,1,6,48,7,1,6,48⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,0,6,1,5,25,0,0,0,0,7,1,6,48,0,0,0,0,7,1,6,48⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,0,6,1,5,25,0,0,0,0,7,1,6,48,7,1,6,48,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,0,6,1,5,25,7,1,6,45,0,0,0,0,0,0,0,0,7,1,6,50⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,0,6,1,5,25,7,1,6,45,0,0,0,0,7,1,6,50,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,0,6,1,5,25,7,1,6,45,7,1,6,50,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,27,0,0,0,0,6,1,5,31,6,1,5,31,6,1,5,31⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,27,6,1,5,31,0,0,0,0,6,1,5,31,6,1,5,31⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,27,6,1,5,31,6,1,5,31,0,0,0,0,6,1,5,31⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,27,6,1,5,31,6,1,5,31,6,1,5,31,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,0,0,0,0,0,7,1,6,57,7,2,5,38,7,2,5,42,7,2,5,43⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,18,6,0,6,18,6,0,6,24⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,26,0,0,0,0,6,0,6,16,6,0,6,18⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,22,6,0,6,18,0,0,0,0,6,0,6,20⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,18,6,0,6,18,6,0,6,24,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,14,5,0,5,15,5,0,5,16,5,0,5,15⟩,
⟨1,1,1,3,0,0,T,63,0,1,0,1,59,6,1,5,46,7,2,5,10,7,2,5,14,7,2,5,26,7,2,5,25⟩,
⟨1,1,1,4,0,0,F,63,0,1,0,1,0,6,1,5,51,7,2,5,57,7,3,4,47,7,3,4,42,7,3,4,43⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,29,0,0,0,0,6,1,5,30,6,1,5,31,6,1,5,31⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,24,6,1,5,35,0,0,0,0,6,1,5,31,6,1,5,31⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,25,6,1,5,35,6,1,5,30,0,0,0,0,6,1,5,31⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,25,6,1,5,35,6,1,5,30,6,1,5,31,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,24,5,1,4,22,5,1,4,28,5,1,4,23,5,1,4,23⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,14,5,0,5,16,5,0,5,14,5,0,5,16⟩
]
private def m_2_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 1,0,0,false=>0| 12,0,0,false=>1| 20,0,0,false=>2| 36,0,0,false=>3| 24,0,0,false=>4| 40,0,0,false=>5| 48,0,0,false=>6| 5,0,0,false=>7| 9,0,0,false=>8| 17,0,0,false=>9| 33,0,0,false=>10| 2,0,1,false=>11| 6,0,1,false=>12| 10,0,1,false=>13| 18,0,1,false=>14| 34,0,1,false=>15| 3,0,1,false=>16| 0,1,0,true=>17| 0,1,0,false=>18| 4,1,0,false=>19| 8,1,0,false=>20| 16,1,0,false=>21| 32,1,0,false=>22| 1,1,0,false=>23| 2,1,2,false=>24| _,_,_,_=>0
private def m_2_hi : ℕ → List (ℕ × ℕ)| 0=>L108| 1=>L108| _=>[]
private def m_2_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,2,7=>L3| 2,2,7=>L5| 2,2,8=>L5| 2,3,7=>L5| 3,2,6=>L6| 3,2,7=>L6| 3,2,8=>L6| 3,3,6=>L6| 3,3,7=>L6| 3,4,6=>L6| 4,2,5=>L7| 4,2,6=>L7| 4,2,7=>L7| 4,2,8=>L7| 4,3,5=>L7| 4,3,6=>L7| 4,3,7=>L7| 4,4,5=>L7| 4,4,6=>L7| 4,5,5=>L7| 5,2,5=>L8| 5,2,6=>L8| 5,2,7=>L8| 5,2,8=>L8| 5,3,5=>L8| 5,3,6=>L8| 5,3,7=>L8| 5,4,5=>L8| 5,4,6=>L8| 5,5,5=>L8| _,_,_=>[]
private def m_2_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 6 (p [7,1,121,350])
 | 0,2=>Fu 6 (p [7,61,121,110])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 1 (p [3,6,7,2])
 | 1,5=>Fu 2 (p [7,11,13,42,61,4,65,4,69,4,73,4])
 | 1,6=>Fb fun| 2,8=>(6,0,p [3,86,65,12,69,12,73,12,125,38,126,32])| 2,9=>(284,915,p [3,4006,7,136,37,917,65,570,69,570,73,570,92,503])| 3,7=>(1260,0,p [3,16660,65,2520,125,8680,126,18760])| 3,8=>(13,0,p [3,161,65,26,69,26,73,26,125,95,126,196])| 3,9=>(53,168,p [3,641,9,93,37,193,61,21,65,224,69,224,73,224,77,47])| 4,7=>(120,0,p [3,1086,65,180,93,300,97,150,101,150,109,150,125,927,126,3300])| 4,8=>(2,0,p [3,4,61,18,65,18,69,18,73,18,77,10,123,32,125,11,126,4])| 4,9=>(391,1597,p [3,3502,7,309,37,1600,65,1117,69,1117,73,1117,123,7731])| 5,7=>(2,5,p [65,10,122,10,123,108,125,12,126,38])| 5,8=>(1,3,p [7,1,61,8,65,8,69,8,73,8,123,33])| 6,7=>(6,29,p [7,7,65,39,122,30,123,327,126,86])| _,_=>(0,0,[])
 | 1,7=>Fu 1 (p [3,4,61,3,65,5,69,5,73,22,77,5])
 | 1,8=>Fu 24 (p [3,279,73,108,77,120])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 6 (p [3,38,7,6])
 | 2,5=>Fu 6 (p [7,32,61,130,81,28,85,28,89,28,122,102])
 | 2,6=>Fb fun| 2,9=>(60,0,p [3,504,9,120,41,660,57,60,61,480,77,120,93,420,125,408,126,960])| 2,10=>(60,0,p [3,528,15,180,41,780,57,60,61,1320,93,540,122,480,125,396])| 3,8=>(11,0,p [3,70,9,86,41,44,77,86,125,74,126,365])| 3,9=>(60,0,p [3,528,41,780,57,60,61,600,93,540,122,1704,125,396,126,720])| 3,10=>(17,63,p [3,168,9,126,15,71,41,112,61,374,93,27,122,617])| 4,7=>(60,0,p [3,108,9,240,123,900,125,306,126,2460])| 4,8=>(4,0,p [9,38,41,16,77,38,122,14,123,134,125,43,126,126])| 4,9=>(1,1,p [41,14,61,8,93,7,122,26,123,59,125,9])| 5,7=>(1,0,p [53,4,122,27,126,53])| 5,8=>(2,9,p [9,18,41,8,122,94,123,84,125,3,126,64])| 6,7=>(1,0,p [53,4,122,27,126,53])| _,_=>(0,0,[])
 | 2,7=>Fu 1260 (p [3,3430,9,15190,61,10150,81,10920,85,10920,89,10920,93,10150,122,59220])
 | 2,8=>Fu 6 (p [3,77,9,29,61,5,93,5,122,78])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 1 (p [7,12])
 | 3,5=>Fb fun| 2,9=>(60,0,p [3,408,65,600,105,60,122,480,125,306,126,1200])| 2,10=>(48,159,p [3,440,7,58,9,96,15,151,65,963,122,479])| 3,8=>(60,0,p [3,384,65,540,122,372,125,288,126,1320])| 3,9=>(60,0,p [3,384,65,540,122,1692,125,288,126,1320])| 3,10=>(12,51,p [3,80,7,22,9,24,15,34,65,207,122,125,123,180])| 4,7=>(60,0,p [3,228,123,780,125,366,126,1860])| 4,8=>(1,0,p [65,9,122,3,123,32,125,8,126,22])| 4,9=>(24,108,p [7,81,122,546,123,1200,125,30,126,312])| 5,6=>(2,0,p [3,3,126,82])| 5,7=>(1,0,p [122,29,126,47])| 5,8=>(1,2,p [7,1,65,5,122,33,123,40,125,5,126,20])| 6,6=>(2,0,p [3,3,126,82])| 6,7=>(1,0,p [65,9,122,29,123,38])| 7,6=>(2,0,p [3,3,123,82])| _,_=>(0,0,[])
 | 3,6=>Fu 1260 (p [3,1400,9,13580,65,24920,81,6720,97,4200,101,4200,105,13580,122,41580])
 | 3,7=>Fu 6 (p [3,49,37,23,57,32,65,63,77,23,108,12])
 | 3,8=>Fu 27 (p [3,334,55,54,57,240,71,54])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fb fun| 2,9=>(225,560,L286)| 2,10=>(420,1486,p [3,5153,7,1039])| 3,8=>(58,0,L176)| 3,9=>(4,0,p [3,30,65,2,73,88,85,2,101,2,125,23])| 3,10=>(6,20,p [3,60,7,10,85,28,101,28,125,2])| 4,7=>(50,0,L178)| 4,8=>(50,0,L179)| 4,9=>(60,0,p [3,36,65,460,73,460,85,460,101,460,123,1640,125,552])| 5,6=>(1,0,p [122,12,126,42])| 5,7=>(1,0,p [73,15,81,15,122,42,123,9,125,6,126,15])| 5,8=>(1,0,p [73,30,122,42,123,24,125,6])| 6,5=>(24,0,p [3,45,126,828])| 6,6=>(1,0,p [122,12,126,42])| 6,7=>(1,4,p [7,2,73,16,122,42,123,40,126,2])| 7,5=>(24,0,p [3,45,126,828])| 7,6=>(1,0,p [122,12,123,42])| 8,5=>(24,0,p [3,45,123,828])| _,_=>(0,0,[])
 | 4,5=>Fb fun| 2,9=>(60,0,p [3,264,122,720,125,198,126,1860])| 2,10=>(420,1380,p [3,3680,9,3360,15,1120,69,8280,113,600,122,4960])| 3,8=>(13,0,p [3,63,125,40,126,374])| 3,9=>(6,0,p [3,8,122,96,123,92,125,29,126,186])| 3,10=>(136,550,p [3,396,7,4,9,1088,15,507,69,2566,123,3212])| 4,7=>(60,0,p [3,332,125,164,126,1520])| 4,8=>(60,0,p [3,96,123,840,125,282,126,1860])| 4,9=>(6,14,p [9,28,69,14,122,110,123,188,125,19,126,144])| 5,6=>(1,0,p [3,4,126,26])| 5,7=>(4,0,p [3,3,126,156])| 5,8=>(2,0,p [122,28,123,44,125,11,126,62])| 6,6=>(1,0,p [3,4,126,26])| 6,7=>(4,0,p [3,3,123,156])| 7,6=>(1,0,p [3,4,123,26])| _,_=>(0,0,[])
 | 4,6=>Fu 1 (p [3,4,9,12,69,12,85,2,113,12,122,16])
 | 4,7=>Fu 60 (p [3,592,37,152,47,120,55,120,57,680,77,152])
 | 4,8=>Fu 27 (p [3,334,47,54,55,54,57,240])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 2,9=>(225,560,L286)| 2,10=>(420,1486,p [3,5153,7,1039])| 3,8=>(232,0,p [3,1804,7,58,61,48,65,48,69,48,73,4922,81,48,85,48,97,48,125,1389,126,96])| 3,9=>(4,0,p [3,31,7,1,65,3,73,83,85,3,101,3,125,24])| 3,10=>(108,344,p [3,1095,7,199,85,511,101,511,125,89])| 4,7=>(200,0,p [3,644,7,50,61,890,65,890,69,890,81,890,85,890,97,890,123,2010,125,1653,126,1780])| 4,8=>(200,0,p [3,288,7,50,61,890,65,890,69,890,81,890,85,890,97,890,123,3790,125,1831,126,1780])| 4,9=>(60,0,p [3,33,7,15,65,445,73,445,85,445,101,445,123,1760,125,576])| 5,6=>(4,0,p [7,1,122,58,126,168])| 5,7=>(4,0,p [7,1,61,57,97,57,122,172,123,51,125,27,126,57])| 5,8=>(4,0,p [7,1,73,114,122,172,123,108,125,27])| 6,5=>(60,0,p [3,103,7,15,126,2108])| 6,6=>(4,0,p [7,1,122,58,126,168])| 6,7=>(2,9,p [7,5,73,27,122,86,123,90,126,3])| 7,5=>(60,0,p [3,103,7,15,126,2108])| 7,6=>(4,0,p [7,1,122,58,123,168])| 8,5=>(60,0,p [3,103,7,15,123,2108])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 2,9=>(60,0,p [3,288,122,900,125,216,126,1860])| 2,10=>(6,21,p [3,56,9,48,15,16,73,117,117,6,122,85])| 3,8=>(13,0,p [3,64,125,46,126,395])| 3,9=>(6,0,p [3,4,45,6,122,108,123,112,125,31,126,186])| 3,10=>(164,734,p [3,448,7,52,9,1312,15,589,73,2882,123,4528])| 4,7=>(60,0,p [3,312,7,15,15,15,125,174,126,1620])| 4,8=>(60,0,p [3,48,49,60,123,1080,125,306,126,1860])| 4,9=>(2,6,p [9,12,45,2,73,6,122,42,123,68,125,5,126,44])| 5,6=>(12,0,p [3,43,7,3,15,3,126,332])| 5,7=>(24,0,p [3,3,7,6,15,6,126,996])| 5,8=>(2,0,p [45,2,122,36,123,44,125,11,126,62])| 6,6=>(12,0,p [3,43,7,3,15,3,126,332])| 6,7=>(24,0,p [3,3,7,6,15,6,123,996])| 7,6=>(12,0,p [3,43,7,3,15,3,123,332])| _,_=>(0,0,[])
 | 5,6=>Fu 1260 (p [3,4480,9,16240,73,14980,89,3360,101,840,109,840,117,14980,122,22680])
 | 5,7=>Fu 60 (p [3,592,37,212,47,120,57,620,71,120,77,152])
 | 5,8=>Fu 27 (p [3,334,47,54,57,240,71,54])
 | _,_=>Fu 0 []
private def m_3_rows : List K7TRow := [
⟨1,0,0,3,1,0,T,62,0,0,0,0,0,6,0,6,120,7,1,6,96,7,2,5,18,7,2,5,64,7,2,5,62⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,6,0,6,106,7,1,6,103,7,2,5,100,7,3,4,85,7,3,4,86⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,6,6,1,5,59,0,0,0,0,0,0,0,0,7,1,6,88,7,1,6,88⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,6,6,1,5,59,0,0,0,0,7,1,6,88,0,0,0,0,7,1,6,88⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,6,6,1,5,59,0,0,0,0,7,1,6,88,7,1,6,88,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,7,6,1,5,59,7,1,6,75,0,0,0,0,0,0,0,0,7,1,6,99⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,13,6,1,5,59,7,1,6,75,0,0,0,0,7,1,6,93,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,7,6,1,5,59,7,1,6,75,7,1,6,100,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,60,0,0,0,0,6,1,5,63,6,1,5,59,6,1,5,58⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,60,6,1,5,63,0,0,0,0,6,1,5,59,6,1,5,58⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,60,6,1,5,63,6,1,5,59,0,0,0,0,6,1,5,58⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,60,6,1,5,63,6,1,5,58,6,1,5,59,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,26,0,0,0,0,7,1,6,89,7,2,5,83,7,2,5,82,7,2,5,81⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,53,6,0,6,32,6,0,6,35⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,39,0,0,0,0,6,0,6,46,6,0,6,35⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,38,6,0,6,51,0,0,0,0,6,0,6,31⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,38,6,0,6,44,6,0,6,38,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,35,5,0,5,31,5,0,5,28,5,0,5,27⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,66,0,0,0,0,6,1,5,58,6,1,5,58,6,1,5,58⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,63,6,1,5,61,0,0,0,0,6,1,5,58,6,1,5,58⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,65,6,1,5,61,6,1,5,56,0,0,0,0,6,1,5,58⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,65,6,1,5,61,6,1,5,56,6,1,5,58,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,55,5,1,4,50,5,1,4,43,5,1,4,45,5,1,4,47⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,35,5,0,5,32,5,0,5,28,5,0,5,26⟩
]
private def m_3_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 1,0,0,true=>0| 1,0,0,false=>1| 12,0,0,false=>2| 20,0,0,false=>3| 36,0,0,false=>4| 24,0,0,false=>5| 40,0,0,false=>6| 48,0,0,false=>7| 5,0,0,false=>8| 9,0,0,false=>9| 17,0,0,false=>10| 33,0,0,false=>11| 2,0,1,false=>12| 6,0,1,false=>13| 10,0,1,false=>14| 18,0,1,false=>15| 34,0,1,false=>16| 3,0,1,false=>17| 4,1,0,false=>18| 8,1,0,false=>19| 16,1,0,false=>20| 32,1,0,false=>21| 1,1,0,false=>22| 2,1,2,false=>23| _,_,_,_=>0
private def m_3_hi : ℕ → List (ℕ × ℕ)| 0=>L108| 1=>L108| _=>[]
private def m_3_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,2,7=>L3| 2,2,7=>L5| 2,2,8=>L5| 2,3,7=>L5| 3,2,6=>L6| 3,2,7=>L6| 3,2,8=>L6| 3,3,6=>L6| 3,3,7=>L6| 3,4,6=>L6| 4,2,6=>L7| 4,2,7=>L7| 4,2,8=>L7| 4,3,6=>L7| 4,3,7=>L7| 4,4,6=>L7| 5,2,6=>L8| 5,2,7=>L8| 5,2,8=>L8| 5,3,6=>L8| 5,3,7=>L8| 5,4,6=>L8| _,_,_=>[]
private def m_3_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 49 (p [3,97,15,135,57,346])
 | 0,2=>Fu 2 (p [3,13])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 6 (p [3,68,7,42])
 | 1,5=>Fu 1260 (p [3,5600,7,2520,13,58800])
 | 1,6=>Fb fun| 2,8=>(1260,0,p [3,28504,7,2100,65,1260,69,1260,73,1260,121,17640,125,14098,126,43960])| 2,9=>(420,1780,p [3,7228,37,6170,61,4390,65,4810,69,4810,73,4810,77,510,121,5880,125,81])| 3,7=>(1260,0,p [3,25480,121,17640,125,12460,126,56560])| 3,8=>(26,0,p [3,480,7,26,65,78,69,26,73,26,121,364,125,319,126,1344])| 3,9=>(144,376,p [3,1948,9,752,37,1610,61,1986,65,2130,69,2130,73,2130,77,890,121,2016,125,521])| 4,7=>(60,0,p [3,976,121,840,125,712,126,3880])| 4,8=>(2,0,p [61,31,65,33,69,33,73,33,77,21,121,28,123,56,125,14,126,33])| 4,9=>(65,346,p [3,551,37,698,61,671,65,736,69,736,73,736,121,910,123,2499])| 5,7=>(1260,0,L355)| 5,8=>(60,168,p [61,870,65,1050,69,930,73,930,77,522,121,840,123,2562])| 6,7=>(1260,0,L355)| _,_=>(0,0,[])
 | 1,7=>Fu 12 (p [3,155,61,89,65,125,69,101,73,101,77,236,121,168])
 | 1,8=>Fu 6 (p [3,155,77,16,121,84])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 6 (p [3,72,7,28])
 | 2,5=>Fu 6 (p [3,56,17,42,61,156,77,12])
 | 2,6=>Fb fun| 2,9=>(1,0,p [3,21,9,10,61,24,93,14,125,9])| 2,10=>(27,128,p [3,568,15,56,41,297,57,27,61,670,93,95])| 3,8=>(13,0,p [3,176,61,182,93,182,125,94,126,459])| 3,9=>(1,0,p [3,18,9,11,57,1,61,26,93,13,125,11,126,14])| 3,10=>(6,32,p [3,112,15,32,41,66,57,6,61,220,93,14,122,32])| 4,7=>(60,0,p [3,836,77,840,125,422,126,2840])| 4,8=>(60,0,p [3,432,61,840,93,840,123,1200,125,624,126,2820])| 4,9=>(1,7,p [3,3,9,11,61,11,123,109,125,4])| 5,7=>(32,39,p [3,130,77,370,126,2562])| 5,8=>(1,7,p [122,6,123,131])| 6,7=>(24,0,p [3,39,77,336,126,1980])| _,_=>(0,0,[])
 | 2,7=>Fu 12 (p [3,166,61,168,81,33,85,33,89,33,93,305])
 | 2,8=>Fu 1 (p [3,26])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 12 (p [3,155,7,17])
 | 3,5=>Fb fun| 2,9=>(60,0,p [3,972,9,60,18,240,65,1080,105,180,117,60,122,1200,125,744,126,2280])| 2,10=>(23,165,p [3,440,9,330,15,27,18,84,21,286,65,499,97,8,101,31,105,46,122,225])| 3,8=>(50,0,p [3,696,65,610,69,110,73,110,77,20,113,90,117,130,122,1308,125,577,126,2300])| 3,9=>(60,0,p [3,984,18,240,65,1020,105,120,117,60,122,4272,125,738,126,2340])| 3,10=>(1,9,p [3,10,9,16,21,10,65,15,97,4,101,4,117,1,123,44])| 4,7=>(2,0,p [61,20,69,7,73,7,93,14,109,17,113,10,117,10,122,25,123,9,125,15,126,136])| 4,8=>(60,0,p [65,732,69,132,73,132,77,24,113,108,117,156,122,1548,123,4176,125,1110,126,2760])| 4,9=>(1260,15540,p [7,1960,9,18900,65,9240,97,2520,101,2520,122,30100,123,158340])| 5,6=>(1,0,p [126,100])| 5,7=>(4,25,p [69,8,73,8,77,2,113,16,122,182,123,234,126,232])| 5,8=>(420,3540,p [69,30,73,30,92,60,109,750,122,34440,123,55350])| 6,6=>(1,0,p [126,100])| 6,7=>(4,25,p [77,18,122,182,123,250,126,232])| 7,6=>(1,0,p [126,100])| _,_=>(0,0,[])
 | 3,6=>Fu 1 (p [3,7,9,9,65,26,105,44,109,2,122,74])
 | 3,7=>Fu 420 (p [3,6660,9,1620,65,2760,77,6000,105,6600,108,5040])
 | 3,8=>Fu 6 (p [3,152,30,72,51,72])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 1 (p [61,45,77,40,122,75])
 | 4,5=>Fb fun| 2,9=>(60,0,p [3,624,69,180,113,60,122,60,125,468,126,3300])| 2,10=>(60,420,p [3,1146,9,780,15,309,69,2202])| 3,8=>(13,0,p [3,158,69,39,113,13,125,90,126,601])| 3,9=>(6,0,p [3,40,69,18,113,6,122,126,123,112,125,58,126,330])| 3,10=>(68,494,p [3,780,7,12,9,884,15,467,69,2462,123,1680])| 4,7=>(60,0,p [3,752,77,60,125,404,126,2840])| 4,8=>(60,0,p [3,336,69,180,113,60,123,1440,125,612,126,3300])| 4,9=>(1,2,p [49,3,69,4,122,23,123,111,125,11])| 5,6=>(4,6,p [3,41,126,200])| 5,7=>(4,3,p [3,10,77,6,126,306])| 5,8=>(4,10,p [15,2,122,84,123,438,125,29])| 6,6=>(2,0,p [3,15,126,110])| 6,7=>(1,0,p [3,1,77,3,126,78])| 7,6=>(2,0,p [3,15,126,110])| _,_=>(0,0,[])
 | 4,6=>Fu 60 (p [3,468,9,948,69,1128,85,168,113,1932,122,204])
 | 4,7=>Fu 1 (p [3,21,30,5,47,5,57,19,77,1])
 | 4,8=>Fu 12 (p [3,307,30,60,47,60,57,75])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 (p [61,47,77,39,122,83])
 | 5,5=>Fb fun| 2,9=>(60,0,p [3,696,73,300,125,492,126,3060])| 2,10=>(12,69,p [3,198,7,2,9,132,15,81,73,447])| 3,8=>(2,0,p [3,26,73,10,125,15,126,88])| 3,9=>(6,0,p [3,56,73,30,122,144,123,56,125,56,126,318])| 3,10=>(68,518,p [3,868,7,96,9,748,15,455,73,2390,123,1540])| 4,7=>(60,0,p [3,776,73,300,125,452,126,2660])| 4,8=>(60,0,p [3,348,73,300,123,1620,125,666,126,3180])| 4,9=>(1,0,p [73,5,122,24,123,109,125,14])| 5,6=>(12,30,p [3,139,126,596])| 5,7=>(32,9,p [3,30,77,142,126,2526])| 5,8=>(4,18,p [15,4,122,96,123,438,125,11])| 6,6=>(1,0,p [3,7,126,58])| 6,7=>(24,0,p [3,9,77,120,126,1908])| 7,6=>(1,0,p [3,7,126,58])| _,_=>(0,0,[])
 | 5,6=>Fu 60 (p [3,324,9,1104,73,1404,89,444,117,2016,122,372])
 | 5,7=>Fu 60 (p [3,1228,47,660,51,660,57,688,77,248])
 | 5,8=>Fu 27 (p [3,685,47,297,51,297,57,24])
 | _,_=>Fu 0 []
private def m_4_rows : List K7TRow := [
⟨2,0,0,2,12,0,F,51,0,1,0,1,1,6,1,5,16,0,0,0,0,0,0,0,0,7,1,6,16,7,1,6,16⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,1,6,1,5,16,0,0,0,0,7,1,6,16,0,0,0,0,7,1,6,16⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,1,6,1,5,16,0,0,0,0,7,1,6,16,7,1,6,16,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,1,6,1,5,16,7,1,6,16,0,0,0,0,0,0,0,0,7,1,6,16⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,1,6,1,5,16,7,1,6,16,0,0,0,0,7,1,6,16,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,1,6,1,5,16,7,1,6,16,7,1,6,16,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,11,0,0,0,0,6,1,5,12,6,1,5,12,6,1,5,13⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,10,6,1,5,13,0,0,0,0,6,1,5,12,6,1,5,13⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,10,6,1,5,13,6,1,5,12,0,0,0,0,6,1,5,13⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,10,6,1,5,13,6,1,5,12,6,1,5,13,0,0,0,0⟩,
⟨1,1,0,2,2,1,T,61,0,1,0,1,1,0,0,0,0,7,1,6,7,7,1,6,15,7,1,6,8,7,1,6,17⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,1,0,0,0,0,7,1,6,20,7,2,5,17,7,2,5,18,7,2,5,16⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,5,6,0,6,8,6,0,6,11⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,11,0,0,0,0,6,0,6,7,6,0,6,6⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,7,6,0,6,10,0,0,0,0,6,0,6,7⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,10,6,0,6,6,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,7,5,0,5,5⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,16,0,0,0,0,6,1,5,11,6,1,5,11,6,1,5,11⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,16,6,1,5,11,0,0,0,0,6,1,5,11,6,1,5,11⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,16,6,1,5,11,6,1,5,11,0,0,0,0,6,1,5,11⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,16,6,1,5,11,6,1,5,11,6,1,5,11,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,9,5,1,4,10,5,1,4,10,5,1,4,10,5,1,4,9⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,5,5,0,5,7,5,0,5,6,5,0,5,6⟩
]
private def m_4_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 12,0,0,false=>0| 20,0,0,false=>1| 36,0,0,false=>2| 24,0,0,false=>3| 40,0,0,false=>4| 48,0,0,false=>5| 5,0,0,false=>6| 9,0,0,false=>7| 17,0,0,false=>8| 33,0,0,false=>9| 2,0,1,true=>10| 2,0,1,false=>11| 6,0,1,false=>12| 10,0,1,false=>13| 18,0,1,false=>14| 34,0,1,false=>15| 3,0,1,false=>16| 4,1,0,false=>17| 8,1,0,false=>18| 16,1,0,false=>19| 32,1,0,false=>20| 1,1,0,false=>21| 2,1,2,false=>22| _,_,_,_=>0
private def m_4_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 2 L9
 | 0,2=>Fu 2 L9
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 1 (p [7,3])
 | 1,5=>Fu 6 (p [3,4,13,54,37,30])
 | 1,6=>Fu 6 (p [3,20,13,6,37,30])
 | 1,7=>Fu 1260 L427
 | 1,8=>Fu 6 L428
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 2 L10
 | 2,5=>Fu 1 (p [3,2,61,5,77,2])
 | 2,6=>Fu 60 (p [3,96,9,60,15,114,57,120,61,312,93,180])
 | 2,7=>Fu 1260 (p [3,5600,37,560,57,2800])
 | 2,8=>Fu 6 L428
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 2 L10
 | 3,5=>Fu 2 (p [9,2,15,7,65,20,105,4,122,6])
 | 3,6=>Fu 4 (p [3,13,37,4,57,12,65,1,77,4,105,4])
 | 3,7=>Fu 1260 L427
 | 3,8=>Fu 6 L428
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 2 L10
 | 4,5=>Fu 4 (p [9,4,15,15,69,40,113,8,118,4,122,30])
 | 4,6=>Fu 1 (p [3,3,53,1,57,3,69,1,75,1,113,2])
 | 4,7=>Fu 1260 (p [3,5600,37,3080,57,280])
 | 4,8=>Fu 6 L428
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 (p [7,3])
 | 5,5=>Fu 2 (p [9,4,15,5,73,18,117,8,122,8])
 | 5,6=>Fu 120 (p [3,349,9,44,37,196,57,120,73,33,117,480])
 | 5,7=>Fu 1260 L427
 | 5,8=>Fu 6 L428
 | _,_=>Fu 0 []
private def m_5_rows : List K7TRow := [
⟨2,0,0,2,12,0,F,51,0,1,0,1,6,6,1,5,6,0,0,0,0,0,0,0,0,7,1,6,6,7,1,6,0⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,6,6,1,5,6,0,0,0,0,7,1,6,6,0,0,0,0,7,1,6,0⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,6,6,1,5,6,0,0,0,0,7,1,6,6,7,1,6,0,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,6,6,1,5,6,7,1,6,6,0,0,0,0,0,0,0,0,7,1,6,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,6,6,1,5,6,7,1,6,6,0,0,0,0,7,1,6,0,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,6,6,1,5,6,7,1,6,6,7,1,6,0,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,6,0,0,0,0,6,1,5,6,6,1,5,6,6,1,5,0⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,6,6,1,5,6,0,0,0,0,6,1,5,6,6,1,5,0⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,6,6,1,5,6,6,1,5,6,0,0,0,0,6,1,5,0⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,6,6,1,5,6,6,1,5,6,6,1,5,0,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,6,0,0,0,0,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,0,0,0,0,6,0,6,0⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,0⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,6,0,0,0,0,6,1,5,6,6,1,5,6,6,1,5,0⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,6,6,1,5,6,0,0,0,0,6,1,5,6,6,1,5,0⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,6,6,1,5,6,6,1,5,6,0,0,0,0,6,1,5,0⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,6,6,1,5,6,6,1,5,6,6,1,5,0,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,6,5,1,4,6,5,1,4,6,5,1,4,6,5,1,4,0⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,0⟩
]
private def m_5_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 12,0,0,false=>0| 20,0,0,false=>1| 36,0,0,false=>2| 24,0,0,false=>3| 40,0,0,false=>4| 48,0,0,false=>5| 5,0,0,false=>6| 9,0,0,false=>7| 17,0,0,false=>8| 33,0,0,false=>9| 6,0,1,false=>10| 10,0,1,false=>11| 18,0,1,false=>12| 34,0,1,false=>13| 3,0,1,false=>14| 4,1,0,false=>15| 8,1,0,false=>16| 16,1,0,false=>17| 32,1,0,false=>18| 1,1,0,false=>19| 2,1,2,false=>20| _,_,_,_=>0
private def m_5_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [37,6,122,12])
 | 0,2=>Fu 1 (p [37,6,122,6])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 1 L441
 | 1,5=>Fu 1 (p [13,6,122,24])
 | 1,6=>Fu 1 (p [13,6,122,18])
 | 1,7=>Fu 1 (p [13,6,122,12])
 | 1,8=>Fu 1 (p [13,6,122,6])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 1 L441
 | 2,5=>Fu 1 (p [17,6,122,30])
 | 2,6=>Fu 1 (p [17,6,122,24])
 | 2,7=>Fu 1 (p [17,6,122,18])
 | 2,8=>Fu 1 (p [17,6,122,12])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 1 L441
 | 3,5=>Fu 1 (p [21,6,122,30])
 | 3,6=>Fu 1 (p [21,6,122,24])
 | 3,7=>Fu 1 (p [21,6,122,18])
 | 3,8=>Fu 1 (p [21,6,122,12])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 1 L441
 | 4,5=>Fu 1 (p [109,6,122,18])
 | 4,6=>Fu 1 (p [109,6,122,12])
 | 4,7=>Fu 1 (p [109,6,122,6])
 | 4,8=>Fu 1 (p [109,6])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 []
 | 5,5=>Fu 1 []
 | 5,6=>Fu 1 []
 | 5,7=>Fu 1 []
 | 5,8=>Fu 1 []
 | _,_=>Fu 0 []
private def m_6_rows : List K7TRow := [
⟨2,0,0,1,12,0,T,51,0,1,0,1,0,6,0,6,5,0,0,0,0,0,0,0,0,7,0,7,7,7,0,7,12⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,0,6,1,5,12,0,0,0,0,0,0,0,0,7,1,6,18,7,1,6,18⟩,
⟨2,0,0,1,20,0,T,43,0,1,0,1,0,6,0,6,5,0,0,0,0,7,0,7,7,0,0,0,0,7,0,7,12⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,0,6,1,5,12,0,0,0,0,7,1,6,18,0,0,0,0,7,1,6,18⟩,
⟨2,0,0,1,36,0,T,27,0,1,0,1,0,6,0,6,5,0,0,0,0,7,0,7,10,7,0,7,9,0,0,0,0⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,0,6,1,5,12,0,0,0,0,7,1,6,18,7,1,6,18,0,0,0,0⟩,
⟨2,0,0,1,24,0,T,39,0,1,0,1,0,6,0,6,5,7,0,7,7,0,0,0,0,0,0,0,0,7,0,7,12⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,0,6,1,5,12,7,1,6,18,0,0,0,0,0,0,0,0,7,1,6,18⟩,
⟨2,0,0,1,40,0,T,23,0,1,0,1,0,6,0,6,5,7,0,7,10,0,0,0,0,7,0,7,9,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,0,6,1,5,12,7,1,6,18,0,0,0,0,7,1,6,18,0,0,0,0⟩,
⟨2,0,0,1,48,0,T,15,0,1,0,1,0,6,0,6,5,7,0,7,9,7,0,7,10,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,0,6,1,5,12,7,1,6,18,7,1,6,18,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,12,0,0,0,0,6,1,5,12,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,12,6,1,5,12,0,0,0,0,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,12,6,1,5,12,6,1,5,12,0,0,0,0,6,1,5,12⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,12,6,1,5,12,6,1,5,12,6,1,5,12,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,7,6,0,6,8,6,0,6,9⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,9,0,0,0,0,6,0,6,8,6,0,6,7⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,7,6,0,6,8,0,0,0,0,6,0,6,9⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,9,6,0,6,8,6,0,6,7,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,6⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,10,0,0,0,0,6,1,5,12,6,1,5,13,6,1,5,13⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,10,6,1,5,13,0,0,0,0,6,1,5,13,6,1,5,13⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,11,6,1,5,13,6,1,5,12,0,0,0,0,6,1,5,13⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,10,6,1,5,13,6,1,5,12,6,1,5,13,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,9,5,1,4,10,5,1,4,10,5,1,4,10,5,1,4,9⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,6⟩
]
private def m_6_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 12,0,0,true=>0| 12,0,0,false=>1| 20,0,0,true=>2| 20,0,0,false=>3| 36,0,0,true=>4| 36,0,0,false=>5| 24,0,0,true=>6| 24,0,0,false=>7| 40,0,0,true=>8| 40,0,0,false=>9| 48,0,0,true=>10| 48,0,0,false=>11| 5,0,0,false=>12| 9,0,0,false=>13| 17,0,0,false=>14| 33,0,0,false=>15| 6,0,1,false=>16| 10,0,1,false=>17| 18,0,1,false=>18| 34,0,1,false=>19| 3,0,1,false=>20| 4,1,0,false=>21| 8,1,0,false=>22| 16,1,0,false=>23| 32,1,0,false=>24| 1,1,0,false=>25| 2,1,2,false=>26| _,_,_,_=>0
private def m_6_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 2 (p [3,5,7,1])
 | 1,5=>Fu 6 (p [3,10,13,36,77,6])
 | 1,6=>Fu 1 L460
 | 1,7=>Fu 1 L460
 | 1,8=>Fu 1 L460
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 6 L461
 | 2,5=>Fu 6 (p [3,13,7,2,61,33])
 | 2,6=>Fu 60 (p [3,176,37,180,57,180,61,72,77,120])
 | 2,7=>Fu 1260 L464
 | 2,8=>Fu 1 L465
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 6 L461
 | 3,5=>Fu 60 (p [3,144,65,288])
 | 3,6=>Fu 60 (p [3,176,37,120,57,240,65,72,77,120])
 | 3,7=>Fu 1260 (p [3,5320,57,6720])
 | 3,8=>Fu 1 L465
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 6 L461
 | 4,5=>Fu 6 (p [3,13,7,2,69,33])
 | 4,6=>Fu 60 (p [3,176,37,180,57,180,69,72,77,120])
 | 4,7=>Fu 1260 L464
 | 4,8=>Fu 1 L465
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 2 (p [3,5,7,1])
 | 5,5=>Fu 6 (p [3,13,7,2,73,33])
 | 5,6=>Fu 1 (p [3,3,37,4,57,2,77,3])
 | 5,7=>Fu 1260 L464
 | 5,8=>Fu 1 L465
 | _,_=>Fu 0 []
private def m_7_rows : List K7TRow := [
⟨2,0,0,1,5,0,T,58,0,0,0,0,0,5,0,5,4,0,0,0,0,6,0,6,7,6,0,6,7,6,0,6,6⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,5,0,5,11,0,0,0,0,6,1,5,13,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,1,9,0,T,54,0,0,0,0,0,5,0,5,4,6,0,6,6,0,0,0,0,6,0,6,7,6,0,6,7⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,5,0,5,11,6,1,5,13,0,0,0,0,6,1,5,12,6,1,5,12⟩,
⟨2,0,0,1,17,0,T,46,0,0,0,0,0,5,0,5,4,6,0,6,6,6,0,6,7,0,0,0,0,6,0,6,7⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,5,0,5,11,6,1,5,13,6,1,5,12,0,0,0,0,6,1,5,12⟩,
⟨2,0,0,1,33,0,T,30,0,0,0,0,0,5,0,5,4,6,0,6,6,6,0,6,7,6,0,6,7,0,0,0,0⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,5,0,5,11,6,1,5,13,6,1,5,12,6,1,5,12,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,9,6,0,6,7,6,0,6,8⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,8,0,0,0,0,6,0,6,8,6,0,6,8⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,8,0,0,0,0,6,0,6,8⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,8,6,0,6,8,6,0,6,8,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,6⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,11,0,0,0,0,6,1,5,13,6,1,5,12,6,1,5,12⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,11,6,1,5,13,0,0,0,0,6,1,5,12,6,1,5,12⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,11,6,1,5,13,6,1,5,12,0,0,0,0,6,1,5,12⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,11,6,1,5,13,6,1,5,12,6,1,5,12,0,0,0,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,7,5,1,4,11,5,1,4,11,5,1,4,10,5,1,4,10⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,6⟩
]
private def m_7_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 5,0,0,true=>0| 5,0,0,false=>1| 9,0,0,true=>2| 9,0,0,false=>3| 17,0,0,true=>4| 17,0,0,false=>5| 33,0,0,true=>6| 33,0,0,false=>7| 6,0,1,false=>8| 10,0,1,false=>9| 18,0,1,false=>10| 34,0,1,false=>11| 3,0,1,false=>12| 4,1,0,false=>13| 8,1,0,false=>14| 16,1,0,false=>15| 32,1,0,false=>16| 1,1,0,false=>17| 2,1,2,false=>18| _,_,_,_=>0
private def m_7_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 2 (p [3,5])
 | 1,5=>Fu 6 (p [3,14,13,24])
 | 1,6=>Fu 1 L460
 | 1,7=>Fu 1 L460
 | 1,8=>Fu 1 L460
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 4 (p [3,9,7,6])
 | 2,5=>Fu 6 (p [3,11,17,3,61,42])
 | 2,6=>Fu 2 (p [3,7,61,5])
 | 2,7=>Fu 2 (p [3,9])
 | 2,8=>Fu 2 (p [3,9])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 4 (p [3,9,7,6])
 | 3,5=>Fu 4 (p [3,9,18,4,65,21])
 | 3,6=>Fu 60 (p [3,232,63,60,65,24])
 | 3,7=>Fu 2 (p [3,9])
 | 3,8=>Fu 2 (p [3,9])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 6 L461
 | 4,5=>Fu 60 (p [3,144,69,288])
 | 4,6=>Fu 1 L460
 | 4,7=>Fu 1 L460
 | 4,8=>Fu 1 L460
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 6 L461
 | 5,5=>Fu 60 (p [3,144,73,288])
 | 5,6=>Fu 1 L460
 | 5,7=>Fu 1 L460
 | 5,8=>Fu 1 L460
 | _,_=>Fu 0 []
private def m_8_rows : List K7TRow := [
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,6,0,0,0,0,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,0,0,0,0,6,0,6,0⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,0,5,0,5,1,5,0,5,5,5,0,5,0⟩,
⟨2,1,1,1,4,0,T,58,0,0,0,0,0,5,0,5,6,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0⟩,
⟨2,1,1,2,4,0,F,58,0,0,0,0,0,5,0,5,6,0,0,0,0,6,1,5,0,6,1,5,1,6,1,5,5⟩,
⟨2,1,1,1,8,0,T,54,0,0,0,0,0,5,0,5,6,6,0,6,6,0,0,0,0,6,0,6,6,6,0,6,0⟩,
⟨2,1,1,2,8,0,F,54,0,0,0,0,0,5,0,5,6,6,1,5,1,0,0,0,0,6,1,5,5,6,1,5,0⟩,
⟨2,1,1,1,16,0,T,46,0,0,0,0,0,5,0,5,6,6,0,6,6,6,0,6,6,0,0,0,0,6,0,6,0⟩,
⟨2,1,1,2,16,0,F,46,0,0,0,0,0,5,0,5,6,6,1,5,5,6,1,5,1,0,0,0,0,6,1,5,0⟩,
⟨2,1,1,1,32,0,T,30,0,0,0,0,0,5,0,5,6,6,0,6,6,6,0,6,6,6,0,6,0,0,0,0,0⟩,
⟨2,1,1,2,32,0,F,30,0,0,0,0,0,5,0,5,6,6,1,5,5,6,1,5,1,6,1,5,0,0,0,0,0⟩,
⟨2,1,1,1,1,0,T,62,0,0,0,0,0,4,0,4,6,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0⟩,
⟨2,1,1,2,1,0,F,62,0,0,0,0,0,4,0,4,6,5,1,4,0,5,1,4,0,5,1,4,2,5,1,4,4⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,0,5,0,5,0,5,0,5,1,5,0,5,5⟩
]
private def m_8_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,1,false=>0| 10,0,1,false=>1| 18,0,1,false=>2| 34,0,1,false=>3| 3,0,1,false=>4| 4,1,0,true=>5| 4,1,0,false=>6| 8,1,0,true=>7| 8,1,0,false=>8| 16,1,0,true=>9| 16,1,0,false=>10| 32,1,0,true=>11| 32,1,0,false=>12| 1,1,0,true=>13| 1,1,0,false=>14| 2,1,2,false=>15| _,_,_,_=>0
private def m_8_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 1 L441
 | 1,5=>Fu 1 L441
 | 1,6=>Fu 1 L441
 | 1,7=>Fu 1 L441
 | 1,8=>Fu 1 L441
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 1 []
 | 2,5=>Fu 1 L441
 | 2,6=>Fu 2 (p [7,3,9,3,15,3])
 | 2,7=>Fu 1 L484
 | 2,8=>Fu 1 L484
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 1 []
 | 3,5=>Fu 2 L9
 | 3,6=>Fu 2 (p [7,3,15,3,45,3])
 | 3,7=>Fu 1 L484
 | 3,8=>Fu 1 L484
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 6 L460
 | 4,5=>Fu 6 (p [7,7,15,10,104,9])
 | 4,6=>Fu 120 (p [7,177,9,120,15,200,121,69])
 | 4,7=>Fu 1 L484
 | 4,8=>Fu 1 L484
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 6 (p [3,2,7,6])
 | 5,5=>Fu 6 (p [3,3,7,7])
 | 5,6=>Fu 6 (p [3,4,7,6])
 | 5,7=>Fu 24 (p [3,23,7,17])
 | 5,8=>Fu 6 (p [3,7,7,3])
 | _,_=>Fu 0 []
private def m_9_rows : List K7TRow := [
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,6,0,6,6,0,0,0,0,6,0,6,6,6,0,6,0⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,0,0,0,0,6,0,6,0⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,6,0,6,6,6,0,6,6,6,0,6,0,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,0⟩,
⟨2,2,1,1,2,2,F,60,0,0,0,0,0,0,0,0,0,5,0,5,6,5,0,5,6,5,0,5,6,5,0,5,0⟩
]
private def m_9_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,1,false=>0| 10,0,1,false=>1| 18,0,1,false=>2| 34,0,1,false=>3| 3,0,1,false=>4| 2,1,2,false=>5| _,_,_,_=>0
private def m_9_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 []
 | 1,3=>Fu 1 []
 | 1,4=>Fu 1 []
 | 1,5=>Fu 1 []
 | 1,6=>Fu 1 []
 | 1,7=>Fu 1 []
 | 1,8=>Fu 1 []
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 []
 | 2,3=>Fu 1 []
 | 2,4=>Fu 1 []
 | 2,5=>Fu 1 L493
 | 2,6=>Fu 1 L493
 | 2,7=>Fu 1 L493
 | 2,8=>Fu 1 L493
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 []
 | 3,3=>Fu 1 []
 | 3,4=>Fu 1 []
 | 3,5=>Fu 1 L493
 | 3,6=>Fu 1 L493
 | 3,7=>Fu 1 L493
 | 3,8=>Fu 1 L493
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 []
 | 4,4=>Fu 1 []
 | 4,5=>Fu 1 L493
 | 4,6=>Fu 2 (p [3,1,15,3])
 | 4,7=>Fu 4 (p [3,3,15,5])
 | 4,8=>Fu 1 (p [3,1,15,1])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 []
 | 5,5=>Fu 1 []
 | 5,6=>Fu 1 []
 | 5,7=>Fu 1 []
 | 5,8=>Fu 1 []
 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma m_0_sig : checkK7SigTableWL4Fast m_0_rows 1 p_sz p_ws (k7ValidSigWL4 1 0 p_sz p_ws) m_0_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_0_flow : checkFlowTableForced 6 m_0_rows.length 24 (fun i => (m_0_rows.getD i rD).nd) (fun i c => (m_0_rows.getD i rD).cAllow c) (fun i c => (m_0_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_0_rows.getD i rD).cAvf c) (fun i c => (m_0_rows.getD i rD).cPrev c) (fun i c => (m_0_rows.getD i rD).cSc c) (fun i c => (m_0_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_0_cap_ok : checkAllCapFast m_0_rows 123 9 2 24 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) m_0_hi m_0_ci m_0_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1_sig : checkK7SigTableWL4Fast m_1_rows 1 p_sz p_ws (k7ValidSigWL4 1 1 p_sz p_ws) m_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1_flow : checkFlowTableForced 6 m_1_rows.length 120 (fun i => (m_1_rows.getD i rD).nd) (fun i c => (m_1_rows.getD i rD).cAllow c) (fun i c => (m_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1_rows.getD i rD).cAvf c) (fun i c => (m_1_rows.getD i rD).cPrev c) (fun i c => (m_1_rows.getD i rD).cSc c) (fun i c => (m_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1_cap_ok : checkAllCapFast m_1_rows 123 9 2 120 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) m_1_hi m_1_ci m_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_sig : checkK7SigTableWL4Fast m_2_rows 1 p_sz p_ws (k7ValidSigWL4 1 2 p_sz p_ws) m_2_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_flow : checkFlowTableForced 6 m_2_rows.length 60 (fun i => (m_2_rows.getD i rD).nd) (fun i c => (m_2_rows.getD i rD).cAllow c) (fun i c => (m_2_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_2_rows.getD i rD).cAvf c) (fun i c => (m_2_rows.getD i rD).cPrev c) (fun i c => (m_2_rows.getD i rD).cSc c) (fun i c => (m_2_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_2_cap_ok : checkAllCapFast m_2_rows 123 9 2 60 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) m_2_hi m_2_ci m_2_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_sig : checkK7SigTableWL4Fast m_3_rows 1 p_sz p_ws (k7ValidSigWL4 1 3 p_sz p_ws) m_3_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_flow : checkFlowTableForced 6 m_3_rows.length 120 (fun i => (m_3_rows.getD i rD).nd) (fun i c => (m_3_rows.getD i rD).cAllow c) (fun i c => (m_3_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_3_rows.getD i rD).cAvf c) (fun i c => (m_3_rows.getD i rD).cPrev c) (fun i c => (m_3_rows.getD i rD).cSc c) (fun i c => (m_3_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_3_cap_ok : checkAllCapFast m_3_rows 123 9 2 120 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) m_3_hi m_3_ci m_3_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_4_sig : checkK7SigTableWL4Fast m_4_rows 1 p_sz p_ws (k7ValidSigWL4 1 4 p_sz p_ws) m_4_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_4_flow : checkFlowTableForced 6 m_4_rows.length 24 (fun i => (m_4_rows.getD i rD).nd) (fun i c => (m_4_rows.getD i rD).cAllow c) (fun i c => (m_4_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_4_rows.getD i rD).cAvf c) (fun i c => (m_4_rows.getD i rD).cPrev c) (fun i c => (m_4_rows.getD i rD).cSc c) (fun i c => (m_4_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_4_cap_ok : checkAllCapFast m_4_rows 123 9 2 24 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) (fun _ => []) (fun _ _ _ => []) m_4_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_5_sig : checkK7SigTableWL4Fast m_5_rows 1 p_sz p_ws (k7ValidSigWL4 1 5 p_sz p_ws) m_5_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_5_flow : checkFlowTableForced 6 m_5_rows.length 6 (fun i => (m_5_rows.getD i rD).nd) (fun i c => (m_5_rows.getD i rD).cAllow c) (fun i c => (m_5_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_5_rows.getD i rD).cAvf c) (fun i c => (m_5_rows.getD i rD).cPrev c) (fun i c => (m_5_rows.getD i rD).cSc c) (fun i c => (m_5_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_5_cap_ok : checkAllCapFast m_5_rows 123 9 2 6 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) (fun _ => []) (fun _ _ _ => []) m_5_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_6_sig : checkK7SigTableWL4Fast m_6_rows 1 p_sz p_ws (k7ValidSigWL4 1 6 p_sz p_ws) m_6_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_6_flow : checkFlowTableForced 6 m_6_rows.length 24 (fun i => (m_6_rows.getD i rD).nd) (fun i c => (m_6_rows.getD i rD).cAllow c) (fun i c => (m_6_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_6_rows.getD i rD).cAvf c) (fun i c => (m_6_rows.getD i rD).cPrev c) (fun i c => (m_6_rows.getD i rD).cSc c) (fun i c => (m_6_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_6_cap_ok : checkAllCapFast m_6_rows 123 9 2 24 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) (fun _ => []) (fun _ _ _ => []) m_6_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_7_sig : checkK7SigTableWL4Fast m_7_rows 1 p_sz p_ws (k7ValidSigWL4 1 7 p_sz p_ws) m_7_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_7_flow : checkFlowTableForced 6 m_7_rows.length 24 (fun i => (m_7_rows.getD i rD).nd) (fun i c => (m_7_rows.getD i rD).cAllow c) (fun i c => (m_7_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_7_rows.getD i rD).cAvf c) (fun i c => (m_7_rows.getD i rD).cPrev c) (fun i c => (m_7_rows.getD i rD).cSc c) (fun i c => (m_7_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_7_cap_ok : checkAllCapFast m_7_rows 123 9 2 24 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) (fun _ => []) (fun _ _ _ => []) m_7_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_8_sig : checkK7SigTableWL4Fast m_8_rows 1 p_sz p_ws (k7ValidSigWL4 1 8 p_sz p_ws) m_8_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_8_flow : checkFlowTableForced 6 m_8_rows.length 6 (fun i => (m_8_rows.getD i rD).nd) (fun i c => (m_8_rows.getD i rD).cAllow c) (fun i c => (m_8_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_8_rows.getD i rD).cAvf c) (fun i c => (m_8_rows.getD i rD).cPrev c) (fun i c => (m_8_rows.getD i rD).cSc c) (fun i c => (m_8_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_8_cap_ok : checkAllCapFast m_8_rows 123 9 2 6 p_ws (k7WL4RowAN p_sz p_ws true false) (k7WL4RowBN 9 p_sz p_ws true false) (fun _ => []) (fun _ _ _ => []) m_8_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_9_sig : checkK7SigTableWL4Fast m_9_rows 1 p_sz p_ws (k7ValidSigWL4 1 9 p_sz p_ws) m_9_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_9_flow : checkFlowTableForced 6 m_9_rows.length 6 (fun i => (m_9_rows.getD i rD).nd) (fun i c => (m_9_rows.getD i rD).cAllow c) (fun i c => (m_9_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_9_rows.getD i rD).cAvf c) (fun i c => (m_9_rows.getD i rD).cPrev c) (fun i c => (m_9_rows.getD i rD).cSc c) (fun i c => (m_9_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_9_cap_ok : checkAllCapFast m_9_rows 123 9 2 6 p_ws (k7WL4RowAN p_sz p_ws false false) (k7WL4RowBN 9 p_sz p_ws false false) (fun _ => []) (fun _ _ _ => []) m_9_cap = true := by rfl
end K7Leaf

set_option maxHeartbeats 1200000 in
open Finset K7Eng K7Leaf in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq' hsz hcb1 hcb2
  have hcS_eq : ∀ c : Fin 7, cS c3 c = (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id := fun c => by
    ext v; simp only [cS, mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    exact ⟨fun ⟨A, hA, hv⟩ => ⟨A.1, ⟨A.2, A.2, hA⟩, hv⟩, fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨⟨b, hb⟩, hc, hv⟩⟩
  have hwsq : ∀ (c₁ c₂ : Fin 7), c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
      (cS c3 c₁).card ≤ (cS c3 c₂).card + A.1.card - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty :=
    fun c₁ c₂ hne A hA hle => hwsq' c₁ c₂ hne A hA (by rw [← hcS_eq c₁, ← hcS_eq c₂]; exact hle)
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hszs7 : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = p_sz c.1 := fun c => by rw [hsz c]; fin_cases c <;> rfl
  have hL3c : L3.card = 9 := by
    have hc7_bij : Function.Bijective c7 := (Fintype.bijective_iff_injective_and_card c7).mpr ⟨hc7_inj, rfl⟩
    have hpart : (univ : Finset ↑L3).card = ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c).card := by
      rw [← card_biUnion]; congr 1; ext X; simp
      intro a _ b _ hab; exact disjoint_left.mpr fun X h1' h2' => hab ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
    have hsum : ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = L3.card := by
      have hbij := Fintype.sum_bijective c7 hc7_bij (fun y => (univ.filter fun B : ↑L3 => c3 B = c7 y).card) (fun y => (univ.filter fun B : ↑L3 => c3 B = y).card) (fun _ => rfl)
      rw [hbij, ← hpart, card_univ, Fintype.card_coe]
    rw [← hsum, Fin.sum_univ_seven]; simp only [hszs7]; rfl
  have hcb1' : c3 ⟨b₁, hb₁3⟩ = c7 ⟨1, by decide⟩ := hcb1 hb₁3
  have hcb2' : c3 ⟨b₂, hb₂3⟩ = c7 ⟨6, by decide⟩ := hcb2 hb₂3
  have hws7 : ∀ c : Fin 7, (cS c3 (c7 c)).card = p_ws c.1 := fun c => by
    rw [colorSupp_card_eq_sum_k7 c3 hc3 (c7 c)]
    have hpt : ∀ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), B.1.card = 3 + (if B = ⟨b₁, hb₁3⟩ then 1 else 0) + (if B = ⟨b₂, hb₂3⟩ then 1 else 0) := fun B _ => by
      by_cases e1 : B = ⟨b₁, hb₁3⟩
      · subst e1; rw [if_pos rfl, if_neg (fun h => hne12 (congrArg Subtype.val h)), hb₁4]
      · by_cases e2 : B = ⟨b₂, hb₂3⟩
        · subst e2; rw [if_neg e1, if_pos rfl, hb₂4]
        · have hBL := mem_filter.mp B.2; have := hrest3 B.1 hBL.1 (fun h => e1 (Subtype.ext h)) (fun h => e2 (Subtype.ext h)); rw [if_neg e1, if_neg e2]; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, hszs7 c]
    have ha : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), (if B = ⟨b₁, hb₁3⟩ then 1 else 0) = if c = ⟨1, by decide⟩ then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hc : c = ⟨1, by decide⟩
      · subst hc; simp [hcb1']
      · rw [if_neg hc, if_neg]; intro hm; exact hc (hc7_inj ((mem_filter.mp hm).2.symm.trans hcb1'))
    have hb : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), (if B = ⟨b₂, hb₂3⟩ then 1 else 0) = if c = ⟨6, by decide⟩ then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hc : c = ⟨6, by decide⟩
      · subst hc; simp [hcb2']
      · rw [if_neg hc, if_neg]; intro hm; exact hc (hc7_inj ((mem_filter.mp hm).2.symm.trans hcb2'))
    rw [ha, hb]; fin_cases c <;> rfl
  refine k7_max3_wl4_cascade L rfl hsize hlin hcov hW12 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 1 p_sz p_ws hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' ?_
  intro m hm vstar Vact hnd_out hout_T6sl hvalid hstar_card
  interval_cases m
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_0_rows 24 (fun _ _ => false) (k7ValidSigWL4 1 0 p_sz p_ws) m_0_ty m_0_hi m_0_ci m_0_cap hvalid (fun _ => hstar_card rfl) m_0_sig m_0_flow m_0_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_1_rows 120 (fun _ _ => false) (k7ValidSigWL4 1 1 p_sz p_ws) m_1_ty m_1_hi m_1_ci m_1_cap hvalid (fun _ => hstar_card rfl) m_1_sig m_1_flow m_1_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_2_rows 60 (fun _ _ => false) (k7ValidSigWL4 1 2 p_sz p_ws) m_2_ty m_2_hi m_2_ci m_2_cap hvalid (fun _ => hstar_card rfl) m_2_sig m_2_flow m_2_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_3_rows 120 (fun _ _ => false) (k7ValidSigWL4 1 3 p_sz p_ws) m_3_ty m_3_hi m_3_ci m_3_cap hvalid (fun _ => hstar_card rfl) m_3_sig m_3_flow m_3_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_4_rows 24 (fun _ _ => false) (k7ValidSigWL4 1 4 p_sz p_ws) m_4_ty (fun _ => []) (fun _ _ _ => []) m_4_cap hvalid (fun _ => hstar_card rfl) m_4_sig m_4_flow m_4_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_5_rows 6 (fun _ _ => false) (k7ValidSigWL4 1 5 p_sz p_ws) m_5_ty (fun _ => []) (fun _ _ _ => []) m_5_cap hvalid (fun _ => hstar_card rfl) m_5_sig m_5_flow m_5_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_6_rows 24 (fun _ _ => false) (k7ValidSigWL4 1 6 p_sz p_ws) m_6_ty (fun _ => []) (fun _ _ _ => []) m_6_cap hvalid (fun _ => hstar_card rfl) m_6_sig m_6_flow m_6_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_7_rows 24 (fun _ _ => false) (k7ValidSigWL4 1 7 p_sz p_ws) m_7_ty (fun _ => []) (fun _ _ _ => []) m_7_cap hvalid (fun _ => hstar_card rfl) m_7_sig m_7_flow m_7_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl true false m_8_rows 6 (fun _ _ => false) (k7ValidSigWL4 1 8 p_sz p_ws) m_8_ty (fun _ => []) (fun _ _ _ => []) m_8_cap hvalid (fun _ => hstar_card rfl) m_8_sig m_8_flow m_8_cap_ok
  · exact close_k7_max3_fast_wl4_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 9 1 p_sz p_ws hL3c hszs7 hws7 rfl rfl (by decide) hb₁3 hb₂3 hcb1' hcb2' vstar Vact hnd_out hout_T6sl false false m_9_rows 6 (fun _ _ => false) (k7ValidSigWL4 1 9 p_sz p_ws) m_9_ty (fun _ => []) (fun _ _ _ => []) m_9_cap hvalid (fun h => absurd h (by decide)) m_9_sig m_9_flow m_9_cap_ok
