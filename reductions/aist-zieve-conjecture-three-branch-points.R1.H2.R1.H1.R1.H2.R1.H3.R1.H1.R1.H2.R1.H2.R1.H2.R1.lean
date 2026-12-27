import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 (Case B1b: Odd d, 4 <= v < u)
-- Credit: @pokemonlover1234
--
-- Lossless 3-way terminal reduction of H2.R1.H2 (Case B1b: Odd d, 4 <= v < u).
-- Directly proves: (1) generic 1D Helly overlaps via helly_2edge_gen + even_anchor_overlap_realizable,
-- (2) failure of hQ_lo via h2_B1b_not_hQ_lo (greedy C_{2k} star-packing), and (3) both-constant
-- J(1, 1) triples (Bno1 = [w^a], Ceven = [v^c]) via h2_B1b_both_const.
-- Splits the remaining J(1, 1) non-constant residual into three disjoint prebuilt terminal leaves:
-- H1: Bno1 = [w^a], v = 4, Cp1 on {4, 2} containing both 4 and 2.
-- H2: Bno1 = [w^a], Cp1 on {v, v - 2} containing v - 2, not (v = 4 and 4 in Cp1).
-- H3: Ceven = [v^c], Bp0 on {w, w - 2} containing w - 2.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_zero card_erase_of_mem card_pos card_replicate card_singleton card_zero cons_add cons_coe cons_erase cons_ne_zero cons_swap count_add count_eq_zero eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on le_sum_of_mem length_sort map_congr map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_sort ofList pair_comm pairwise_sort replicate_add replicate_succ replicate_zero singleton_add sort_eq sum_add sum_coe sum_cons sum_erase sum_replicate sum_singleton sum_zero)
open List (eq_replicate_iff ext_getElem getElem_mem getElem_ofFn length_replicate ofFn)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_union mem_univ sum_congr sum_const_zero)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aE {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bn {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _av {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham:a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _au {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma:m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _a {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _a6 {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ae {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _a hxb;have h2:c.card * x≤ d:=hcsum ▸ _a hxc
 have h3:(b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4:4≤ u:=by omega
 have hf1:1≤ f:=by omega
 have hd_eq:d=u+f - 2:=by omega
 by_contra hgt
 have hxf:f+1≤ x:=by omega
 have hmul:u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2:u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _T {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _a2 {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _v (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _q (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_v,_v,cons_swap]

private lemma _bN {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _ax {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private def _bQ (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _g (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _f (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _aS {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _al {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_g L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_g]
 | cons a t ih =>
   cases k with
   | zero => simp [_g]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_g] using ih hk'
     rw [_g,List.take_succ_cons,List.sum_cons,← hih]
     have h0:(0:Fin (a :: t).length) ∈
         Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1):=by simp
     rw [← add_sum_erase _ (fun i:Fin (a :: t).length => (a :: t)[i.val]) h0]
     congr 1
     let e:Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin t.length => i.val < k')).map e:=by
       ext x
       simp only [mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.sum_map];rfl

private lemma _b1 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _f L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_al (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_g,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_al (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [List.sum_append] at htd;rw [_g] at hsum;rw [_f];omega

private lemma _aM {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => i.val < k)).card=k:=by
 induction n generalizing k with
 | zero =>
   have hk0:k=0:=by omega
   subst hk0;simp
 | succ n ih =>
   cases k with
   | zero => simp
   | succ k' =>
     have hk':k'≤ n:=by omega
     have h0:(0:Fin (n+1)) ∈ Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1):=by simp
     rw [← Finset.card_erase_add_one h0];let e:Fin n ↪ Fin (n+1):=⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin n => i.val < k')).map e:=by
       ext x
       simp only [mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.card_map,ih hk']

private lemma _aL {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aM (by omega:n - k≤ n)] at h
 omega

private lemma _bp {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
   (hne:S≠ Finset.univ.filter (fun i:Fin n => n - k≤ i.val)) :
   ∃ (i:Fin n) (hi:i.val+1 < n),i ∈ S∧⟨i.val+1,hi⟩ ∉ S:=by
 by_contra hall
 push Not at hall
 have hup : ∀ i:Fin n,i ∈ S→ ∀ j:Fin n,i.val≤ j.val→ j ∈ S:=by
   intro i hi j hij
   obtain ⟨d,hd⟩ : ∃ d,j.val=i.val+d:=⟨j.val - i.val,by omega⟩
   induction d generalizing j with
   | zero =>
     have:j=i:=Fin.ext (by omega)
     exact this ▸ hi
   | succ d ih =>
     have hlt:i.val+d < n:=by omega
     have hprev:(⟨i.val+d,hlt⟩:Fin n) ∈ S:=ih ⟨i.val+d,hlt⟩ (Nat.le_add_right _ _) rfl
     have hnext:=hall ⟨i.val+d,hlt⟩ (by dsimp;omega) hprev
     have:j=⟨i.val+d+1,by omega⟩:=Fin.ext (by omega)
     exact this ▸ hnext
 have hsub:S ⊆ Finset.univ.filter (fun i:Fin n => n - k≤ i.val):=by
   intro i hi;rw [mem_filter];refine ⟨mem_univ _,?_⟩
   by_contra hlt
   push Not at hlt
   have hge:Finset.univ.filter (fun j:Fin n => i.val≤ j.val) ⊆ S:=by
     intro j hj;exact hup i hi j (mem_filter.mp hj).2
   have hc1:=Finset.card_le_card hge
   have hc2:(Finset.univ.filter (fun j:Fin n => i.val≤ j.val)).card=n - i.val:=by
     have:=_aL (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aL hk,hcard]))

private lemma _ad {L:List ℕ} (S:Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=S.card∧s₁.sum=S.sum (fun i => L[i.val]):=by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val]);let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val]);refine ⟨s₁,s₂,?_,?_,?_⟩
 · have hval:S.val+(Finset.univ \ S).val=(Finset.univ:Finset (Fin L.length)).val:=by
     have hu:S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff=Finset.univ:=by
       rw [Finset.disjUnion_eq_union,Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap:s₁ + s₂ = ((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val]):=by
     dsimp only [s₁,s₂];rw [← Multiset.map_add,hval]
   rw [hmap]
   have hfl:((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val])=(L:Multiset ℕ):=by
     have h1:(Finset.univ:Finset (Fin L.length)).val=(List.finRange L.length:Multiset (Fin L.length)):=by
       simp [Fin.univ_def]
     have hmap_eq:(List.finRange L.length).map (fun i => L[i.val])=L:=by
       apply ext_getElem
       · simp
       · intro i h1 h2;simp
     rw [h1,Multiset.map_coe,hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma _b2 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bQ G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_g L k≤ B) (hmax_ge:A≤ _f L k)
   (hstep:A≤ _g L k∨_f L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _ad (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aM hk],by rw [hsum,_al hk];exact hlo,
     by rw [hsum,_al hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _ad (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aL hk],by rw [hsum,_b1 hk];exact hmax_ge,
     by rw [hsum,_b1 hk];exact hhi⟩
 · have hwalk : ∀ (rem : ℕ) (S:Finset (Fin L.length)),
       S.card=k→ S.sum (fun i => L[i.val])≤ B →
       k * L.length - S.sum (fun i => i.val)≤ rem →
       ∃ T:Finset (Fin L.length),T.card=k ∧
         A≤ T.sum (fun i => L[i.val])∧T.sum (fun i => L[i.val])≤ B:=by
     intro rem
     induction rem with
     | zero =>
       intro S hcard hle hrem
       have hSmax:S.sum (fun i => i.val) < k * L.length∨k=0:=by
         by_cases hk0:k=0
         · exact Or.inr hk0
         · left
           have:S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
           simpa [hcard] using this
       rcases hSmax with hlt | rfl
       · omega
       · have hS0:S = ∅ := Finset.card_eq_zero.mp hcard;subst hS0
         have hA0:A=0:=by
           have:=hmax_ge;simp [_f] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_b1 hk] at hge;exact hge hmax_ge
         rcases _bp hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
         have hj_ne_i:j≠ i:=by intro h;have:=congrArg Fin.val h;dsimp [j] at this;omega
         have hj_not_er:j ∉ S.erase i:=fun h => hj_not (Finset.mem_of_mem_erase h)
         have hcard':S'.card=k:=by
           rw [Finset.card_insert_of_notMem hj_not_er,Finset.card_erase_of_mem hi_in,hcard]
           have:0 < k:=by rw [← hcard];exact Finset.card_pos.mpr ⟨i,hi_in⟩
           omega
         have hsum_er:(S.erase i).sum (fun x => L[x.val])+L[i.val]=S.sum (fun x => L[x.val]) :=
           Finset.sum_erase_add S (fun x => L[x.val]) hi_in
         have hsum':S'.sum (fun x => L[x.val])=(S.erase i).sum (fun x => L[x.val])+L[i.val+1]:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hgap_ij:L[i.val+1]≤ L[i.val]+G:=hgap i.val hi
         have hle':S'.sum (fun x => L[x.val])≤ B:=by omega
         have hidx_er:(S.erase i).sum (fun x => x.val)+i.val=S.sum (fun x => x.val) :=
           Finset.sum_erase_add S (fun x => x.val) hi_in
         have hidx':S'.sum (fun x => x.val)=S.sum (fun x => x.val)+1:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hlt_tot:S.sum (fun x => x.val) < k * L.length:=by
           have:S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty ⟨i,hi_in⟩ (fun x _ => x.isLt)
           simpa [hcard] using this
         exact ih S' hcard' hle' (by omega)
   let S0:=Finset.univ.filter (fun i:Fin L.length => i.val < k)
   rcases hwalk (k * L.length) S0 (_aM hk) (by rw [_al hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _ad (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _l (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _g L k+_f L (L.length - k)=L.sum:=by
 rw [_g,_f,show L.length - (L.length - k)=k by omega,
   ← List.sum_append,List.take_append_drop]

private lemma _bK (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_g L j≤ _g L k:=by
 rw [_g,_g]
 have h:(L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (List.take_append_drop j (L.take k));rw [List.sum_append] at this;omega

private lemma _bJ (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_f L j≤ _f L k:=by
 rw [_f,_f]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [List.sum_append] at this;omega

private lemma _S {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _g L k≤ _f L k:=by
 have h1:_g L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_g]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_f L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_f]
   have hd:L.drop (L.length - k)=(List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_drop];omega
     · intro i h1 h2;simp
   rw [hd]
 rw [h1,h2]
 have hsum_le : ∀ {α : Type} (l:List α) (f g : α → ℕ),
     (∀ x ∈ l,f x≤ g x)→ (l.map f).sum≤ (l.map g).sum:=by
   intro α l f g hfg
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.map_cons,List.sum_cons]
     have ha:=hfg a (by simp)
     have ht:=ih (fun x hx => hfg x (by simp [hx]))
     omega
 exact hsum_le (List.finRange k) _ _ (fun i _ => by
   have hi:=i.isLt
   exact _aS hsort (by omega) (by omega))

private lemma _bT {lo hi : ℕ} (hlohi:lo≤ hi)
   (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
   (hP_hi:P₁ hi∧P₂ hi∧P₃ hi)
   (hQ_lo:Q₁ lo∧Q₂ lo∧Q₃ lo)
   (hnojump : ∀ k,lo≤ k→ k < hi →
     (¬ P₁ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₂ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₃ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1))) :
   ∃ k,lo≤ k∧k≤ hi∧P₁ k∧P₂ k∧P₃ k∧Q₁ k∧Q₂ k∧Q₃ k:=by
 classical
 let P : ℕ → Prop:=fun k => P₁ k∧P₂ k∧P₃ k
 have hex : ∃ n,n≤ hi - lo∧P (lo+n):=⟨hi - lo,le_rfl,by rwa [Nat.add_sub_of_le hlohi]⟩
 let n₀ := Nat.find hex;have hn₀_spec:n₀ ≤ hi - lo∧P (lo+n₀):=Nat.find_spec hex
 have hk_hi:lo+n₀ ≤ hi:=by omega
 by_cases hn0:n₀ = 0
 · refine ⟨lo,le_rfl,hlohi,?_,?_,?_,hQ_lo.1,hQ_lo.2.1,hQ_lo.2.2⟩
   · have:=hn₀_spec.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.2;rwa [hn0,Nat.add_zero] at this
 · have hlt:n₀ - 1 < n₀ := by omega
   have hnot : ¬ (n₀ - 1≤ hi - lo∧P (lo+(n₀ - 1))):=Nat.find_min hex hlt
   have hnotP : ¬ P (lo+(n₀ - 1)):=fun h => hnot ⟨by omega,h⟩
   have hkm:lo+(n₀ - 1)+1=lo+n₀ := by omega
   have hnj:=hnojump (lo+(n₀ - 1)) (by omega) (by omega)
   have hQ:Q₁ (lo+n₀)∧Q₂ (lo+n₀)∧Q₃ (lo+n₀):=by
     rw [← hkm]
     by_cases h1:P₁ (lo+(n₀ - 1))
     · by_cases h2:P₂ (lo+(n₀ - 1))
       · exact hnj.2.2 (fun h3 => hnotP ⟨h1,h2,h3⟩)
       · exact hnj.2.1 h2
     · exact hnj.1 h1
   exact ⟨lo+n₀,by omega,hk_hi,hn₀_spec.2.1,hn₀_spec.2.2.1,hn₀_spec.2.2.2,
     hQ.1,hQ.2.1,hQ.2.2⟩

private lemma _ai {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk:k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _g L (k+1)≤ _f L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha:a≤ w:=hle a (by simp)
   have hk':k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort:t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin:_g (a :: t) (k+1)=a+_g t k:=by simp [_g]
   have hmax:_f (a :: t) k=_f t k:=by
     rw [_f,_f,List.length_cons]
     have hpos:t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_S ht_sort hk';omega

private lemma _t {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _f L k:=by
 have haux : ∀ (l:List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
   intro l hl
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.length_cons,List.sum_cons]
     have ha:=hl a (by simp)
     have ht:=ih (fun x hx => hl x (by simp [hx]))
     omega
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
 rw [List.length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _aG {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _g L k:=by
 have hlen:(L.take k).length=k:=by rw [List.length_take,Nat.min_eq_left hk]
 have htake2 : ∀ x ∈ L.take k,2≤ x:=fun x hx => h2 x (List.mem_of_mem_take hx)
 have hsum : ∀ (A:List ℕ),(∀ x ∈ A,2≤ x)→ 2 * A.length≤ A.sum:=by
   intro A hA
   induction A with
   | nil => simp
   | cons a t ih =>
     simp only [List.length_cons,List.sum_cons]
     have:=hA a (by simp)
     have:=ih (fun x hx => hA x (by simp [hx]))
     omega
 have:=hsum (L.take k) htake2;rw [hlen] at this;exact this

private noncomputable def _P {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_P p a).card

private lemma _p {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _P p a↔p.SameCycle a x:=by
 classical
 simp [_P]

private lemma _bM {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _P p a :=
 _p.mpr (SameCycle.refl p a)

private lemma _bu {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_P p a=_P p b:=by
 ext x
 simp only [_p];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _aX {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_P p a) (_P p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_p.mp ha).trans (_p.mp hb).symm)

private lemma _b5 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_P p a={a}:=by
 ext x
 simp only [_p,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _a9 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_P p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_p,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bR {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bM p a⟩

private lemma _G {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _a9 hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_b5 h]

private lemma _a7 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_a9 h]

private lemma _d {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bu h]

private lemma _a4 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_P p⁻¹ a=_P p a:=by
   ext x
   simp only [_p]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _af {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _y {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _M {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _I {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _u {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _z {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn:(q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna:p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_M p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_M p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact _I h1
   exact _I (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_y p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact (_I h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _I (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _ay {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_I rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _I hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _I (by rw [hpow n,hn])

private lemma _m {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_y p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_z p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_z p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _W {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_y p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_ay p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aN {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_P (swap a b * p) a=_P p a ∪ _P p b:=by
   ext x
   simp only [_p,mem_union];exact _z p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aX hab)]

private lemma _X {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_P (p * swap a b) a=_P p a ∪ _P p b:=by
   ext x
   simp only [_p,mem_union];exact _m p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aX hab)]

private lemma _bh {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_P (swap a b * p) x=_P p x:=by
   ext y
   simp only [_p];exact _ay p ha hb
 simp [oL,horb]

private lemma _ao {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_P (p * swap a b) x=_P p x:=by
   ext y
   simp only [_p];exact _W p ha hb
 simp [oL,horb]

private def _k {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _R {m : ℕ} (p:Perm (Fin m)):_k p 0=0:=rfl

private lemma _w {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _k p i.succ=(p i).succ:=rfl

private lemma _bF {m : ℕ}:_k (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _b8 {m : ℕ} (p q:Perm (Fin m)):_k (p * q)=_k p * _k q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bU {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _k (p ^ k)=(_k p) ^ k:=by
 induction k with
 | zero => exact _bF
 | succ k ih => rw [pow_succ,pow_succ,_b8,ih]

private lemma _A {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_k p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bU,_w] at hk;exact _I (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _I (by rw [← _bU,_w,hk])

private lemma _r {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_k p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_R p);exact Fin.succ_ne_zero i this.symm

private lemma _b9 {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_k p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_k p)⁻¹ = _k p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_R]
   · rw [Perm.inv_eq_iff_eq];simp [_w]
 have hpow : ∀ n : ℤ,(_k p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _w,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_w,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _J {m : ℕ} (p:Perm (Fin m)):oL (_k p) 0=1 :=
 (_G (_k p) 0).mpr (_R p)

private lemma _x {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_k p) i.succ=oL p i:=by
 have hbij:_P (_k p) i.succ=(_P p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_p,_r]
   · simp only [_p,mem_image,_A,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bO {m : ℕ} (p:Perm (Fin m)) :
   (_k p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_k p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_R]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_w]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _E {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_k p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_k p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_w]
 have hqu:q u.succ=0:=by simp [q,t,_R]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_w]
 have hstep : ∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau:p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne':p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv:q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j:Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_y] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _a5 {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _k p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _k p)⁻¹ = _k p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _u,hinv_eq,_E,_u]

private def _b {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _Q {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_b]

private lemma _Z {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_b]

private lemma _bi {d₁ d₂ : ℕ} :
   _b (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _aV {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _b (p₁ * q₁) (p₂ * q₂)=_b p₁ p₂ * _b q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _ac {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_b p₁ p₂)⁻¹ = _b p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _aV,mul_inv_cancel,mul_inv_cancel,_bi])).symm

private lemma _aP {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_Q,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ac,_Q,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bo {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_Z,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ac,_Z,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aJ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aP] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aP p₁ p₂ k a⟩

private lemma _aK {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bo] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bo p₁ p₂ k a⟩

private lemma _n {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aP] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _H {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_P (_b p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_P p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_p,mem_image,_aJ];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_p,mem_image];constructor
     · intro hsc;exact absurd hsc (_n p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _V {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_P (_b p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_P p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_p,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_n p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_p,mem_image,_aK];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _ba {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _s {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _aY {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _o {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔ ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx:u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _ap {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz:z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,heq]

private lemma _a3 {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_y p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_y p]
 have hdisj_ra:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq:p=ca * cb * r:=by
   have h1:ca * cb=cb * ca:=hdisj_ab.commute;have h2:r * ca=ca * r:=hdisj_ra.commute;have h3:r * cb=cb * r:=hdisj_rb.commute;have h4:ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q:_P q a=_P p a ∪ _P p b:=by
   ext x
   simp only [_p,mem_union];exact _z p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_z p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _a9 hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_aX hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_z p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_z p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_z p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct:q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr:(ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_G p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_a7 hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_af q;have hple:=_af p
 have hfix_cnt:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _D {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_ba];exact _a3 p hab

private lemma _aH {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_G p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_P p u=Finset.univ:=by
     ext x
     simp only [_p,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _az {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
   {k : ℕ} {rest:Multiset ℕ} (h:fullCycleType p=oL p u::ₘk::ₘrest) :
   ∃ v:Fin m,¬ p.SameCycle u v∧oL p v=k:=by
 classical
 by_cases hk1:k=1
 · subst hk1
   have hcnt:(fullCycleType p).count 1=(Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
     have hno1:p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1 => by have:=two_le_of_mem_cycleType h1;omega)
     have hfix_card:(Finset.univ.filter (fun x:Fin m => p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have hcompl:(Finset.univ.filter (fun x:Fin m => p x=x))=p.supportᶜ := by
         ext x;simp [mem_support]
       rw [hcompl,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,hno1,hfix_card]
   by_cases hpu:p u=u
   · have hou:oL p u=1:=(_G p u).mpr hpu
     have hge2:1 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_G p v).mpr hv_mem⟩
   · have hge1:0 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_G p v).mpr hv_mem⟩
 · have hk_pos:0 < k:=by
     have hmem:k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType hct;omega
     · omega
   have hk2:2≤ k:=by omega
   have hct_count : ∀ x,2≤ x→ (fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have hrep:(Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm => by
         have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,hrep]
   have hct_def:p.cycleType=p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases hkeq:oL p u=k
   · have hpu:p u≠ u:=fun h1 => by have:=(_G p u).mpr h1;omega
     have hge2:2≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h,hkeq];simp
     rw [hct_def,Multiset.count_map] at hge2
     have hcard_f:1 < (p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
       have hfeq:(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card =
           (Multiset.filter (fun a:Perm (Fin m) => k=a.support.card) p.cycleFactorsFinset.val).card:=by
         change (Multiset.filter (fun c:Perm (Fin m) => c.support.card=k) p.cycleFactorsFinset.val).card=_
         congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne hcard_f (p.cycleOf u);simp only [mem_filter] at hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     · intro hsc
       exact hne_c (by rw [← hcv,hsc.cycleOf_eq])
     · rw [_a7 hpv,hcv,hc_mem.2]
   · have hge1:1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have hk_mem:k ∈ p.cycleType:=Multiset.count_pos.mp (by omega)
     rw [hct_def,mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov:oL p v=k:=by rw [_a7 hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_d hsc,hov]),hov⟩

private lemma _N {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_k p)=fullCycleType p+{1}:=by
 have hle:=_af p;simp only [fullCycleType,_bO]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _C {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bR p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_G,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aE];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_G p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _a7 hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne:p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_a7 hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _e {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _C];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _aU {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_C p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _F {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_b p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_C,_C,_C]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_b p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_H]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_V]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aO {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_b x₁ x₂ * swap j₁ j₂) * (_b y₁ y₂ * swap i₁ i₂) * _b z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _b y₁ y₂ = _b y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_Q]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_Z y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_Q]
   | inr b =>
     simp only [Perm.mul_apply,_Z]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_Q y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_Z]
 calc (_b x₁ x₂ * swap j₁ j₂) * (_b y₁ y₂ * swap i₁ i₂) * _b z₁ z₂
     = _b x₁ x₂ * (swap j₁ j₂ * _b y₁ y₂) * swap i₁ i₂ * _b z₁ z₂ := by group
   _=_b x₁ x₂ * (_b y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _b z₁ z₂ := by rw [hcomm]
   _=_b x₁ x₂ * _b y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _b z₁ z₂ := by group
   _=_b x₁ x₂ * _b y₁ y₂ * _b z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_b (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_aV,_aV]
   _=1:=by rw [hxyz₁,hxyz₂,_bi]

private lemma _aD {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_b x₁ x₂ * swap j₁ j₂) (_b y₁ y₂ * swap i₁ i₂) (_b z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aO hxyz₁ hxyz₂ u₁ u₂;rw [_o hxyz'];set y':=_b y₁ y₂ * swap i₁ i₂;set z':=_b z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_b y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_b y₁ y₂).SameCycle i₁ a
     · have hb1:(_b y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_m (_b y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_m (_b y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_b y₁ y₂).SameCycle i₂ a
       · have hb2:(_b y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_m (_b y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_m (_b y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_W (_b y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_o hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aJ y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_Q z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_o hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aK y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_Z z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _b y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_Z]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _bV {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_k x * ty;let y':=_k y * t;let z':=_k z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_k y * t=ty * _k y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_R,_w]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_R,_w]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_w,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_k x * ty * (_k y * t) * _k z:=rfl
     _=_k x * ty * (ty * _k y) * _k z:=by rw [hty_conj]
     _=_k x * (ty * ty) * _k y * _k z:=by group
     _=_k x * _k y * _k z:=by simp [ty]
     _=_k (x * y * z):=by rw [← _b8,← _b8]
     _=1:=by rw [hxyz,_bF]
 have htr':Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_w]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_R,_w]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_w]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_k x).SameCycle (y u).succ 0:=_r x (y u);have hny : ¬ (_k y).SameCycle u.succ 0:=_r y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_D (_k x) hnx;rw [_N,_x,_J] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_D (_k y) hny;rw [_N,_x,_J] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_N z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_m (_k y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _d hy_sc0,_X (_k y) hny,_x,_J]
 have hoL_z0:oL z' 0=1:=_J z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_k y).SameCycle u.succ e.succ:=fun h =>
     hne ((_A y u e).mp h)
   have h2 : ¬ (_k y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r y e h.symm
   refine ⟨by rw [_ao (_k y) h1 h2,_x],fun hsc => ?_⟩
   rcases (_m (_k y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_k y).SameCycle u.succ e.succ:=(_A y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_m (_k y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_X (_k y) hny,_x,_J,
     _d hse]
 · intro e;exact ⟨_x z e,fun f => _A z e f⟩

private lemma _bA {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_k x * ty;let y':=_k y;let z':=t * _k z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _k y=_k y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_R,_w]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_R,_w]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_w,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_k x * (ty * _k y) * (t * _k z):=by simp [x',y',z',mul_assoc]
     _=_k x * (_k y * t) * (t * _k z):=by rw [hty_conj]
     _=_k x * _k y * (t * t) * _k z:=by group
     _=_k x * _k y * _k z:=by simp [t]
     _=_k (x * y * z):=by rw [← _b8,← _b8]
     _=1:=by rw [hxyz,_bF]
 have htr':Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_R]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_w,_R,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_w,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_k x).SameCycle (y u).succ 0:=_r x (y u);have hnz : ¬ (_k z).SameCycle u.succ 0:=_r z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_D (_k x) hnx;rw [_N,_x,_J] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_N y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a3 (_k z) hnz;rw [_N,_x,_J] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_z (_k z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_J y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _d hz_sc0,_aN (_k z) hnz,_x,_J]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_k z).SameCycle u.succ e.succ:=fun h =>
     hne ((_A z u e).mp h)
   have h2 : ¬ (_k z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r z e h.symm
   refine ⟨by rw [_bh (_k z) h1 h2,_x],fun hsc => ?_⟩
   rcases (_z (_k z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_k z).SameCycle u.succ e.succ:=(_A z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_z (_k z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_aN (_k z) hnz,_x,_J,
     _d hse]
 · intro e;exact ⟨_x y e,fun f => _A y e f⟩

private lemma _bP {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _k x * t;let y':=t * _k y;let z':=_k z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=t * _k x * (t * t) * _k y * _k z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_k x * _k y * _k z) * t:=by simp [t,mul_assoc]
     _=t * _k (x * y * z) * t:=by rw [← _b8,← _b8]
     _=1:=by rw [hxyz,_bF,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_R]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_w,_R,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_w,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_R,_w]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_w]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_k y).SameCycle u.succ 0:=_r y u;have hnz : ¬ (_k z).SameCycle u.succ 0:=_r z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _k x * t⁻¹ by rw [← htinv],_ba,_N]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a3 (_k y) hny;rw [_N,_x,_J] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_D (_k z) hnz;rw [_N,_x,_J] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_k y).SameCycle u.succ e.succ:=fun h =>
     hne ((_A y u e).mp h)
   have h2 : ¬ (_k y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r y e h.symm
   refine ⟨by rw [_bh (_k y) h1 h2,_x],fun hsc => ?_⟩
   rcases (_z (_k y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_k y).SameCycle u.succ e.succ:=(_A y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_z (_k y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_aN (_k y) hny,_x,_J,
     _d hse]
 · intro e hne
   have h1 : ¬ (_k z).SameCycle u.succ e.succ:=fun h =>
     hne ((_A z u e).mp h)
   have h2 : ¬ (_k z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r z e h.symm
   refine ⟨by rw [_ao (_k z) h1 h2,_x],fun hsc => ?_⟩
   rcases (_m (_k z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_k z).SameCycle u.succ e.succ:=(_A z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_m (_k z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_X (_k z) hnz,_x,_J,
     _d hse]

private def _i (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _Y {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_i d b c):_i d' b c:=by
 subst h;exact ht

private lemma _L {d : ℕ} {b c:Multiset ℕ}
   (ht:_i d b c):_i d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
     rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_u,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_p];exact _u x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_s,hfx,add_comm]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_u z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_u y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bC:_i 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_b5 (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bD (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c:Multiset ℕ},
   k≤ d →
   (∃ (x y z:Perm (Fin d)) (g u:Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v:Fin d,∃ w:Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin d,∃ w:Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bP hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _k x * t;let y':=t * _k y;let z':=_k z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_k x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _k x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _k x * t⁻¹) ^ n=t * (_k x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _k x * t⁻¹) ^ n=t * (_k x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_P x' g').card=(_P (_k x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_p] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_p] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_p,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_x,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _k x * t)=_;rw [hfx',hfx]
     have hrep:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'':fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'':fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e:Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1:t g'=g.succ:=by simp [g',t]
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_w]
     rw [h1,h2,_b9];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_R]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_R]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_a5 y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_a5 y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_E z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_E z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _O {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_i d b ((y0 - m)::ₘc)) :
   _i (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _e hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _d hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _d hu_face,hgoL]
 rcases _bA hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_k x * swap (y u).succ (0:Fin (d+1));let y1:=_k y;let z1:=swap u.succ (0:Fin (d+1)) * _k z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_E x (y u) g (y u)).mpr hu_face;rw [_d hsc_gu];have hns : ¬ (_k x).SameCycle (y u).succ 0:=_r x (y u);have ho:=_X (_k x) hns;rw [_x,_J,hxu_oL,hk_eq] at ho;exact ho
 have hfx1':fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1:fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1':fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1':fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0:x1.SameCycle g1 0:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_E x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_R]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_R] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_b9 y e w).mpr hw1,
       by simpa [y1,_w] using (_E x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_R] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_a5 z u e w).mpr hw1,
       by simpa [y1,_w] using (_E x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bD (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _Y hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bG {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_i d b c) :
   _i (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1:g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0:Fin g:=⟨0,by omega⟩
 let glast:Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_M,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_y,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_M,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_y,hkl] }
 have hXYZ:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0 < k.val
   · have hZp_v:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt:k.val - 1+1 < g:=by omega
     have hkeq:(⟨k.val - 1+1,hlt⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h:k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0:k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v:Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v:Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v:Yp (z e,glast)=(y (z e),z0):=by
       change (if h:glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e:x (y (z e))=e:=by
       have:=congrArg (fun p:Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e:Fin d) (j : ℕ) (hj:j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow:Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e:Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_y]
 have hZp_pow_down : ∀ (e:Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos:0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow:Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step:Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e:Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_y]
 have hYp_sc_k : ∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero:r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1:r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt:r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p:Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e:Fin d) (k:Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ':X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr':Transitive X Y Z:=by
   rw [_o hXYZ'];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
   have hY_mem:Y ∈ G:=subset_closure (by simp)
   have hZ_mem:Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_p] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_p,hsc_congr];exact _p.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_P Yp (e,k)=_P y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_p,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_P Zp (e,k)=_P z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_p,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_p,hXp_sc0] at h;exact _p.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_p,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_p.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_p.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_G Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _e h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _e hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _bR p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_C]
   have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd:g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e:Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _C]
     have hcnt:((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx':fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add:fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0:m=0
     · subst hm0
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _e h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _e h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_C,count_add,mul_add,_C]
     have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1:m=1
     · subst hm1
       have hpart:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d => oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           Finset.mem_singleton,mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,Multiset.count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_af x;omega
     rw [hsumx] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg:d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _am {d xb yc : ℕ} {b c:Multiset ℕ}
   (hb3:3≤ b.card) (hc3:3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum:b.sum=d) (hcsum:c.sum=d)
   (hg1:(b+c).gcd=1) (hle:b.card+c.card - 1≤ d)
   (hxb_in:xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in:yc ∈ c) (hxb_lt:xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum:b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1:g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
     _ae (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_a6 (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1:g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne:c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in:y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc:g1 ∣ yc:=by
       have:yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx:z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy:z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1':g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2:xb < y2:=by
     have hle2:xb≤ y2:=hxb_c y2 hy2_in;have hne2:y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2:g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2:2≤ g2:=by
       have hg2_pos:0 < g2:=_a6 (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1:g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop:Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bN hyc_in hy2_er))
       have hp_xb:p ∣ xb:=by
         have hsub:p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have:xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx:z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy:z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact Multiset.dvd_gcd.mpr hall
     have hbr_ge:b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _a;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _a;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
       have hz2:z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3':c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4':c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le:c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,sum_cons] at h2';rw [sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq:(b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA:(b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB:(c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC:(b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g:g1≠ g2:=by
       intro heq
       have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos:0 < mn:=by omega
     have h3mn:3 * mn≤ g1 * g2:=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle'
         have hg2_3:3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3:3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt:d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra:3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL:(b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL':3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR':2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2:mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3:3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _B (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _i d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _i d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c:1≤ b.card:=card_pos.mpr hb0;have hc_pos_c:1≤ c.card:=card_pos.mpr hc0
     by_cases hb1:b.card=1
     · rcases Multiset.card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hd1:d=1:=by
           have hdvd:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos:0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _bC
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne:c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum:c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt:c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card:c_rest.card=c.card - 1:=card_erase_of_mem hc0_in
         have hgd':({d - c0}+c_rest).gcd * (({d - c0}:Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1:c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _a (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_L hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_a (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_O (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_L (_Y (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hn1:b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne:b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum:b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt:b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hb0_in
         have hgd':(b_rest+{d - b0}).gcd * (b_rest.card+({d - b0}:Multiset ℕ).card - 1)≤ d - b0:=by
           have h1:b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _a (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_a (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_O (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_Y (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _i d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _au hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos:0 < b1:=hb'pos b1 (by simp)
           have hb2_pos:0 < b2:=hb'pos b2 (by simp)
           have hb12_sum:b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max:b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum:c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,sum_cons] at this;simp only [c2,c_er,sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card:c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2:({b2}+c2).gcd * (({b2}:Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1:c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _a (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_a (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_O (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_Y (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _av hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne:c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum:c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [c_er];omega
             have hcer_card:c_er.card=c'.card - 1:=card_erase_of_mem hx_in
             have hx_lt_b2:x < b2:=by
               by_contra hge
               have hxe:x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e:b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs:c'.sum=c'.card * b2:=by
                 have h1:c'=Multiset.replicate c'.card b2:=eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1:b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap:x≤ d+2 - (2+c'.card) :=
               _ae (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _i d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_L hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_O (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_L (_Y (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_a6 (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum:g1 ∣ d - x:=by
                 have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1:d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2:q < c_er.card+1:=by
                   have:g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe:q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge:g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt:g1+1≤ z:=by omega
                 have hrest:=_a (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,sum_cons] at hs
                 have:c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1:1≤ c_er.card:=card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega:c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2:g1 ∣ b2:=by
                   have:b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx:z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1:g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1:x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq:z0=g1:=hall_g1 z0 hz0;have hz0_in:z0 ∈ c':=mem_of_mem_erase hz0;have hle1:x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1:x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2:g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x}:Multiset ℕ)+c_er).gcd
               have hgd2:g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt:d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge:c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_a6 (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2:q < c_er.card+1:=by
                   have:g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2:d - x=c_er.card * g2:=by rw [hq,(by omega:q=c_er.card),mul_comm]
                 have hg12:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2:g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x}:Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_L hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_O (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_L (_Y (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _L (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _av hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _av hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _au hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _au hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1:xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs:b.sum=b.card:=by
                 have h1':b=Multiset.replicate b.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs:c.sum=c.card:=by
                 have h1':c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside:xb≤ xc∧xb < yc
             · rcases _am hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ae hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_O (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_Y (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _am hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ae hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_O (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_L (_Y (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_a6 hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bn hg_pos hgb;have hdc:=_bn hg_pos hgc
   have hdg:g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g)
   set c':=c.map (· / g)
   set d':=d / g
   have hb'sum:b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum:c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1:(b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx:g ∣ x:=gcd_dvd hx
       have hx_in:x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5:g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos':0 < (b'+c').gcd:=_a6 (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1:(b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1:(b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle':b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have:g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_bG hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _Y (Nat.div_mul_cancel hdg) hinf

private def _h (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _ah {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_h d b c w v):_h d' b c w v:=by
 subst h;exact ht

private lemma _aC {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_h d b c w v):_h d c b v w:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hsub hg,hgi⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',?_,?_,?_,?_,?_⟩
 · rw [_s,hfx,add_comm c.card b.card]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · rw [_a4,hzu]
 · rw [_a4,hyu]

private lemma _bv {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_b x₁ x₂) (_b y₁ y₂ * τ) (τ * _b z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_b x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_b y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _b z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_b x₁ x₂ * _b y₁ y₂ * (τ * τ) * _b z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_b (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _aV]
     _=1:=by rw [hxyz₁,hxyz₂,_bi]
 rw [_ap hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_b y₁ y₂).SameCycle e₁ e₂ := _n y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_m (_b y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_m (_b y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _Q y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_m (_b y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _Z y₁ y₂ u₂⟩))
 rcases hsc_e1_y1u1 with ⟨k₁,hk₁⟩;rcases hsc_e2_y2u2 with ⟨k₂,hk₂⟩;rcases hsc_e1_e2 with ⟨km,hkm⟩

 let P₁ : Fin d₁ → Prop:=fun i => ∃ g ∈ H,g e₁ = finSumFinEquiv (Sum.inl i);have hP1_u1:P₁ u₁ := ⟨1,H.one_mem,rfl⟩
 have hP1_all : ∀ i:Fin d₁,P₁ i:=by
   let K₁ : Subgroup (Perm (Fin d₁)):={
     carrier:={ g₁ | ∀ i,P₁ i↔P₁ (g₁ i) }
     mul_mem':=fun ha hb i => (hb i).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha i => by
       have:=(ha (a⁻¹ i)).symm;simpa using this
   }
   have hle₁ : Subgroup.closure ({x₁,y₁}:Set (Perm (Fin d₁)))≤ K₁ := by
     rw [closure_le];intro g₁ hg₁;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₁;rcases hg₁ with hg₁ | hg₁
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_Q]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ac,_Q,_M]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_Q]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ac]
           rw [hinv,Perm.mul_apply,_Q,_M,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_ap hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

 let P₂ : Fin d₂ → Prop:=fun j => ∃ g ∈ H,g e₂ = finSumFinEquiv (Sum.inr j);have hP2_u2:P₂ u₂ := ⟨1,H.one_mem,rfl⟩
 have hP2_all : ∀ j:Fin d₂,P₂ j:=by
   let K₂ : Subgroup (Perm (Fin d₂)):={
     carrier:={ g₂ | ∀ j,P₂ j↔P₂ (g₂ j) }
     mul_mem':=fun ha hb j => (hb j).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha j => by
       have:=(ha (a⁻¹ j)).symm;simpa using this
   }
   have hle₂ : Subgroup.closure ({x₂,y₂}:Set (Perm (Fin d₂)))≤ K₂ := by
     rw [closure_le];intro g₂ hg₂;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₂;rcases hg₂ with hg₂ | hg₂
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_Z]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ac,_Z,_M]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_Z]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ac]
           rw [hinv,Perm.mul_apply,_Z,_M,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_ap hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_M,hgbe]

private lemma _bx {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _h d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _h d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_b x₁ x₂;let y':=_b y₁ y₂ * τ;let z' := τ * _b z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_b x₁ x₂ * _b y₁ y₂ * (τ * τ) * _b z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_b (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _aV]
     _=1:=by rw [hxyz₁,hxyz₂,_bi]
 have htr':Transitive x' y' z' :=
   _bv hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_F,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_D (_b y₁ y₂) (_n y₁ y₂ u₁ u₂);rw [_H,_V,hyu₁,hyu₂,_F,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_v,
             cons_add,add_cons,_v]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_a3 (_b z₁ z₂) (_n z₁ z₂ u₁ u₂);rw [_H,_V,hzu₁,hzu₂,_F,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_v,
             cons_add,add_cons,_v]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _b7 {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _h d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _T;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_i (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _B (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _e (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _d hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _d hxu₁,hgoL,hcard_sub]
 have hlift:=_bA hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_k x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_k x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_k x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_k y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_v]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _k z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _k z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _k z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _ah hdim
 refine ⟨_k x₀ * swap (y₀ u₁).succ 0,_k y₀,swap u₁.succ 0 * _k z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aB {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _h d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _T;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_i d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _B ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
     (by simp) (by simp)
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb
     · omega
     · exact hbr_pos x hxb
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · simp only [sum_cons];exact hbsum
   · simp only [sum_cons];exact hcsum
   · rw [hgcd,one_mul,hcard_eq];exact hle
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _e (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _aU y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_G y u).mp (hall1 _ hbr)

   let K:Subgroup (Perm (Fin d)):={
     carrier:={ g | ∀ u,z.SameCycle u₀ u↔z.SameCycle u₀ (g u) }
     mul_mem':=fun ha hb u => (hb u).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha u => by have:=(ha (a⁻¹ u)).symm;simpa using this
   }
   have hleK:Subgroup.closure ({y,z}:Set (Perm (Fin d)))≤ K:=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg
     · rw [hg];intro u;constructor
       · intro hsc;rw [hy_fix u hsc];exact hsc
       · intro hsc;have hyu_fix:=hy_fix (y u) hsc;have:y u=u:=y.injective hyu_fix
         rwa [this] at hsc
     · rw [hg];intro u;constructor
       · intro hsc;exact hsc.trans ⟨1,by simp⟩
       · intro hsc;exact hsc.trans ⟨-1,by simp⟩
   rcases _e (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_o hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_G y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _d hsc,hu₀]⟩

private lemma _bf {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _h d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _T (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_i (d - 2) (1::ₘb_sub) c_rem:=by
   apply _B ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _e (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _d hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_G y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _d hxu₁,hgoL,hcard0]

 have hW:=_bV hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _k x₀ * swap (y₀ u₁).succ 0;let y₁ := _k y₀ * swap u₁.succ 0;let z₁ := _k z₀
 have hfx₁_eq:fullCycleType x₁ =
     (b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₁ + {oL x₀ (y₀ u₁)}=fullCycleType x₀ + {oL x₀ (y₀ u₁)+1} at hfx₁;rw [hoL_x1,hfx₀,hcard0] at hfx₁
   have hrep:d - 2 - (b_rem.card+c_rem.card - 1)=d - (b_rem.card+c_rem.card+1):=by omega
   have hinc:b_rem.card+c_rem.card - 1+1=b_rem.card+c_rem.card:=by omega
   rw [hrep,hinc] at hfx₁
   have hcancel:fullCycleType x₁ + {b_rem.card+c_rem.card - 1} =
       ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card - 1}:=by
     calc fullCycleType x₁ + {b_rem.card+c_rem.card - 1}
         = ((b_rem.card+c_rem.card - 1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=hfx₁
       _=((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq:fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel:fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq:fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_v]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_w,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _k x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_X (_k x₀) (_r x₀ u₁),
     _x,_J]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_bA hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _k x₁ * swap (y₁ 0).succ 0;let y₂ := _k y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _k z₁
 have hfx₂_eq:fullCycleType x₂ =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₂ + {oL x₁ (y₁ 0)}=fullCycleType x₁ + {oL x₁ (y₁ 0)+1} at hfx₂;rw [hoL_x1_y10,hfx₁_eq] at hfx₂
   have hcancel:fullCycleType x₂ + {b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType x₂ + {b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₂
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq:fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_v,cons_swap]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel:fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hoL_y2:oL y₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2:oL z₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim:d - 2+1+1=d:=by omega
 apply _ah hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _bb :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _h d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _b7 (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _aC (_b7 (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aB hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _aC (_aB hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_a2 hx_big_mem;have hcr_ne:c_rem≠ 0:=_a2 hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_a2 hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_a2 hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_h (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_bP hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _k x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _k y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _k y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _k y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_k z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_k z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_k z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _ah hdim
       refine ⟨swap u₀.succ 0 * _k x₀ * swap u₀.succ 0,swap u₀.succ 0 * _k y₀,
         _k z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bf hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _aC (_bf (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _h d (w'::ₘbr) (v'::ₘcr) w' v':=by
       intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb,hyb_mem,hyb2⟩;let br_sub:=br.erase 1;let cr_sub:=(yb - 1)::ₘ(cr.erase yb);have hbr_eq:1::ₘbr_sub=br:=cons_erase h1br;have hcr_eq:yb::ₘ(cr.erase yb)=cr:=cons_erase hyb_mem
       have hbr_card:br_sub.card+1=br.card:=by
         have:=congrArg Multiset.card hbr_eq;simp only [card_cons] at this;omega
       have hcr_card:cr_sub.card=cr.card:=by
         have:=congrArg Multiset.card hcr_eq;simp only [cr_sub,card_cons] at this ⊢;omega
       have hbr_sum:1+br_sub.sum=br.sum:=by
         have:=congrArg Multiset.sum hbr_eq;simp only [sum_cons] at this;omega
       have hcr_sum:cr_sub.sum+1=cr.sum:=by
         have:=congrArg Multiset.sum hcr_eq;simp only [cr_sub,sum_cons] at this ⊢;omega

       have h1_sub:1 ∈ br_sub∨1 ∈ cr_sub:=by
         by_contra hno1
         push Not at hno1
         have hge2_sum : ∀ {s:Multiset ℕ},(∀ x ∈ s,2≤ x)→ 2 * s.card≤ s.sum:=by
           intro s hs
           induction s using induction_on with
           | empty => simp
           | cons a t iht =>
             simp only [card_cons,sum_cons];have ha:=hs a (mem_cons_self _ _);have ht:=iht (fun x hx => hs x (mem_cons_of_mem hx));omega
         have hsb2:2 * br_sub.card≤ br_sub.sum:=hge2_sum (fun x hx => by
           have hxp:=hbr' x (mem_of_mem_erase hx);have hx1:x≠ 1:=fun h => hno1.1 (h ▸ hx)
           omega)
         have hsc2:2 * cr_sub.card≤ cr_sub.sum:=hge2_sum (fun y hy => by
           have hyp:0 < y:=by
             rcases mem_cons.mp hy with rfl | hy2
             · omega
             · exact hcr' y (mem_of_mem_erase hy2)
           have hy1:y≠ 1:=fun h => hno1.2 (h ▸ hy)
           omega)
         omega
       have hprev:_h (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
         apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
         · intro x hx;exact hbr' x (mem_of_mem_erase hx)
         · intro y hy;rcases mem_cons.mp hy with rfl | hy2
           · omega
           · exact hcr' y (mem_of_mem_erase hy2)
         · omega
         · omega
         · omega
         · exact h1_sub
       rcases hprev with ⟨x₀,y₀,z₀,u_edge,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu,hzu⟩
       have hcard0:(w'::ₘbr_sub).card+(v'::ₘcr_sub).card - 1=d - 1:=by
         simp only [card_cons];omega
       have hfx0_sing:fullCycleType x₀ = {d - 1}:=by
         rw [hfx₀,hcard0,Nat.sub_self,replicate_zero];rfl
       have hfz0_form:fullCycleType z₀ = oL z₀ u_edge::ₘ(yb - 1)::ₘ(cr.erase yb):=by
         rw [hzu,hfz₀]
       rcases _az z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_aH hfx0_sing (y₀ u₀);have hB:=_bA hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_k x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_k x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_k x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_k y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_v,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _k z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _k z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _k z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_q]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _ah hdim
       refine ⟨_k x₀ * swap (y₀ u₀).succ 0,_k y₀,swap u₀.succ 0 * _k z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _aC (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _ab {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_i (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _h d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _e (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _d hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _d hxu₁,hgoL,hcard_sub]
 rcases _bA hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_k x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_k x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_k x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_k y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_v]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _k z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _k z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _k z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _ah hdim
 refine ⟨_k x₀ * swap (y₀ u₁).succ 0,_k y₀,swap u₁.succ 0 * _k z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aT {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_i (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _h d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _aC (_ab hw2 hd1 (by omega) (_L hmt))

private lemma _bk {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,x≤ m) :
   s.sum≤ s.card * m:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _a1 {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_af p;omega

private lemma _bL {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _k x * t;let y':=t * _k y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_w]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_k x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _k x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_k x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_p] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_p] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_x]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _A x (y a) (y b)

private lemma _by {d f1 f2 s w v k : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (_hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (_hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hk_lt_B:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le_C:f1 - 2 - k≤ Lc.length)
   (hno_j11:w+_f Lb k < 1+_g Lc (f1 - 2 - k) →
     2+_g Lb (k+1)≤ (v - 1)+_f Lc (f1 - 2 - k - 1)) :
   (¬ (1+_g Lc (f1 - 2 - k)≤ w+_f Lb k) →
     2+_g Lb (k+1)≤ (v - 1)+_f Lc (f1 - 2 - (k+1)) ∧
     2+_g Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_f Lc (f1 - 2 - (k+1))) ∧
   (¬ (f1≤ w+_f Lb k) →
     2+_g Lb (k+1)≤ (v - 1)+_f Lc (f1 - 2 - (k+1)) ∧
     2+_g Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_f Lc (f1 - 2 - (k+1))) ∧
   (¬ (1+_g Lc (f1 - 2 - k)≤ d - f2) →
     2+_g Lb (k+1)≤ (v - 1)+_f Lc (f1 - 2 - (k+1)) ∧
     2+_g Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_f Lc (f1 - 2 - (k+1))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2;set kc:=f1 - 2 - k
 have hkc1_eq:f1 - 2 - (k+1)=kc - 1:=by omega
 have hstep_b:=_ai hsort_b hk_lt_B hLb_le
 have hstep_c:_g Lc kc≤ _f Lc (kc - 1)+v:=by
   have h:=_ai hsort_c (k:=kc - 1) (by omega) hLc_le
   rwa [show kc - 1+1=kc by omega] at h
 have hmax_b_2:=_t hLb2 (k:=k) (by omega)
 have hmax_c_2:=_t hLc2 (k:=kc - 1) (by omega)
 have hcompl_b:=_l Lb (k:=k+1) (by omega)
 have hcompl_c:=_l Lc (k:=kc) hkc_le_C
 have hrem_b:=_t hLb2 (k:=Lb.length - (k+1)) (by omega)
 have hrem_c:=_t hLc2 (k:=Lc.length - kc) (by omega)
 rw [hkc1_eq]
 have hj11:w+_f Lb k < 1+_g Lc kc →
     2+_g Lb (k+1)≤ (v - 1)+_f Lc (kc - 1):=hno_j11
 clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
 refine ⟨fun hnp1 => ⟨hj11 (by omega),by omega,by omega⟩,
   fun hnp2 => ⟨by omega,by omega,by omega⟩,
   fun hnp3 => ⟨by omega,by omega,by omega⟩⟩

private lemma _aW {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hP_hi :
     (1+_g Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_f Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_f Lb (min Lb.length (f1 - 2))) ∧
     (1+_g Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2))
   (hQ_lo :
     (2+_g Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_f Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_g Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_f Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))) :
   (∃ k,k≤ Lb.length∧k≤ f1 - 2∧f1 - 2 - k≤ Lc.length ∧
     max (max (2+_g Lb k) (1+_g Lc (f1 - 2 - k))) f1 ≤
     min (min (w+_f Lb k) ((v - 1)+_f Lc (f1 - 2 - k))) (d - f2)) ∨
   (∃ k,k < Lb.length∧1≤ f1 - 2 - k∧f1 - 2 - k≤ Lc.length ∧
     w+_f Lb k < 1+_g Lc (f1 - 2 - k) ∧
     (v - 1)+_f Lc (f1 - 2 - k - 1) < 2+_g Lb (k+1)):=by
 by_contra hneither
 push Not at hneither;rcases hneither with ⟨hno_ov,hno_j11⟩
 have hlohi:max 0 (f1 - 2 - Lc.length)≤ min Lb.length (f1 - 2):=by omega
 have hnojump:=fun k (hlo_k:max 0 (f1 - 2 - Lc.length)≤ k) (hk_hi:k < min Lb.length (f1 - 2)) =>
   _by hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hres_sum
     hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
     (hno_j11 k (by omega) (by omega) (by omega))
 rcases _bT hlohi
   (fun k => 1+_g Lc (f1 - 2 - k)≤ w+_f Lb k)
   (fun k => f1≤ w+_f Lb k)
   (fun k => 1+_g Lc (f1 - 2 - k)≤ d - f2)
   (fun k => 2+_g Lb k≤ (v - 1)+_f Lc (f1 - 2 - k))
   (fun k => 2+_g Lb k≤ d - f2)
   (fun k => f1≤ (v - 1)+_f Lc (f1 - 2 - k))
   hP_hi hQ_lo hnojump with ⟨k,hlo_k,hk_hi,hp1,hp2,hp3',hq1,hq2,hq3⟩
 have hle_b:=_S hsort_b (k:=k) (by omega)
 have hle_c:=_S hsort_c (k:=f1 - 2 - k) (by omega)
 exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

private lemma _b3 {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hB_hi_ok:Lb.length < f1 - 2 →
     B_res.sum+2≤ v+C_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)) ∧
     f2+1≤ v+C_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)))
   (hC_lo_ok:Lc.length < f1 - 2 →
     C_res.sum+2≤ w+B_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)) ∧
     f2+1≤ w+B_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card))) :
   ((1+_g Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_f Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_f Lb (min Lb.length (f1 - 2))) ∧
     (1+_g Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2)) ∧
   ((2+_g Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_f Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_g Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_f Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;constructor
 · by_cases hhiB:f1 - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_g Lc 0=0:=rfl;have hmax_ge:=_t hLb2 (k:=f1 - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_f Lb Lb.length=Lb.sum:=by simp [_f]
     have hcompl:=_l Lc (k:=f1 - 2 - Lb.length) (by omega)
     have hmax_c:=_t hLc2 (k:=Lc.length - (f1 - 2 - Lb.length)) (by omega)
     have hrem_eq:Lc.length - (f1 - 2 - Lb.length)=f2 - 1 - (B_res.card+C_res.card):=by omega
     rw [hrem_eq] at hcompl hmax_c
     have hok:=hB_hi_ok (by omega)
     have hLb_ge2:2 * Lb.length≤ Lb.sum:=by
       simpa [_f] using _t hLb2 (k:=Lb.length) le_rfl
     have hLc_ge2:2 * Lc.length≤ Lc.sum:=by
       simpa [_f] using _t hLc2 (k:=Lc.length) le_rfl
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:f1 - 2≤ Lc.length
   · rw [show max 0 (f1 - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_g Lb 0=0:=rfl;have hmax_ge:=_t hLc2 (k:=f1 - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (f1 - 2 - Lc.length)=f1 - 2 - Lc.length by omega,
       show f1 - 2 - (f1 - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_f Lc Lc.length=Lc.sum:=by simp [_f]
     have hcompl:=_l Lb (k:=f1 - 2 - Lc.length) (by omega)
     have hmax_b:=_t hLb2 (k:=Lb.length - (f1 - 2 - Lc.length)) (by omega)
     have hrem_eq:Lb.length - (f1 - 2 - Lc.length)=f2 - 1 - (B_res.card+C_res.card):=by omega
     rw [hrem_eq] at hcompl hmax_b
     have hok:=hC_lo_ok (by omega)
     have hLb_ge2:2 * Lb.length≤ Lb.sum:=by
       simpa [_f] using _t hLb2 (k:=Lb.length) le_rfl
     have hLc_ge2:2 * Lc.length≤ Lc.sum:=by
       simpa [_f] using _t hLc2 (k:=Lc.length) le_rfl
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩

private lemma _U {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hCp_sp:Cp=C1+C2_rem)
   (hB1c:B1.card=k) (hC1c:C1.card=f1 - 2 - k) (hk_f:k≤ f1 - 2)
   (hw1:1≤ w1) (hv1:1≤ v1) (hwv1:3≤ w1+v1) (hww:w1+w2=w) (hvv:v1+v2=v)
   (hB1s:w1+1+B1.sum=d1) (hC1s:v1+C1.sum=d1) (hd1_lo:f1≤ d1) (hd1_hi:d1+f2≤ d)
   (hT2:_h (d - d1) (w2::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) w2 v2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by
   have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inl hx))).1;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by
   have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inl hy))).1;omega
 have hB2c:B2_rem.card+k=Bp.card:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2c:C2_rem.card+(f1 - 2 - k)=Cp.card:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hT1:_h d1 (w1::ₘ1::ₘB1) (v1::ₘC1) w1 v1:=by
   apply _bb d1 (by simp only [card_cons,hB1c,hC1c];omega)
     hw1 hv1 hwv1
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hB1_pos x hxb
   · exact hC1_pos
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons,hB1c,hC1c];omega
   · exact Or.inl (mem_cons_self 1 B1)
 rcases _bx hT1 hT2 with ⟨x_p,y_p,z_p,hfx,hfy,hfz,hxyz,htr⟩
 apply _aY (show d1+(d - d1)=d by omega)
 refine ⟨x_p,y_p,z_p,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:(1::ₘB1).card+C1.card+1=f1:=by simp only [card_cons,hB1c,hC1c];omega
   have h2:(B_res+B2_rem).card+(C_res+C2_rem).card+1=f2:=by
     simp only [card_add];omega
   rw [h1,h2]
   have hs_eq:(d1 - f1)+(d - d1 - f2)=s:=by omega
   rw [← hs_eq,replicate_add];simp only [← singleton_add];abel
 · rw [hfy,hww,hBp_sp];simp only [← singleton_add];abel
 · rw [hfz,hvv,hCp_sp];simp only [← singleton_add];abel

private lemma _b0 {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hB1c:B1.card=k) (hk_f:k≤ f1 - 2) (hkc_le:f1 - 2 - k≤ Cp.card)
   (hB2_ne:B_res+B2_rem≠ 0)
   (hd1_le:(w+B1.sum)+f2+1≤ d)
   (hov_lo1:1+_g (Cp.sort (· ≤ ·)) (f1 - 2 - k)≤ w+B1.sum)
   (hov_f1:f1≤ w+B1.sum)
   (hlt1:w+B1.sum < (v - 1)+_f (Cp.sort (· ≤ ·)) (f1 - 2 - k))
   (hgcd_T2 : ∀ (C2_rem:Multiset ℕ) (v2 : ℕ),
     C2_rem≤ Cp→ 2≤ v2→ v2+C_res.sum+C2_rem.sum=d - (w+B1.sum) →
     C2_rem.card=Cp.card - (f1 - 2 - k) →
     ((B_res+B2_rem)+((v2 - 1)::ₘ(C_res+C2_rem))).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hgap_c:_bQ (v - 2) Lc:=by
   intro i hi
   have hi':i < Lc.length:=by omega
   have h1:=hCp_bd Lc[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hCp_bd Lc[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=w+B1.sum
 have hstep_c:d1+1 - (v - 1)≤ _g Lc kc∨_f Lc kc≤ d1 - 1 ∨
     v - 2≤ (d1 - 1) - (d1+1 - (v - 1))+1:=by
   by_cases h0:d1+1 - (v - 1)=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b2 hsort_c hgap_c (by omega:kc≤ Lc.length) (by omega) (by omega)
   (by omega) hstep_c with ⟨C1,C2_rem,hCp_sp,hC1c,hSC_lo,hSC_hi⟩
 rw [hLc_coe] at hCp_sp;set v1:=d1 - C1.sum;set v2:=v - v1
 have hB2_card:B2_rem.card=Bp.card - k:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2_card:C2_rem.card=Cp.card - kc:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hB2_sum:B1.sum+B2_rem.sum=Bp.sum:=by
   have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
 have hC2_sum:C1.sum+C2_rem.sum=Cp.sum:=by
   have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
 have hf2_eq:(B_res+B2_rem).card+((v2 - 1)::ₘ(C_res+C2_rem)).card - 1=f2 - 1:=by
   simp only [card_cons,card_add,hB2_card,hC2_card]
   have hkb:k≤ Bp.card:=by
     have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
   clear * - hBC hkb hk_f hkc_le hf1 hf2 kc;omega
 have hT2_mt:_i (d - d1 - 1) (B_res+B2_rem) ((v2 - 1)::ₘ(C_res+C2_rem)):=by
   apply _B f2
   · clear * - hf2_eq hf2;omega
   · exact hB2_ne
   · exact cons_ne_zero
   · intro x hx;rcases mem_add.mp hx with hr | hb
     · have:=hBres_ge2 x hr;omega
     · have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hb))).1;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy1
     · clear * - hSC_lo hSC_hi hv3 v1 v2;omega
     · rcases mem_add.mp hy1 with hr | hc
       · have:=hCres_ge2 y hr;omega
       · have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hc))).1;omega
   · simp only [sum_add];clear * - hB_sum hB2_sum hd1_le d1;omega
   · simp only [sum_cons,sum_add];clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1;omega
   · rw [hf2_eq]
     exact hgcd_T2 C2_rem v2 (hCp_sp ▸ Multiset.le_add_left _ _)
       (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
       (by clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1;omega) hC2_card
 have hT2:_h (d - d1) (1::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) 1 v2 :=
   _ab (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _U (w1:=w - 1) (v1:=v1) (w2:=1) (v2:=v2)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hw3;omega) (by clear * - hSC_hi hw3 v1 d1;omega)
   (by clear * - hw3 hSC_hi v1 d1;omega) (by clear * - hw3;omega)
   (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1;omega) (by clear * - hw3 d1;omega)
   (by clear * - hSC_hi hw3 v1 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _aZ {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp C1 C2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hCp_sp:Cp=C1+C2_rem) (hk_le:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hC1c:C1.card=f1 - 2 - k)
   (hC2_ne:C_res+C2_rem≠ 0)
   (hd1_le:((v - 1)+C1.sum)+f2+1≤ d)
   (hov_lo2:2+_g (Bp.sort (· ≤ ·)) k≤ (v - 1)+C1.sum)
   (hov_f1:f1≤ (v - 1)+C1.sum)
   (hlt2:(v - 1)+C1.sum < w+_f (Bp.sort (· ≤ ·)) k)
   (hgcd_T2 : ∀ (B2_rem:Multiset ℕ) (w2 : ℕ),
     B2_rem≤ Bp→ 2≤ w2→ w2≤ w - 1→ w2+B_res.sum+B2_rem.sum=d - ((v - 1)+C1.sum) →
     B2_rem.card=Bp.card - k →
     (((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hgap_b:_bQ (w - 2) Lb:=by
   intro i hi
   have hi':i < Lb.length:=by omega
   have h1:=hBp_bd Lb[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hBp_bd Lb[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=(v - 1)+C1.sum
 have hstep_b:d1+1 - w≤ _g Lb k∨_f Lb k≤ d1 - 2 ∨
     w - 2≤ (d1 - 2) - (d1+1 - w)+1:=by
   by_cases h0:d1+1 - w=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b2 hsort_b hgap_b (by omega:k≤ Lb.length) (by omega) (by omega)
   (by omega) hstep_b with ⟨B1,B2_rem,hBp_sp,hB1c,hSB_lo,hSB_hi⟩
 rw [hLb_coe] at hBp_sp;set w1:=d1 - 1 - B1.sum;set w2:=w - w1
 have hB2_card:B2_rem.card=Bp.card - k:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2_card:C2_rem.card=Cp.card - kc:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hB2_sum:B1.sum+B2_rem.sum=Bp.sum:=by
   have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
 have hC2_sum:C1.sum+C2_rem.sum=Cp.sum:=by
   have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
 have hf2_eq:((w2 - 1)::ₘ(B_res+B2_rem)).card+(C_res+C2_rem).card - 1=f2 - 1:=by
   simp only [card_cons,card_add,hB2_card,hC2_card]
   have hkc_le:kc≤ Cp.card:=by
     have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
   clear * - hBC hk_le hk_f hkc_le hf1 hf2 kc;omega
 have hT2_mt:_i (d - d1 - 1) ((w2 - 1)::ₘ(B_res+B2_rem)) (C_res+C2_rem):=by
   apply _B f2
   · clear * - hf2_eq hf2;omega
   · exact cons_ne_zero
   · exact hC2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · clear * - hSB_lo hSB_hi hw3 w1 w2;omega
     · rcases mem_add.mp hx1 with hr | hb
       · have:=hBres_ge2 x hr;omega
       · have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hb))).1;omega
   · intro y hy;rcases mem_add.mp hy with hr | hc
     · have:=hCres_ge2 y hr;omega
     · have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hc))).1;omega
   · simp only [sum_cons,sum_add];clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1;omega
   · simp only [sum_add];clear * - hC_sum hC2_sum hv3 hd1_le d1;omega
   · rw [hf2_eq]
     exact hgcd_T2 B2_rem w2 (hBp_sp ▸ Multiset.le_add_left _ _)
       (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
       (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
       (by clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1;omega) hB2_card
 have hT2:_h (d - d1) (w2::ₘ(B_res+B2_rem)) (1::ₘ(C_res+C2_rem)) w2 1 :=
   _aT (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _U (w1:=w1) (v1:=v - 1) (w2:=w2) (v2:=1)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hv3;omega)
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
   (by clear * - hv3;omega) (by clear * - hSB_hi hv3 w1 d1;omega)
   (by clear * - hv3 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _a0 {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_i d₂ B_t (v_t::ₘC_t)) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=B₁ + B_t ∧
     fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t) ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ a b:Fin d₁,z₁.SameCycle a b→ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ a b:Fin d₁,¬ z₁.SameCycle u₀ a→ ¬ z₁.SameCycle a b →
       ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ w:Fin d₁,¬ z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ w:Fin d₁,z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=v₀ + v_t) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ a b:Fin d₁,x₁.SameCycle (y₁ a) (y₁ b) →
       x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
     (∀ w:Fin d₁,oL y (finSumFinEquiv (Sum.inl w))=oL y₁ w) ∧
     (∀ a b:Fin d₁,y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
       y₁.SameCycle a b):=by
 rcases ht with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,_,hzf₂⟩
 have hv_mem:v_t ∈ fullCycleType z₂ := by rw [hfz₂];exact mem_cons_self _ _
 rcases _e hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _d hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _d hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_o hxyz₁'];rw [_o hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_o hxyz₂'];rw [_o hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_b x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_b z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_b y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_aO hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aD hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_o hxyz];rw [_o halg'] at htr'
   have hle:Subgroup.closure ({Z',Y'}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqz | hq'
     · rw [hqz,← inv_inv Z'];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Y']
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htr' a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hsc_x_z1:x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀):=by
   have h1:x₁ (y₁ u₀)=z₁⁻¹ u₀ := by
     have ha:(x₁ * y₁ * z₁) (z₁⁻¹ u₀)=z₁⁻¹ u₀ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₁ z₁⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hsc_x_z2:x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂):=by
   have h1:x₂ (y₂ u₂)=z₂⁻¹ u₂ := by
     have ha:(x₂ * y₂ * z₂) (z₂⁻¹ u₂)=z₂⁻¹ u₂ := by rw [hxyz₂];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₂ z₂⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hnot_x : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _n x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _n z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_D (_b x₁⁻¹ x₂⁻¹) hnot_x
   rw [_F,_H,_V,_s,_s,
     _a4,_a4,hfx₁,hfx₂,hfT_eq,_d hsc_x_z1,hxyu₀,
     _d hsc_x_z2,hxyu₂] at h
   rw [← _s X'] at h
   have h2:fullCycleType x+({f₂}+{B_t.card+C_t.card}) =
       (f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
       ({f₂}+{B_t.card+C_t.card}):=by
     calc fullCycleType x+({f₂}+{B_t.card+C_t.card})
         = fullCycleType x+{f₂,B_t.card+C_t.card}:=rfl
       _=(f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
           ((B_t.card+C_t.card)::ₘMultiset.replicate (d₂ - (B_t.card+C_t.card)) 1) +
           {f₂ + (B_t.card+C_t.card)}:=h
       _=(f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
           ({f₂}+{B_t.card+C_t.card}):=by
           rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy_eq:y=_b y₁ y₂ := by simp [y,Y',_ac]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_F,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_D (_b z₁⁻¹ z₂⁻¹) hnot_z
   rw [_F,_H,_V,_s,_s,
     _a4,_a4,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _s Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_b p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_b p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Q,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ac,_Q,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_b p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Q,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ac,_Q,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_Q]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_m (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_m (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_W (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_W (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_a4,_ao (_b z₁⁻¹ z₂⁻¹) hw1 hw2,
     _H,_a4]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_m (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_a4,← _d hsc,
     _X (_b z₁⁻¹ z₂⁻¹) hnot_z,_H,_V,
     _a4,_a4,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _n x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a4,_ao (_b x₁⁻¹ x₂⁻¹) hw1 hw2,
       _H,_a4]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a4,← _d hjw,
       _X (_b x₁⁻¹ x₂⁻¹) hnot_x,_H,_V,
       _a4,_a4,_d hsc_x_z1,hxyu₀,_d hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_m (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _n x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_W (_b x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_H]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _aq {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_i dL brL (t::ₘcrL))
   (hR:_i dR (t::ₘbrR) crR) :
   _h (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_a1 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_h (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _ab (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_G y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_G z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_G x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _aU x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _e ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _d hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _d hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_b x₁ x₂ * swap j₁ j₂;let Y:=_b y₁ y₂ * swap i₁ i₂;let Z:=_b z₁ z₂;have hXYZ:X * Y * Z=1:=_aO hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aD hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_b x₁ x₂).SameCycle j₁ j₂ := _n x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_D (_b x₁ x₂) hnot_x;rw [_F,_H,_V,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_a1 x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_a1 x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     omega
   rw [hcard_tot]
   have h2:fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card}) =
       (((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
         Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
       ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
     calc fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card})
         = fullCycleType X+{brL.card+crL.card+1,brR.card+crR.card}:=rfl
       _=((brL.card+crL.card+1)::ₘMultiset.replicate (dL+1 - (brL.card+crL.card+1)) 1) +
           ((brR.card+crR.card)::ₘMultiset.replicate (dR - (brR.card+crR.card)) 1) +
           {(brL.card+crL.card+1)+(brR.card+crR.card)}:=h
       _=(((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
             Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
           ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
           rw [← hrep_tot,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy:fullCycleType Y=(t+1)::ₘ(brL+brR):=by
   have h:=_D (_b y₁ y₂) hnot_y;rw [_F,_H,_V,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_b z₁ z₂ from rfl,_F,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_b y₁ y₂ * swap i₁ i₂ from rfl,_X (_b y₁ y₂) hnot_y,
     _H,_V,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_b z₁ z₂ from rfl,_H,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _bd (t : ℕ) (ht:1≤ t):_i t {t} {t}:=by
 apply _B 2
 · simp
 · exact Multiset.singleton_ne_zero _
 · exact Multiset.singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _ax ht (gcd_dvd (by simp))
   omega

private lemma _ak {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_i d br cr) :
   _h (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_aq ht1 hd1 hmt (_bd t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_ah hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _b6 {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_i d br cr) :
   _h (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _aC (_ak ht1 hd1 ht_mem (_L hmt))

private lemma _as {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_i d₂ (w_t::ₘB_t) C_t) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=(w₀ + w_t)::ₘ(B₁_rem+B_t) ∧
     fullCycleType z=C₁ + C_t ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ a b:Fin d₁,y₁.SameCycle a b→ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ a b:Fin d₁,¬ y₁.SameCycle u₀ a→ ¬ y₁.SameCycle a b →
       ¬ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ w:Fin d₁,¬ y₁.SameCycle u₀ w→ oL y (finSumFinEquiv (Sum.inl w))=oL y₁ w) ∧
     (∀ w:Fin d₁,y₁.SameCycle u₀ w→ oL y (finSumFinEquiv (Sum.inl w))=w₀ + w_t) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ a b:Fin d₁,x₁.SameCycle (y₁ a) (y₁ b) →
       x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
     (∀ w:Fin d₁,oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ a b:Fin d₁,z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
       z₁.SameCycle a b):=by
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_o hxyz₁'];rw [_o hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hz1_eq : ∀ w:Fin d₁,z₁⁻¹ w=x₁ (y₁ w):=fun w => by
   have h1:z₁⁻¹ = x₁ * y₁ := by
     calc z₁⁻¹ = (x₁ * y₁ * z₁) * z₁⁻¹ := by rw [hxyz₁,one_mul]
       _=x₁ * y₁ := by group
   rw [h1,Perm.mul_apply]
 have hsc_x1 : ∀ a b:Fin d₁,x₁⁻¹.SameCycle (z₁⁻¹ a) (z₁⁻¹ b)↔x₁.SameCycle (y₁ a) (y₁ b):=by
   intro a b;rw [_u,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_a4,hz1_eq w]
   exact (_d (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _a0 x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_s,hfx₁]) (by rw [_s,hfz₁])
   (by rw [_s,hfy₁]) (by rw [_a4,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_L ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_o hxyz];rw [_o hXYZ] at htrX
   have hle:Subgroup.closure ({Y,Z}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqY | hq'
     · rw [hqY,← inv_inv Y];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Z]
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htrX a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hY_eq : ∀ w:Fin (d₁ + d₂),y w=x⁻¹ (Y w):=fun w => by
   have h1:Z⁻¹ = X * Y:=by
     calc Z⁻¹ = (X * Y * Z) * Z⁻¹ := by rw [hXYZ,one_mul]
       _=X * Y:=by group
   change Z⁻¹ w=X (Y w);rw [h1,Perm.mul_apply]
 have hoL_x : ∀ w:Fin (d₁ + d₂),oL x (y w)=oL X (Y w):=fun w => by
   rw [hY_eq w];change oL X⁻¹ (X (Y w))=oL X (Y w)
   rw [_a4];exact (_d (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_u]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_s,hfx,hcard_comm]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · intro a b hab;rw [_u];exact hzsc a b ((_u _ _ _).mpr hab)
 · intro a b h1 h3;rw [_u];exact hzdisj a b (mt (_u _ _ _).mp h1) (mt (_u _ _ _).mp h3)
 · intro w hw;rw [_a4,hzo_out w (mt (_u _ _ _).mp hw),_a4]
 · intro w hw;rw [_a4,hzo_in w ((_u _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_a4,hyo w,_a4]
 · intro a b;rw [_u,hysc a b,_u]

private lemma _aI {u a D : ℕ} {R:Multiset ℕ}
   (hu_odd:Odd u) (hu3:3≤ u) (ha_odd:Odd a) (ha1:1≤ a)
   (hR : ∀ x ∈ R,Even x∧2≤ x)
   (hsum:(u::ₘa::ₘR).sum=2 * D) :
   (u::ₘa::ₘR).gcd * (R.card+1)≤ D:=by
 have _:=ha_odd;set S:=u::ₘa::ₘR;set g:=S.gcd;have hg_dvd_u:g ∣ u:=gcd_dvd (mem_cons_self _ _);have hg_dvd_a:g ∣ a:=gcd_dvd (mem_cons_of_mem (mem_cons_self _ _));have hg_odd:Odd g:=Odd.of_dvd_nat hu_odd hg_dvd_u
 have hg_pos:0 < g:=by rcases hg_odd with ⟨k,hk⟩;omega
 by_cases hg1:g=1
 · rw [hg1,one_mul];have hR2:R.card * 2≤ R.sum:=_a (s:=R) (m:=2) (fun x hx => (hR x hx).2);simp only [S,sum_cons] at hsum;omega
 · have hg3:3≤ g:=by rcases hg_odd with ⟨k,hk⟩;omega
   have hu_ge:g≤ u:=_ax (by omega) hg_dvd_u
   have ha_ge:g≤ a:=_ax (by omega) hg_dvd_a
   have hcop:Nat.Coprime 2 g:=by
     rw [Nat.coprime_two_left];exact hg_odd
   have hR_2g : ∀ x ∈ R,2 * g≤ x:=fun x hx => by
     have h2x:2 ∣ x:=even_iff_two_dvd.mp (hR x hx).1;have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem (mem_cons_of_mem hx));have h2gx:2 * g ∣ x:=hcop.mul_dvd_of_dvd_of_dvd h2x hgx
     exact _ax (by have:=(hR x hx).2;omega) h2gx
   have hR_sum:R.card * (2 * g)≤ R.sum:=_a (s:=R) (m:=2 * g) hR_2g;simp only [S,sum_cons] at hsum
   have hmul:g * (R.card+1) * 2=g+g+R.card * (2 * g):=by ring
   omega

private lemma _at {L:List ℕ} (hL : ∀ x ∈ L,2≤ x) :
   2 * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.length_cons,List.sum_cons]
   have ha:=hL a (by simp)
   have ht:=ih (fun x hx => hL x (List.mem_cons_of_mem _ hx));omega

private lemma _a8 (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_f (M.sort (· ≤ ·)) k ∧
     M2.sum=_g (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,Multiset.coe_add,List.take_append_drop,hcoe]
 · simp [List.length_drop];omega
 · simp [_f]
 · simp [_g,hlen]
 · simp [hlen]

private lemma _ag {d f1 f2 s w v u k : ℕ}
   {B_res C_res Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hu3:3≤ u)
   (hres_eq:(B_res={u}∧C_res=0)∨(B_res=0∧C_res={u}))
   (hBp_ev : ∀ x ∈ Bp,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (hov:max (max (2+_g (Bp.sort (· ≤ ·)) k) (1+_g (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_f (Bp.sort (· ≤ ·)) k) ((v - 1)+_f (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 have hBres_ge2 : ∀ x ∈ B_res,2≤ x:=by
   intro x hx;rcases hres_eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
   · rw [mem_singleton.mp hx];omega
   · simp at hx
 have hCres_ge2 : ∀ y ∈ C_res,2≤ y:=by
   intro y hy;rcases hres_eq with ⟨_,rfl⟩ | ⟨_,rfl⟩
   · simp at hy
   · rw [mem_singleton.mp hy];omega
 have hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w:=fun x hx => (hBp_ev x hx).2;have hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v:=fun y hy => (hCp_ev y hy).2
 set Lb:=Bp.sort (· ≤ ·);set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k;have hkc_def:kc=f1 - 2 - k:=rfl
 have hov':max (max (2+_g Lb k) (1+_g Lc kc)) f1 ≤
     min (min (w+_f Lb k) ((v - 1)+_f Lc kc)) (d - f2):=hov
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hres_card:B_res.card+C_res.card=1:=by
   rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
 have hmult_even_sum : ∀ M:Multiset ℕ,(∀ x ∈ M,Even x)→ Even M.sum:=by
   intro M hM;induction M using induction_on with
   | empty => exact ⟨0,rfl⟩
   | cons a t ih =>
     rw [sum_cons];exact (hM a (mem_cons_self _ _)).add (ih (fun x hx => hM x (mem_cons_of_mem hx)))

 have hmaxB_ev:Even (_f Lb k):=by
   rcases _a8 Bp k hk_le_B with ⟨B1,_,hsp,_,hB1s,_,_⟩;rw [← hB1s];exact hmult_even_sum B1 (fun x hx => (hBp_ev x (hsp ▸ mem_add.mpr (Or.inl hx))).1)
 have hmaxC_ev:Even (_f Lc kc):=by
   rcases _a8 Cp kc hkc_le_C with ⟨C1,_,hsp,_,hC1s,_,_⟩;rw [← hC1s];exact hmult_even_sum C1 (fun y hy => (hCp_ev y (hsp ▸ mem_add.mpr (Or.inl hy))).1)
 have hne_par:w+_f Lb k≠ (v - 1)+_f Lc kc:=by
   rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv_,hrv⟩;rcases hmaxB_ev with ⟨rb,hrb⟩;rcases hmaxC_ev with ⟨rc,hrc⟩;omega
 have hres_sum:2 * (B_res.card+C_res.card)+1≤ B_res.sum+C_res.sum:=by
   rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (simp;omega)
 have hmin_le:min (w+_f Lb k) ((v - 1)+_f Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_l Lb (k:=Lb.length - k) (by omega)
   rw [show Lb.length - (Lb.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_l Lc (k:=Lc.length - kc) (by omega)
   rw [show Lc.length - (Lc.length - kc)=kc by omega] at hcomp_c
   have h2b:=_aG (L:=Lb) (k:=Lb.length - k)
     (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1) (by omega)
   have h2c:=_aG (L:=Lc) (k:=Lc.length - kc)
     (fun y hy => (hCp_bd y ((mem_sort (· ≤ ·)).mp hy)).1) (by omega)
   have hLb_s:Lb.sum=Bp.sum:=by rw [← sum_coe,hLb_coe]
   have hLc_s:Lc.sum=Cp.sum:=by rw [← sum_coe,hLc_coe]
   clear * - hcomp_b hcomp_c h2b h2c hLb_s hLc_s hLb_len hLc_len hB_sum hC_sum hBC hres_card hres_sum hk_le_B hkc_le_C hk_f hkc_def hf1 hf2 hv4;omega
 rcases lt_or_gt_of_ne hne_par with hlt | hgt
 ·
   rcases _a8 Bp k hk_le_B with ⟨B1,B2,hBp_sp,hB1c,hB1s,_,_⟩;have hB1s':B1.sum=_f Lb k:=hB1s
   have hB2_card:B2.card=Bp.card - k:=by
     have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
   have hB2_sum:B1.sum+B2.sum=Bp.sum:=by
     have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
   have hd1_le:(w+B1.sum)+f2+1≤ d:=by
     rw [hB1s'];clear * - hmin_le hlt;omega
   have hB2_ne:B_res+B2≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;clear * - hB_sum hB2_sum hs0 hd1_le hf2;omega
   exact _b0 hf1 hf2 hd_eq (by omega) (by omega)
     hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hBp_sp hB1c hk_f hkc_le_C hB2_ne hd1_le
     (by change 1+_g Lc kc≤ w+B1.sum;rw [hB1s'];clear * - hov' hlt;omega)
     (by rw [hB1s'];clear * - hov' hlt;omega)
     (by change w+B1.sum < (v - 1)+_f Lc kc;rw [hB1s'];exact hlt)
     (fun C2_rem v2 hC2le hv2 hv2sum hC2c => by
       have hC2_ev : ∀ y ∈ C2_rem,Even y∧2≤ y:=fun y hy =>
         ⟨(hCp_ev y (mem_of_le hC2le hy)).1,(hCp_ev y (mem_of_le hC2le hy)).2.1⟩
       have hB2_ev : ∀ x ∈ B2,Even x∧2≤ x:=fun x hx =>
         ⟨(hBp_ev x (hBp_sp ▸ mem_add.mpr (Or.inr hx))).1,(hBp_ev x (hBp_sp ▸ mem_add.mpr (Or.inr hx))).2.1⟩
       have hB2s_ev:=hmult_even_sum B2 (fun x hx => (hB2_ev x hx).1);have hC2s_ev:=hmult_even_sum C2_rem (fun y hy => (hC2_ev y hy).1)
       have hv2_ev:Even v2:=by
         rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         · simp only [sum_singleton,sum_zero] at hB_sum hv2sum;rcases hu_odd with ⟨ru,hru⟩;rcases hB2s_ev with ⟨rb,hrb⟩;rcases hC2s_ev with ⟨rc,hrc⟩;refine ⟨ru+rb+1 - rc,?_⟩;clear * - hB_sum hB2_sum hv2sum hru hrb hrc hd1_le;omega
         · simp only [sum_singleton,sum_zero] at hB_sum hv2sum;rcases hu_odd with ⟨ru,hru⟩;rcases hB2s_ev with ⟨rb,hrb⟩;rcases hC2s_ev with ⟨rc,hrc⟩;refine ⟨rb - ru - rc,?_⟩;clear * - hB_sum hB2_sum hv2sum hru hrb hrc hd1_le;omega
       have hv2m1_odd:Odd (v2 - 1):=by rcases hv2_ev with ⟨rv,hrv⟩;exact ⟨rv - 1,by omega⟩
       have hS_eq:(B_res+B2)+((v2 - 1)::ₘ(C_res+C2_rem))=u::ₘ(v2 - 1)::ₘ(B2+C2_rem):=by
         rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (simp only [zero_add,← singleton_add];abel)
       rw [hS_eq]
       have hcard_R:(B2+C2_rem).card+1=f2 - 1:=by
         rw [card_add,hB2_card,hC2c];clear * - hBC hres_card hk_le_B hk_f hkc_le_C hkc_def hf1 hf2;omega
       rw [← hcard_R]
       apply _aI hu_odd hu3 hv2m1_odd (by omega)
       · intro x hx;rcases mem_add.mp hx with hb | hc;exact hB2_ev x hb;exact hC2_ev x hc
       · have hsum_B2:(B_res+B2).sum=d - (w+B1.sum) - 1:=by
           rw [sum_add];clear * - hB_sum hB2_sum hd1_le;omega
         have hsum_eq:(u::ₘ(v2 - 1)::ₘ(B2+C2_rem)).sum =
             ((B_res+B2)+((v2 - 1)::ₘ(C_res+C2_rem))).sum:=by rw [← hS_eq]
         rw [hsum_eq,sum_add,hsum_B2,sum_cons,sum_add]
         clear * - hv2 hv2sum hd1_le;omega)
 ·
   rcases _a8 Cp kc hkc_le_C with ⟨C1,C2,hCp_sp,hC1c,hC1s,_,_⟩;have hC1s':C1.sum=_f Lc kc:=hC1s
   have hC2_card:C2.card=Cp.card - kc:=by
     have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
   have hC2_sum:C1.sum+C2.sum=Cp.sum:=by
     have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
   have hd1_le:((v - 1)+C1.sum)+f2+1≤ d:=by
     rw [hC1s'];clear * - hmin_le hgt;omega
   have hC2_ne:C_res+C2≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;clear * - hC_sum hC2_sum hs0 hd1_le hf2;omega
   exact _aZ hf1 hf2 hd_eq (by omega) (by omega)
     hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hCp_sp hk_le_B hk_f hC1c hC2_ne hd1_le
     (by change 2+_g Lb k≤ (v - 1)+C1.sum;rw [hC1s'];clear * - hov' hgt;omega)
     (by rw [hC1s'];clear * - hov' hgt;omega)
     (by change (v - 1)+C1.sum < w+_f Lb k;rw [hC1s'];exact hgt)
     (fun B2_rem w2 hB2le hw2 _hw2_le hw2sum hB2c => by
       have hB2_ev : ∀ x ∈ B2_rem,Even x∧2≤ x:=fun x hx =>
         ⟨(hBp_ev x (mem_of_le hB2le hx)).1,(hBp_ev x (mem_of_le hB2le hx)).2.1⟩
       have hC2_ev : ∀ y ∈ C2,Even y∧2≤ y:=fun y hy =>
         ⟨(hCp_ev y (hCp_sp ▸ mem_add.mpr (Or.inr hy))).1,(hCp_ev y (hCp_sp ▸ mem_add.mpr (Or.inr hy))).2.1⟩
       have hB2s_ev:=hmult_even_sum B2_rem (fun x hx => (hB2_ev x hx).1);have hC2s_ev:=hmult_even_sum C2 (fun y hy => (hC2_ev y hy).1)
       have hw2_ev:Even w2:=by
         rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         · simp only [sum_singleton,sum_zero] at hC_sum hw2sum;rcases hu_odd with ⟨ru,hru⟩;rcases hB2s_ev with ⟨rb,hrb⟩;rcases hC2s_ev with ⟨rc,hrc⟩;refine ⟨rc - ru - rb,?_⟩;clear * - hC_sum hC2_sum hw2sum hru hrb hrc hd1_le hv4;omega
         · simp only [sum_singleton,sum_zero] at hC_sum hw2sum;rcases hu_odd with ⟨ru,hru⟩;rcases hB2s_ev with ⟨rb,hrb⟩;rcases hC2s_ev with ⟨rc,hrc⟩;refine ⟨ru+rc+1 - rb,?_⟩;clear * - hC_sum hC2_sum hw2sum hru hrb hrc hd1_le hv4;omega
       have hw2m1_odd:Odd (w2 - 1):=by rcases hw2_ev with ⟨rw_,hrw⟩;exact ⟨rw_ - 1,by omega⟩
       have hS_eq:((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2)=u::ₘ(w2 - 1)::ₘ(B2_rem+C2):=by
         rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (simp only [zero_add,← singleton_add];abel)
       rw [hS_eq]
       have hcard_R:(B2_rem+C2).card+1=f2 - 1:=by
         rw [card_add,hB2c,hC2_card];clear * - hBC hres_card hk_le_B hk_f hkc_le_C hkc_def hf1 hf2;omega
       rw [← hcard_R]
       apply _aI hu_odd hu3 hw2m1_odd (by omega)
       · intro x hx;rcases mem_add.mp hx with hb | hc;exact hB2_ev x hb;exact hC2_ev x hc
       · have hsum_C2:(C_res+C2).sum=d - ((v - 1)+C1.sum) - 1:=by
           rw [sum_add];clear * - hC_sum hC2_sum hd1_le hv4;omega
         have hsum_eq:(u::ₘ(w2 - 1)::ₘ(B2_rem+C2)).sum =
             (((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2)).sum:=by rw [← hS_eq]
         rw [hsum_eq,sum_add,sum_cons,sum_add,hsum_C2]
         clear * - hw2 hw2sum hd1_le;omega)

private lemma _K {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _g L (k+1)≤ L[0]'(by omega)+_f L k:=by
 have h1:_g L (k+1)=L[0]'(by omega)+(L.tail.take k).sum:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp [_g,List.take_succ_cons,List.sum_cons]
 rw [h1]
 have h2:(L.tail.take k).sum≤ (L.drop (L.length - k)).sum:=by
   have hlen1:(L.tail.take k).length=k:=by simp;omega
   have hlen2:(L.drop (L.length - k)).length=k:=by simp;omega
   have hpw : ∀ (A B:List ℕ) (_hlen:A.length=B.length),
       (∀ (i : ℕ) (hi:i < A.length),A[i]≤ B[i]'(by omega))→ A.sum≤ B.sum:=by
     intro A
     induction A with
     | nil => intro B hlen _;cases B <;> simp_all
     | cons x xs ih =>
       intro B hlen hle
       cases B with
       | nil => simp at hlen
       | cons y ys =>
         simp only [List.sum_cons]
         have h0:x≤ y:=hle 0 (by simp)
         have htail:xs.sum≤ ys.sum:=ih ys (by simpa using hlen) (fun i hi => by
           have:=hle (i+1) (by simp;omega);simpa using this)
         omega
   apply hpw _ _ (by omega)
   intro i hi
   have hi_k:i < k:=by omega
   have hlt1:i+1 < L.length:=by omega
   have hlt2:L.length - k+i < L.length:=by omega
   have hget1:(L.tail.take k)[i]=L[i+1]'hlt1:=by
     rw [List.getElem_take,List.getElem_tail]
   have hget2:(L.drop (L.length - k))[i]'(by omega)=L[L.length - k+i]'hlt2:=by
     rw [List.getElem_drop]
   rw [hget1,hget2]
   have hle_idx:i+1≤ L.length - k+i:=by omega
   rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
   · simp only [heq];exact le_rfl
   · exact List.pairwise_iff_getElem.mp hsort (i+1) (L.length - k+i) hlt1 hlt2 hlt_idx
 unfold _f;omega

private lemma _be {w v k kc : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw_ev:Even w) (hv_ev:Even v)
   (hLb_ev : ∀ x ∈ Lb,Even x∧x≤ w) (hLc_ev : ∀ y ∈ Lc,Even y∧y≤ v)
   (hk_lt:k < Lb.length) (hkc_pos:1≤ kc) (hkc_le:kc≤ Lc.length)
   (hjp:w+_f Lb k < 1+_g Lc kc)
   (hjq:(v - 1)+_f Lc (kc - 1) < 2+_g Lb (k+1)) :
   ((∀ x ∈ Lb,x=w)∧(∀ y ∈ Lc,y=v∨y=v - 2)) ∨
   ((∀ y ∈ Lc,y=v)∧(∀ x ∈ Lb,x=w∨x=w - 2)):=by
 have hlist_ev_sum : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=by
   intro L hL;induction L with
   | nil => exact ⟨0,rfl⟩
   | cons a t ih =>
     rw [List.sum_cons]
     exact (hL a (by simp)).add (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
 have hmb_ev:Even (_f Lb k):=hlist_ev_sum _ (fun x hx => (hLb_ev x (List.mem_of_mem_drop hx)).1);have hmc_ev:Even (_g Lc kc):=hlist_ev_sum _ (fun y hy => (hLc_ev y (List.mem_of_mem_take hy)).1);have hmc1_ev:Even (_f Lc (kc - 1)):=hlist_ev_sum _ (fun y hy => (hLc_ev y (List.mem_of_mem_drop hy)).1);have hmb1_ev:Even (_g Lb (k+1)):=hlist_ev_sum _ (fun x hx => (hLb_ev x (List.mem_of_mem_take hx)).1)
 have hjp':w+_f Lb k≤ _g Lc kc:=by
   rcases hw_ev with ⟨rw_,hrw⟩;rcases hmb_ev with ⟨rb,hrb⟩;rcases hmc_ev with ⟨rc,hrc⟩;omega
 have hjq':v+_f Lc (kc - 1)≤ 2+_g Lb (k+1):=by
   rcases hv_ev with ⟨rv_,hrv⟩;rcases hmc1_ev with ⟨rc,hrc⟩;rcases hmb1_ev with ⟨rb,hrb⟩;omega
 have hstep_b:=_K hsort_b hk_lt
 have hstep_c:_g Lc kc≤ Lc[0]'(by omega)+_f Lc (kc - 1):=by
   have h:=_K hsort_c (k:=kc - 1) (by omega)
   rwa [show kc - 1+1=kc by omega] at h
 have h0b:=hLb_ev (Lb[0]'(by omega)) (getElem_mem (by omega))
 have h0c:=hLc_ev (Lc[0]'(by omega)) (getElem_mem (by omega))
 have hsum_0:w+v - 2≤ Lb[0]'(by omega)+Lc[0]'(by omega):=by omega
 have hmin_b : ∀ x ∈ Lb,Lb[0]'(by omega)≤ x:=fun x hx => by
   rcases List.getElem_of_mem hx with ⟨i,hi,rfl⟩
   by_cases hi0:i=0
   · subst hi0;exact le_rfl
   · exact List.pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega)
 have hmin_c : ∀ y ∈ Lc,Lc[0]'(by omega)≤ y:=fun y hy => by
   rcases List.getElem_of_mem hy with ⟨i,hi,rfl⟩
   by_cases hi0:i=0
   · subst hi0;exact le_rfl
   · exact List.pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi (by omega)
 by_cases hb_eq:Lb[0]'(by omega)=w
 · left
   refine ⟨fun x hx => by have:=hmin_b x hx;have:=(hLb_ev x hx).2;omega,fun y hy => ?_⟩
   have hy1:=hmin_c y hy;have hy2:=hLc_ev y hy;rcases hv_ev with ⟨rv,hrv⟩;rcases hy2.1 with ⟨ry,hry⟩;rcases h0c.1 with ⟨r0,hr0⟩;omega
 · right
   have hc_eq:Lc[0]'(by omega)=v:=by
     rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv_,hrv⟩;rcases h0b.1 with ⟨rb0,hrb0⟩;rcases h0c.1 with ⟨rc0,hrc0⟩;omega
   refine ⟨fun y hy => by have:=hmin_c y hy;have:=(hLc_ev y hy).2;omega,fun x hx => ?_⟩
   have hx1:=hmin_b x hx;have hx2:=hLb_ev x hx;rcases hw_ev with ⟨rw_,hrw⟩;rcases hx2.1 with ⟨rx,hrx⟩;rcases h0b.1 with ⟨r0,hr0⟩;omega

private lemma _bz {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
   (x y z:Perm (Fin d)) (u:Fin d)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=w0::ₘB_rem)
   (hfz:fullCycleType z=v0::ₘC_rem)
   (hyu:oL y u=w0) (hzu:oL z u=v0) :
   ∃ (x' y' z':Perm (Fin (d+1))),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+1) 1 ∧
     fullCycleType y'=(w0+1)::ₘB_rem ∧
     fullCycleType z'=(v0+1)::ₘC_rem ∧
     (∀ w:Fin d,oL x' (y' w.succ)=oL x (y w)) ∧
     (∀ a b:Fin d,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)) ∧
     (∀ w:Fin d,y.SameCycle u w→ oL y' w.succ=oL y w+1∧y'.SameCycle u.succ w.succ) ∧
     (∀ w:Fin d,¬ y.SameCycle u w→ oL y' w.succ=oL y w ∧ ¬ y'.SameCycle u.succ w.succ) ∧
     (∀ a b:Fin d,y'.SameCycle a.succ b.succ↔y.SameCycle a b) ∧
     (∀ w:Fin d,z.SameCycle u w→ oL z' w.succ=oL z w+1∧z'.SameCycle u.succ w.succ) ∧
     (∀ w:Fin d,¬ z.SameCycle u w→ oL z' w.succ=oL z w ∧ ¬ z'.SameCycle u.succ w.succ) ∧
     (∀ a b:Fin d,z'.SameCycle a.succ b.succ↔z.SameCycle a b):=by
 rcases _bP hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _k x * t;let y':=t * _k y;let z':=_k z * t;have hxpres:=_bL (x:=x) (y:=y) u
 have hfx_eq:fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+1) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx'
   rw [hfx',hfx,cons_add,cons_add,add_comm (Multiset.replicate s 1) {1},
     singleton_add,replicate_succ]
 have hfy_eq:fullCycleType y'=(w0+1)::ₘB_rem:=by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel :
     fullCycleType y'+{w0}=((w0+1)::ₘB_rem)+{w0})
 have hfz_eq:fullCycleType z'=(v0+1)::ₘC_rem:=by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel :
     fullCycleType z'+{v0}=((v0+1)::ₘC_rem)+{v0})

 have hy_sc_iff : ∀ a b:Fin d,y'.SameCycle a.succ b.succ↔y.SameCycle a b:=by
   intro a b
   by_cases ha:y.SameCycle u a
   · constructor
     · intro h;by_cases hb:y.SameCycle u b
       · exact ha.symm.trans hb
       · exfalso;exact (hy_out b hb).2 ((hy_in a ha).2.trans h)
     · intro hab;exact (hy_in a ha).2.symm.trans (hy_in b (ha.trans hab)).2
   · constructor
     · intro h;by_cases hb:y.SameCycle u b
       · exfalso;exact (hy_out a ha).2 ((hy_in b hb).2.trans h.symm)
       ·
         have hstep : ∀ w:Fin d,¬ y.SameCycle u w→ y' w.succ=(y w).succ:=fun w hw => by
           have hne1:(y w).succ≠ u.succ:=fun h =>
             hw (SameCycle.symm ⟨1,by rw [zpow_one];exact Fin.succ_injective _ h⟩)
           have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_w,swap_apply_of_ne_of_ne hne1 hne2]
         have hpow : ∀ n : ℕ,(y' ^ n) a.succ=((y ^ n) a).succ:=by
           intro n;induction n with
           | zero => rfl
           | succ n ih =>
             rw [pow_succ',Perm.mul_apply,ih,hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
             rw [pow_succ',Perm.mul_apply]
         obtain ⟨m,hm_eq⟩:=Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=y') h
         exact ⟨(m : ℤ),by rw [zpow_natCast];exact Fin.succ_injective _ (by rw [← hpow m,hm_eq])⟩
     · intro hab
       have hstep : ∀ w:Fin d,¬ y.SameCycle u w→ y' w.succ=(y w).succ:=fun w hw => by
         have hne1:(y w).succ≠ u.succ:=fun h =>
           hw (SameCycle.symm ⟨1,by rw [zpow_one];exact Fin.succ_injective _ h⟩)
         have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_w,swap_apply_of_ne_of_ne hne1 hne2]
       have hpow : ∀ n : ℕ,(y' ^ n) a.succ=((y ^ n) a).succ:=by
         intro n;induction n with
         | zero => rfl
         | succ n ih =>
           rw [pow_succ',Perm.mul_apply,ih,hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
           rw [pow_succ',Perm.mul_apply]
       obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=y) hab)
       exact ⟨(m : ℤ),by rw [zpow_natCast,hpow m,hm_eq]⟩
 have hz_sc_iff : ∀ a b:Fin d,z'.SameCycle a.succ b.succ↔z.SameCycle a b:=by
   intro a b
   by_cases ha:z.SameCycle u a
   · constructor
     · intro h;by_cases hb:z.SameCycle u b
       · exact ha.symm.trans hb
       · exfalso;exact (hz_out b hb).2 ((hz_in a ha).2.trans h)
     · intro hab;exact (hz_in a ha).2.symm.trans (hz_in b (ha.trans hab)).2
   · constructor
     · intro h;by_cases hb:z.SameCycle u b
       · exfalso;exact (hz_out a ha).2 ((hz_in b hb).2.trans h.symm)
       · have hstep : ∀ w:Fin d,¬ z.SameCycle u w→ z' w.succ=(z w).succ:=fun w hw => by
           have hne1:w.succ≠ u.succ:=fun h => hw (by rw [Fin.succ_injective _ h])
           have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_w]
         have hpow : ∀ n : ℕ,(z' ^ n) a.succ=((z ^ n) a).succ:=by
           intro n;induction n with
           | zero => rfl
           | succ n ih =>
             rw [pow_succ',Perm.mul_apply,ih,hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
             rw [pow_succ',Perm.mul_apply]
         obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=z') h)
         exact ⟨(m : ℤ),by rw [zpow_natCast];exact Fin.succ_injective _ (by rw [← hpow m,hm_eq])⟩
     · intro hab
       have hstep : ∀ w:Fin d,¬ z.SameCycle u w→ z' w.succ=(z w).succ:=fun w hw => by
         have hne1:w.succ≠ u.succ:=fun h => hw (by rw [Fin.succ_injective _ h])
         have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_w]
       have hpow : ∀ n : ℕ,(z' ^ n) a.succ=((z ^ n) a).succ:=by
         intro n;induction n with
         | zero => rfl
         | succ n ih =>
           rw [pow_succ',Perm.mul_apply,ih,hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
           rw [pow_succ',Perm.mul_apply]
       obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=z) hab)
       exact ⟨(m : ℤ),by rw [zpow_natCast,hpow m,hm_eq]⟩
 exact ⟨x',y',z',hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hxpres.1,hxpres.2,
   hy_in,hy_out,hy_sc_iff,hz_in,hz_out,hz_sc_iff⟩

private lemma _b4 (t : ℕ) :
   ∀ {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
   (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1→ Transitive x y z →
   fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 →
   fullCycleType y=w0::ₘB_rem →
   fullCycleType z=v0::ₘC_rem →
   oL y u=w0→ oL z u=v0 →
   ∃ (x' y' z':Perm (Fin (d+t))) (emb:Fin d→ Fin (d+t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+t) 1 ∧
     fullCycleType y'=(w0+t)::ₘB_rem ∧
     fullCycleType z'=(v0+t)::ₘC_rem ∧
     (∀ w:Fin d,oL x' (y' (emb w))=oL x (y w)) ∧
     (∀ a b:Fin d,x'.SameCycle (y' (emb a)) (y' (emb b))↔x.SameCycle (y a) (y b)) ∧
     (∀ w:Fin d,y.SameCycle u w→ oL y' (emb w)=oL y w+t) ∧
     (∀ w:Fin d,¬ y.SameCycle u w→ oL y' (emb w)=oL y w) ∧
     (∀ a b:Fin d,y'.SameCycle (emb a) (emb b)↔y.SameCycle a b) ∧
     (∀ w:Fin d,z.SameCycle u w→ oL z' (emb w)=oL z w+t) ∧
     (∀ w:Fin d,¬ z.SameCycle u w→ oL z' (emb w)=oL z w) ∧
     (∀ a b:Fin d,z'.SameCycle (emb a) (emb b)↔z.SameCycle a b):=by
 induction t with
 | zero =>
   intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
   exact ⟨x,y,z,id,hxyz,htr,by simpa using hfx,by simpa using hfy,by simpa using hfz,
     fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ => by simp,fun _ _ => rfl,
     fun _ _ => Iff.rfl,fun _ _ => by simp,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
 | succ t ih =>
   intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
   rcases ih x y z u hxyz htr hfx hfy hfz hyu hzu with
     ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hxo1,hxsc1,hyin1,hyout1,hysc1,hzin1,hzout1,hzsc1⟩
   rcases _bz x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
     (by rw [hyin1 u (SameCycle.refl _ _),hyu])
     (by rw [hzin1 u (SameCycle.refl _ _),hzu]) with
     ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hxo2,hxsc2,hyin2,hyout2,hysc2,hzin2,hzout2,hzsc2⟩
   refine ⟨x2,y2,z2,fun w => (emb1 w).succ,hxyz2,htr2,
     by simpa [Nat.add_assoc] using hfx2,by simpa [Nat.add_assoc] using hfy2,
     by simpa [Nat.add_assoc] using hfz2,
     fun w => (hxo2 (emb1 w)).trans (hxo1 w),
     fun a b => (hxsc2 (emb1 a) (emb1 b)).trans (hxsc1 a b),
     fun w hw => by rw [(hyin2 (emb1 w) ((hysc1 u w).mpr hw)).1,hyin1 w hw];omega,
     fun w hw => by rw [(hyout2 (emb1 w) (mt (hysc1 u w).mp hw)).1,hyout1 w hw],
     fun a b => (hysc2 (emb1 a) (emb1 b)).trans (hysc1 a b),
     fun w hw => by rw [(hzin2 (emb1 w) ((hzsc1 u w).mpr hw)).1,hzin1 w hw];omega,
     fun w hw => by rw [(hzout2 (emb1 w) (mt (hzsc1 u w).mp hw)).1,hzout1 w hw],
     fun a b => (hzsc2 (emb1 a) (emb1 b)).trans (hzsc1 a b)⟩

private lemma _bS (k : ℕ) (hk:2≤ k) :
   ∃ (x y z:Perm (Fin (2 * k))) (uE uO:Fin k→ Fin (2 * k)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1 ∧
     fullCycleType y=Multiset.replicate k 2 ∧
     fullCycleType z=Multiset.replicate k 2 ∧
     (∀ i:Fin k,oL y (uE i)=2∧oL y (uO i)=2 ∧
       y.SameCycle (uE ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩) (uO i)) ∧
     (∀ i:Fin k,oL z (uE i)=2∧oL z (uO i)=2∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 have hk0:0 < k:=by omega
 let stepK:Fin k→ Fin k:=fun i => ⟨(i.val+1) % k,Nat.mod_lt _ hk0⟩;let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ hk0⟩
 have hsp : ∀ i:Fin k,stepK (predK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK];rw [Nat.mod_add_mod]
   rw [show i.val+k - 1+1=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 have hps : ∀ i:Fin k,predK (stepK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK]
   rw [show (i.val+1) % k+k - 1=(i.val+1) % k+(k - 1) by omega,Nat.mod_add_mod,
     show i.val+1+(k - 1)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 let Yp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => (p.1,if p.2.val=0 then 1 else 0)
     invFun:=fun p => (p.1,if p.2.val=0 then 1 else 0)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> rfl
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> rfl }
 let Zp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => if p.2.val=0 then (stepK p.1,1) else (predK p.1,0)
     invFun:=fun p => if p.2.val=0 then (stepK p.1,1) else (predK p.1,0)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps]
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps] }
 let Xp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => if p.2.val=0 then (predK p.1,0) else (stepK p.1,1)
     invFun:=fun p => if p.2.val=0 then (stepK p.1,0) else (predK p.1,1)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps]
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps] }
 have hXYZp:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨i,j⟩;fin_cases j <;> simp [Xp,Yp,Zp,hsp,hps]
 have hYp_sc : ∀ p q:Fin k × Fin 2,Yp.SameCycle p q↔p.1=q.1:=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩;constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),((Yp ^ z) a).1=a.1:=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Yp b).1=b.1:=fun ⟨_,_⟩ => rfl;rw [hs,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Yp⁻¹ b).1=b.1:=fun ⟨_,_⟩ => rfl;rw [hs,ih]
     exact (hf n (i1,j1)).symm.trans (congrArg Prod.fst hn)
   · intro h;dsimp only at h;subst h
     fin_cases j1 <;> fin_cases j2
     · exact SameCycle.refl _ _
     · exact ⟨1,rfl⟩
     · exact ⟨1,rfl⟩
     · exact SameCycle.refl _ _
 have hZp_sc : ∀ p q:Fin k × Fin 2,Zp.SameCycle p q ↔
     (if p.2.val=0 then p.1 else predK p.1)=(if q.2.val=0 then q.1 else predK q.1):=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩
   have htag : ∀ a:Fin k × Fin 2,
       (if (Zp a).2.val=0 then (Zp a).1 else predK (Zp a).1) =
       (if a.2.val=0 then a.1 else predK a.1):=fun ⟨i,j⟩ => by fin_cases j <;> simp [Zp,hps]
   have htag_inv : ∀ a:Fin k × Fin 2,
       (if (Zp⁻¹ a).2.val=0 then (Zp⁻¹ a).1 else predK (Zp⁻¹ a).1) =
       (if a.2.val=0 then a.1 else predK a.1):=fun ⟨i,j⟩ => by fin_cases j <;> simp [Zp,hps]
   constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),
         (if ((Zp ^ z) a).2.val=0 then ((Zp ^ z) a).1 else predK ((Zp ^ z) a).1) =
         (if a.2.val=0 then a.1 else predK a.1):=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,htag,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,htag_inv,ih]
     exact (hf n (i1,j1)).symm.trans (by rw [hn])
   · intro h;fin_cases j1 <;> fin_cases j2 <;> simp at h
     · subst h;exact SameCycle.refl _ _
     · exact ⟨1,by simp [Zp,h,hsp]⟩
     · exact ⟨1,by simp [Zp,h]⟩
     · have:i1=i2:=by rw [← hsp i1,← hsp i2,h]
       subst this;exact SameCycle.refl _ _
 have hXp_pow0 : ∀ (n : ℕ) (i:Fin k),(Xp ^ n) (i,(0:Fin 2))=(⟨(i.val+k * n - n) % k,Nat.mod_lt _ hk0⟩,0):=by
   intro n;induction n with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ n ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i]
     show (predK ⟨(i.val+k * n - n) % k,_⟩,0)=_
     refine Prod.ext (Fin.ext ?_) rfl;dsimp [predK]
     have h1:(i.val+k * n - n) % k+k - 1=(i.val+k * n - n) % k+(k - 1):=by omega
     rw [h1,Nat.mod_add_mod];congr 1;have:n≤ k * n:=Nat.le_mul_of_pos_left n hk0;have:k * (n+1)=k * n+k:=Nat.mul_succ k n;omega
 have hXp_pow1 : ∀ (n : ℕ) (i:Fin k),(Xp ^ n) (i,(1:Fin 2))=(⟨(i.val+n) % k,Nat.mod_lt _ hk0⟩,1):=by
   intro n;induction n with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ n ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i]
     show (stepK ⟨(i.val+n) % k,_⟩,1)=_
     refine Prod.ext (Fin.ext ?_) rfl;dsimp [stepK];rw [Nat.mod_add_mod];congr 1
 have hXp_sc : ∀ p q:Fin k × Fin 2,Xp.SameCycle p q↔p.2=q.2:=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩;constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),((Xp ^ z) a).2=a.2:=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Xp b).2=b.2:=fun ⟨_,j⟩ => by fin_cases j <;> rfl
         rw [hs,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Xp⁻¹ b).2=b.2:=fun ⟨_,j⟩ => by fin_cases j <;> rfl
         rw [hs,ih]
     exact (hf n (i1,j1)).symm.trans (congrArg Prod.snd hn)
   · intro h;dsimp only at h;subst h;fin_cases j1
     · refine ⟨((i1.val+k - i2.val) % k : ℕ),?_⟩;change (Xp ^ (((i1.val+k - i2.val) % k : ℕ) : ℤ)) (i1,(0:Fin 2))=(i2,(0:Fin 2));rw [zpow_natCast,hXp_pow0];refine Prod.ext (Fin.ext ?_) rfl;dsimp only;set m:=(i1.val+k - i2.val) % k;have hmk:m < k:=Nat.mod_lt _ hk0;have hm_le:m≤ k * m:=Nat.le_mul_of_pos_left m hk0
       have h1:(i1.val+k * m - m) % k=(i1.val+(k - 1) * m) % k:=by
         congr 1;have:k * m=(k - 1) * m+m:=by rw [Nat.sub_mul,one_mul];omega
         omega
       have h2:i1.val+(k - 1) * m+m=i1.val+k * m:=by
         have:(k - 1) * m+m=k * m:=by rw [Nat.sub_mul,one_mul];omega
         omega
       have hmod:(i1.val+(k - 1) * m) % k=i2.val:=by
         have hsub:(i2.val+m) % k=i1.val % k:=by
           dsimp [m];rw [Nat.add_mod_mod,show i2.val+(i1.val+k - i2.val)=i1.val+k by omega,Nat.add_mod_right]
         have h3:(i2.val+m) % k=i1.val:=by rwa [Nat.mod_eq_of_lt i1.isLt] at hsub
         have h4:((i1.val+(k - 1) * m)+m) % k=(i2.val+m) % k:=by
           rw [h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i1.isLt,h3]
         have h5:(i1.val+(k - 1) * m) % k=i2.val % k:=by
           have:=congrArg (fun t => (t+(k - m)) % k) h4;simp only [Nat.mod_add_mod] at this
           rw [show i1.val+(k - 1) * m+m+(k - m)=i1.val+(k - 1) * m+k by omega,
             show i2.val+m+(k - m)=i2.val+k by omega,Nat.add_mod_right,Nat.add_mod_right] at this
           exact this
         rwa [Nat.mod_eq_of_lt i2.isLt] at h5
       rw [h1,hmod]
     · refine ⟨((i2.val+k - i1.val) % k : ℕ),?_⟩;change (Xp ^ (((i2.val+k - i1.val) % k : ℕ) : ℤ)) (i1,(1:Fin 2))=(i2,(1:Fin 2));rw [zpow_natCast,hXp_pow1];refine Prod.ext (Fin.ext ?_) rfl;dsimp only
       rw [Nat.add_mod_mod,show i1.val+(i2.val+k - i1.val)=i2.val+k by omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt i2.isLt]

 let φ : Fin k × Fin 2 ≃ Fin (2 * k):=finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
 let Φ : Perm (Fin k × Fin 2) ≃* Perm (Fin (2 * k)) :=
   { toEquiv:=Equiv.permCongr φ
     map_mul':=fun a b => by ext w;simp [Equiv.permCongr_apply] }
 have hΦ_app : ∀ (P:Perm (Fin k × Fin 2)) (a:Fin k × Fin 2),(Φ P) (φ a) = φ (P a):=fun P a => by
   change (Equiv.permCongr φ P) (φ a) = φ (P a);simp [Equiv.permCongr_apply]
 let x := Φ Xp;let y := Φ Yp;let z := Φ Zp
 have hxyz:x * y * z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZp,map_one]
 have htr:Transitive x y z:=by
   rw [_ap hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
   have hxH:x ∈ H:=subset_closure (by simp)
   have hyH:y ∈ H:=subset_closure (by simp)
   have h0 : ∀ p:Fin k × Fin 2,∃ g ∈ H,g (φ (⟨0,hk0⟩,0)) = φ p:=by
     rintro ⟨i,j⟩
     have hsc0:Xp.SameCycle (⟨0,hk0⟩,(0:Fin 2)) (i,0):=(hXp_sc _ _).mpr rfl;rcases hsc0 with ⟨n,hn⟩
     have hto0 : ∃ g ∈ H,g (φ (⟨0,hk0⟩,0)) = φ (i,0) :=
       ⟨x ^ n,zpow_mem H hxH n,by
         rw [show x ^ n = Φ (Xp ^ n) from (map_zpow Φ Xp n).symm,hΦ_app,hn]⟩
     fin_cases j
     · exact hto0
     · rcases hto0 with ⟨g,hg,hgi⟩
       exact ⟨y * g,H.mul_mem hyH hg,by
         rw [Perm.mul_apply,hgi];exact (hΦ_app Yp (i,0)).trans (by simp [Yp])⟩
   intro a b;rcases h0 (φ.symm a) with ⟨ga,hga,hgea⟩;rcases h0 (φ.symm b) with ⟨gb,hgb,hgeb⟩;rw [Equiv.apply_symm_apply] at hgea hgeb
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_M,hgeb]⟩
 have hsc_congr : ∀ (P:Perm (Fin k × Fin 2)) (a b:Fin k × Fin 2),
     (Φ P).SameCycle (φ a) (φ b)↔P.SameCycle a b:=fun P a b => by
   constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow Φ P n,hΦ_app] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow Φ P n,hΦ_app,hn]
 have hoL_congr : ∀ (P:Perm (Fin k × Fin 2)) (a:Fin k × Fin 2),
     oL (Φ P) (φ a)=(Finset.univ.filter (fun b:Fin k × Fin 2 => P.SameCycle a b)).card:=fun P a => by
   simp only [oL];refine card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
   · intro w hw;rw [_p] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_p];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
 have hoL_y : ∀ a:Fin k × Fin 2,oL y (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Yp (i,j)]
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Yp.SameCycle (i,j) b)={(i,0),(i,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hYp_sc,
       Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
     fin_cases j'
     · change i=i'↔(i'=i∧(0:Fin 2)=0∨i'=i∧(0:Fin 2)=1);simp [eq_comm]
     · change i=i'↔(i'=i∧(1:Fin 2)=0∨i'=i∧(1:Fin 2)=1);simp [eq_comm]
   rw [hset,Finset.card_pair (fun h => by have:=congrArg Prod.snd h;simp at this)]
 have hoL_z : ∀ a:Fin k × Fin 2,oL z (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Zp (i,j)];set i0:Fin k:=if j.val=0 then i else predK i
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Zp.SameCycle (i,j) b)={(i0,0),(stepK i0,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc,
       Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
     fin_cases j'
     · change i0=i'↔(i'=i0∧(0:Fin 2)=0∨i'=stepK i0∧(0:Fin 2)=1);simp [eq_comm]
     · change i0=predK i'↔(i'=i0∧(1:Fin 2)=0∨i'=stepK i0∧(1:Fin 2)=1)
       simp only [show ((1:Fin 2)=0)↔False by decide,
         and_false,false_or,and_true]
       exact ⟨fun h => by rw [h,hsp],fun h => by rw [h,hps]⟩
   rw [hset,Finset.card_pair (fun h => by have:=congrArg Prod.snd h;simp at this)]
 have hoL_x : ∀ a:Fin k × Fin 2,oL x (φ a)=k:=fun ⟨i,j⟩ => by
   rw [hoL_congr Xp (i,j)]
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Xp.SameCycle (i,j) b) =
       Finset.univ.image (fun i':Fin k => (i',j)):=by
     ext ⟨i',j'⟩;simp [hXp_sc,eq_comm]
   rw [hset,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),Finset.card_fin]

 have hfy:fullCycleType y=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL y a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_y _
   have hmem : ∀ m ∈ fullCycleType y,m=2:=fun m hm => by
     rcases _e hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a1 y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _e hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a1 z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _e hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a1 x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
   have hc:(fullCycleType x).card=2:=by nlinarith only [hsum,hk]
   rw [hrep,hc];simp
 refine ⟨x,y,z,fun i => φ (i,0),fun i => φ (stepK i,1),hxyz,htr,hfx,hfy,hfz,?_,?_,?_,?_,?_,?_⟩
 · intro i;exact ⟨hoL_y _,hoL_y _,(hsc_congr Yp _ _).mpr ((hYp_sc _ _).mpr rfl)⟩
 · intro i;exact ⟨hoL_z _,hoL_z _,(hsc_congr Zp _ _).mpr ((hZp_sc _ _).mpr (by simp [hps]))⟩
 · intro i
   have hy1:y (φ (stepK i,1)) = φ (stepK i,0):=(hΦ_app Yp (stepK i,1)).trans (by simp [Yp])
   have hy2:y (φ (i,0)) = φ (i,1):=(hΦ_app Yp (i,0)).trans (by simp [Yp])
   rw [hy1,hy2]
   exact ⟨hoL_x _,hoL_x _,fun h => by have:=(hXp_sc _ _).mp ((hsc_congr Xp _ _).mp h);simp at this⟩
 · intro i j hij h;exact hij ((hYp_sc _ _).mp ((hsc_congr Yp _ _).mp h))
 · intro i j hij h;have:=(hZp_sc _ _).mp ((hsc_congr Zp _ _).mp h);simp at this;exact hij this
 · intro i j
   have hyO : ∀ r:Fin k,y (φ (stepK r,1)) = φ (stepK r,0):=fun r => (hΦ_app Yp (stepK r,1)).trans (by simp [Yp])
   have hyE : ∀ r:Fin k,y (φ (r,0)) = φ (r,1):=fun r => (hΦ_app Yp (r,0)).trans (by simp [Yp])
   rw [hyO i,hyO j,hyE i,hyE j];exact ⟨(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl),(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl)⟩

private lemma _bE (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
   (heE : ∀ i,1≤ eE i) (heO : ∀ i,1≤ eO i) :
   let D := ∑ i:Fin k,(eE i+eO i)
   let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩
   let _stepK:Fin k→ Fin k:=fun i => ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩
   ∃ (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D - 2 * k) 1 ∧
     fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) ∧
     fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) ∧
     (∀ i:Fin k,oL y (uE i)=eE i+eO (predK i) ∧
       oL y (uO (predK i))=eE i+eO (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
     (∀ i:Fin k,oL z (uE i)=eE i+eO i∧oL z (uO i)=eE i+eO i∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 intro D predK stepK
 have hk0:0 < k:=by omega
 have hsp : ∀ i:Fin k,stepK (predK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK];rw [Nat.mod_add_mod]
   rw [show i.val+k - 1+1=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 have hps : ∀ i:Fin k,predK (stepK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK]
   rw [show (i.val+1) % k+k - 1=(i.val+1) % k+(k - 1) by omega,Nat.mod_add_mod,
     show i.val+1+(k - 1)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

 let a:Fin k→ ℕ := fun i => eE i - 1;let b:Fin k→ ℕ := fun i => eO i - 1;let eE_n : ℕ → Fin k→ ℕ := fun n i => if i.val < n then eE i else 1;let eO_n : ℕ → Fin k→ ℕ := fun n i => if i.val < n then eO i else 1
 have hstep_ind : ∀ n : ℕ,n≤ k →
     let Dn := ∑ i:Fin k,(eE_n n i+eO_n n i)
     ∃ (x y z:Perm (Fin Dn)) (uE uO:Fin k→ Fin Dn),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=k::ₘk::ₘMultiset.replicate (Dn - 2 * k) 1 ∧
       fullCycleType y=ofList (ofFn fun i:Fin k => eE_n n i+eO_n n (predK i)) ∧
       fullCycleType z=ofList (ofFn fun i:Fin k => eE_n n i+eO_n n i) ∧
       (∀ i:Fin k,oL y (uE i)=eE_n n i+eO_n n (predK i) ∧
         oL y (uO (predK i))=eE_n n i+eO_n n (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
       (∀ i:Fin k,oL z (uE i)=eE_n n i+eO_n n i∧oL z (uO i)=eE_n n i+eO_n n i∧z.SameCycle (uE i) (uO i)) ∧
       (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
       (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
       (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
       (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
   intro n
   induction n with
   | zero =>
     intro _
     have hD0:(∑ i:Fin k,(eE_n 0 i+eO_n 0 i))=2 * k:=by
       simp [eE_n,eO_n,mul_comm]
     have hY0:ofList (ofFn fun i:Fin k => eE_n 0 i+eO_n 0 (predK i))=Multiset.replicate k 2:=by
       have h1:(ofFn fun i:Fin k => eE_n 0 i+eO_n 0 (predK i))=List.replicate k 2:=by
         apply ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
       rw [h1];rfl
     have hZ0:ofList (ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=Multiset.replicate k 2:=by
       have h1:(ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=List.replicate k 2:=by
         apply ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
       rw [h1];rfl
     dsimp only;rw [hD0,hY0,hZ0,Nat.sub_self];rcases _bS k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,hyd,hzd,hxsc⟩;refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,?_,hz1,hx1,hyd,hzd,hxsc⟩;intro i;have h1:=hy1 (predK i)
     have hsp':(⟨((predK i).val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=i:=hsp i
     rw [hsp'] at h1;exact ⟨(hy1 i).1,h1.2.1,h1.2.2⟩
   | succ n ih =>
     intro hnk
     rcases ih (by omega) with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
     let i0:Fin k:=⟨n,by omega⟩
     let j0:Fin k:=stepK i0

     have hofFn_erase : ∀ (f g:Fin k→ ℕ) (idx:Fin k),(∀ r,r≠ idx→ f r=g r) →
         ∃ R:Multiset ℕ,
           ofList (ofFn f)=f idx::ₘR ∧
           ofList (ofFn g)=g idx::ₘR:=by
       intro f g idx hother
       have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=by
         intro h;rw [List.ofFn_eq_map];rfl
       rw [hcoe f,hcoe g]
       have huniv:(Finset.univ:Finset (Fin k)).val=idx::ₘ(Finset.univ.erase idx).val:=by
         exact (cons_erase (mem_univ idx)).symm
       refine ⟨(Finset.univ.erase idx).val.map f,?_,?_⟩
       · rw [huniv,map_cons]
       · rw [huniv,map_cons];congr 1;exact map_congr rfl (fun r hr => (hother r (mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)

     set tE:=eE i0 - 1;let eE_mid:Fin k→ ℕ := fun i => if i.val < n+1 then eE i else 1
     have hY_mid_eq : ∀ r:Fin k,r≠ i0 →
         eE_n n r+eO_n n (predK r)=eE_mid r+eO_n n (predK r):=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h)
       congr 1;dsimp only [eE_n,eE_mid]
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     have hZ_mid_eq : ∀ r:Fin k,r≠ i0 →
         eE_n n r+eO_n n r=eE_mid r+eO_n n r:=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h)
       congr 1;dsimp only [eE_n,eE_mid]
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     rcases hofFn_erase _ _ i0 hY_mid_eq with ⟨RY1,hY0_sp,hY1_sp⟩;rcases hofFn_erase _ _ i0 hZ_mid_eq with ⟨RZ1,hZ0_sp,hZ1_sp⟩
     have hi0_eE0:eE_n n i0=1:=by simp [eE_n,i0]
     have hi0_eEm:eE_mid i0=eE i0:=by simp [eE_mid,i0]
     have hY1_val:eE_n n i0+eO_n n (predK i0)+tE=eE_mid i0+eO_n n (predK i0):=by
       rw [hi0_eE0,hi0_eEm];have:=heE i0;omega
     have hZ1_val:eE_n n i0+eO_n n i0+tE=eE_mid i0+eO_n n i0:=by
       rw [hi0_eE0,hi0_eEm];have:=heE i0;omega
     rcases _b4 tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
       (hfy0.trans hY0_sp) (hfz0.trans hZ0_sp) (hy0 i0).1 (hz0 i0).1 with
       ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hxo1,hxsc1,hyin1,hyout1,hysc1,hzin1,hzout1,hzsc1⟩
     rw [hY1_val,← hY1_sp] at hfy1;rw [hZ1_val,← hZ1_sp] at hfz1

     set tO:=eO i0 - 1
     have hY_fin_eq : ∀ r:Fin k,r≠ j0 →
         eE_mid r+eO_n n (predK r)=eE_n (n+1) r+eO_n (n+1) (predK r):=fun r hr => by
       have hpr_ne:predK r≠ i0:=fun h => hr (by rw [← hsp r,h])
       have hne:(predK r).val≠ n:=fun h => hpr_ne (Fin.ext h);dsimp only [eE_mid,eE_n,eO_n];congr 1
       by_cases hlt:(predK r).val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     have hZ_fin_eq : ∀ r:Fin k,r≠ i0 →
         eE_mid r+eO_n n r=eE_n (n+1) r+eO_n (n+1) r:=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h);dsimp only [eE_mid,eE_n,eO_n];congr 1
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     rcases hofFn_erase _ _ j0 hY_fin_eq with ⟨RY2,hY1_sp2,hY2_sp⟩;rcases hofFn_erase _ _ i0 hZ_fin_eq with ⟨RZ2,hZ1_sp2,hZ2_sp⟩
     have hi0_eO0:eO_n n i0=1:=by simp [eO_n,i0]
     have hi0_eOf:eO_n (n+1) i0=eO i0:=by simp [eO_n,i0]
     have hpr_j0:predK j0=i0:=hps i0
     have hY2_val:eE_mid j0+eO_n n (predK j0)+tO=eE_n (n+1) j0+eO_n (n+1) (predK j0):=by
       rw [hpr_j0,hi0_eO0,hi0_eOf];have:=heO i0;simp only [eE_mid,eE_n];omega
     have hZ2_val:eE_mid i0+eO_n n i0+tO=eE_n (n+1) i0+eO_n (n+1) i0:=by
       rw [hi0_eO0,hi0_eOf];have:=heO i0;simp only [eE_mid,eE_n];omega
     have hj0_ne_i0:j0≠ i0:=fun h => by
       have:=congrArg Fin.val h;dsimp [j0,stepK,i0] at this
       by_cases hlt:n+1 < k
       · rw [Nat.mod_eq_of_lt hlt] at this;omega
       · have h1:n+1=k:=by omega
         rw [h1,Nat.mod_self] at this;omega
     have hy1_uO:oL y1 (emb1 (uO0 i0))=eE_mid j0+eO_n n (predK j0):=by
       have hnot_sc : ¬ y0.SameCycle (uE0 i0) (uO0 i0):=fun h =>
         hyd0 i0 j0 hj0_ne_i0.symm (h.trans (by rw [← hpr_j0];exact (hy0 j0).2.2.symm))
       rw [hyout1 (uO0 i0) hnot_sc];have h1:=(hy0 j0).2.1;rw [hpr_j0] at h1;rw [h1,← hpr_j0,hY_mid_eq j0 hj0_ne_i0]
     have hz1_uO:oL z1 (emb1 (uO0 i0))=eE_mid i0+eO_n n i0:=by
       rw [hzin1 (uO0 i0) (hz0 i0).2.2,(hz0 i0).2.1,hZ1_val]
     rcases _b4 tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
       (hfy1.trans hY1_sp2) (hfz1.trans hZ1_sp2) hy1_uO hz1_uO with
       ⟨x2,y2,z2,emb2,hxyz2,htr2,hfx2,hfy2,hfz2,hxo2,hxsc2,hyin2,hyout2,hysc2,hzin2,hzout2,hzsc2⟩
     rw [hY2_val,← hY2_sp] at hfy2;rw [hZ2_val,← hZ2_sp] at hfz2

     have hD_step:(∑ i:Fin k,(eE_n n i+eO_n n i))+tE+tO =
         ∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i):=by
       have h1:(∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i)) =
           (eE_n (n+1) i0+eO_n (n+1) i0) + ∑ i ∈ Finset.univ.erase i0,(eE_n (n+1) i+eO_n (n+1) i) :=
         (add_sum_erase _ _ (mem_univ i0)).symm
       have h2:(∑ i:Fin k,(eE_n n i+eO_n n i)) =
           (eE_n n i0+eO_n n i0) + ∑ i ∈ Finset.univ.erase i0,(eE_n n i+eO_n n i) :=
         (add_sum_erase _ _ (mem_univ i0)).symm
       have h3 : ∑ i ∈ Finset.univ.erase i0,(eE_n (n+1) i+eO_n (n+1) i) =
           ∑ i ∈ Finset.univ.erase i0,(eE_n n i+eO_n n i):=by
         apply sum_congr rfl;intro i hi;have hne:i.val≠ n:=fun h => (mem_erase.mp hi).1 (Fin.ext h)
         by_cases hlt:i.val < n
         · simp [eE_n,eO_n,hlt,Nat.lt_succ_of_lt hlt]
         · have hnot : ¬ (i.val < n+1):=by omega
           simp [eE_n,eO_n,hlt,hnot]
       have h4:eE_n (n+1) i0=eE i0:=by simp [eE_n,i0]
       rw [h1,h2,h3,h4,hi0_eE0,hi0_eO0,hi0_eOf];have:=heE i0;have:=heO i0;omega
     have hDn_ge:2 * k≤ ∑ i:Fin k,(eE_n n i+eO_n n i):=by
       have h1 : ∑ i:Fin k,2≤ ∑ i:Fin k,(eE_n n i+eO_n n i):=by
         apply Finset.sum_le_sum;intro i _
         have:=heE i;have:=heO i;dsimp [eE_n,eO_n];split_ifs <;> omega
       simpa [mul_comm] using h1
     have hrep_eq:(∑ i:Fin k,(eE_n n i+eO_n n i)) - 2 * k+tE+tO =
         (∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i)) - 2 * k:=by omega
     rw [hrep_eq] at hfx2;let emb:=fun w => emb2 (emb1 w)

     have hy2_all : ∀ i:Fin k,oL y2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
         oL y2 (emb (uO0 (predK i)))=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
         y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))):=by
       intro i
       have hsc12:y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) :=
         (hysc2 _ _).mpr ((hysc1 _ _).mpr (hy0 i).2.2)
       have hoL_E:oL y2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) (predK i):=by
         have hoL1:oL y1 (emb1 (uE0 i))=eE_mid i+eO_n n (predK i):=by
           by_cases hi:i=i0
           · subst hi;rw [hyin1 _ (SameCycle.refl _ _),(hy0 i0).1,hY1_val]
           · rw [hyout1 _ (hyd0 i0 i (Ne.symm hi)),(hy0 i).1,hY_mid_eq i hi]
         by_cases hj:i=j0
         · subst hj
           have hsc_u:y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 j0)) :=
             (hysc1 _ _).mpr (by rw [← hpr_j0];exact (hy0 j0).2.2.symm)
           rw [hyin2 _ hsc_u,hoL1,hY2_val]
         · have hnot_u : ¬ y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)):=fun h => by
             have h0:=(hysc1 _ _).mp h
             have h1':y0.SameCycle (uE0 j0) (uO0 i0):=by rw [← hpr_j0];exact (hy0 j0).2.2
             exact hyd0 j0 i (Ne.symm hj) (h1'.trans h0)
           rw [hyout2 _ hnot_u,hoL1,hY_fin_eq i hj]
       exact ⟨hoL_E,by rw [← _d hsc12,hoL_E],hsc12⟩
     have hz2_all : ∀ i:Fin k,oL z2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) i ∧
         oL z2 (emb (uO0 i))=eE_n (n+1) i+eO_n (n+1) i ∧
         z2.SameCycle (emb (uE0 i)) (emb (uO0 i)):=by
       intro i
       have hsc12:z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) :=
         (hzsc2 _ _).mpr ((hzsc1 _ _).mpr (hz0 i).2.2)
       have hoL_E:oL z2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) i:=by
         by_cases hi:i=i0
         · subst hi;rw [hzin2 _ ((hzsc1 _ _).mpr (hz0 i0).2.2.symm),hzin1 _ (SameCycle.refl _ _),(hz0 i0).1,hZ1_val,hZ2_val]
         · have hnot1 : ¬ z0.SameCycle (uE0 i0) (uE0 i):=hzd0 i0 i (Ne.symm hi)
           have hnot2 : ¬ z1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)):=fun h =>
             hnot1 ((hz0 i0).2.2.trans ((hzsc1 _ _).mp h))
           rw [hzout2 _ hnot2,hzout1 _ hnot1,(hz0 i).1,hZ_mid_eq i hi,hZ_fin_eq i hi]
       exact ⟨hoL_E,by rw [← _d hsc12,hoL_E],hsc12⟩

     have hcast : ∀ {D1 D2 : ℕ} (hD:D1=D2) (x y z:Perm (Fin D1)) (uE uO:Fin k→ Fin D1),
         x * y * z=1→ Transitive x y z →
         fullCycleType x=k::ₘk::ₘMultiset.replicate (D2 - 2 * k) 1 →
         fullCycleType y=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) (predK i)) →
         fullCycleType z=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) i) →
         (∀ i:Fin k,oL y (uE i)=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
           oL y (uO (predK i))=eE_n (n+1) i+eO_n (n+1) (predK i)∧y.SameCycle (uE i) (uO (predK i))) →
         (∀ i:Fin k,oL z (uE i)=eE_n (n+1) i+eO_n (n+1) i ∧
           oL z (uO i)=eE_n (n+1) i+eO_n (n+1) i∧z.SameCycle (uE i) (uO i)) →
         (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) →
         (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) →
         (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) →
         (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))) →
         ∃ (x' y' z':Perm (Fin D2)) (uE' uO':Fin k→ Fin D2),
           x' * y' * z'=1∧Transitive x' y' z' ∧
           fullCycleType x'=k::ₘk::ₘMultiset.replicate (D2 - 2 * k) 1 ∧
           fullCycleType y'=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) (predK i)) ∧
           fullCycleType z'=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) i) ∧
           (∀ i:Fin k,oL y' (uE' i)=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
             oL y' (uO' (predK i))=eE_n (n+1) i+eO_n (n+1) (predK i)∧y'.SameCycle (uE' i) (uO' (predK i))) ∧
           (∀ i:Fin k,oL z' (uE' i)=eE_n (n+1) i+eO_n (n+1) i ∧
             oL z' (uO' i)=eE_n (n+1) i+eO_n (n+1) i∧z'.SameCycle (uE' i) (uO' i)) ∧
           (∀ i:Fin k,oL x' (y' (uO' i))=k∧oL x' (y' (uE' i))=k ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
           (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
           (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
           (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j))):=by
       intro D1 D2 hD;subst hD;intro x y z uE uO h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11;exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
     exact hcast hD_step x2 y2 z2 (fun i => emb (uE0 i)) (fun i => emb (uO0 i))
       hxyz2 htr2 hfx2 hfy2 hfz2 hy2_all hz2_all
       (fun i => ⟨(hxo2 _).trans ((hxo1 _).trans (hx0 i).1),(hxo2 _).trans ((hxo1 _).trans (hx0 i).2.1),
         fun h => (hx0 i).2.2 ((hxsc1 _ _).mp ((hxsc2 _ _).mp h))⟩)
       (fun i j hij h => hyd0 i j hij ((hysc1 _ _).mp ((hysc2 _ _).mp h)))
       (fun i j hij h => hzd0 i j hij ((hzsc1 _ _).mp ((hzsc2 _ _).mp h)))
       (fun i j => ⟨(hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).1),
         (hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).2)⟩)
 have hfinal:=hstep_ind k le_rfl
 have hDeq:(∑ i:Fin k,(eE_n k i+eO_n k i))=D:=by
   apply sum_congr rfl;intro i _;simp [eE_n,eO_n,i.isLt]
 have hYeq' : ∀ i:Fin k,eE_n k i+eO_n k (predK i)=eE i+eO (predK i):=fun i => by
   simp [eE_n,eO_n,i.isLt,(predK i).isLt]
 have hZeq' : ∀ i:Fin k,eE_n k i+eO_n k i=eE i+eO i:=fun i => by
   simp [eE_n,eO_n,i.isLt]
 have hYeq:(fun i:Fin k => eE_n k i+eO_n k (predK i))=(fun i:Fin k => eE i+eO (predK i)) :=
   funext hYeq'
 have hZeq:(fun i:Fin k => eE_n k i+eO_n k i)=(fun i:Fin k => eE i+eO i) :=
   funext hZeq'
 have hcastD : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcastD hDeq (fun D0 =>
   ∃ (x y z:Perm (Fin D0)) (uE uO:Fin k→ Fin D0),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D0 - 2 * k) 1 ∧
     fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) ∧
     fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) ∧
     (∀ i:Fin k,oL y (uE i)=eE i+eO (predK i) ∧
       oL y (uO (predK i))=eE i+eO (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
     (∀ i:Fin k,oL z (uE i)=eE i+eO i∧oL z (uO i)=eE i+eO i∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))) (by
   rcases hfinal with ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   have h4':fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) :=
     h4.trans (congrArg (ofList ∘ ofFn) hYeq)
   have h5':fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) :=
     h5.trans (congrArg (ofList ∘ ofFn) hZeq)
   exact ⟨x,y,z,uE,uO,h1,h2,h3,h4',h5',fun i => by simpa only [hYeq' i] using h6 i,
     fun i => by simpa only [hZeq' i] using h7 i,h8,h9,h10,h11⟩)

private lemma _ar {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _i L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=sum_erase ha;have:=hL_pos a ha;omega
 apply _B (L.card+1)
 · simp
 · exact hL_ne
 · exact Multiset.singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _ax (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_a (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _bw (L:List ℕ) (hk:2≤ L.length) (hL : ∀ x ∈ L,2≤ x) :
   ∃ (x y z:Perm (Fin L.sum)) (uE uO:Fin L.length→ Fin L.sum),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=L.length::ₘL.length::ₘMultiset.replicate (L.sum - 2 * L.length) 1 ∧
     fullCycleType y=(L:Multiset ℕ) ∧
     fullCycleType z=(L:Multiset ℕ) ∧
     (∀ i:Fin L.length,oL y (uE i)=L[i.val] ∧
       oL y (uO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩)=L[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin L.length,oL z (uE i)=L[i.val]∧oL z (uO i)=L[i.val]∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin L.length,oL x (y (uO i))=L.length∧oL x (y (uE i))=L.length ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin L.length,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin L.length,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin L.length,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 let eE:Fin L.length→ ℕ := fun i => L[i.val] - 1;let eO:Fin L.length→ ℕ := fun _ => 1
 have heE : ∀ i,1≤ eE i:=fun i => by have:=hL L[i.val] (getElem_mem i.isLt);dsimp [eE];omega
 have hD:(∑ i:Fin L.length,(eE i+eO i))=L.sum:=by
   have h1:(∑ i:Fin L.length,(eE i+eO i)) = ∑ i:Fin L.length,L[i.val] :=
     sum_congr rfl (fun i _ => by have:=hL L[i.val] (getElem_mem i.isLt);dsimp [eE,eO];omega)
   rw [h1]
   have h2:L=ofFn (fun i:Fin L.length => L[i.val]):=by
     apply ext_getElem;simp;intro i hi _;simp
   conv_rhs => rw [h2,List.sum_ofFn]
 have hY:ofList (ofFn fun i:Fin L.length => eE i+eO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩) =
     (L:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp;intro i hi _
   have:=hL L[i] (getElem_mem (by simp at hi;exact hi));simp only [getElem_ofFn,eE,eO];omega
 have hval : ∀ i:Fin L.length,eE i+eO i=L[i.val]:=fun i => by
   have:=hL L[i.val] (getElem_mem i.isLt);dsimp [eE,eO];omega
 have hres:=_bE L.length hk eE eO heE (fun _ => le_rfl);dsimp only at hres
 have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2)
     (P:(D : ℕ)→ Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 rw [hY] at hres
 have hres':=hcast hD (fun D =>
   ∃ (x y z:Perm (Fin D)) (uE uO:Fin L.length→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=L.length::ₘL.length::ₘMultiset.replicate (D - 2 * L.length) 1 ∧
     fullCycleType y=(L:Multiset ℕ) ∧
     fullCycleType z=(L:Multiset ℕ) ∧
     (∀ i:Fin L.length,oL y (uE i)=L[i.val] ∧
       oL y (uO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩)=L[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin L.length,oL z (uE i)=L[i.val]∧oL z (uO i)=L[i.val]∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin L.length,oL x (y (uO i))=L.length∧oL x (y (uE i))=L.length ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin L.length,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin L.length,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin L.length,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))) (by
   rcases hres with ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,fun i => by simpa [eO,hval i] using h6 i,
     fun i => by simpa [hval i] using h7 i,h8,h9,h10,h11⟩)
 exact hres'

private lemma _aA {d f1 f2 s dz : ℕ} {B_all Z_rem L1 L2:Multiset ℕ}
   (x y z:Perm (Fin d)) (u1 u2:Fin d)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=B_all) (hfz:fullCycleType z=dz::ₘZ_rem)
   (hz1:oL z u1=dz) (hz2:oL z u2=dz) (hzsc:z.SameCycle u1 u2)
   (hx1:oL x (y u1)=f1) (hx2:oL x (y u2)=f2) (hxnot : ¬ x.SameCycle (y u1) (y u2))
   (hL1 : ∀ w ∈ L1,0 < w) (hL2 : ∀ w ∈ L2,0 < w) :
   ∃ (x' y' z':Perm (Fin (d+L1.sum+L2.sum))) (emb:Fin d→ Fin (d+L1.sum+L2.sum)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1+L1.card)::ₘ(f2+L2.card)::ₘMultiset.replicate (s+(L1.sum - L1.card)+(L2.sum - L2.card)) 1 ∧
     fullCycleType y'=B_all+L1+L2 ∧
     fullCycleType z'=(dz+L1.sum+L2.sum)::ₘZ_rem ∧
     (∀ a b,z.SameCycle a b→ z'.SameCycle (emb a) (emb b)) ∧
     (∀ a b,¬ z.SameCycle u1 a→ ¬ z.SameCycle a b→ ¬ z'.SameCycle (emb a) (emb b)) ∧
     (∀ w,¬ z.SameCycle u1 w→ oL z' (emb w)=oL z w) ∧
     (∀ w,z.SameCycle u1 w→ oL z' (emb w)=dz+L1.sum+L2.sum) ∧
     (∀ w,oL y' (emb w)=oL y w) ∧
     (∀ a b,y'.SameCycle (emb a) (emb b)↔y.SameCycle a b) ∧
     (∀ w,x.SameCycle (y u1) (y w)→ oL x' (y' (emb w))=f1+L1.card∧x'.SameCycle (y' (emb u1)) (y' (emb w))) ∧
     (∀ w,x.SameCycle (y u2) (y w)→ oL x' (y' (emb w))=f2+L2.card∧x'.SameCycle (y' (emb u2)) (y' (emb w))) ∧
     (∀ a b,x.SameCycle (y a) (y b)→ x'.SameCycle (y' (emb a)) (y' (emb b))) ∧
     ¬ x'.SameCycle (y' (emb u1)) (y' (emb u2)):=by
 have _:=hz2
 have hstep1 : ∃ (x1 y1 z1:Perm (Fin (d+L1.sum))) (emb1:Fin d→ Fin (d+L1.sum)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     fullCycleType x1=(f1+L1.card)::ₘf2::ₘMultiset.replicate (s+(L1.sum - L1.card)) 1 ∧
     fullCycleType y1=B_all+L1 ∧
     fullCycleType z1=(dz+L1.sum)::ₘZ_rem ∧
     (∀ a b,z.SameCycle a b→ z1.SameCycle (emb1 a) (emb1 b)) ∧
     (∀ a b,¬ z.SameCycle u1 a→ ¬ z.SameCycle a b→ ¬ z1.SameCycle (emb1 a) (emb1 b)) ∧
     (∀ w,¬ z.SameCycle u1 w→ oL z1 (emb1 w)=oL z w) ∧
     (∀ w,z.SameCycle u1 w→ oL z1 (emb1 w)=dz+L1.sum) ∧
     (∀ w,oL y1 (emb1 w)=oL y w) ∧
     (∀ a b,y1.SameCycle (emb1 a) (emb1 b)↔y.SameCycle a b) ∧
     (∀ w,x.SameCycle (y u1) (y w)→ oL x1 (y1 (emb1 w))=f1+L1.card∧x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
     (∀ w,¬ x.SameCycle (y u1) (y w)→ oL x1 (y1 (emb1 w))=oL x (y w) ∧ ¬ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
     (∀ a b,x.SameCycle (y a) (y b)→ x1.SameCycle (y1 (emb1 a)) (y1 (emb1 b))):=by
   by_cases hL10:L1=0
   · subst hL10;simp only [sum_zero,card_zero,add_zero,Nat.sub_self]
     exact ⟨x,y,z,id,hxyz,htr,hfx,hfy,hfz,fun _ _ h => h,fun _ _ _ h => h,fun _ _ => rfl,
       fun w hw => (_d hw).symm.trans hz1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_d hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_i L1.sum L1 (L1.sum::ₘ0):=by simpa using _ar hL10 hL1
     rcases _a0 x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hz1 hx1 hst with
       ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hzsc1,hzdisj1,hzo_out1,hzo_in1,hxo_out1,hxo_in1,hxsc1,hyo1,hysc1⟩
     have hfx1':fullCycleType x1=(f1+L1.card)::ₘf2::ₘMultiset.replicate (s+(L1.sum - L1.card)) 1:=by
       rw [hfx1,cons_swap];simp
     have hfz1':fullCycleType z1=(dz+L1.sum)::ₘZ_rem:=by simpa using hfz1
     exact ⟨x1,y1,z1,fun w => finSumFinEquiv (Sum.inl w),hxyz1,htr1,hfx1',hfy1,hfz1',
       hzsc1,hzdisj1,hzo_out1,hzo_in1,hyo1,hysc1,
       fun w hw => by simpa using hxo_in1 w hw,hxo_out1,hxsc1⟩
 rcases hstep1 with ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hzsc1,hzdisj1,hzo_out1,hzo_in1,hyo1,hysc1,hxo_in1,hxo_out1,hxsc1⟩
 by_cases hL20:L2=0
 · subst hL20;simp only [sum_zero,card_zero,add_zero,Nat.sub_self]
   refine ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hzsc1,hzdisj1,hzo_out1,hzo_in1,hyo1,hysc1,
     hxo_in1,?_,hxsc1,(hxo_out1 u2 hxnot).2⟩
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_d hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_i L2.sum L2 (L2.sum::ₘ0):=by simpa using _ar hL20 hL2
   have hz1_u2:oL z1 (emb1 u2)=dz+L1.sum:=hzo_in1 u2 hzsc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _a0 x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hz1_u2 hx1_u2 hst2 with
     ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,hzsc2,hzdisj2,hzo_out2,hzo_in2,hxo_out2,hxo_in2,hxsc2,hyo2,hysc2⟩
   let emb:Fin d→ Fin (d+L1.sum+L2.sum):=fun w => finSumFinEquiv (Sum.inl (emb1 w));have hsc12:z1.SameCycle (emb1 u1) (emb1 u2):=hzsc1 u1 u2 hzsc;have hnot_x12 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 u1)):=fun h => (hxo_out1 u2 hxnot).2 h.symm
   refine ⟨x2,y2,z2,emb,hxyz2,htr2,by simpa using hfx2,hfy2,by simpa using hfz2,
     fun a b hab => hzsc2 _ _ (hzsc1 a b hab),
     fun a b ha hab => hzdisj2 _ _ (fun h => hzdisj1 a u1 ha (fun h' => ha h'.symm) (hsc12.trans h).symm) (hzdisj1 a b ha hab),
     fun w hw => by dsimp only [emb];rw [hzo_out2 _ (fun h => hzdisj1 w u1 hw (fun h' => hw h'.symm) (hsc12.trans h).symm),hzo_out1 w hw],
     fun w hw => hzo_in2 _ (hsc12.symm.trans (hzsc1 u1 w hw)),
     fun w => by rw [hyo2,hyo1],
     fun a b => (hysc2 _ _).trans (hysc1 a b),
     fun w hw => ?_,fun w hw => ?_,fun a b hab => hxsc2 _ _ (hxsc1 a b hab),?_⟩
   · have h1:=hxo_in1 w hw;have hnot2 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 w)):=fun h => hnot_x12 (h.trans h1.2.symm)
     exact ⟨by rw [(hxo_out2 _ hnot2).1,h1.1],hxsc2 _ _ h1.2⟩
   · have h2:=hxo_in2 _ (hxsc1 u2 w hw)
     exact ⟨by change oL x2 (y2 (finSumFinEquiv (Sum.inl (emb1 w))))=f2+L2.card;rw [h2.1];simp,h2.2⟩
   · exact fun h => (hxo_out2 _ hnot_x12).2 h.symm

private lemma _bm {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2:Multiset ℕ}
   (x y z:Perm (Fin d)) (u1 u2:Fin d)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=dy::ₘY_rem) (hfz:fullCycleType z=C_all)
   (hy1:oL y u1=dy) (hy2:oL y u2=dy) (hysc:y.SameCycle u1 u2)
   (hx1:oL x (y u1)=f1) (hx2:oL x (y u2)=f2) (hxnot : ¬ x.SameCycle (y u1) (y u2))
   (hL1 : ∀ v ∈ L1,0 < v) (hL2 : ∀ v ∈ L2,0 < v) :
   ∃ (x' y' z':Perm (Fin (d+L1.sum+L2.sum))) (emb:Fin d→ Fin (d+L1.sum+L2.sum)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1+L1.card)::ₘ(f2+L2.card)::ₘMultiset.replicate (s+(L1.sum - L1.card)+(L2.sum - L2.card)) 1 ∧
     fullCycleType y'=(dy+L1.sum+L2.sum)::ₘY_rem ∧
     fullCycleType z'=C_all+L1+L2 ∧
     (∀ a b,y.SameCycle a b→ y'.SameCycle (emb a) (emb b)) ∧
     (∀ a b,¬ y.SameCycle u1 a→ ¬ y.SameCycle a b→ ¬ y'.SameCycle (emb a) (emb b)) ∧
     (∀ w,¬ y.SameCycle u1 w→ oL y' (emb w)=oL y w) ∧
     (∀ w,y.SameCycle u1 w→ oL y' (emb w)=dy+L1.sum+L2.sum) ∧
     (∀ w,oL z' (emb w)=oL z w) ∧
     (∀ a b,z'.SameCycle (emb a) (emb b)↔z.SameCycle a b) ∧
     (∀ w,x.SameCycle (y u1) (y w)→ oL x' (y' (emb w))=f1+L1.card∧x'.SameCycle (y' (emb u1)) (y' (emb w))) ∧
     (∀ w,x.SameCycle (y u2) (y w)→ oL x' (y' (emb w))=f2+L2.card∧x'.SameCycle (y' (emb u2)) (y' (emb w))) ∧
     (∀ a b,x.SameCycle (y a) (y b)→ x'.SameCycle (y' (emb a)) (y' (emb b))) ∧
     ¬ x'.SameCycle (y' (emb u1)) (y' (emb u2)):=by
 have _:=hy2
 have hstep1 : ∃ (x1 y1 z1:Perm (Fin (d+L1.sum))) (emb1:Fin d→ Fin (d+L1.sum)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     fullCycleType x1=(f1+L1.card)::ₘf2::ₘMultiset.replicate (s+(L1.sum - L1.card)) 1 ∧
     fullCycleType y1=(dy+L1.sum)::ₘY_rem ∧
     fullCycleType z1=C_all+L1 ∧
     (∀ a b,y.SameCycle a b→ y1.SameCycle (emb1 a) (emb1 b)) ∧
     (∀ a b,¬ y.SameCycle u1 a→ ¬ y.SameCycle a b→ ¬ y1.SameCycle (emb1 a) (emb1 b)) ∧
     (∀ w,¬ y.SameCycle u1 w→ oL y1 (emb1 w)=oL y w) ∧
     (∀ w,y.SameCycle u1 w→ oL y1 (emb1 w)=dy+L1.sum) ∧
     (∀ w,oL z1 (emb1 w)=oL z w) ∧
     (∀ a b,z1.SameCycle (emb1 a) (emb1 b)↔z.SameCycle a b) ∧
     (∀ w,x.SameCycle (y u1) (y w)→ oL x1 (y1 (emb1 w))=f1+L1.card∧x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
     (∀ w,¬ x.SameCycle (y u1) (y w)→ oL x1 (y1 (emb1 w))=oL x (y w) ∧ ¬ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
     (∀ a b,x.SameCycle (y a) (y b)→ x1.SameCycle (y1 (emb1 a)) (y1 (emb1 b))):=by
   by_cases hL10:L1=0
   · subst hL10;simp only [sum_zero,card_zero,add_zero,Nat.sub_self]
     exact ⟨x,y,z,id,hxyz,htr,hfx,hfy,hfz,fun _ _ h => h,fun _ _ _ h => h,fun _ _ => rfl,
       fun w hw => (_d hw).symm.trans hy1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_d hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_i L1.sum (L1.sum::ₘ0) L1:=by simpa using _L (_ar hL10 hL1)
     rcases _as x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hy1 hx1 hst with
       ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hysc1,hydisj1,hyo_out1,hyo_in1,hxo_out1,hxo_in1,hxsc1,hzo1,hzsc1⟩
     have hfx1':fullCycleType x1=(f1+L1.card)::ₘf2::ₘMultiset.replicate (s+(L1.sum - L1.card)) 1:=by
       rw [hfx1,cons_swap];simp
     have hfy1':fullCycleType y1=(dy+L1.sum)::ₘY_rem:=by simpa using hfy1
     exact ⟨x1,y1,z1,fun w => finSumFinEquiv (Sum.inl w),hxyz1,htr1,hfx1',hfy1',hfz1,
       hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,
       fun w hw => by simpa using hxo_in1 w hw,hxo_out1,hxsc1⟩
 rcases hstep1 with ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,hxo_in1,hxo_out1,hxsc1⟩
 by_cases hL20:L2=0
 · subst hL20;simp only [sum_zero,card_zero,add_zero,Nat.sub_self]
   refine ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,
     hxo_in1,?_,hxsc1,(hxo_out1 u2 hxnot).2⟩
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_d hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_i L2.sum (L2.sum::ₘ0) L2:=by simpa using _L (_ar hL20 hL2)
   have hy1_u2:oL y1 (emb1 u2)=dy+L1.sum:=hyo_in1 u2 hysc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _as x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hy1_u2 hx1_u2 hst2 with
     ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,hysc2,hydisj2,hyo_out2,hyo_in2,hxo_out2,hxo_in2,hxsc2,hzo2,hzsc2⟩
   let emb:Fin d→ Fin (d+L1.sum+L2.sum):=fun w => finSumFinEquiv (Sum.inl (emb1 w));have hsc12:y1.SameCycle (emb1 u1) (emb1 u2):=hysc1 u1 u2 hysc;have hnot_x12 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 u1)):=fun h => (hxo_out1 u2 hxnot).2 h.symm
   refine ⟨x2,y2,z2,emb,hxyz2,htr2,by simpa using hfx2,by simpa using hfy2,hfz2,
     fun a b hab => hysc2 _ _ (hysc1 a b hab),
     fun a b ha hab => hydisj2 _ _ (fun h => hydisj1 a u1 ha (fun h' => ha h'.symm) (hsc12.trans h).symm) (hydisj1 a b ha hab),
     fun w hw => by dsimp only [emb];rw [hyo_out2 _ (fun h => hydisj1 w u1 hw (fun h' => hw h'.symm) (hsc12.trans h).symm),hyo_out1 w hw],
     fun w hw => hyo_in2 _ (hsc12.symm.trans (hysc1 u1 w hw)),
     fun w => by rw [hzo2,hzo1],
     fun a b => (hzsc2 _ _).trans (hzsc1 a b),
     fun w hw => ?_,fun w hw => ?_,fun a b hab => hxsc2 _ _ (hxsc1 a b hab),?_⟩
   · have h1:=hxo_in1 w hw;have hnot2 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 w)):=fun h => hnot_x12 (h.trans h1.2.symm)
     exact ⟨by rw [(hxo_out2 _ hnot2).1,h1.1],hxsc2 _ _ h1.2⟩
   · have h2:=hxo_in2 _ (hxsc1 u2 w hw)
     exact ⟨by change oL x2 (y2 (finSumFinEquiv (Sum.inl (emb1 w))))=f2+L2.card;rw [h2.1];simp,h2.2⟩
   · exact fun h => (hxo_out2 _ hnot_x12).2 h.symm

private lemma _aR {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
   {Y_deg Z_deg:Fin k→ ℕ} {B_extra C_extra:Multiset ℕ}
   (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=ofList (ofFn Y_deg)+B_extra)
   (hfz:fullCycleType z=ofList (ofFn Z_deg)+C_extra)
   (hy : ∀ i:Fin k,oL y (uE i)=Y_deg i ∧
     oL y (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
     y.SameCycle (uE i) (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩))
   (hz : ∀ i:Fin k,oL z (uE i)=Z_deg i∧oL z (uO i)=Z_deg i∧z.SameCycle (uE i) (uO i))
   (hx : ∀ i:Fin k,oL x (y (uO i))=f1∧oL x (y (uE i))=f2 ∧ ¬ x.SameCycle (y (uO i)) (y (uE i)))
   (hyd : ∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j))
   (hzd : ∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j))
   (hxsc : ∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))
   (r1 r2:Fin k→ ℕ) :
   let T1 := ∑ i:Fin k,r1 i;let T2 := ∑ i:Fin k,r2 i;let Z_new:Fin k→ ℕ := fun i => Z_deg i+(r1 i+r2 i) * m
   ∃ (x' y' z':Perm (Fin (D+(T1+T2) * m))) (uE' uO':Fin k→ Fin (D+(T1+T2) * m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1+T1)::ₘ(f2+T2)::ₘMultiset.replicate (s+(T1+T2) * (m - 1)) 1 ∧
     fullCycleType y'=ofList (ofFn Y_deg)+B_extra+Multiset.replicate (T1+T2) m ∧
     fullCycleType z'=ofList (ofFn Z_new)+C_extra ∧
     (∀ i:Fin k,oL y' (uE' i)=Y_deg i ∧
       oL y' (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
       y'.SameCycle (uE' i) (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z' (uE' i)=Z_new i∧oL z' (uO' i)=Z_new i∧z'.SameCycle (uE' i) (uO' i)) ∧
     (∀ i:Fin k,oL x' (y' (uO' i))=f1+T1∧oL x' (y' (uE' i))=f2+T2 ∧
       ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j))):=by
 let S1 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r1 i else 0;let S2 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r2 i else 0;let zdeg : ℕ → Fin k→ ℕ := fun n i => if i.val < n then Z_deg i+(r1 i+r2 i) * m else Z_deg i
 have hind : ∀ n (hn:n≤ k),
     let Dn:=D+(S1 n+S2 n) * m
     ∃ (x0 y0 z0:Perm (Fin Dn)) (uE0 uO0:Fin k→ Fin Dn),
       x0 * y0 * z0=1∧Transitive x0 y0 z0 ∧
       fullCycleType x0=(f1+S1 n)::ₘ(f2+S2 n)::ₘMultiset.replicate (s+(S1 n+S2 n) * (m - 1)) 1 ∧
       fullCycleType y0=ofList (ofFn Y_deg)+B_extra+Multiset.replicate (S1 n+S2 n) m ∧
       fullCycleType z0=ofList (ofFn (zdeg n))+C_extra ∧
       (∀ i:Fin k,oL y0 (uE0 i)=Y_deg i ∧
         oL y0 (uO0 ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
         y0.SameCycle (uE0 i) (uO0 ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
       (∀ i:Fin k,oL z0 (uE0 i)=zdeg n i∧oL z0 (uO0 i)=zdeg n i∧z0.SameCycle (uE0 i) (uO0 i)) ∧
       (∀ i:Fin k,oL x0 (y0 (uO0 i))=f1+S1 n∧oL x0 (y0 (uE0 i))=f2+S2 n ∧
         ¬ x0.SameCycle (y0 (uO0 i)) (y0 (uE0 i))) ∧
       (∀ i j:Fin k,i≠ j→ ¬ y0.SameCycle (uE0 i) (uE0 j)) ∧
       (∀ i j:Fin k,i≠ j→ ¬ z0.SameCycle (uE0 i) (uE0 j)) ∧
       (∀ i j:Fin k,x0.SameCycle (y0 (uO0 i)) (y0 (uO0 j))∧x0.SameCycle (y0 (uE0 i)) (y0 (uE0 j))):=by
   intro n;induction n with
   | zero =>
     intro _
     have hS10:S1 0=0:=by simp [S1]
     have hS20:S2 0=0:=by simp [S2]
     have hz0:zdeg 0=Z_deg:=by funext i;simp [zdeg]
     have hD0:D+(S1 0+S2 0) * m=D:=by simp [S1,S2]
     dsimp only;rw [hD0,hS10,hS20,hz0];simp only [add_zero,zero_mul,replicate_zero];exact ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
   | succ n ih =>
     intro hnk
     rcases ih (by omega) with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
     let i0:Fin k:=⟨n,hnk⟩
     have hS1s:S1 (n+1)=S1 n+r1 i0:=by
       dsimp [S1];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r1 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r1 i else 0) (mem_univ i0)).symm
       have h3 : ∑ a ∈ Finset.univ.erase i0,(if a.val < n+1 then r1 a else 0) =
           ∑ a ∈ Finset.univ.erase i0,(if a.val < n then r1 a else 0):=by
         apply sum_congr rfl;intro a ha;have hne:a.val≠ n:=fun h => (mem_erase.mp ha).1 (Fin.ext h)
         by_cases hlt:a.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · simp [hlt,show ¬ (a.val < n+1) by omega]
       rw [h1,h2,h3];simp [i0];omega
     have hS2s:S2 (n+1)=S2 n+r2 i0:=by
       dsimp [S2];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r2 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r2 i else 0) (mem_univ i0)).symm
       have h3 : ∑ a ∈ Finset.univ.erase i0,(if a.val < n+1 then r2 a else 0) =
           ∑ a ∈ Finset.univ.erase i0,(if a.val < n then r2 a else 0):=by
         apply sum_congr rfl;intro a ha;have hne:a.val≠ n:=fun h => (mem_erase.mp ha).1 (Fin.ext h)
         by_cases hlt:a.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · simp [hlt,show ¬ (a.val < n+1) by omega]
       rw [h1,h2,h3];simp [i0];omega
     have hz_erase : ∃ R:Multiset ℕ,
         ofList (ofFn (zdeg n))=Z_deg i0::ₘR ∧
         ofList (ofFn (zdeg (n+1)))=(Z_deg i0+(r1 i0+r2 i0) * m)::ₘR:=by
       have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=fun h => by
         rw [List.ofFn_eq_map];rfl
       rw [hcoe,hcoe]
       have huniv:(Finset.univ:Finset (Fin k)).val=i0::ₘ(Finset.univ.erase i0).val :=
         (cons_erase (mem_univ i0)).symm
       refine ⟨(Finset.univ.erase i0).val.map (zdeg n),?_,?_⟩
       · rw [huniv,map_cons];simp [zdeg,i0]
       · rw [huniv,map_cons];simp only [zdeg,i0,Nat.lt_succ_self,↓reduceIte];congr 1
         exact map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hz_erase with ⟨Rz,hRz0,hRz1⟩
     have hfz0':fullCycleType z0=Z_deg i0::ₘ(Rz+C_extra):=by rw [hfz0,hRz0,cons_add]
     rcases _aA (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
       x0 y0 z0 (uO0 i0) (uE0 i0) hxyz0 htr0 hfx0 hfy0 hfz0'
       (by simpa [zdeg,i0] using (hz0 i0).2.1) (by simpa [zdeg,i0] using (hz0 i0).1) (hz0 i0).2.2.symm
       (hx0 i0).1 (hx0 i0).2.1 (hx0 i0).2.2
       (fun w hw => by rw [(mem_replicate.mp hw).2];omega)
       (fun w hw => by rw [(mem_replicate.mp hw).2];omega) with
       ⟨x1,y1,z1,emb,hxyz1,htr1,hfx1,hfy1,hfz1,hzsc1,hzdisj1,hzo_out1,hzo_in1,hyo1,hysc1,hx_in1,hx_in2,hxsc1,hnot_x1⟩
     have hD_eq:D+(S1 n+S2 n) * m+(Multiset.replicate (r1 i0) m).sum+(Multiset.replicate (r2 i0) m).sum =
         D+(S1 (n+1)+S2 (n+1)) * m:=by
       simp only [sum_replicate,smul_eq_mul,hS1s,hS2s];ring
     have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
     exact hcast hD_eq (fun Dn =>
       ∃ (x1 y1 z1:Perm (Fin Dn)) (uE1 uO1:Fin k→ Fin Dn),
         x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
         fullCycleType x1=(f1+S1 (n+1))::ₘ(f2+S2 (n+1))::ₘMultiset.replicate (s+(S1 (n+1)+S2 (n+1)) * (m - 1)) 1 ∧
         fullCycleType y1=ofList (ofFn Y_deg)+B_extra+Multiset.replicate (S1 (n+1)+S2 (n+1)) m ∧
         fullCycleType z1=ofList (ofFn (zdeg (n+1)))+C_extra ∧
         (∀ i:Fin k,oL y1 (uE1 i)=Y_deg i ∧
           oL y1 (uO1 ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
           y1.SameCycle (uE1 i) (uO1 ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
         (∀ i:Fin k,oL z1 (uE1 i)=zdeg (n+1) i∧oL z1 (uO1 i)=zdeg (n+1) i∧z1.SameCycle (uE1 i) (uO1 i)) ∧
         (∀ i:Fin k,oL x1 (y1 (uO1 i))=f1+S1 (n+1)∧oL x1 (y1 (uE1 i))=f2+S2 (n+1) ∧
           ¬ x1.SameCycle (y1 (uO1 i)) (y1 (uE1 i))) ∧
         (∀ i j:Fin k,i≠ j→ ¬ y1.SameCycle (uE1 i) (uE1 j)) ∧
         (∀ i j:Fin k,i≠ j→ ¬ z1.SameCycle (uE1 i) (uE1 j)) ∧
         (∀ i j:Fin k,x1.SameCycle (y1 (uO1 i)) (y1 (uO1 j))∧x1.SameCycle (y1 (uE1 i)) (y1 (uE1 j)))) (by
       refine ⟨x1,y1,z1,fun i => emb (uE0 i),fun i => emb (uO0 i),hxyz1,htr1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
       · rw [hfx1];simp only [card_replicate,sum_replicate,smul_eq_mul,hS1s,hS2s,Nat.add_assoc]
         have h1:r1 i0 * m - r1 i0=r1 i0 * (m - 1):=by rw [Nat.mul_sub_left_distrib,mul_one]
         have h2:r2 i0 * m - r2 i0=r2 i0 * (m - 1):=by rw [Nat.mul_sub_left_distrib,mul_one]
         rw [show s+((S1 n+S2 n) * (m - 1)+(r1 i0 * m - r1 i0+(r2 i0 * m - r2 i0))) =
             s+(S1 n+(r1 i0+(S2 n+r2 i0))) * (m - 1) by rw [h1,h2];ring]
       · rw [hfy1,add_assoc,add_assoc,← replicate_add,← replicate_add,hS1s,hS2s]
         congr 2;omega
       · rw [hfz1,hRz1,cons_add];simp only [sum_replicate,smul_eq_mul];congr 1;ring
       · intro i;exact ⟨by rw [hyo1,(hy0 i).1],by rw [hyo1,(hy0 i).2.1],(hysc1 _ _).mpr (hy0 i).2.2⟩
       · intro i;have hsc:z1.SameCycle (emb (uE0 i)) (emb (uO0 i)):=hzsc1 _ _ (hz0 i).2.2
         have hoE:oL z1 (emb (uE0 i))=zdeg (n+1) i:=by
           by_cases hi:i=i0
           · subst hi;rw [hzo_in1 _ (hz0 i0).2.2.symm];simp only [sum_replicate,smul_eq_mul,zdeg,i0,Nat.lt_succ_self,↓reduceIte];ring
           · have hnot0 : ¬ z0.SameCycle (uO0 i0) (uE0 i):=fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h);rw [hzo_out1 _ hnot0,(hz0 i).1];have hne:i.val≠ n:=fun h => hi (Fin.ext h)
             by_cases hlt:i.val < n
             · simp [zdeg,hlt,Nat.lt_succ_of_lt hlt]
             · simp [zdeg,hlt,show ¬ (i.val < n+1) by omega]
         exact ⟨hoE,by rw [← _d hsc,hoE],hsc⟩
       · intro i;have h1:=hx_in1 (uO0 i) (hxsc0 i0 i).1;have h2:=hx_in2 (uE0 i) (hxsc0 i0 i).2
         have hnot_i : ¬ x1.SameCycle (y1 (emb (uO0 i))) (y1 (emb (uE0 i))):=fun h =>
           hnot_x1 (h1.2.trans (h.trans h2.2.symm))
         exact ⟨by simpa [hS1s,Nat.add_assoc] using h1.1,by simpa [hS2s,Nat.add_assoc] using h2.1,hnot_i⟩
       · intro i j hij;exact mt (hysc1 _ _).mp (hyd0 i j hij)
       · intro i j hij
         by_cases hi:i=i0
         · subst hi;have hnot_j : ¬ z0.SameCycle (uO0 i0) (uE0 j):=fun h => hzd0 i0 j hij ((hz0 i0).2.2.trans h);exact fun h => hzdisj1 (uE0 j) (uE0 i0) hnot_j (fun h' => hzd0 i0 j hij h'.symm) h.symm
         · have hnot_i : ¬ z0.SameCycle (uO0 i0) (uE0 i):=fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h);exact hzdisj1 (uE0 i) (uE0 j) hnot_i (hzd0 i j hij)
       · intro i j;exact ⟨hxsc1 _ _ (hxsc0 i j).1,hxsc1 _ _ (hxsc0 i j).2⟩)
 have hS1k:S1 k = ∑ i:Fin k,r1 i:=sum_congr rfl (fun i _ => by simp [i.isLt])
 have hS2k:S2 k = ∑ i:Fin k,r2 i:=sum_congr rfl (fun i _ => by simp [i.isLt])
 have hzk:zdeg k=fun i => Z_deg i+(r1 i+r2 i) * m:=by funext i;simp [zdeg,i.isLt]
 have hzk' : ∀ i:Fin k,zdeg k i=Z_deg i+(r1 i+r2 i) * m:=fun i => by simp [zdeg,i.isLt]
 have hDk:D+(S1 k+S2 k) * m=D+((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) * m:=by rw [hS1k,hS2k]
 have hcastD : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcastD hDk (fun Dn =>
   ∃ (x' y' z':Perm (Fin Dn)) (uE' uO':Fin k→ Fin Dn),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1 + ∑ i:Fin k,r1 i)::ₘ(f2 + ∑ i:Fin k,r2 i) ::ₘ
       Multiset.replicate (s+((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) * (m - 1)) 1 ∧
     fullCycleType y'=ofList (ofFn Y_deg)+B_extra +
       Multiset.replicate ((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) m ∧
     fullCycleType z'=ofList (ofFn fun i:Fin k => Z_deg i+(r1 i+r2 i) * m)+C_extra ∧
     (∀ i:Fin k,oL y' (uE' i)=Y_deg i ∧
       oL y' (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
       y'.SameCycle (uE' i) (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z' (uE' i)=Z_deg i+(r1 i+r2 i) * m ∧
       oL z' (uO' i)=Z_deg i+(r1 i+r2 i) * m∧z'.SameCycle (uE' i) (uO' i)) ∧
     (∀ i:Fin k,oL x' (y' (uO' i))=f1 + ∑ i:Fin k,r1 i ∧
       oL x' (y' (uE' i))=f2 + ∑ i:Fin k,r2 i ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j)))) (by
   rcases hind k le_rfl with ⟨x0,y0,z0,uE0,uO0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   exact ⟨x0,y0,z0,uE0,uO0,h1,h2,h3.trans (by rw [hS1k,hS2k]),h4.trans (by rw [hS1k,hS2k]),
     h5.trans (by rw [hzk]),h6,fun i => by simpa only [hzk' i] using h7 i,
     fun i => ⟨(h8 i).1.trans (by rw [hS1k]),(h8 i).2.1.trans (by rw [hS2k]),(h8 i).2.2⟩,h9,h10,h11⟩)

private lemma _aQ {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
   {Y_deg Z_deg:Fin k→ ℕ} {B_extra C_extra:Multiset ℕ}
   (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=ofList (ofFn Y_deg)+B_extra)
   (hfz:fullCycleType z=ofList (ofFn Z_deg)+C_extra)
   (hy : ∀ i:Fin k,oL y (uE i)=Y_deg i ∧
     oL y (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i ∧
     y.SameCycle (uE i) (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩))
   (hz : ∀ i:Fin k,oL z (uE i)=Z_deg i∧oL z (uO i)=Z_deg i∧z.SameCycle (uE i) (uO i))
   (hx : ∀ i:Fin k,oL x (y (uO i))=f1∧oL x (y (uE i))=f2 ∧ ¬ x.SameCycle (y (uO i)) (y (uE i)))
   (hyd : ∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j))
   (hzd : ∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j))
   (hxsc : ∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))
   (r1 r2:Fin k→ ℕ) :
   let T1 := ∑ i:Fin k,r1 i;let T2 := ∑ i:Fin k,r2 i;let Y_new:Fin k→ ℕ := fun i => Y_deg i+(r1 i+r2 i) * m
   ∃ (x' y' z':Perm (Fin (D+(T1+T2) * m))) (uE' uO':Fin k→ Fin (D+(T1+T2) * m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1+T1)::ₘ(f2+T2)::ₘMultiset.replicate (s+(T1+T2) * (m - 1)) 1 ∧
     fullCycleType y'=ofList (ofFn Y_new)+B_extra ∧
     fullCycleType z'=ofList (ofFn Z_deg)+C_extra+Multiset.replicate (T1+T2) m ∧
     (∀ i:Fin k,oL y' (uE' i)=Y_new i ∧
       oL y' (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_new i ∧
       y'.SameCycle (uE' i) (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z' (uE' i)=Z_deg i∧oL z' (uO' i)=Z_deg i∧z'.SameCycle (uE' i) (uO' i)) ∧
     (∀ i:Fin k,oL x' (y' (uO' i))=f1+T1∧oL x' (y' (uE' i))=f2+T2 ∧
       ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j))):=by
 let S1 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r1 i else 0;let S2 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r2 i else 0;let ydeg : ℕ → Fin k→ ℕ := fun n i => if i.val < n then Y_deg i+(r1 i+r2 i) * m else Y_deg i
 let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩
 have hind : ∀ n (hn:n≤ k),
     let Dn:=D+(S1 n+S2 n) * m
     ∃ (x0 y0 z0:Perm (Fin Dn)) (uE0 uO0:Fin k→ Fin Dn),
       x0 * y0 * z0=1∧Transitive x0 y0 z0 ∧
       fullCycleType x0=(f1+S1 n)::ₘ(f2+S2 n)::ₘMultiset.replicate (s+(S1 n+S2 n) * (m - 1)) 1 ∧
       fullCycleType y0=ofList (ofFn (ydeg n))+B_extra ∧
       fullCycleType z0=ofList (ofFn Z_deg)+C_extra+Multiset.replicate (S1 n+S2 n) m ∧
       (∀ i:Fin k,oL y0 (uE0 i)=ydeg n i∧oL y0 (uO0 (predK i))=ydeg n i∧y0.SameCycle (uE0 i) (uO0 (predK i))) ∧
       (∀ i:Fin k,oL z0 (uE0 i)=Z_deg i∧oL z0 (uO0 i)=Z_deg i∧z0.SameCycle (uE0 i) (uO0 i)) ∧
       (∀ i:Fin k,oL x0 (y0 (uO0 i))=f1+S1 n∧oL x0 (y0 (uE0 i))=f2+S2 n ∧
         ¬ x0.SameCycle (y0 (uO0 i)) (y0 (uE0 i))) ∧
       (∀ i j:Fin k,i≠ j→ ¬ y0.SameCycle (uE0 i) (uE0 j)) ∧
       (∀ i j:Fin k,i≠ j→ ¬ z0.SameCycle (uE0 i) (uE0 j)) ∧
       (∀ i j:Fin k,x0.SameCycle (y0 (uO0 i)) (y0 (uO0 j))∧x0.SameCycle (y0 (uE0 i)) (y0 (uE0 j))):=by
   intro n;induction n with
   | zero =>
     intro _
     have hS10:S1 0=0:=by simp [S1]
     have hS20:S2 0=0:=by simp [S2]
     have hy0:ydeg 0=Y_deg:=by funext i;simp [ydeg]
     have hD0:D+(S1 0+S2 0) * m=D:=by simp [S1,S2]
     dsimp only;rw [hD0,hS10,hS20,hy0];simp only [add_zero,zero_mul,replicate_zero];exact ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
   | succ n ih =>
     intro hnk
     rcases ih (by omega) with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
     let i0:Fin k:=⟨n,hnk⟩
     have hS1s:S1 (n+1)=S1 n+r1 i0:=by
       dsimp [S1];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r1 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r1 i else 0) (mem_univ i0)).symm
       have h3 : ∑ a ∈ Finset.univ.erase i0,(if a.val < n+1 then r1 a else 0) =
           ∑ a ∈ Finset.univ.erase i0,(if a.val < n then r1 a else 0):=by
         apply sum_congr rfl;intro a ha;have hne:a.val≠ n:=fun h => (mem_erase.mp ha).1 (Fin.ext h)
         by_cases hlt:a.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · simp [hlt,show ¬ (a.val < n+1) by omega]
       rw [h1,h2,h3];simp [i0];omega
     have hS2s:S2 (n+1)=S2 n+r2 i0:=by
       dsimp [S2];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r2 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r2 i else 0) (mem_univ i0)).symm
       have h3 : ∑ a ∈ Finset.univ.erase i0,(if a.val < n+1 then r2 a else 0) =
           ∑ a ∈ Finset.univ.erase i0,(if a.val < n then r2 a else 0):=by
         apply sum_congr rfl;intro a ha;have hne:a.val≠ n:=fun h => (mem_erase.mp ha).1 (Fin.ext h)
         by_cases hlt:a.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · simp [hlt,show ¬ (a.val < n+1) by omega]
       rw [h1,h2,h3];simp [i0];omega
     have hy_erase : ∃ R:Multiset ℕ,
         ofList (ofFn (ydeg n))=Y_deg i0::ₘR ∧
         ofList (ofFn (ydeg (n+1)))=(Y_deg i0+(r1 i0+r2 i0) * m)::ₘR:=by
       have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=fun h => by
         rw [List.ofFn_eq_map];rfl
       rw [hcoe,hcoe]
       have huniv:(Finset.univ:Finset (Fin k)).val=i0::ₘ(Finset.univ.erase i0).val :=
         (cons_erase (mem_univ i0)).symm
       refine ⟨(Finset.univ.erase i0).val.map (ydeg n),?_,?_⟩
       · rw [huniv,map_cons];simp [ydeg,i0]
       · rw [huniv,map_cons];simp only [ydeg,i0,Nat.lt_succ_self,↓reduceIte];congr 1
         exact map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hy_erase with ⟨Ry,hRy0,hRy1⟩
     have hfy0':fullCycleType y0=Y_deg i0::ₘ(Ry+B_extra):=by rw [hfy0,hRy0,cons_add]
     have hx_not0 : ¬ x0.SameCycle (y0 (uO0 (predK i0))) (y0 (uE0 i0)):=fun h =>
       (hx0 i0).2.2 ((hxsc0 i0 (predK i0)).1.trans h)
     rcases _bm (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
       x0 y0 z0 (uO0 (predK i0)) (uE0 i0) hxyz0 htr0 hfx0 hfy0' hfz0
       (by simpa [ydeg,i0] using (hy0 i0).2.1) (by simpa [ydeg,i0] using (hy0 i0).1) (hy0 i0).2.2.symm
       (hx0 (predK i0)).1 (hx0 i0).2.1 hx_not0
       (fun w hw => by rw [(mem_replicate.mp hw).2];omega)
       (fun w hw => by rw [(mem_replicate.mp hw).2];omega) with
       ⟨x1,y1,z1,emb,hxyz1,htr1,hfx1,hfy1,hfz1,hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,hx_in1,hx_in2,hxsc1,hnot_x1⟩
     have hD_eq:D+(S1 n+S2 n) * m+(Multiset.replicate (r1 i0) m).sum+(Multiset.replicate (r2 i0) m).sum =
         D+(S1 (n+1)+S2 (n+1)) * m:=by
       simp only [sum_replicate,smul_eq_mul,hS1s,hS2s];ring
     have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
     exact hcast hD_eq (fun Dn =>
       ∃ (x1 y1 z1:Perm (Fin Dn)) (uE1 uO1:Fin k→ Fin Dn),
         x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
         fullCycleType x1=(f1+S1 (n+1))::ₘ(f2+S2 (n+1))::ₘMultiset.replicate (s+(S1 (n+1)+S2 (n+1)) * (m - 1)) 1 ∧
         fullCycleType y1=ofList (ofFn (ydeg (n+1)))+B_extra ∧
         fullCycleType z1=ofList (ofFn Z_deg)+C_extra+Multiset.replicate (S1 (n+1)+S2 (n+1)) m ∧
         (∀ i:Fin k,oL y1 (uE1 i)=ydeg (n+1) i∧oL y1 (uO1 (predK i))=ydeg (n+1) i∧y1.SameCycle (uE1 i) (uO1 (predK i))) ∧
         (∀ i:Fin k,oL z1 (uE1 i)=Z_deg i∧oL z1 (uO1 i)=Z_deg i∧z1.SameCycle (uE1 i) (uO1 i)) ∧
         (∀ i:Fin k,oL x1 (y1 (uO1 i))=f1+S1 (n+1)∧oL x1 (y1 (uE1 i))=f2+S2 (n+1) ∧
           ¬ x1.SameCycle (y1 (uO1 i)) (y1 (uE1 i))) ∧
         (∀ i j:Fin k,i≠ j→ ¬ y1.SameCycle (uE1 i) (uE1 j)) ∧
         (∀ i j:Fin k,i≠ j→ ¬ z1.SameCycle (uE1 i) (uE1 j)) ∧
         (∀ i j:Fin k,x1.SameCycle (y1 (uO1 i)) (y1 (uO1 j))∧x1.SameCycle (y1 (uE1 i)) (y1 (uE1 j)))) (by
       refine ⟨x1,y1,z1,fun i => emb (uE0 i),fun i => emb (uO0 i),hxyz1,htr1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
       · rw [hfx1];simp only [card_replicate,sum_replicate,smul_eq_mul,hS1s,hS2s,Nat.add_assoc]
         have h1:r1 i0 * m - r1 i0=r1 i0 * (m - 1):=by rw [Nat.mul_sub_left_distrib,mul_one]
         have h2:r2 i0 * m - r2 i0=r2 i0 * (m - 1):=by rw [Nat.mul_sub_left_distrib,mul_one]
         rw [show s+((S1 n+S2 n) * (m - 1)+(r1 i0 * m - r1 i0+(r2 i0 * m - r2 i0))) =
             s+(S1 n+(r1 i0+(S2 n+r2 i0))) * (m - 1) by rw [h1,h2];ring]
       · rw [hfy1,hRy1,cons_add];simp only [sum_replicate,smul_eq_mul];congr 1;ring
       · rw [hfz1,add_assoc,add_assoc,← replicate_add,← replicate_add,hS1s,hS2s]
         congr 2;omega
       · intro i;have hsc:y1.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))):=hysc1 _ _ (hy0 i).2.2
         have hoE:oL y1 (emb (uE0 i))=ydeg (n+1) i:=by
           by_cases hi:i=i0
           · subst hi;rw [hyo_in1 _ (hy0 i0).2.2.symm];simp only [sum_replicate,smul_eq_mul,ydeg,i0,Nat.lt_succ_self,↓reduceIte];ring
           · have hnot0 : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 i):=fun h => hyd0 i0 i (Ne.symm hi) ((hy0 i0).2.2.trans h);rw [hyo_out1 _ hnot0,(hy0 i).1];have hne:i.val≠ n:=fun h => hi (Fin.ext h)
             by_cases hlt:i.val < n
             · simp [ydeg,hlt,Nat.lt_succ_of_lt hlt]
             · simp [ydeg,hlt,show ¬ (i.val < n+1) by omega]
         exact ⟨hoE,by rw [← _d hsc,hoE],hsc⟩
       · intro i;exact ⟨by rw [hzo1,(hz0 i).1],by rw [hzo1,(hz0 i).2.1],(hzsc1 _ _).mpr (hz0 i).2.2⟩
       · intro i;have h1:=hx_in1 (uO0 i) (hxsc0 (predK i0) i).1;have h2:=hx_in2 (uE0 i) (hxsc0 i0 i).2
         have hnot_i : ¬ x1.SameCycle (y1 (emb (uO0 i))) (y1 (emb (uE0 i))):=fun h =>
           hnot_x1 (h1.2.trans (h.trans h2.2.symm))
         exact ⟨by simpa [hS1s,Nat.add_assoc] using h1.1,by simpa [hS2s,Nat.add_assoc] using h2.1,hnot_i⟩
       · intro i j hij
         by_cases hi:i=i0
         · subst hi;have hnot_j : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 j):=fun h => hyd0 i0 j hij ((hy0 i0).2.2.trans h);exact fun h => hydisj1 (uE0 j) (uE0 i0) hnot_j (fun h' => hyd0 i0 j hij h'.symm) h.symm
         · have hnot_i : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 i):=fun h => hyd0 i0 i (Ne.symm hi) ((hy0 i0).2.2.trans h);exact hydisj1 (uE0 i) (uE0 j) hnot_i (hyd0 i j hij)
       · intro i j hij;exact mt (hzsc1 _ _).mp (hzd0 i j hij)
       · intro i j;exact ⟨hxsc1 _ _ (hxsc0 i j).1,hxsc1 _ _ (hxsc0 i j).2⟩)
 have hS1k:S1 k = ∑ i:Fin k,r1 i:=sum_congr rfl (fun i _ => by simp [i.isLt])
 have hS2k:S2 k = ∑ i:Fin k,r2 i:=sum_congr rfl (fun i _ => by simp [i.isLt])
 have hyk:ydeg k=fun i => Y_deg i+(r1 i+r2 i) * m:=by funext i;simp [ydeg,i.isLt]
 have hyk' : ∀ i:Fin k,ydeg k i=Y_deg i+(r1 i+r2 i) * m:=fun i => by simp [ydeg,i.isLt]
 have hDk:D+(S1 k+S2 k) * m=D+((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) * m:=by rw [hS1k,hS2k]
 have hcastD : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcastD hDk (fun Dn =>
   ∃ (x' y' z':Perm (Fin Dn)) (uE' uO':Fin k→ Fin Dn),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=(f1 + ∑ i:Fin k,r1 i)::ₘ(f2 + ∑ i:Fin k,r2 i) ::ₘ
       Multiset.replicate (s+((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) * (m - 1)) 1 ∧
     fullCycleType y'=ofList (ofFn fun i:Fin k => Y_deg i+(r1 i+r2 i) * m)+B_extra ∧
     fullCycleType z'=ofList (ofFn Z_deg)+C_extra +
       Multiset.replicate ((∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i)) m ∧
     (∀ i:Fin k,oL y' (uE' i)=Y_deg i+(r1 i+r2 i) * m ∧
       oL y' (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_deg i+(r1 i+r2 i) * m ∧
       y'.SameCycle (uE' i) (uO' ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z' (uE' i)=Z_deg i∧oL z' (uO' i)=Z_deg i∧z'.SameCycle (uE' i) (uO' i)) ∧
     (∀ i:Fin k,oL x' (y' (uO' i))=f1 + ∑ i:Fin k,r1 i ∧
       oL x' (y' (uE' i))=f2 + ∑ i:Fin k,r2 i ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
     (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j)))) (by
   rcases hind k le_rfl with ⟨x0,y0,z0,uE0,uO0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   exact ⟨x0,y0,z0,uE0,uO0,h1,h2,h3.trans (by rw [hS1k,hS2k]),h4.trans (by rw [hyk]),
     h5.trans (by rw [hS1k,hS2k]),fun i => by simpa only [hyk' i] using h6 i,h7,
     fun i => ⟨(h8 i).1.trans (by rw [hS1k]),(h8 i).2.1.trans (by rw [hS2k]),(h8 i).2.2⟩,h9,h10,h11⟩)

private lemma _bl {d p q s w v : ℕ} {Bp Cp:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv4:4≤ v) (hwv9:9≤ w+v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hstrict:(∀ x ∈ Bp,x < w)∨(∀ y ∈ Cp,y < v))
   (hB_sum:1+w+Bp.sum=d) (hC_sum:v+Cp.sum=d)
   (hBC:Bp.card+Cp.card+3=p+q) :
   (∃ k,k≤ Bp.card∧k≤ p - 2∧p - 2 - k≤ Cp.card ∧
     max (max (2+_g (Bp.sort (· ≤ ·)) k) (1+_g (Cp.sort (· ≤ ·)) (p - 2 - k))) p ≤
     min (min (w+_f (Bp.sort (· ≤ ·)) k) ((v - 1)+_f (Cp.sort (· ≤ ·)) (p - 2 - k))) (d - q)) ∨
   (∃ k,k≤ Bp.card∧k≤ q - 2∧q - 2 - k≤ Cp.card ∧
     max (max (2+_g (Bp.sort (· ≤ ·)) k) (1+_g (Cp.sort (· ≤ ·)) (q - 2 - k))) q ≤
     min (min (w+_f (Bp.sort (· ≤ ·)) k) ((v - 1)+_f (Cp.sort (· ≤ ·)) (q - 2 - k))) (d - p)):=by
 set Lb:=Bp.sort (· ≤ ·);set Lc:=Cp.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hLb_sum:1+w+(0:Multiset ℕ).sum+Lb.sum=d:=by rw [← sum_coe,hLb_coe];simpa using hB_sum
 have hLc_sum:v+(0:Multiset ℕ).sum+Lc.sum=d:=by rw [← sum_coe,hLc_coe];simpa using hC_sum
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBC':Lb.length+Lc.length+(0:Multiset ℕ).card+(0:Multiset ℕ).card=p+q - 3:=by simp;omega
 have hend_p:=_b3 (B_res:=0) (C_res:=0) hp3 (by omega) hs2 hd_eq (by omega) (by omega)
   hLb_bd hLc_bd hLb_sum hLc_sum hBC' (by simp) (fun _ => by simp;omega) (fun _ => by simp;omega)
 have hend_q:=_b3 (B_res:=0) (C_res:=0) (by omega:3≤ q) hp3 hs2 (by omega) (by omega) (by omega)
   hLb_bd hLc_bd hLb_sum hLc_sum (by omega) (by simp) (fun _ => by simp;omega) (fun _ => by simp;omega)
 rcases _aW (B_res:=0) (C_res:=0) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
   (by omega) (by omega) (by omega) (by simp) hLb_bd hLc_bd hLb_sum hLc_sum hBC' (by simp)
   hend_p.1 hend_p.2 with ⟨k,hk1,hk2,hk3,hov⟩ | ⟨k2,hk2_lt,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · exact Or.inl ⟨k,by omega,hk2,by omega,hov⟩
 · rcases _aW (B_res:=0) (C_res:=0) hsort_b hsort_c (by omega) hp3 hs2 (by omega)
     (by omega) (by omega) (by omega) (by simp) hLb_bd hLc_bd hLb_sum hLc_sum (by omega) (by simp)
     hend_q.1 hend_q.2 with ⟨k,hk1,hk2,hk3,hov⟩ | ⟨k1,hk1_lt,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · exact Or.inr ⟨k,by omega,hk2,by omega,hov⟩
   · exfalso;set B_len:=Lb.length;set C_len:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
     have hsum_idx:(k1+k2)+(kc1+kc2)=B_len+C_len - 1:=by omega
     by_cases hge_B:B_len≤ k1+k2
     · have hmax_b:Lb.sum≤ _f Lb k1+_f Lb k2:=by
         have h1:=_bJ Lb (show Lb.length - k2≤ k1 by omega)
         have h2:=_S hsort_b (k:=k2) (by omega)
         have h3:=_l Lb (k:=k2) (by omega);omega
       have hmin_c:_g Lc kc1+_g Lc kc2≤ Lc.sum:=by
         have h1:=_bK Lc (show kc1≤ Lc.length - kc2 by omega)
         have h2:=_S hsort_c (k:=kc2) (by omega)
         have h3:=_l Lc (k:=Lc.length - kc2) (by omega)
         rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
       omega
     by_cases hle_B3:k1+k2+3≤ B_len
     · have hmax_c:Lc.sum≤ _f Lc (kc1 - 1)+_f Lc (kc2 - 1):=by
         have h1:=_bJ Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
         have h2:=_S hsort_c (k:=kc2 - 1) (by omega)
         have h3:=_l Lc (k:=kc2 - 1) (by omega);omega
       have hmin_b:_g Lb (k1+1)+_g Lb (k2+1)≤ Lb.sum:=by
         have h1:=_bK Lb (show k1+1≤ Lb.length - (k2+1) by omega)
         have h2:=_S hsort_b (k:=k2+1) (by omega)
         have h3:=_l Lb (k:=Lb.length - (k2+1)) (by omega)
         rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
       omega
     by_cases heq_B2:k1+k2+2=B_len
     · have hmin_b:_g Lb (k1+1)+_g Lb (k2+1)≤ Lb.sum:=by
         have h1:=_S hsort_b (k:=k2+1) (by omega)
         have h2:=_l Lb (k:=k1+1) (by omega)
         rw [show Lb.length - (k1+1)=k2+1 by omega] at h2;omega
       have hmax_c:Lc.sum≤ _f Lc (kc1 - 1)+_f Lc (kc2 - 1)+Lc[0]'(by omega):=by
         have h1:=_l Lc (k:=kc1) (by omega)
         rw [show Lc.length - kc1=kc2 - 1 by omega] at h1
         have h2:=_K hsort_c (k:=kc1 - 1) (by omega)
         rw [show kc1 - 1+1=kc1 by omega] at h2;omega
       have hc0:Lc[0]'(by omega)≤ v:=(hLc_bd _ (getElem_mem (by omega))).2
       omega
     ·
       have hmin_c:_g Lc kc1+_g Lc kc2≤ Lc.sum:=by
         have h1:=_S hsort_c (k:=kc2) (by omega)
         have h2:=_l Lc (k:=kc1) (by omega)
         rw [show Lc.length - kc1=kc2 by omega] at h2;omega
       have hmax_b:Lb.sum≤ _f Lb k1+_f Lb k2+Lb[0]'(by omega):=by
         have h1:=_l Lb (k:=k1+1) (by omega)
         rw [show Lb.length - (k1+1)=k2 by omega] at h1
         have h2:=_K hsort_b (k:=k1) (by omega);omega
       have hb0:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
       rcases hstrict with hsb | _
       · have hb0_lt:Lb[0]'(by omega) < w:=hsb _ ((mem_sort (· ≤ ·)).mp (getElem_mem (by omega)))
         omega
       · omega

private lemma _bB {k : ℕ} (r:Fin k→ ℕ) {t1 : ℕ} (ht1:t1≤ ∑ i:Fin k,r i) :
   ∃ r1 r2:Fin k→ ℕ,(∀ i,r1 i+r2 i=r i) ∧
     (∑ i:Fin k,r1 i)=t1∧(∑ i:Fin k,r2 i)=(∑ i:Fin k,r i) - t1:=by
 let pref : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r i else 0;let r1:Fin k→ ℕ := fun i => min (r i) (t1 - pref i.val);let r2:Fin k→ ℕ := fun i => r i - r1 i
 have hr12 : ∀ i,r1 i+r2 i=r i:=fun i => by dsimp [r1,r2];omega
 have hpref_succ : ∀ n (hn:n < k),pref (n+1)=pref n+r ⟨n,hn⟩:=fun n hn => by
   dsimp [pref];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r i else 0) (mem_univ ⟨n,hn⟩)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r i else 0) (mem_univ ⟨n,hn⟩)).symm
   have h3 : ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n+1 then r x else 0) =
       ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n then r x else 0):=by
     apply sum_congr rfl;intro x hx;have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
     by_cases hlt:x.val < n
     · simp [hlt,Nat.lt_succ_of_lt hlt]
     · simp [hlt,show ¬ (x.val < n+1) by omega]
   rw [h1,h2,h3];simp;omega
 have hsum_r1_pref : ∀ n (hn:n≤ k),(∑ i:Fin k,if i.val < n then r1 i else 0)=min t1 (pref n):=by
   intro n;induction n with
   | zero => intro _;simp [pref]
   | succ n ih =>
     intro hn;have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r1 i else 0) (mem_univ ⟨n,hn⟩)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r1 i else 0) (mem_univ ⟨n,hn⟩)).symm
     have h3 : ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n+1 then r1 x else 0) =
         ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n then r1 x else 0):=by
       apply sum_congr rfl;intro x hx;have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
       by_cases hlt:x.val < n
       · simp [hlt,Nat.lt_succ_of_lt hlt]
       · simp [hlt,show ¬ (x.val < n+1) by omega]
     have hih:=ih (by omega)
     rw [h1,h3,show ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n then r1 x else 0)=min t1 (pref n) by
       rw [h2] at hih;simp at hih;exact hih]
     rw [hpref_succ n hn];simp only [Nat.lt_succ_self,↓reduceIte,r1];omega
 have hpref_k:pref k = ∑ i:Fin k,r i:=sum_congr rfl (fun i _ => by simp [i.isLt])
 have hsum_r1:(∑ i:Fin k,r1 i)=t1:=by
   have h1:=hsum_r1_pref k le_rfl
   have h2:(∑ i:Fin k,if i.val < k then r1 i else 0) = ∑ i:Fin k,r1 i :=
     sum_congr rfl (fun i _ => by simp [i.isLt])
   rw [h2,hpref_k] at h1;omega
 have hsum_r2:(∑ i:Fin k,r2 i)=(∑ i:Fin k,r i) - t1:=by
   have h1:(∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i) = ∑ i:Fin k,r i:=by
     rw [← Finset.sum_add_distrib];exact sum_congr rfl (fun i _ => hr12 i)
   omega
 exact ⟨r1,r2,hr12,hsum_r1,hsum_r2⟩

private lemma _aF {d f1 f2 s w v : ℕ} {Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp.sum=d) (hC_sum:v+Cp.sum=d)
   (hBC:Bp.card+Cp.card+3=f1+f2)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (h1_card:B1.card+C1.card=f1 - 2) (hB2_ne:B2≠ 0)
   (hd1_lo:f1≤ w+B1.sum) (hd1_hi:(w+B1.sum)+f2+1≤ d)
   (hv1_lo:1+C1.sum≤ w+B1.sum) (hv1_hi:w+B1.sum≤ (v - 2)+C1.sum)
   (hgcd:(B2+((v - (w+B1.sum - C1.sum) - 1)::ₘC2)).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp ∧
     fullCycleType z=v::ₘCp ∧
     x * y * z=1∧Transitive x y z:=by
 set d1:=w+B1.sum;set v1:=d1 - C1.sum;set v2:=v - v1
 have hB2s:B1.sum+B2.sum=Bp.sum:=by have:=congrArg Multiset.sum hBp_sp;rw [sum_add] at this;omega
 have hC2s:C1.sum+C2.sum=Cp.sum:=by have:=congrArg Multiset.sum hCp_sp;rw [sum_add] at this;omega
 have hB2c:B1.card+B2.card=Bp.card:=by have:=congrArg Multiset.card hBp_sp;rw [card_add] at this;omega
 have hC2c:C1.card+C2.card=Cp.card:=by have:=congrArg Multiset.card hCp_sp;rw [card_add] at this;omega
 have hT2_mt:_i (d - d1 - 1) B2 ((v2 - 1)::ₘC2):=by
   apply _B f2
   · simp only [card_cons];omega
   · exact hB2_ne
   · exact cons_ne_zero
   · intro x hx;have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hx))).1;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy'
     · omega
     · have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hy'))).1;omega
   · omega
   · simp only [sum_cons];omega
   · simp only [card_cons];rw [show B2.card+(C2.card+1) - 1=f2 - 1 by omega];exact hgcd
 have hT2:_h (d - d1) (1::ₘ(0+B2)) (v2::ₘ(0+C2)) 1 v2:=by
   rw [zero_add,zero_add]
   exact _ab (by omega) (by omega) (by omega) hT2_mt
 simpa only [zero_add] using _U (B_res:=0) (C_res:=0)
   (k:=B1.card) (d1:=d1) (w1:=w - 1) (v1:=v1) (w2:=1) (v2:=v2)
   hf1 hf2 hd_eq hBp_bd hCp_bd (by simp;omega) hBp_sp hCp_sp rfl (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo (by omega) hT2

private lemma _bq {d f1 f2 s w v : ℕ} {Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp.sum=d) (hC_sum:v+Cp.sum=d)
   (hBC:Bp.card+Cp.card+3=f1+f2)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (h1_card:B1.card+C1.card=f1 - 2) (hC2_ne:C2≠ 0)
   (hd1_lo:f1≤ (v - 1)+C1.sum) (hd1_hi:((v - 1)+C1.sum)+f2+1≤ d)
   (hw1_lo:2+B1.sum≤ (v - 1)+C1.sum) (hw1_hi:(v - 1)+C1.sum≤ (w - 1)+B1.sum)
   (hgcd:(((w - ((v - 1)+C1.sum - 1 - B1.sum) - 1)::ₘB2)+C2).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp ∧
     fullCycleType z=v::ₘCp ∧
     x * y * z=1∧Transitive x y z:=by
 set d1:=(v - 1)+C1.sum;set w1:=d1 - 1 - B1.sum;set w2:=w - w1
 have hB2s:B1.sum+B2.sum=Bp.sum:=by have:=congrArg Multiset.sum hBp_sp;rw [sum_add] at this;omega
 have hC2s:C1.sum+C2.sum=Cp.sum:=by have:=congrArg Multiset.sum hCp_sp;rw [sum_add] at this;omega
 have hB2c:B1.card+B2.card=Bp.card:=by have:=congrArg Multiset.card hBp_sp;rw [card_add] at this;omega
 have hC2c:C1.card+C2.card=Cp.card:=by have:=congrArg Multiset.card hCp_sp;rw [card_add] at this;omega
 have hT2_mt:_i (d - d1 - 1) ((w2 - 1)::ₘB2) C2:=by
   apply _B f2
   · simp only [card_cons];omega
   · exact cons_ne_zero
   · exact hC2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hx'))).1;omega
   · intro y hy;have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hy))).1;omega
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons];rw [show B2.card+1+C2.card - 1=f2 - 1 by omega];exact hgcd
 have hT2:_h (d - d1) (w2::ₘ(0+B2)) (1::ₘ(0+C2)) w2 1:=by
   rw [zero_add,zero_add]
   exact _aT (by omega) (by omega) (by omega) hT2_mt
 simpa only [zero_add] using _U (B_res:=0) (C_res:=0)
   (k:=B1.card) (d1:=d1) (w1:=w1) (v1:=v - 1) (w2:=w2) (v2:=1)
   hf1 hf2 hd_eq hBp_bd hCp_bd (by simp;omega) hBp_sp hCp_sp rfl (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo (by omega) hT2

private lemma _bj {d f1 f2 s w v t : ℕ} {Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (ht2:2≤ t) (htw:t+2≤ w) (htv:t+2≤ v)
   (hwv:2 * t+5≤ w+v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp.sum=d) (hC_sum:v+Cp.sum=d)
   (hBC:Bp.card+Cp.card+3=f1+f2)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (h1_card:B1.card+C1.card=f1 - 2) (hB2_ne:B2≠ 0) (hC2_ne:C2≠ 0)
   (htie:w+B1.sum=(v - 1)+C1.sum)
   (ht_mem:t ∈ B2∨t ∈ C2)
   (hd1_lo:f1≤ w+B1.sum - t) (hd1_hi:(w+B1.sum - t)+f2≤ d)
   (hgcd:(B2+C2).gcd * (f2 - 2)≤ d - (w+B1.sum - t) - (t+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp ∧
     fullCycleType z=v::ₘCp ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hw3;set d1:=w+B1.sum - t;set w1:=w - (t+1);set v1:=v - (t+1)
 have hB2s:B1.sum+B2.sum=Bp.sum:=by have:=congrArg Multiset.sum hBp_sp;rw [sum_add] at this;omega
 have hC2s:C1.sum+C2.sum=Cp.sum:=by have:=congrArg Multiset.sum hCp_sp;rw [sum_add] at this;omega
 have hB2c:B1.card+B2.card=Bp.card:=by have:=congrArg Multiset.card hBp_sp;rw [card_add] at this;omega
 have hC2c:C1.card+C2.card=Cp.card:=by have:=congrArg Multiset.card hCp_sp;rw [card_add] at this;omega
 have hB2_sum2:B2.sum=d - d1 - (t+1):=by omega
 have hC2_sum2:C2.sum=d - d1 - (t+1):=by omega
 have hmt:_i (d - d1 - (t+1)) B2 C2:=by
   apply _B (f2 - 1)
   · omega
   · exact hB2_ne
   · exact hC2_ne
   · intro x hx;have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hx))).1;omega
   · intro y hy;have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hy))).1;omega
   · exact hB2_sum2
   · exact hC2_sum2
   · rw [show B2.card+C2.card - 1=f2 - 2 by omega];exact hgcd
 have hT2_0:_h ((d - d1 - (t+1))+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1):=by
   have hd_pos:1≤ d - d1 - (t+1):=by
     rcases exists_mem_of_ne_zero hB2_ne with ⟨x,hx⟩;have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hx))).1;have hle:=le_sum_of_mem hx;omega
   rcases ht_mem with htb | htc
   · exact _b6 (by omega) hd_pos htb hmt
   · exact _ak (by omega) hd_pos htc hmt
 have hT2:_h (d - d1) ((t+1)::ₘ(0+B2)) ((t+1)::ₘ(0+C2)) (t+1) (t+1):=by
   rw [zero_add,zero_add]
   exact _ah (by omega) hT2_0
 simpa only [zero_add] using _U (B_res:=0) (C_res:=0)
   (k:=B1.card) (d1:=d1) (w1:=w1) (v1:=v1) (w2:=t+1) (v2:=t+1)
   hf1 hf2 hd_eq hBp_bd hCp_bd (by simp;omega) hBp_sp hCp_sp rfl (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo hd1_hi hT2

private lemma _an {d p q s mw mc : ℕ} (L:List ℕ)
   (hk2:2≤ L.length) (hkp:L.length≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hL2 : ∀ x ∈ L,2≤ x) (hmw:1≤ mw) (hmc:1≤ mc)
   (rb rc:Fin L.length→ ℕ)
   (hsum_d:L.sum+1+(∑ i,rb i) * mw+(∑ i,rc i) * mc=d)
   (hcnt:2 * L.length+1+(∑ i,rb i)+(∑ i,rc i)=p+q) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ(ofList (ofFn fun i:Fin L.length => L[i.val]+rc i * mc) +
       Multiset.replicate (∑ i,rb i) mw) ∧
     fullCycleType z=ofList (ofFn fun i:Fin L.length =>
       (if i.val=0 then L[i.val]+1 else L[i.val])+rb i * mw)+Multiset.replicate (∑ i,rc i) mc ∧
     x * y * z=1∧Transitive x y z:=by
 let k:=L.length;set Tb := ∑ i:Fin k,rb i;set Tc := ∑ i:Fin k,rc i;have hTb_def:Tb = ∑ i:Fin L.length,rb i:=rfl;have hTc_def:Tc = ∑ i:Fin L.length,rc i:=rfl

 set t1_b:=min (p - k) Tb;set t1_c:=min (p - k - t1_b) Tc;have ht1b_def:t1_b=min (p - L.length) Tb:=rfl;have ht1c_def:t1_c=min (p - L.length - t1_b) Tc:=rfl
 have hleaf1_le:p - k - t1_b - t1_c≤ 1:=by omega
 rcases _bB rb (t1:=t1_b) (Nat.min_le_right _ _) with ⟨rb1,rb2,hrb12,hsrb1,hsrb2⟩;rcases _bB rc (t1:=t1_c) (Nat.min_le_right _ _) with ⟨rc1,rc2,hrc12,hsrc1,hsrc2⟩;rcases _bw L hk2 hL2 with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 have hL_fn:ofList (ofFn fun i:Fin k => L[i.val])=(L:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k];intro i hi _;simp

 rcases _aQ (B_extra:=0) (C_extra:=0) hk2 hmc x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
   (by rw [hfy0,← hL_fn,add_zero]) (by rw [hfz0,← hL_fn,add_zero]) hy0 hz0 hx0 hyd0 hzd0 hxsc0 rc1 rc2 with
   ⟨x1,y1,z1,uE1,uO1,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hz1,hx1,hyd1,hzd1,hxsc1⟩

 let i0:Fin k:=⟨0,by omega⟩
 have hfz1_split : ∃ Rz:Multiset ℕ,
     ofList (ofFn fun i:Fin k => L[i.val])=L[0]'(by omega)::ₘRz ∧
     ofList (ofFn fun i:Fin k => if i.val=0 then L[i.val]+1 else L[i.val])=(L[0]'(by omega)+1)::ₘRz:=by
   have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=fun h => by
     rw [List.ofFn_eq_map];rfl
   rw [hcoe,hcoe]
   have huniv:(Finset.univ:Finset (Fin k)).val=i0::ₘ(Finset.univ.erase i0).val :=
     (cons_erase (s:=(Finset.univ:Finset (Fin k)).val) (mem_univ i0)).symm
   refine ⟨(Finset.univ.erase i0).val.map (fun i:Fin k => L[i.val]),?_,?_⟩
   · rw [huniv,map_cons]
   · rw [huniv,map_cons];simp only [i0,↓reduceIte];congr 1
     exact map_congr rfl (fun j hj => by have:j.val≠ 0:=fun h => (mem_erase.mp (show j ∈ Finset.univ.erase i0 from hj)).1 (Fin.ext h);simp [this])
 rcases hfz1_split with ⟨Rz,hRz0,hRz1⟩;set L1_one:Multiset ℕ := if p - k - t1_b - t1_c=1 then {1} else 0;set L2_one:Multiset ℕ := if p - k - t1_b - t1_c=1 then 0 else {1}
 have hL12_sum:L1_one.sum+L2_one.sum=1:=by dsimp [L1_one,L2_one];split_ifs <;> simp
 have hL12_add:L1_one+L2_one={1}:=by dsimp [L1_one,L2_one];split_ifs <;> simp
 have hfz1':fullCycleType z1=L[0]'(by omega)::ₘ(Rz+Multiset.replicate (∑ i,rc1 i + ∑ i,rc2 i) mc):=by
   rw [hfz1,add_zero,hRz0,cons_add]
 rcases _aA (L1:=L1_one) (L2:=L2_one) x1 y1 z1 (uO1 i0) (uE1 i0) hxyz1 htr1 hfx1 hfy1 hfz1'
   (hz1 i0).2.1 (hz1 i0).1 (hz1 i0).2.2.symm (hx1 i0).1 (hx1 i0).2.1 (hx1 i0).2.2
   (fun w hw => by (by_cases h:p - k - t1_b - t1_c=1 <;> simp [L1_one,h] at hw);omega)
   (fun w hw => by (by_cases h:p - k - t1_b - t1_c=1 <;> simp [L2_one,h] at hw);omega) with
   ⟨x2,y2,z2,emb2,hxyz2,htr2,hfx2,hfy2,hfz2,hzsc2,hzdisj2,hzo_out2,hzo_in2,hyo2,hysc2,hx_in2_1,hx_in2_2,hxsc2,hnot_x2⟩

 let Y_deg2:Fin k→ ℕ := fun i => L[i.val]+(rc1 i+rc2 i) * mc;let Z_deg2:Fin k→ ℕ := fun i => if i.val=0 then L[i.val]+1 else L[i.val]
 have hfz2':fullCycleType z2=ofList (ofFn Z_deg2)+Multiset.replicate (∑ i,rc1 i + ∑ i,rc2 i) mc:=by
   rw [hfz2,hRz1,cons_add];congr 1;omega
 have hfy2':fullCycleType y2=ofList (ofFn Y_deg2)+{1}:=by
   rw [hfy2,add_zero,add_assoc,hL12_add]
 have hz2_t : ∀ i:Fin k,oL z2 (emb2 (uE1 i))=Z_deg2 i∧oL z2 (emb2 (uO1 i))=Z_deg2 i ∧
     z2.SameCycle (emb2 (uE1 i)) (emb2 (uO1 i)):=fun i => by
   have hsc:=hzsc2 _ _ (hz1 i).2.2
   have ho:oL z2 (emb2 (uE1 i))=Z_deg2 i:=by
     by_cases hi:i=i0
     · subst hi;rw [hzo_in2 _ (hz1 i0).2.2.symm];dsimp [Z_deg2,i0];omega
     · have hnot0 : ¬ z1.SameCycle (uO1 i0) (uE1 i):=fun h => hzd1 i0 i (Ne.symm hi) ((hz1 i0).2.2.trans h);rw [hzo_out2 _ hnot0,(hz1 i).1];have:i.val≠ 0:=fun h => hi (Fin.ext h);simp [Z_deg2,this]
   exact ⟨ho,by rw [← _d hsc,ho],hsc⟩
 have hx2_t : ∀ i:Fin k,oL x2 (y2 (emb2 (uO1 i)))=k + ∑ j,rc1 j+L1_one.card ∧
     oL x2 (y2 (emb2 (uE1 i)))=k + ∑ j,rc2 j+L2_one.card ∧
     ¬ x2.SameCycle (y2 (emb2 (uO1 i))) (y2 (emb2 (uE1 i))):=fun i => by
   have h1:=hx_in2_1 (uO1 i) (hxsc1 i0 i).1;have h2:=hx_in2_2 (uE1 i) (hxsc1 i0 i).2;exact ⟨h1.1,h2.1,fun h => hnot_x2 (h1.2.trans (h.trans h2.2.symm))⟩
 have hzd2 : ∀ i j:Fin k,i≠ j→ ¬ z2.SameCycle (emb2 (uE1 i)) (emb2 (uE1 j)):=fun i j hij => by
   by_cases hi:i=i0
   · subst hi;have hnot_j : ¬ z1.SameCycle (uO1 i0) (uE1 j):=fun h => hzd1 i0 j hij ((hz1 i0).2.2.trans h);exact fun h => hzdisj2 (uE1 j) (uE1 i0) hnot_j (fun h' => hzd1 i0 j hij h'.symm) h.symm
   · have hnot_i : ¬ z1.SameCycle (uO1 i0) (uE1 i):=fun h => hzd1 i0 i (Ne.symm hi) ((hz1 i0).2.2.trans h);exact hzdisj2 (uE1 i) (uE1 j) hnot_i (hzd1 i j hij)
 rcases _aR hk2 hmw x2 y2 z2 (fun i => emb2 (uE1 i)) (fun i => emb2 (uO1 i))
   hxyz2 htr2 hfx2 hfy2' hfz2'
   (fun i => ⟨by rw [hyo2,(hy1 i).1],by rw [hyo2,(hy1 i).2.1],(hysc2 _ _).mpr (hy1 i).2.2⟩)
   hz2_t hx2_t (fun i j hij => mt (hysc2 _ _).mp (hyd1 i j hij)) hzd2
   (fun i j => ⟨hxsc2 _ _ (hxsc1 i j).1,hxsc2 _ _ (hxsc1 i j).2⟩) rb1 rb2 with
   ⟨x,y,z,_,_,hxyz,htr,hfx,hfy,hfz,_,_,_,_,_,_⟩
 have ht1b_le:t1_b≤ Tb:=Nat.min_le_right _ _;have ht1c_le:t1_c≤ Tc:=Nat.min_le_right _ _
 have hsrb_sum : ∑ i,rb1 i + ∑ i,rb2 i=Tb:=by rw [hsrb1,hsrb2,← hTb_def];exact Nat.add_sub_of_le ht1b_le
 have hsrc_sum : ∑ i,rc1 i + ∑ i,rc2 i=Tc:=by rw [hsrc1,hsrc2,← hTc_def];exact Nat.add_sub_of_le ht1c_le
 have hdim:L.sum+(∑ i,rc1 i + ∑ i,rc2 i) * mc+L1_one.sum+L2_one.sum+(∑ i,rb1 i + ∑ i,rb2 i) * mw=d:=by
   rw [hsrc_sum,hsrb_sum];clear * - hsum_d hL12_sum hTb_def hTc_def;omega
 apply _aY hdim;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,hsrc1,hsrc2,hsrb1,hsrb2,← hTc_def,← hTb_def]
   have hL1c:L1_one.card=p - k - t1_b - t1_c:=by
     dsimp [L1_one];split_ifs with hcond <;> (simp only [card_singleton,card_zero];clear * - hleaf1_le hcond;omega)
   have hL2c:L2_one.card=1 - (p - k - t1_b - t1_c):=by
     dsimp [L2_one];split_ifs with hcond <;> (simp only [card_singleton,card_zero];clear * - hleaf1_le hcond;omega)
   have hL1sub:L1_one.sum - L1_one.card=0:=by dsimp [L1_one];split_ifs <;> simp
   have hL2sub:L2_one.sum - L2_one.card=0:=by dsimp [L2_one];split_ifs <;> simp
   have h1:k+t1_c+L1_one.card+t1_b=p:=by
     clear * - hkp ht1b_def ht1c_def hL1c hleaf1_le;omega
   have h2:k+(Tc - t1_c)+L2_one.card+(Tb - t1_b)=q:=by
     clear * - hkp hpq hcnt hTb_def hTc_def ht1b_def ht1c_def hL2c hleaf1_le;omega
   have h3:L.sum - 2 * k+(t1_c+(Tc - t1_c)) * (mc - 1)+(L1_one.sum - L1_one.card) +
       (L2_one.sum - L2_one.card)+(t1_b+(Tb - t1_b)) * (mw - 1)=s:=by
     rw [hL1sub,hL2sub,Nat.add_sub_of_le ht1c_le,Nat.add_sub_of_le ht1b_le,
       Nat.mul_sub_left_distrib,mul_one,Nat.mul_sub_left_distrib,mul_one]
     have h2k:2 * k≤ L.sum:=_at hL2;have hTc:Tc≤ Tc * mc:=Nat.le_mul_of_pos_right Tc hmc;have hTb:Tb≤ Tb * mw:=Nat.le_mul_of_pos_right Tb hmw;clear * - hd_eq hsum_d hcnt hTb_def hTc_def h2k hTc hTb;omega
   rw [h1,h2,h3]
 · rw [hfy,hsrb_sum]
   have hfn:Y_deg2=fun i:Fin k => L[i.val]+rc i * mc:=by funext i;dsimp [Y_deg2];rw [hrc12 i]
   rw [hfn];simp only [← singleton_add];abel
 · rw [hfz,hsrc_sum]
   have hfn:(fun i:Fin k => Z_deg2 i+(rb1 i+rb2 i) * mw) =
       fun i:Fin k => (if i.val=0 then L[i.val]+1 else L[i.val])+rb i * mw:=by
     funext i;dsimp [Z_deg2];rw [hrb12 i]
   rw [hfn]

private lemma _aw {d p q s u m mw mc : ℕ} {B_rem C_rem:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hm2:2≤ m) (hmw:1≤ mw) (hmc:1≤ mc) (hmu:m < u)
   (rb rc:Fin p→ ℕ) (hrb0:rb ⟨0,by omega⟩=0)
   (hBrem_2 : ∀ x ∈ B_rem,2≤ x) (hCrem_2 : ∀ y ∈ C_rem,2≤ y)
   (hB_sum:1+(p * m+(∑ i,rc i) * mc)+(∑ i,rb i) * mw+B_rem.sum=d)
   (hC_sum:u+((p - 1) * m+(∑ i,rb i) * mw)+(∑ i,rc i) * mc+C_rem.sum=d)
   (hBC:(p+1+(∑ i,rb i)+B_rem.card)+(p+(∑ i,rc i)+C_rem.card)=p+q) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ(ofList (ofFn fun i:Fin p => m+rc i * mc) +
       Multiset.replicate (∑ i,rb i) mw+B_rem) ∧
     fullCycleType z=u::ₘ(ofList (ofFn fun i:Fin (p - 1) =>
       m+rb ⟨i.val+1,by omega⟩ * mw)+Multiset.replicate (∑ i,rc i) mc+C_rem) ∧
     x * y * z=1∧Transitive x y z:=by
 set L:=List.replicate p m;have hL_len:L.length=p:=length_replicate
 have hL_sum:L.sum=p * m:=by simp [L]
 rcases _bw L (by omega) (fun x hx => by rw [(List.mem_replicate.mp hx).2];exact hm2) with
   ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 let eP:Fin p ≃ Fin L.length:=finCongr hL_len.symm
 have hL_fn:ofList (ofFn fun _:Fin p => m)=(L:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [L];intro i hi _;simp [L]
 rcases _aQ (k:=p) (B_extra:=0) (C_extra:=0) (by omega) hmc x0 y0 z0
   (fun i => uE0 (eP i)) (fun i => uO0 (eP i)) hxyz0 htr0 (by simpa [hL_len] using hfx0)
   (by rw [hfy0,← hL_fn,add_zero]) (by rw [hfz0,← hL_fn,add_zero])
   (fun i => by simpa [L,eP,hL_len] using hy0 (eP i))
   (fun i => by simpa [L,eP] using hz0 (eP i))
   (fun i => by simpa [eP,hL_len] using hx0 (eP i))
   (fun i j hij => hyd0 (eP i) (eP j) (fun h => hij (eP.injective h)))
   (fun i j hij => hzd0 (eP i) (eP j) (fun h => hij (eP.injective h)))
   (fun i j => hxsc0 (eP i) (eP j)) (fun _ => 0) rc with
   ⟨x1,y1,z1,uE1,uO1,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hz1,hx1,hyd1,hzd1,hxsc1⟩
 rcases _aR (k:=p) (by omega) hmw x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1 hfy1
   (by rw [hfz1,add_assoc,zero_add])
   hy1 hz1 hx1 hyd1 hzd1 hxsc1 (fun _ => 0) rb with
   ⟨x2,y2,z2,uE2,uO2,hxyz2,htr2,hfx2,hfy2,hfz2,_,hz2,hx2,_,_,_⟩
 let i0:Fin p:=⟨0,by omega⟩
 have hfz2_split:fullCycleType z2=m::ₘ(ofList (ofFn fun i:Fin (p - 1) =>
     m+rb ⟨i.val+1,by omega⟩ * mw)+Multiset.replicate (∑ i,rc i) mc):=by
   rw [hfz2,sum_const_zero,zero_add]
   have hfn:ofFn (fun i:Fin p => m+(0+rb i) * mw) =
       m :: ofFn (fun i:Fin (p - 1) => m+rb ⟨i.val+1,by omega⟩ * mw):=by
     apply ext_getElem;simp;omega;intro i hi _
     cases i with
     | zero => simp [hrb0]
     | succ j => simp
   rw [hfn,← cons_coe,cons_add]
 have hBrem_sum:1+B_rem.sum=(u - m)+C_rem.sum:=by
   have:p * m=(p - 1) * m+m:=by
     cases p with | zero => omega | succ p' => simp [Nat.add_mul]
   omega
 have hT_rem:_i (1+B_rem.sum) (1::ₘB_rem) ((u - m)::ₘC_rem):=by
   apply _B ((1+B_rem.card)+(1+C_rem.card))
   · simp only [card_cons];omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · omega
     · have:=hBrem_2 x hx1;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy1
     · omega
     · have:=hCrem_2 y hy1;omega
   · simp only [sum_cons]
   · simp only [sum_cons];omega
   · have hg1:((1::ₘB_rem)+((u - m)::ₘC_rem)).gcd=1 :=
       _T (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     rw [hg1,one_mul];have hB2:=_a (s:=B_rem) (m:=2) hBrem_2;have hC2:=_a (s:=C_rem) (m:=2) hCrem_2;simp only [card_cons];omega
 rcases _a0 x2 y2 z2 (uE2 i0) hxyz2 htr2
   (by simpa [sum_const_zero,add_zero,zero_add] using hfx2)
   (by simpa [sum_const_zero,add_zero,zero_add] using hfy2) hfz2_split
   (by simpa [i0,hrb0] using (hz2 i0).1) (by simpa [sum_const_zero,add_zero,zero_add] using (hx2 i0).2.1) hT_rem with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,_,_,_,_,_,_,_⟩
 have hdim:L.sum+(∑ _:Fin p,(0 : ℕ) + ∑ i,rc i) * mc+(∑ _:Fin p,(0 : ℕ) + ∑ i,rb i) * mw+(1+B_rem.sum)=d:=by
   simp only [sum_const_zero,zero_add,hL_sum];omega
 apply _aY hdim;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx];simp only [card_cons,hL_sum]
   have h1:p + ∑ i,rc i + ∑ i,rb i+(B_rem.card+1+C_rem.card)=q:=by omega
   have h2:p * m - 2 * p+(∑ i,rc i) * (mc - 1)+(∑ i,rb i) * (mw - 1) +
       (1+B_rem.sum - (B_rem.card+1+C_rem.card))=s:=by
     rw [Nat.mul_sub_left_distrib,mul_one,Nat.mul_sub_left_distrib,mul_one]
     have h2p:2 * p≤ p * m:=by nlinarith only [hm2]
     have hrc : ∑ i,rc i≤ (∑ i,rc i) * mc:=Nat.le_mul_of_pos_right _ hmc;have hrb : ∑ i,rb i≤ (∑ i,rb i) * mw:=Nat.le_mul_of_pos_right _ hmw;have hB2:=_a (s:=B_rem) (m:=2) hBrem_2;have hC2:=_a (s:=C_rem) (m:=2) hCrem_2;omega
   rw [h1,h2]
 · rw [hfy];simp only [← singleton_add];abel
 · rw [hfz,show m+(u - m)=u by omega]

private lemma _aa {g a b : ℕ} (ha4:4≤ a) (hb4:4≤ b)
   (hnab : ¬ (a ∣ b)) (hnba : ¬ (b ∣ a)) (hga:g ∣ a) (hgb:g ∣ b) :
   g * 2≤ a∧g * 2≤ b∧(g * 3≤ a∨g * 3≤ b):=by
 by_cases hg0:g=0
 · subst hg0;omega
 rcases hga with ⟨ka,hka⟩;rcases hgb with ⟨kb,hkb⟩
 have hka0:ka≠ 0:=fun h => by rw [h,mul_zero] at hka;omega
 have hkb0:kb≠ 0:=fun h => by rw [h,mul_zero] at hkb;omega
 have hka1:ka≠ 1:=fun h => by rw [h,mul_one] at hka;subst hka;exact hnab ⟨kb,hkb⟩
 have hkb1:kb≠ 1:=fun h => by rw [h,mul_one] at hkb;subst hkb;exact hnba ⟨ka,hka⟩
 have hka2:2≤ ka:=by omega
 have hkb2:2≤ kb:=by omega
 have hne:ka≠ kb:=fun h => by subst h;rw [← hkb] at hka;exact hnab ⟨1,by omega⟩
 refine ⟨by nlinarith only [hka,hka2],by nlinarith only [hkb,hkb2],?_⟩
 by_cases h3a:3≤ ka
 · left;nlinarith only [hka,h3a]
 · right;have h3b:3≤ kb:=by omega
   nlinarith only [hkb,h3b]

private lemma _bI {g a_lo b_lo res d2m1 : ℕ} {B2 C2:Multiset ℕ}
   (hB2_ge : ∀ x ∈ B2,a_lo≤ x) (hC2_ge : ∀ y ∈ C2,b_lo≤ y)
   (hga:g * 2≤ a_lo) (hgb:g * 2≤ b_lo) (hg3:g * 3≤ a_lo∨g * 3≤ b_lo)
   (hres_pos:1≤ res) (hgres:g ∣ res)
   (hsum1:(B2.sum=d2m1∧res+C2.sum=d2m1)∨(C2.sum=d2m1∧res+B2.sum=d2m1)) :
   g * (B2.card+C2.card+1)≤ d2m1:=by
 by_cases hg0:g=0
 · subst hg0;simp
 have hg_le_res:g≤ res:=Nat.le_of_dvd (by omega) hgres
 have hBs:B2.card * a_lo≤ B2.sum:=_a hB2_ge;have hCs:C2.card * b_lo≤ C2.sum:=_a hC2_ge
 have h2d:B2.sum+C2.sum+res=2 * d2m1:=by rcases hsum1 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
 have hmulB:2 * (g * B2.card)≤ B2.sum:=by nlinarith only [hBs,hga]
 have hmulC:2 * (g * C2.card)≤ C2.sum:=by nlinarith only [hCs,hgb]

 by_cases hres2:2 * g≤ res
 · nlinarith only [h2d,hmulB,hmulC,hres2]

 have hres_eq:res=g:=by
   rcases hgres with ⟨k,hk⟩
   have hk0:k≠ 0:=fun h => by rw [h,mul_zero] at hk;omega
   have hk2:k < 2:=by nlinarith only [hk,hres2,hg0]
   have:k=1:=by omega
   rw [this,mul_one] at hk;exact hk
 rcases hg3 with h3a | h3b
 · by_cases hBne:1≤ B2.card
   · have h3B:2 * (g * B2.card)+g≤ B2.sum:=by nlinarith only [hBs,h3a,hBne]
     nlinarith only [h2d,h3B,hmulC,hres_eq]
   · have hB0:B2.card=0:=by omega
     have hB_eq0:B2=0:=card_eq_zero.mp hB0;rw [hB_eq0,sum_zero] at hsum1;rcases hsum1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · omega
     · have hCne:1≤ C2.card:=by
         by_contra hc0;push Not at hc0
         have hC0:C2=0:=card_eq_zero.mp (by omega)
         rw [hC0,sum_zero] at h1;omega
       have:C2.sum=g:=by omega
       have hg1:1≤ g:=by omega
       nlinarith only [hCs,hgb,hCne,this,hg1]
 · by_cases hCne:1≤ C2.card
   · have h3C:2 * (g * C2.card)+g≤ C2.sum:=by nlinarith only [hCs,h3b,hCne]
     nlinarith only [h2d,hmulB,h3C,hres_eq]
   · have hC0:C2.card=0:=by omega
     have hC_eq0:C2=0:=card_eq_zero.mp hC0;rw [hC_eq0,sum_zero] at hsum1;rcases hsum1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · have hBne:1≤ B2.card:=by
         by_contra hb0;push Not at hb0
         have hB0:B2=0:=card_eq_zero.mp (by omega)
         rw [hB0,sum_zero] at h1;omega
       have:B2.sum=g:=by omega
       have hg1:1≤ g:=by omega
       nlinarith only [hBs,hga,hBne,this,hg1]
     · omega

private lemma _bt {d p q s w v u m : ℕ} {Bp0 Cp1:Multiset ℕ}
   (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hCp_ev : ∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v)
   (hc3:3≤ Cp1.card+1)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:u+v+Cp1.sum=d)
   (hBC:(Bp0.card+2)+(Cp1.card+2)=p+q)
   (hm2:2≤ m) (hBp0_const:Bp0=Multiset.replicate Bp0.card m)
   (hC_ndiv : ∀ y ∈ (v::ₘCp1),m ∣ y)
   (hpc2:Cp1.card+3≤ p)
   (hCev_le_am:(v::ₘCp1).sum≤ Bp0.card * m) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=u::ₘv::ₘCp1 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hv_ev;set a:=Bp0.card+1;set c:=Cp1.card+1;set Ceven:=v::ₘCp1
 have hCev_ev : ∀ y ∈ Ceven,Even y∧2≤ y∧y≤ v:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hy';exact ⟨hv_ev,by omega,le_rfl⟩;exact hCp_ev y hy'
 have hCev_sum:Ceven.sum=v+Cp1.sum:=sum_cons _ _
 have hCev_card:Ceven.card=c:=by simp [Ceven,c]
 have hBp0_s:Bp0.sum=(a - 1) * m:=by
   have h1:=congrArg Multiset.sum hBp0_const;simp only [sum_replicate,smul_eq_mul] at h1;simpa [a] using h1
 set Clist:=Ceven.toList;have hCl_coe:(Clist:Multiset ℕ)=Ceven:=Multiset.coe_toList Ceven
 have hCl_len:Clist.length=c:=by rw [Multiset.length_toList,hCev_card]
 have hCl_div : ∀ i:Fin c,m ∣ Clist[i.val]'(by omega):=fun i =>
   hC_ndiv _ (hCl_coe ▸ mem_coe.mpr (getElem_mem _))
 have hCl_pos : ∀ i:Fin c,1≤ Clist[i.val]'(by omega) / m:=fun i => by
   rcases hCl_div i with ⟨r,hr⟩
   have h2:2≤ Clist[i.val]'(by omega) :=
     (hCev_ev (Clist[i.val]'(by omega)) (hCl_coe ▸ mem_coe.mpr (getElem_mem (by omega)))).2.1
   rw [hr] at h2 ⊢;rw [Nat.mul_div_cancel_left _ (by omega)];nlinarith only [h2,hm2]
 have hCev_div_m:m ∣ Ceven.sum:=by
   have : ∀ M:Multiset ℕ,(∀ y ∈ M,m ∣ y)→ m ∣ M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact dvd_zero m
     | cons a t ih => intro h;rw [sum_cons];exact dvd_add (h a (mem_cons_self _ _)) (ih (fun y hy => h y (mem_cons_of_mem hy)))
   exact this Ceven hC_ndiv
 have hcm_eq:(Ceven.sum / m) * m=Ceven.sum:=Nat.div_mul_cancel hCev_div_m
 have hcm_ge:c * m≤ Ceven.sum:=by
   have:=_a (s:=Ceven) (m:=m) (fun y hy => Nat.le_of_dvd (by have:=(hCev_ev y hy).2.1;omega) (hC_ndiv y hy))
   rwa [hCev_card] at this
 have hc_le:c≤ Ceven.sum / m:=by nlinarith only [hcm_ge,hcm_eq,hm2]
 have hle1:Ceven.sum / m≤ a - 1:=by
   have h1:Ceven.sum≤ (a - 1) * m:=by simpa [a,Ceven] using hCev_le_am
   nlinarith only [h1,hcm_eq,hm2]
 set L:=w :: List.replicate c m
 have hL_len:L.length=c+1:=by simp [L]
 let rb:Fin L.length→ ℕ := fun i =>
   if h0:i.val=0 then (a - 1) - Ceven.sum / m
   else Clist[i.val - 1]'(by have hi:=i.isLt;omega) / m - 1
 have hsum_C_div:(∑ i:Fin c,(Clist[i.val]'(by omega) / m - 1))=Ceven.sum / m - c:=by
   have hmul:(∑ i:Fin c,(Clist[i.val]'(by omega) / m - 1)) * m+c * m=Ceven.sum:=by
     rw [Finset.sum_mul,show c * m = ∑ _:Fin c,m by simp,← Finset.sum_add_distrib]
     have hcongr:(∑ i:Fin c,((Clist[i.val]'(by omega) / m - 1) * m+m)) = ∑ i:Fin c,Clist[i.val]'(by omega):=by
       apply sum_congr rfl;intro i _
       rw [show (Clist[i.val]'(by omega) / m - 1) * m+m=(Clist[i.val]'(by omega) / m - 1+1) * m by ring,
         show Clist[i.val]'(by omega) / m - 1+1=Clist[i.val]'(by omega) / m by have:=hCl_pos i;omega]
       exact Nat.div_mul_cancel (hCl_div i)
     rw [hcongr,← List.sum_ofFn]
     have hfn:ofFn (fun i:Fin c => Clist[i.val]'(by omega))=Clist :=
       ext_getElem (by simp only [List.length_ofFn,hCl_len]) (fun i hi _ => by simp only [getElem_ofFn])
     rw [hfn,← sum_coe,hCl_coe]
   have hsub:(Ceven.sum / m - c) * m+c * m=Ceven.sum:=by
     rw [← Nat.add_mul,show Ceven.sum / m - c+c=Ceven.sum / m by omega,hcm_eq]
   exact Nat.eq_of_mul_eq_mul_right (by omega:0 < m) (by omega)
 have hrb_sum:(∑ i:Fin L.length,rb i)=(a - 1) - c:=by
   let i0:Fin L.length:=⟨0,by rw [hL_len];omega⟩
   rw [← add_sum_erase _ _ (mem_univ i0)];simp only [rb,i0,↓reduceDIte]
   have hrest : ∑ i ∈ Finset.univ.erase i0,rb i = ∑ j:Fin c,(Clist[j.val]'(by omega) / m - 1):=by
     refine Finset.sum_bij (fun i hi => ⟨i.val - 1,by have hlt:=i.isLt;have hne:i.val≠ 0:=fun h => (mem_erase.mp hi).1 (Fin.ext h);omega⟩)
       (fun _ _ => mem_univ _) ?_ ?_ ?_
     · intro x hx y hy hxy;have hx0:x.val≠ 0:=fun h => (mem_erase.mp hx).1 (Fin.ext h);have hy0:y.val≠ 0:=fun h => (mem_erase.mp hy).1 (Fin.ext h);have hval:x.val - 1=y.val - 1:=congrArg Fin.val hxy
       exact Fin.ext (by omega)
     · intro j _;refine ⟨⟨j.val+1,by rw [hL_len];omega⟩,mem_erase.mpr ⟨fun h => by have:=congrArg Fin.val h;simp [i0] at this,mem_univ _⟩,Fin.ext (by simp)⟩
     · intro i hi;have hne:i.val≠ 0:=fun h => (mem_erase.mp hi).1 (Fin.ext h);dsimp only [rb];exact dif_neg hne
   rw [hrest,hsum_C_div];omega
 rcases _an (d:=d) (p:=p) (q:=q) (s:=s) (mw:=m) (mc:=1) L
   (by rw [hL_len];omega) (by rw [hL_len];omega) hpq hd_eq
   (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx';omega;rw [(List.mem_replicate.mp hx').2];omega)
   (by omega) le_rfl rb (fun _ => 0)
   (by simp only [sum_const_zero,zero_mul,add_zero,hrb_sum,L,List.sum_cons,List.sum_replicate,smul_eq_mul]
       have:c * m+(a - 1 - c) * m=(a - 1) * m:=by rw [← Nat.add_mul,show c+(a - 1 - c)=a - 1 by omega]
       omega)
   (by simp only [sum_const_zero,add_zero,hrb_sum,hL_len];omega) with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
 · rw [hfy,hrb_sum,hBp0_const]
   have hfn:ofFn (fun i:Fin L.length => L[i.val]+0 * 1)=L :=
     ext_getElem (by simp only [List.length_ofFn]) (fun i hi _ => by simp only [getElem_ofFn,zero_mul,add_zero])
   rw [hfn];simp only [L,← cons_coe,cons_add];congr 2;change Multiset.replicate c m+Multiset.replicate (a - 1 - c) m=Multiset.replicate Bp0.card m;rw [← replicate_add];congr 1;omega
 · rw [hfz];simp only [sum_const_zero,replicate_zero,add_zero]
   have hfn:ofFn (fun i:Fin L.length => (if i.val=0 then L[i.val]+1 else L[i.val])+rb i * m)=u :: Clist:=by
     refine ext_getElem (by simp only [List.length_ofFn,List.length_cons,hL_len,hCl_len]) (fun i hi _ => ?_)
     simp only [getElem_ofFn]
     cases i with
     | zero =>
       simp only [↓reduceIte,List.getElem_cons_zero]
       have hrb0:rb ⟨0,by rw [hL_len];omega⟩=(a - 1) - Ceven.sum / m:=by dsimp only [rb];exact dif_pos rfl
       rw [hrb0]
       have hL0:L[0]'(by rw [hL_len];omega)=w:=rfl
       rw [hL0]
       have h1:(a - 1 - Ceven.sum / m) * m+(Ceven.sum / m) * m=(a - 1) * m:=by
         rw [← Nat.add_mul,show a - 1 - Ceven.sum / m+Ceven.sum / m=a - 1 by omega]
       rw [hcm_eq] at h1;omega
     | succ j =>
       have hiL:j+1 < L.length:=by simpa only [List.length_ofFn] using hi
       have hj:j < c:=by omega
       have hjCl:j < Clist.length:=by omega
       have hne:j+1≠ 0:=Nat.succ_ne_zero j;simp only [hne,↓reduceIte,List.getElem_cons_succ]
       have hrbj:rb ⟨j+1,hiL⟩=Clist[j]'hjCl / m - 1:=by dsimp only [rb];rw [dif_neg hne];simp
       have hLj:L[j+1]'hiL=m:=by simp [L]
       rw [hrbj,hLj]
       have h1:m+(Clist[j]'hjCl / m - 1) * m=(Clist[j]'hjCl / m) * m:=by
         have hp:1≤ Clist[j]'hjCl / m:=hCl_pos ⟨j,hj⟩
         rw [show m+(Clist[j]'hjCl / m - 1) * m=(1+(Clist[j]'hjCl / m - 1)) * m by ring,
           show 1+(Clist[j]'hjCl / m - 1)=Clist[j]'hjCl / m by omega]
       rw [h1,Nat.div_mul_cancel (hCl_div ⟨j,hj⟩)]
   rw [hfn,← cons_coe,hCl_coe]

private lemma _bH {d p q s w v u : ℕ} {Bp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hvu:v < u)
   (hBp_ev : ∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v)
   (ha3:3≤ Bp0.card+1) (hc3:3≤ Cp1.card+1)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:u+v+Cp1.sum=d)
   (hBC:(Bp0.card+2)+(Cp1.card+2)=p+q)
   (hnot_Q : ¬ ((2+_g (Bp0.sort (· ≤ ·)) (max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length)) ≤
       (v - 1)+_f (Cp1.sort (· ≤ ·)) (p - 2 - max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))) ∧
     (2+_g (Bp0.sort (· ≤ ·)) (max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))≤ d - q) ∧
     (p≤ (v - 1)+_f (Cp1.sort (· ≤ ·)) (p - 2 - max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))))) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=u::ₘv::ₘCp1 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hw_ev;have _:=hu_odd;set a:=Bp0.card+1;set c:=Cp1.card+1;set Ceven:=v::ₘCp1
 set Lb:=Bp0.sort (· ≤ ·);set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hLb_len:Lb.length=a - 1:=by simp [Lb,a]
 have hLc_len:Lc.length=c - 1:=by simp [Lc,c]
 have hLb_coe:(Lb:Multiset ℕ)=Bp0:=sort_eq Bp0 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp1:=sort_eq Cp1 (· ≤ ·)
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2.1
 have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2.1
 have hCev_ev : ∀ y ∈ Ceven,Even y∧2≤ y∧y≤ v:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hy';exact ⟨hv_ev,by omega,le_rfl⟩;exact hCp_ev y hy'

 have hpc2:c+2≤ p:=by
   by_contra hlt
   apply hnot_Q
   have hmax0:max 0 (p - 2 - Lc.length)=0:=by omega
   rw [hmax0,Nat.sub_zero];simp only [_g,List.take_zero,List.sum_nil,add_zero]
   have h2:=_t hLc2 (k:=p - 2) (by omega)
   omega
 set k_lo:=p - 2 - (c - 1)
 have hklo_pos:1≤ k_lo:=by omega
 have hklo_le:k_lo≤ a - 1:=by omega
 have hmax_lo:max 0 (p - 2 - Lc.length)=k_lo:=by omega
 have hCev_sum:Ceven.sum=v+Cp1.sum:=sum_cons _ _
 have hCev_card:Ceven.card=c:=by simp [Ceven,c]

 have hCev_le_min:Ceven.sum≤ _g Lb k_lo+2:=by
   have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
   have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
   have hcomp:=_l Lb (k:=k_lo) (by omega)
   have hrem:Lb.length - k_lo=q - 2:=by omega
   rw [hrem] at hcomp
   have h2b:=_t hLb2 (k:=q - 2) (by omega)
   have hmax_all:_f Lc Lc.length=Lc.sum:=by simp [_f]
   have h2c:2 * (c - 1)≤ Lc.sum:=by simpa [hLc_len] using _at hLc2
   have h2lo:2 * k_lo≤ _g Lb k_lo:=_aG hLb2 (by omega)
   have hsum_ev : ∀ M:Multiset ℕ,(∀ x ∈ M,Even x)→ Even M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [sum_cons];exact (h a (mem_cons_self _ _)).add (ih (fun x hx => h x (mem_cons_of_mem hx)))
   have hCev_e:Even Ceven.sum:=hsum_ev Ceven (fun y hy => (hCev_ev y hy).1)
   have hmin_e:Even (_g Lb k_lo):=by
     have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
       induction L with
       | nil => intro _;exact ⟨0,rfl⟩
       | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
     exact this _ (fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
   have hQ2:2+_g Lb k_lo≤ d - q:=by omega
   by_cases hQ3:p≤ (v - 1)+Lc.sum
   · have hfail1:(v - 1)+Lc.sum < 2+_g Lb k_lo:=by
       by_contra hge;apply hnot_Q;rw [hmax_lo,show p - 2 - k_lo=Lc.length by omega,hmax_all];exact ⟨by omega,hQ2,hQ3⟩
     rcases hCev_e with ⟨rc,hrc⟩;rcases hmin_e with ⟨rm,hrm⟩;omega
   · omega
 have hu_ge:2 * (q - 2)+3≤ u:=by
   have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
   have hcomp:=_l Lb (k:=k_lo) (by omega)
   have hrem:Lb.length - k_lo=q - 2:=by omega
   rw [hrem] at hcomp
   have h2b:=_t hLb2 (k:=q - 2) (by omega)
   omega
 have hCev_ge:2 * c+2≤ Ceven.sum:=by
   have h1:=_a (s:=Cp1) (m:=2) (fun y hy => (hCp_ev y hy).2.1);omega

 have hlt_shot : ∀ (B1 B2:Multiset ℕ) (y : ℕ),Bp0=B1+B2→ B1.card=k_lo→ y ∈ Ceven →
     _g Lb k_lo≤ B1.sum→ (w+B1.sum)+q+1≤ d→ y+1≤ B2.sum →
     (B2+((u - (w+B1.sum - (Ceven.erase y).sum) - 1)::ₘ{y})).gcd * (q - 1)≤ d - (w+B1.sum) - 1 →
     ∃ x y z:Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘw::ₘBp0 ∧
       fullCycleType z=u::ₘCeven ∧
       x * y * z=1∧Transitive x y z:=by
   intro B1 B2 y hBsp hB1c hy_mem hB1_lo hd1_hi hy_lt hgcd
   have hCsp:Ceven=Ceven.erase y+{y}:=by rw [add_comm,singleton_add,cons_erase hy_mem]
   have hy2:2≤ y:=(hCev_ev y hy_mem).2.1
   have hC1_c:(Ceven.erase y).card=c - 1:=by have:=Multiset.card_erase_add_one hy_mem;omega
   have hC1_s:y+(Ceven.erase y).sum=Ceven.sum:=sum_erase hy_mem
   have hB2_c:B2.card=q - 2:=by have:=congrArg Multiset.card hBsp;rw [card_add,hB1c] at this;omega
   have hB12:B1.sum+B2.sum=Bp0.sum:=by have:=congrArg Multiset.sum hBsp;rw [sum_add] at this;omega
   have h2b1:2 * k_lo≤ B1.sum:=by have:=_a (s:=B1) (m:=2) (fun x hx => (hBp_ev x (hBsp ▸ mem_add.mpr (Or.inl hx))).2.1);omega
   have h2b2:2 * (q - 2)≤ B2.sum:=by have:=_a (s:=B2) (m:=2) (fun x hx => (hBp_ev x (hBsp ▸ mem_add.mpr (Or.inr hx))).2.1);omega
   have hB1_hi:w+B1.sum≤ (u - 2)+(Ceven.erase y).sum:=by omega
   exact _aF (w:=w) (v:=u) (Bp:=Bp0) (Cp:=Ceven) (B1:=B1) (B2:=B2)
     (C1:=Ceven.erase y) (C2:={y}) hp3 (by omega) hd_eq (by omega) (by omega)
     (fun x hx => (hBp_ev x hx).2) (fun z hz => ⟨(hCev_ev z hz).2.1,le_trans (hCev_ev z hz).2.2 (le_of_lt hvu)⟩)
     hB_sum (by omega) (by omega) hBsp hCsp (by omega) (card_pos.mp (by omega))
     (by omega) hd1_hi (by omega) hB1_hi hgcd

 set B1:Multiset ℕ := ((Lb.take k_lo:List ℕ):Multiset ℕ);set B2:Multiset ℕ := ((Lb.drop k_lo:List ℕ):Multiset ℕ)
 have hBsp:Bp0=B1+B2:=by rw [← hLb_coe,Multiset.coe_add,List.take_append_drop]
 have hB1c:B1.card=k_lo:=by simp [B1,hLb_len];omega
 have hB2c:B2.card=q - 2:=by simp [B2,hLb_len];omega
 have hB1s:B1.sum=_g Lb k_lo:=by simp [B1,_g]
 have hB12:B1.sum+B2.sum=Bp0.sum:=by have:=congrArg Multiset.sum hBsp;rw [sum_add] at this;omega
 set m:=Lb[k_lo]'(by omega)
 have hm_in_B2:m ∈ B2:=by
   have hget:(Lb.drop k_lo)[0]'(by simp [hLb_len];omega)=m:=by simp [List.getElem_drop,m]
   exact mem_coe.mpr (hget ▸ getElem_mem _)
 have hm_ev:Even m:=(hBp_ev m (hBsp ▸ mem_add.mpr (Or.inr hm_in_B2))).1;have hm2:2≤ m:=(hBp_ev m (hBsp ▸ mem_add.mpr (Or.inr hm_in_B2))).2.1
 have hm_le_B2 : ∀ x ∈ B2,m≤ x:=fun x hx => by
   rcases List.getElem_of_mem (mem_coe.mp hx) with ⟨i,hi,rfl⟩;rw [List.getElem_drop]
   by_cases hi0:i=0
   · subst hi0;simp [m]
   · exact List.pairwise_iff_getElem.mp hsort_b k_lo (k_lo+i) (by omega) (by simp [List.length_drop,hLb_len] at hi;omega) (by omega)
 have hB1_le_m : ∀ x ∈ B1,x≤ m:=fun x hx => by
   rcases List.getElem_of_mem (mem_coe.mp hx) with ⟨i,hi,rfl⟩;rw [List.getElem_take]
   exact List.pairwise_iff_getElem.mp hsort_b i k_lo (by simp [List.length_take,hLb_len] at hi;omega) (by omega) (by simp [List.length_take,hLb_len] at hi;omega)
 have hd1_hi_B1:(w+B1.sum)+q+1≤ d:=by
   have h2b2:2 * (q - 2)≤ B2.sum:=by have:=_a (s:=B2) (m:=2) (fun x hx => (hBp_ev x (hBsp ▸ mem_add.mpr (Or.inr hx))).2.1);omega
   omega
 have hB1_le_km:B1.sum≤ k_lo * m:=by
   have:=_bk (s:=B1) (m:=m) hB1_le_m;rwa [hB1c] at this
 have hB2_ge_qm:(q - 2) * m≤ B2.sum:=by
   have:=_a (s:=B2) (m:=m) hm_le_B2;rwa [hB2c] at this
 have hCev_le_B2:Ceven.sum≤ B2.sum:=by
   have hk_lt_q:k_lo+2≤ q - 2:=by omega
   have hmul:(k_lo+2) * m≤ (q - 2) * m:=Nat.mul_le_mul_right m hk_lt_q;nlinarith only [hCev_le_min,hB1s,hB1_le_km,hB2_ge_qm,hmul,hm2]

 by_cases hC_ndiv : ∃ y ∈ Ceven,¬ (m ∣ y)
 · rcases hC_ndiv with ⟨y,hy_mem,hndiv⟩
   have hy_lt:y+1≤ B2.sum:=by
     have hse:=sum_erase hy_mem;have hce:=Multiset.card_erase_add_one hy_mem;have h2:=_a (s:=Ceven.erase y) (m:=2) (fun z hz => (hCev_ev z (mem_of_mem_erase hz)).2.1);omega
   refine hlt_shot B1 B2 y hBsp hB1c hy_mem (le_of_eq hB1s.symm) hd1_hi_B1 hy_lt ?_;set res:=u - (w+B1.sum - (Ceven.erase y).sum) - 1;set g:=(B2+(res::ₘ{y})).gcd;have hgm:g ∣ m:=gcd_dvd (mem_add.mpr (Or.inl hm_in_B2));have hgy:g ∣ y:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (Multiset.mem_singleton_self y))))
   have h2g:2 * g≤ m:=by
     rcases hgm with ⟨r,hr⟩
     have hr2:2≤ r:=by
       by_contra hlt;have hr01:r=0∨r=1:=by omega
       rcases hr01 with rfl | rfl
       · omega
       · rw [mul_one] at hr;exact hndiv (hr ▸ hgy)
     nlinarith only [hr,hr2]
   have hd2_eq:d - (w+B1.sum) - 1=B2.sum:=by omega
   rw [hd2_eq]
   have hq_sub:q - 1≤ 2 * (q - 2):=by omega
   calc g * (q - 1)≤ g * (2 * (q - 2)):=Nat.mul_le_mul_left g hq_sub
     _=(q - 2) * (2 * g):=by ring
     _≤ (q - 2) * m:=Nat.mul_le_mul_left _ h2g
     _≤ B2.sum:=hB2_ge_qm

 by_cases hB2_nc : ∃ x ∈ B2,m < x
 · rcases hB2_nc with ⟨x,hx_mem,hmx⟩
   have hv_lt:v+1≤ B2.sum:=by
     have h2:=_a (s:=Cp1) (m:=2) (fun z hz => (hCp_ev z hz).2.1);omega
   refine hlt_shot B1 B2 v hBsp hB1c (mem_cons_self _ _) (le_of_eq hB1s.symm) hd1_hi_B1 hv_lt ?_;set res:=u - (w+B1.sum - (Ceven.erase v).sum) - 1;set g:=(B2+(res::ₘ{v})).gcd;have hgm:g ∣ m:=gcd_dvd (mem_add.mpr (Or.inl hm_in_B2));have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl hx_mem))
   have hd2_eq:d - (w+B1.sum) - 1=B2.sum:=by omega
   rw [hd2_eq]
   by_cases hmx_div:m ∣ x
   · rcases hmx_div with ⟨r,hr⟩
     have hr2:2≤ r:=by nlinarith only [hr,hmx,hm2]
     have hx_2m:2 * m≤ x:=by nlinarith only [hr,hr2]
     have hB2_er:(B2.erase x).card * m≤ (B2.erase x).sum :=
       _a (fun z hz => hm_le_B2 z (mem_of_mem_erase hz))
     have hce:=Multiset.card_erase_add_one hx_mem;have hse:=sum_erase hx_mem
     have hgm_le:g≤ m:=Nat.le_of_dvd (by omega) hgm
     have hcard_er:(B2.erase x).card+2=q - 1:=by omega
     have hqm:(q - 1) * m≤ B2.sum:=by rw [← hcard_er,Nat.add_mul];omega
     exact le_trans (Nat.mul_le_mul_right (q - 1) hgm_le) (by rw [mul_comm];exact hqm)
   · have h2g:2 * g≤ m:=by
       rcases hgm with ⟨r,hr⟩
       have hr2:2≤ r:=by
         by_contra hlt;have hr01:r=0∨r=1:=by omega
         rcases hr01 with rfl | rfl
         · omega
         · rw [mul_one] at hr;exact hmx_div (hr ▸ hgx)
       nlinarith only [hr,hr2]
     have hq_sub:q - 1≤ 2 * (q - 2):=by omega
     calc g * (q - 1)≤ g * (2 * (q - 2)):=Nat.mul_le_mul_left g hq_sub
       _=(q - 2) * (2 * g):=by ring
       _≤ (q - 2) * m:=Nat.mul_le_mul_left _ h2g
       _≤ B2.sum:=hB2_ge_qm

 push Not at hC_ndiv hB2_nc
 have hB2_const:B2=Multiset.replicate (q - 2) m :=
   eq_replicate.mpr ⟨hB2c,fun x hx => le_antisymm (hB2_nc x hx) (hm_le_B2 x hx)⟩
 have hB2_s:B2.sum=(q - 2) * m:=by rw [hB2_const];simp

 by_cases hB1_lt : ∃ x ∈ B1,x < m
 · rcases hB1_lt with ⟨x,hx_mem,hxm⟩;have hx_ev:Even x:=(hBp_ev x (hBsp ▸ mem_add.mpr (Or.inl hx_mem))).1;have hx2:2≤ x:=(hBp_ev x (hBsp ▸ mem_add.mpr (Or.inl hx_mem))).2.1
   have hm4:4≤ m:=by rcases hm_ev with ⟨rm,hrm⟩;rcases hx_ev with ⟨rx,hrx⟩;omega
   set B1':=m::ₘB1.erase x;set B2':=x::ₘB2.erase m
   have hBsp':Bp0=B1'+B2':=by
     rw [hBsp];have h1:=cons_erase hx_mem;have h2:=cons_erase hm_in_B2
     calc B1+B2=(x::ₘB1.erase x)+(m::ₘB2.erase m):=by rw [h1,h2]
       _=B1'+B2':=by simp only [B1',B2',← singleton_add];abel
   have hB1'c:B1'.card=k_lo:=by simp [B1',Multiset.card_erase_add_one hx_mem,hB1c]
   have hB1's:B1'.sum=B1.sum+(m - x):=by simp only [B1',sum_cons];have:=sum_erase hx_mem;omega
   have hB2's:B2'.sum=x+(q - 3) * m:=by
     have h1:B2.erase m=Multiset.replicate (q - 3) m:=by
       rw [hB2_const,show Multiset.replicate (q - 2) m=m::ₘMultiset.replicate (q - 3) m by rw [← replicate_succ,show q - 3+1=q - 2 by omega],Multiset.erase_cons_head]
     simp [B2',h1]
   have hq4:4≤ q:=by omega
   have hd1_hi':(w+B1'.sum)+q+1≤ d:=by
     have h1:B1'.sum+B2'.sum=Bp0.sum:=by have:=congrArg Multiset.sum hBsp';rw [sum_add] at this;omega
     have h4q:(q - 3) * 4≤ (q - 3) * m:=Nat.mul_le_mul_left (q - 3) hm4;omega
   have hv_lt':v+1≤ B2'.sum:=by
     have hk_lt_q:k_lo+1≤ q - 3:=by omega
     have hmul:(k_lo+1) * m≤ (q - 3) * m:=Nat.mul_le_mul_right m hk_lt_q;have h2:=_a (s:=Cp1) (m:=2) (fun z hz => (hCp_ev z hz).2.1);nlinarith only [hCev_le_min,hB1s,hB1_le_km,hB2's,hmul,hm4,hx2,hCev_sum,h2,hc3]
   refine hlt_shot B1' B2' v hBsp' hB1'c (mem_cons_self _ _) (by omega) hd1_hi' hv_lt' ?_
   set res:=u - (w+B1'.sum - (Ceven.erase v).sum) - 1;set g:=(B2'+(res::ₘ{v})).gcd;have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hgm:g ∣ m:=by
     have h1:m ∈ B2.erase m:=by
       rw [hB2_const,show Multiset.replicate (q - 2) m=m::ₘMultiset.replicate (q - 3) m by rw [← replicate_succ,show q - 3+1=q - 2 by omega],Multiset.erase_cons_head]
       exact mem_replicate.mpr ⟨by omega,rfl⟩
     exact gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem h1)))
   have h2g:2 * g≤ m:=by
     rcases hgm with ⟨r,hr⟩
     have hr2:2≤ r:=by
       by_contra hlt;have hr01:r=0∨r=1:=by omega
       rcases hr01 with rfl | rfl
       · omega
       · rw [mul_one] at hr;have:=Nat.le_of_dvd (by omega) (hr ▸ hgx);omega
     nlinarith only [hr,hr2]
   have hgx_le:g≤ x:=Nat.le_of_dvd (by omega) hgx
   have hd2_eq:d - (w+B1'.sum) - 1=B2'.sum:=by
     have h1:B1'.sum+B2'.sum=Bp0.sum:=by have:=congrArg Multiset.sum hBsp';rw [sum_add] at this;omega
     omega
   rw [hd2_eq,hB2's,show q - 1=1+(q - 2) by omega,mul_add,mul_one]
   have hq_sub:q - 2≤ 2 * (q - 3):=by omega
   have h2:g * (q - 2)≤ (q - 3) * m:=by
     calc g * (q - 2)≤ g * (2 * (q - 3)):=Nat.mul_le_mul_left g hq_sub
       _=(q - 3) * (2 * g):=by ring
       _≤ (q - 3) * m:=Nat.mul_le_mul_left _ h2g
   omega

 push Not at hB1_lt
 have hBp0_const:Bp0=Multiset.replicate Bp0.card m:=by
   apply eq_replicate.mpr;refine ⟨rfl,fun x hx => ?_⟩;rcases mem_add.mp (hBsp ▸ hx) with h1 | h2
   · exact le_antisymm (hB1_le_m x h1) (hB1_lt x h1)
   · exact (mem_replicate.mp (hB2_const ▸ h2)).2
 have hCev_le_am:Ceven.sum≤ Bp0.card * m:=by
   have hmin_eq:_g Lb k_lo=k_lo * m:=by
     have hLb_rep:Lb=List.replicate (a - 1) m:=by
       apply eq_replicate_iff.mpr;refine ⟨hLb_len,fun x hx => by have:=(mem_sort (· ≤ ·)).mp hx;rw [hBp0_const] at this;exact (mem_replicate.mp this).2⟩
     simp [_g,hLb_rep,Nat.min_eq_left hklo_le]
   have hq4:4≤ q:=by omega
   have h1:k_lo+2≤ Bp0.card:=by omega
   have h2:(k_lo+1) * m≤ Bp0.card * m:=Nat.mul_le_mul_right m (by omega)
   have h3:(k_lo+1) * m=k_lo * m+m:=by ring
   omega
 exact _bt hpq hd_eq hw4 hv_ev hv4 hCp_ev hc3 hB_sum hC_sum hBC hm2 hBp0_const hC_ndiv (by omega) hCev_le_am

private lemma _bs {d p q s w v u a c r : ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv4:4≤ v) (hvu:v < u)
   (ha3:3≤ a) (hc3:3≤ c)
   (hB_sum:1+a * w=d) (hC_sum:u+c * v=d)
   (hBC:(a+1)+(c+1)=p+q)
   (hr:w=v * r) (hr2:2≤ r) (hrc_le:r≤ c - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=ha3;set k0:=c / r+1
 have hk0_ge2:2≤ k0:=by have:1≤ c / r:=Nat.div_pos (by omega) (by omega);omega
 have hcar:c+1≤ a * r:=by
   have h1:a * w=(a * r) * v:=by rw [hr];ring
   nlinarith only [h1,hB_sum,hC_sum,hvu,hv4]
 have hk0_le_a:k0≤ a:=by
   have h1:(c / r) * r≤ c:=Nat.div_mul_le_self c r
   have h2:(k0 - 1) * r≤ c:=by dsimp [k0];omega
   have h3:(k0 - 1) * r+r=k0 * r:=by
     rw [show (k0 - 1) * r+r=((k0 - 1)+1) * r by ring,show k0 - 1+1=k0 by omega]
   nlinarith only [h2,h3,hcar,hr2]
 set s0:=k0 * r - c
 have hs0_lo:1≤ s0:=by
   have h1:c < (c / r+1) * r:=by have:=Nat.lt_div_mul_add (a:=c) (b:=r) (by omega);nlinarith only [this]
   have h2:k0 * r=(c / r+1) * r:=rfl;omega
 have hs0_hi:s0≤ r:=by
   have:(c / r) * r≤ c:=Nat.div_mul_le_self c r
   have:k0 * r=(c / r) * r+r:=by dsimp [k0];ring
   omega
 set qu:=a - k0
 have hu_eq:u=(s0 * v+1)+qu * w:=by
   have h1:a * w=(qu+k0) * (r * v):=by rw [hr,show qu+k0=a by omega,mul_comm v r]
   have h2:(qu+k0) * (r * v)=qu * w+(k0 * r) * v:=by rw [hr,mul_comm v r];ring
   have h3:(k0 * r) * v=c * v+s0 * v:=by rw [← Nat.add_mul,show c+s0=k0 * r by omega]
   omega
 by_cases hk0p:k0≤ p
 · set L:=(s0 * v) :: List.replicate (k0 - 1) v
   have hL_len:L.length=k0:=by simp [L];omega
   let rb:Fin L.length→ ℕ := fun i => if i.val=0 then qu else 0;let rc:Fin L.length→ ℕ := fun i => if i.val=0 then r - s0 else r - 1
   have hrb_sum:(∑ i:Fin L.length,rb i)=qu:=by
     let i0:Fin L.length:=⟨0,by rw [hL_len];omega⟩
     rw [← add_sum_erase _ _ (mem_univ i0)];simp only [rb,i0,↓reduceIte]
     rw [Finset.sum_eq_zero (fun j hj => by have:j.val≠ 0:=fun h => (mem_erase.mp hj).1 (Fin.ext h);simp [this]),add_zero]
   have hrc_sum:(∑ i:Fin L.length,rc i)=c - (k0 - 1):=by
     let i0:Fin L.length:=⟨0,by rw [hL_len];omega⟩
     rw [← add_sum_erase _ _ (mem_univ i0)];simp only [rc,i0,↓reduceIte]
     have hsum_rc : ∑ j ∈ Finset.univ.erase i0,rc j = ∑ _j ∈ Finset.univ.erase i0,(r - 1) :=
       sum_congr rfl (fun j hj => by have:j.val≠ 0:=fun h => (mem_erase.mp hj).1 (Fin.ext h);dsimp only [rc];exact if_neg this)
     rw [hsum_rc,Finset.sum_const,Finset.card_erase_of_mem (mem_univ _),Finset.card_fin,smul_eq_mul,hL_len]
     have:(k0 - 1) * (r - 1)+(k0 - 1)=(k0 - 1) * r:=by
       rw [show (k0 - 1) * (r - 1)+(k0 - 1)=(k0 - 1) * ((r - 1)+1) by ring,show r - 1+1=r by omega]
     have:(k0 - 1) * r+r=k0 * r:=by
       rw [show (k0 - 1) * r+r=((k0 - 1)+1) * r by ring,show k0 - 1+1=k0 by omega]
     omega
   have hk0m1_le_c:k0 - 1≤ c:=by have:(c / r) * r≤ c:=Nat.div_mul_le_self c r;dsimp [k0];nlinarith only [this,hr2]
   rcases _an (d:=d) (p:=p) (q:=q) (s:=s) (mw:=w) (mc:=v) L
     (by rw [hL_len];omega) (by rw [hL_len];omega) hpq hd_eq
     (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx';nlinarith only [hs0_lo,hv4];rw [(List.mem_replicate.mp hx').2];omega)
     (by omega) (by omega) rb rc
     (by simp only [hrb_sum,hrc_sum,L,List.sum_cons,List.sum_replicate,smul_eq_mul]
         have:(k0 - 1) * v+(c - (k0 - 1)) * v=c * v:=by rw [← Nat.add_mul,show k0 - 1+(c - (k0 - 1))=c by omega]
         omega)
     (by rw [hrb_sum,hrc_sum,hL_len];omega) with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
   · rw [hfy,hrb_sum]
     have hfn:ofFn (fun i:Fin L.length => L[i.val]+rc i * v)=List.replicate k0 w:=by
       apply ext_getElem;simp [hL_len,k0];intro i hi _;simp only [getElem_ofFn,rc]
       cases i with
       | zero =>
         simp only [↓reduceIte,List.getElem_cons_zero,List.getElem_replicate,L]
         have h1:s0 * v+(r - s0) * v=r * v:=by rw [← Nat.add_mul,show s0+(r - s0)=r by omega]
         rw [mul_comm v r] at hr;rw [← hr] at h1;exact h1
       | succ j =>
         simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,List.getElem_cons_succ,List.getElem_replicate,L]
         have:v+(r - 1) * v=r * v:=by rw [show v+(r - 1) * v=(1+(r - 1)) * v by ring,show 1+(r - 1)=r by omega]
         rw [mul_comm v r] at hr;omega
     rw [hfn]
     congr 1
     change Multiset.replicate k0 w+Multiset.replicate qu w=Multiset.replicate a w;rw [← replicate_add];congr 1;omega
   · rw [hfz,hrc_sum]
     have hfn:ofFn (fun i:Fin L.length => (if i.val=0 then L[i.val]+1 else L[i.val])+rb i * w) =
         u :: List.replicate (k0 - 1) v:=by
       apply ext_getElem;simp [hL_len];omega;intro i hi _;simp only [getElem_ofFn,rb]
       cases i with
       | zero => simp [L];omega
       | succ j => simp [L]
     rw [hfn,← cons_coe,cons_add];congr 1;change Multiset.replicate (k0 - 1) v+Multiset.replicate (c - (k0 - 1)) v=Multiset.replicate c v;rw [← replicate_add];congr 1;omega
 · have hpr_le_c:p * r≤ c:=le_trans (Nat.mul_le_mul_right r (by omega:p≤ c / r)) (Nat.div_mul_le_self c r)
   have hrc_s:(∑ _:Fin p,(r - 1))=p * (r - 1):=by simp
   have hpr_eq:(p - 1)+p * (r - 1)=p * r - 1:=by
     have:p * (r - 1)+p=p * r:=by
       rw [show p * (r - 1)+p=p * ((r - 1)+1) by ring,show r - 1+1=r by omega]
     omega
   rcases _aw (d:=d) (p:=p) (q:=q) (s:=s) (u:=u) (m:=v) (mw:=1) (mc:=v)
     (B_rem:=Multiset.replicate (a - p) w) (C_rem:=Multiset.replicate (c - (p * r - 1)) v)
     hp3 hpq hd_eq (by omega) le_rfl (by omega) hvu (fun _ => 0) (fun _ => r - 1) rfl
     (fun x hx => by rw [(mem_replicate.mp hx).2];omega)
     (fun y hy => by rw [(mem_replicate.mp hy).2];omega)
     (by simp only [sum_const_zero,zero_mul,add_zero,hrc_s,sum_replicate,smul_eq_mul]
         have h1:p * v+p * (r - 1) * v=p * w:=by
           rw [← Nat.add_mul,show p+p * (r - 1)=p * r by
             rw [show p+p * (r - 1)=p * (1+(r - 1)) by ring,show 1+(r - 1)=r by omega],
             mul_assoc,mul_comm r v,← hr]
         have h2:p * w+(a - p) * w=a * w:=by rw [← Nat.add_mul,show p+(a - p)=a by omega]
         omega)
     (by simp only [sum_const_zero,zero_mul,add_zero,hrc_s,sum_replicate,smul_eq_mul]
         have:(p - 1) * v+p * (r - 1) * v+(c - (p * r - 1)) * v=c * v:=by
           rw [← Nat.add_mul,← Nat.add_mul,hpr_eq,show p * r - 1+(c - (p * r - 1))=c by omega]
         omega)
     (by simp only [sum_const_zero,add_zero,hrc_s,card_replicate];omega) with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
   · rw [hfy];simp only [sum_const_zero,replicate_zero,add_zero]
     have h1:ofList (ofFn fun _:Fin p => v+(r - 1) * v)=Multiset.replicate p w:=by
       have:ofFn (fun _:Fin p => v+(r - 1) * v)=List.replicate p w:=by
         apply ext_getElem;simp;intro i hi _;simp only [getElem_ofFn,List.getElem_replicate]
         have:v+(r - 1) * v=r * v:=by rw [show v+(r - 1) * v=(1+(r - 1)) * v by ring,show 1+(r - 1)=r by omega]
         rw [mul_comm v r] at hr;omega
       rw [this];rfl
     rw [h1,← replicate_add,show p+(a - p)=a by omega]
   · rw [hfz,hrc_s];simp only [zero_mul,add_zero]
     have h1:ofList (ofFn fun _:Fin (p - 1) => v)=Multiset.replicate (p - 1) v:=by
       have:ofFn (fun _:Fin (p - 1) => v)=List.replicate (p - 1) v:=by apply ext_getElem;simp;intro i hi _;simp
       rw [this];rfl
     rw [h1,← replicate_add,← replicate_add,hpr_eq,show p * r - 1+(c - (p * r - 1))=c by omega]

private lemma _bc {d s w v u a c f1 f2 k : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hvu:v < u)
   (ha3:3≤ a) (hc3:3≤ c)
   (hB_sum:1+a * w=d) (hC_sum:u+c * v=d)
   (hBCf:a+1+(c+1)=f1+f2)
   (hndiv2 : ¬ (w ∣ v)) (hdiv : ¬ (v ∣ w))
   (hk_le_B:k≤ a - 1) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ c)
   (hov:max (max (2+k * w) (1+(f1 - 2 - k) * v)) f1 ≤
     min (min (w+k * w) ((u - 1)+(f1 - 2 - k) * v)) (d - f2))
   (heq:w+k * w=(u - 1)+(f1 - 2 - k) * v) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z:=by
 set kc:=f1 - 2 - k;have hkc_eq:kc=f1 - 2 - k:=rfl
 have hB12:k * w+(a - 1 - k) * w=(a - 1) * w:=by
   rw [← Nat.add_mul,show k+(a - 1 - k)=a - 1 by clear * - hk_le_B;omega]
 have hC12:kc * v+(c - kc) * v=c * v:=by
   rw [← Nat.add_mul,show kc+(c - kc)=c by clear * - hkc_le_C;omega]
 have ha_w:w+(a - 1) * w=a * w:=by
   rw [show w+(a - 1) * w=(1+(a - 1)) * w by ring,show 1+(a - 1)=a by clear * - ha3;omega]
 have hB2_c1:1≤ a - 1 - k:=by
   by_contra h0;have h0':a - 1 - k=0:=by omega
   have hC2_0:c - kc=0:=by
     have:(c - kc) * v=0:=by rw [h0',zero_mul] at hB12;omega
     exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
   omega
 have hC2_c1:1≤ c - kc:=by
   by_contra h0;have h0':c - kc=0:=by omega
   have hB2_0:a - 1 - k=0:=by
     have:(a - 1 - k) * w=0:=by rw [h0',zero_mul] at hC12;omega
     exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
   omega
 have hB2_eq_C2:(a - 1 - k) * w=(c - kc) * v:=by omega
 have h4b2:4 * (a - 1 - k)≤ (a - 1 - k) * w:=by nlinarith only [hw4]
 have h4c2:4 * (c - kc)≤ (c - kc) * v:=by nlinarith only [hv4]
 have hB_cons:Multiset.replicate a w=w::ₘMultiset.replicate (a - 1) w:=by
   rw [← replicate_succ,show a - 1+1=a by clear * - ha3;omega]
 have hB_sum':1+w+(Multiset.replicate (a - 1) w).sum=d:=by
   simp only [sum_replicate,smul_eq_mul];clear * - ha_w hB_sum;omega
 have hC_sum':u+(Multiset.replicate c v).sum=d:=by simpa [smul_eq_mul] using hC_sum
 have hBsp:Multiset.replicate (a - 1) w=Multiset.replicate k w+Multiset.replicate (a - 1 - k) w:=by
   rw [← replicate_add];congr 1;clear * - hk_le_B;omega
 have hCsp:Multiset.replicate c v=Multiset.replicate kc v+Multiset.replicate (c - kc) v:=by
   rw [← replicate_add];congr 1;clear * - hkc_le_C;omega
 rw [hB_cons]
 by_cases hvw:v < w
 · by_cases hv2u:v+2≤ u
   · have h4k:4 * k≤ k * w:=by nlinarith only [hw4]
     have h4kc:4 * kc≤ kc * v:=by nlinarith only [hv4]
     refine _bj (w:=w) (v:=u) (t:=v) hf1 hf2 hdf (by clear * - hw4;omega) (by clear * - hv4 hvu;omega)
       (by clear * - hv4;omega) (by rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv,hrv⟩;clear * - hrw hrv hvw;omega) hv2u
       (by rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv,hrv⟩;rcases hu_odd with ⟨ru,hru⟩;clear * - hrw hrv hru hvw hv2u;omega)
       (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨by clear * - hw4;omega,le_rfl⟩)
       (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨by clear * - hv4;omega,le_of_lt hvu⟩)
       hB_sum' hC_sum' (by simp only [card_replicate];clear * - hBCf ha3;omega) hBsp hCsp
       (by simp only [card_replicate];clear * - hk_f;omega)
       (card_pos.mp (by simp only [card_replicate];clear * - hB2_c1;omega))
       (card_pos.mp (by simp only [card_replicate];clear * - hC2_c1;omega))
       (by simp only [sum_replicate,smul_eq_mul];exact heq)
       (Or.inr (mem_replicate.mpr ⟨by clear * - hC2_c1;omega,rfl⟩))
       (by simp only [sum_replicate,smul_eq_mul];clear * - h4k h4kc heq hvw hv2u hf1 hk_f hkc_eq;omega)
       (by simp only [sum_replicate,smul_eq_mul];clear * - h4b2 h4c2 hB2_eq_C2 hB12 ha_w hB_sum hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 hw4 hv4 hvw;omega) ?_
     set g:=(Multiset.replicate (a - 1 - k) w+Multiset.replicate (c - kc) v).gcd
     have hgw:g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hB2_c1;omega,rfl⟩)))
     have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hC2_c1;omega,rfl⟩)))
     have h56:=_aa hw4 hv4 hndiv2 hdiv hgw hgv
     have hd_sub:d - (w+(Multiset.replicate k w).sum - v) - (v+1)=(a - 1 - k) * w:=by
       simp only [sum_replicate,smul_eq_mul];clear * - hB12 ha_w hB_sum hvw;omega
     rw [hd_sub,show f2 - 2=(a - 1 - k)+(c - kc) - 1 by clear * - hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 ha3;omega]
     have:g * ((a - 1 - k)+(c - kc))≤ (a - 1 - k) * w:=by nlinarith only [h56.1,h56.2.1,hB2_eq_C2]
     exact le_trans (Nat.mul_le_mul_left g (Nat.sub_le _ _)) this
   · have hu_eq:u=v+1:=by rcases hu_odd with ⟨ru,hru⟩;rcases hv_ev with ⟨rv,hrv⟩;clear * - hru hrv hvu hv2u;omega
     have hrep_b:(Multiset.replicate (a - 1) w).sort (· ≤ ·)=List.replicate (a - 1) w:=by
       apply eq_replicate_iff.mpr;refine ⟨by simp,fun x hx => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hx)).2⟩
     have hrep_c:(Multiset.replicate (c - 1) v).sort (· ≤ ·)=List.replicate (c - 1) v:=by
       apply eq_replicate_iff.mpr;refine ⟨by simp,fun y hy => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hy)).2⟩
     have hC_cons:Multiset.replicate c v=v::ₘMultiset.replicate (c - 1) v:=by
       rw [← replicate_succ,show c - 1+1=c by clear * - hc3;omega]
     rw [hC_cons,cons_swap u v]
     simpa using _ag (f1:=f1) (f2:=f2) (B_res:=0) (C_res:={u})
       (Bp:=Multiset.replicate (a - 1) w) (Cp:=Multiset.replicate (c - 1) v) (k:=k)
       hf1 hf2 hdf hw_ev hw4 hv_ev hv4 hu_odd (by clear * - hu_eq hv4;omega) (Or.inr ⟨rfl,rfl⟩)
       (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨hw_ev,by clear * - hw4;omega,le_rfl⟩)
       (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨hv_ev,by clear * - hv4;omega,le_rfl⟩)
       (by simpa using hB_sum') (by simp only [sum_singleton,sum_replicate,smul_eq_mul]
                                    have:v+(c - 1) * v=c * v:=by
                                      rw [show v+(c - 1) * v=(1+(c - 1)) * v by ring,show 1+(c - 1)=c by clear * - hc3;omega]
                                    clear * - this hC_sum;omega)
       (by simp only [card_zero,card_singleton,card_replicate];clear * - hBCf ha3 hc3;omega)
       (by simpa only [card_replicate] using hk_le_B) hk_f
       (by simp only [card_replicate];clear * - hC2_c1 hkc_eq;omega)
       (by rw [hrep_b,hrep_c]
           have hkc_le':f1 - 2 - k≤ c - 1:=by clear * - hC2_c1 hkc_eq;omega
           simp only [_g,_f,length_replicate,List.take_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul,
             Nat.min_eq_left hk_le_B,Nat.min_eq_left hkc_le',
             show a - 1 - (a - 1 - k)=k by clear * - hk_le_B;omega,show c - 1 - (c - 1 - (f1 - 2 - k))=f1 - 2 - k by clear * - hkc_le';omega]
           have h4k:4 * k≤ k * w:=by nlinarith only [hw4]
           have h4kc:4 * kc≤ kc * v:=by nlinarith only [hv4]
           rw [← hkc_eq]
           clear * - hov hu_eq hv4 hw4 heq h4k h4kc hf1 hk_f hkc_eq;omega)
 · have hw_lt_v:w < v:=by
     rcases eq_or_lt_of_le (show w≤ v by clear * - hvw;omega) with rfl | hlt'
     · exact (hndiv2 dvd_rfl).elim
     · exact hlt'
   have hkc2_ge2:2≤ c - kc:=by
     by_contra hlt2
     have h1:c - kc=1:=by clear * - hC2_c1 hlt2;omega
     rw [h1,one_mul] at hB2_eq_C2
     exact hndiv2 ⟨a - 1 - k,by rw [mul_comm,hB2_eq_C2]⟩
   set q0:=v / w;set t:=v % w
   have hq0_pos:1≤ q0:=Nat.div_pos (le_of_lt hw_lt_v) (by clear * - hw4;omega)
   have hv_decomp:q0 * w+t=v:=by rw [mul_comm];exact Nat.div_add_mod v w
   have ht_pos:1≤ t:=by
     by_contra h0;have ht0:t=0:=by clear * - h0;omega
     exact hndiv2 (Nat.dvd_of_mod_eq_zero ht0)
   have ht_lt_w:t < w:=Nat.mod_lt v (by clear * - hw4;omega)
   have ht_bd:2≤ t∧t≤ w - 2:=by
     rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv,hrv⟩;have hq0_ev:Even (q0 * w):=Even.mul_left ⟨rw_,hrw⟩ q0;rcases hq0_ev with ⟨rq,hrq⟩;clear * - hrw hrv hrq hv_decomp ht_pos ht_lt_w;omega
   have hq0_lt_k2:q0+1≤ a - 1 - k:=by
     have h1:(q0+1) * w≤ (a - 1 - k) * w:=by
       have:2 * v≤ (c - kc) * v:=Nat.mul_le_mul_right v hkc2_ge2;nlinarith only [hv_decomp,ht_lt_w,hq0_pos,this,hB2_eq_C2]
     nlinarith only [h1,hw4]
   set k2:=a - 1 - k;set kc2:=c - kc
   have hdL_sum:(k2 - q0) * w=t+(kc2 - 1) * v:=by
     have h1:(k2 - q0) * w+q0 * w=k2 * w:=by rw [← Nat.add_mul,show k2 - q0+q0=k2 by clear * - hq0_lt_k2;omega]
     have h2:(kc2 - 1) * v+v=kc2 * v:=by rw [show (kc2 - 1) * v+v=((kc2 - 1)+1) * v by ring,show kc2 - 1+1=kc2 by clear * - hkc2_ge2;omega]
     clear * - h1 h2 hv_decomp hB2_eq_C2;omega
   have hR:_i v (t::ₘMultiset.replicate q0 w) {v}:=by
     have h1:=_ar (L:=t::ₘMultiset.replicate q0 w) cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | hx'
       · clear * - ht_bd;omega
       · rw [(mem_replicate.mp hx').2];clear * - hw4;omega)
     have hs:(t::ₘMultiset.replicate q0 w).sum=v:=by simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - hv_decomp;omega
     simpa [hs] using h1
   have hL:_i ((k2 - q0) * w) (Multiset.replicate (k2 - q0) w) (t::ₘMultiset.replicate (kc2 - 1) v):=by
     apply _B ((k2 - q0)+kc2)
     · simp only [card_replicate,card_cons];clear * - hkc2_ge2;omega
     · exact card_pos.mp (by simp only [card_replicate];clear * - hq0_lt_k2;omega)
     · exact cons_ne_zero
     · intro x hx;rw [(mem_replicate.mp hx).2];clear * - hw4;omega
     · intro y hy;rcases mem_cons.mp hy with rfl | hy';clear * - ht_bd;omega;rw [(mem_replicate.mp hy').2];clear * - hv4;omega
     · simp only [sum_replicate,smul_eq_mul]
     · simp only [sum_cons,sum_replicate,smul_eq_mul];exact hdL_sum.symm
     · set g:=(Multiset.replicate (k2 - q0) w+(t::ₘMultiset.replicate (kc2 - 1) v)).gcd
       have hgw:g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hq0_lt_k2;omega,rfl⟩)))
       have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hkc2_ge2;omega,rfl⟩))))
       have h56:=_aa hw4 hv4 hndiv2 hdiv hgw hgv
       have h3gv:3 * g≤ v:=by have:=h56.2.2;clear * - this hw_lt_v;omega
       simp only [card_replicate,card_cons]
       rw [show k2 - q0+(kc2 - 1+1) - 1=(k2 - q0)+(kc2 - 1) by clear * - hkc2_ge2;omega]
       nlinarith only [h56.1,h3gv,hdL_sum,ht_bd]
   have hk2q:1≤ k2 - q0:=by clear * - hq0_lt_k2;omega
   have hT2_0:=_aq (by clear * - ht_bd;omega:1≤ t) (by nlinarith only [hk2q,hw4]:1≤ (k2 - q0) * w) hL hR
   have hB2_merge:Multiset.replicate (k2 - q0) w+Multiset.replicate q0 w=Multiset.replicate k2 w:=by
     rw [← replicate_add];congr 1;clear * - hq0_lt_k2;omega
   have hC2_merge:Multiset.replicate (kc2 - 1) v+{v}=Multiset.replicate kc2 v:=by
     rw [add_comm,singleton_add,← replicate_succ];congr 1;clear * - hkc2_ge2;omega
   rw [hB2_merge,hC2_merge] at hT2_0
   have hd_sub:(k2 - q0) * w+1+v=d - (w+k * w - t):=by
     have h1:(k2 - q0) * w+q0 * w=k2 * w:=by rw [← Nat.add_mul,show k2 - q0+q0=k2 by clear * - hq0_lt_k2;omega]
     clear * - h1 hv_decomp hB12 ha_w hB_sum ht_lt_w;omega
   have hT2:_h (d - (w+k * w - t)) ((t+1)::ₘ(0+Multiset.replicate k2 w))
       ((t+1)::ₘ(0+Multiset.replicate kc2 v)) (t+1) (t+1):=by
     rw [zero_add,zero_add];exact _ah hd_sub hT2_0
   have h4k:4 * k≤ k * w:=by nlinarith only [hw4]
   have hv6:6≤ v:=by rcases hv_ev with ⟨rv,hrv⟩;clear * - hrv hw4 hw_lt_v;omega
   have h6kc:6 * kc≤ kc * v:=by nlinarith only [hv6]
   have hd1_lo:f1≤ w+k * w - t:=by clear * - h4k h6kc heq hvu hw_lt_v ht_bd hf1 hk_f hkc_eq;omega
   have hd1_hi:(w+k * w - t)+f2≤ d:=by clear * - h4b2 h4c2 hB2_eq_C2 hB12 ha_w hB_sum hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 ht_bd;omega
   simpa only [zero_add] using _U (B_res:=0) (C_res:=0)
     (k:=k) (d1:=w+k * w - t) (w1:=w - (t+1)) (v1:=u - (t+1)) (w2:=t+1) (v2:=t+1)
     hf1 hf2 hdf
     (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨by clear * - hw4;omega,le_rfl⟩)
     (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨by clear * - hv4;omega,le_of_lt hvu⟩)
     (by simp only [card_zero,card_replicate];clear * - hBCf ha3;omega) hBsp hCsp
     (by simp only [card_replicate]) (by simp only [card_replicate];clear * - hk_f;omega) hk_f
     (by clear * - ht_bd;omega) (by clear * - ht_bd hw_lt_v hvu;omega) (by clear * - ht_bd hw_lt_v hvu;omega)
     (by clear * - ht_bd;omega) (by clear * - ht_bd hw_lt_v hvu;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - ht_bd;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - heq ht_bd hw_lt_v hvu;omega)
     hd1_lo hd1_hi hT2

private lemma _aj {d s w v u a c f1 f2 k : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hvu:v < u)
   (ha3:3≤ a) (hc3:3≤ c)
   (hB_sum:1+a * w=d) (hC_sum:u+c * v=d)
   (hBCf:a+1+(c+1)=f1+f2)
   (hndiv2 : ¬ (w ∣ v)) (hdiv : ¬ (v ∣ w))
   (hk_le_B:k≤ a - 1) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ c)
   (hov0:max (max (2+_g ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) k)
            (1+_g ((Multiset.replicate c v).sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_f ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) k)
              ((u - 1)+_f ((Multiset.replicate c v).sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z:=by
 set kc:=f1 - 2 - k;have hkc_eq:kc=f1 - 2 - k:=rfl
 have hov:max (max (2+k * w) (1+kc * v)) f1≤ min (min (w+k * w) ((u - 1)+kc * v)) (d - f2):=by
   have hrep_b:(Multiset.replicate (a - 1) w).sort (· ≤ ·)=List.replicate (a - 1) w:=by
     apply eq_replicate_iff.mpr;refine ⟨by simp,fun x hx => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hx)).2⟩
   have hrep_c_all:(Multiset.replicate c v).sort (· ≤ ·)=List.replicate c v:=by
     apply eq_replicate_iff.mpr;refine ⟨by simp,fun y hy => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hy)).2⟩
   rw [hrep_b,hrep_c_all] at hov0
   simpa only [_g,_f,length_replicate,List.take_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul,
     Nat.min_eq_left hk_le_B,Nat.min_eq_left hkc_le_C,
     show a - 1 - (a - 1 - k)=k by omega,show c - (c - kc)=kc by omega] using hov0
 clear hov0;rcases lt_trichotomy (w+k * w) ((u - 1)+kc * v) with hlt | heq | hgt
 · have hA_ev:Even (w+k * w):=hw_ev.add (Even.mul_left hw_ev k)
   have hB_ev:Even ((u - 1)+kc * v):=by
     have hu1_ev:Even (u - 1):=by rcases hu_odd with ⟨ru,hru⟩;exact ⟨ru,by omega⟩
     exact hu1_ev.add (Even.mul_left hv_ev kc)
   have hB12:k * w+(a - 1 - k) * w=(a - 1) * w:=by rw [← Nat.add_mul,show k+(a - 1 - k)=a - 1 by clear * - hk_le_B;omega]
   have hC12:kc * v+(c - kc) * v=c * v:=by rw [← Nat.add_mul,show kc+(c - kc)=c by clear * - hkc_le_C;omega]
   have ha_w:w+(a - 1) * w=a * w:=by rw [show w+(a - 1) * w=(1+(a - 1)) * w by ring,show 1+(a - 1)=a by clear * - ha3;omega]
   have hdiff2:2≤ ((u - 1)+kc * v) - (w+k * w):=by rcases hA_ev with ⟨r1,hr1⟩;rcases hB_ev with ⟨r2,hr2⟩;clear * - hr1 hr2 hlt;omega
   have hB2_c1:1≤ a - 1 - k:=by
     by_contra h0
     have h0':a - 1 - k=0:=by omega
     rw [h0',zero_mul] at hB12;clear * - hB12 ha_w hB_sum hC_sum hC12 hlt hvu;omega
   have h2b2:4 * (a - 1 - k)≤ (a - 1 - k) * w:=by nlinarith only [hw4]
   have h2c2:4 * (c - kc)≤ (c - kc) * v:=by nlinarith only [hv4]
   have hB_cons:Multiset.replicate a w=w::ₘMultiset.replicate (a - 1) w:=by
     rw [← replicate_succ];congr 1;clear * - ha3;omega
   have hB_sum':1+w+(Multiset.replicate (a - 1) w).sum=d:=by
     simp only [sum_replicate,smul_eq_mul];clear * - ha_w hB_sum;omega
   have hC_sum':u+(Multiset.replicate c v).sum=d:=by simpa [smul_eq_mul] using hC_sum
   have hBsp:Multiset.replicate (a - 1) w=Multiset.replicate k w+Multiset.replicate (a - 1 - k) w:=by
     rw [← replicate_add];congr 1;clear * - hk_le_B;omega
   have hCsp:Multiset.replicate c v=Multiset.replicate kc v+Multiset.replicate (c - kc) v:=by
     rw [← replicate_add];congr 1;clear * - hkc_le_C;omega
   rw [hB_cons]
   refine _aF (w:=w) (v:=u) hf1 hf2 hdf (by clear * - hw4;omega) (by clear * - hv4 hvu;omega)
     (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨by clear * - hw4;omega,le_rfl⟩)
     (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨by clear * - hv4;omega,le_of_lt hvu⟩)
     hB_sum' hC_sum' (by simp only [card_replicate];clear * - hBCf ha3;omega) hBsp hCsp
     (by simp only [card_replicate];clear * - hk_f;omega)
     (card_pos.mp (by simp only [card_replicate];clear * - hB2_c1;omega))
     (by simp only [sum_replicate,smul_eq_mul];clear * - hov;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - h2b2 h2c2 hB12 ha_w hB_sum hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 hC12 hC_sum hdiff2 hvu;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - hov;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - hdiff2 hvu hv4;omega) ?_
   simp only [sum_replicate,smul_eq_mul];set res:=u - (w+k * w - kc * v) - 1;set g:=(Multiset.replicate (a - 1 - k) w+(res::ₘMultiset.replicate (c - kc) v)).gcd
   have hgw:g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hB2_c1;omega,rfl⟩)))
   have hgres:g ∣ res:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   by_cases hC2_0:c - kc=0
   · have hg_le_w:g≤ w:=Nat.le_of_dvd (by clear * - hw4;omega) hgw
     have hcard_eq:f2 - 1=a - 1 - k:=by clear * - hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 hC2_0 ha3;omega
     have hd_eq_b:d - (w+k * w) - 1=(a - 1 - k) * w:=by clear * - hB12 ha_w hB_sum;omega
     rw [hcard_eq,hd_eq_b,mul_comm (a - 1 - k) w];exact Nat.mul_le_mul_right _ hg_le_w
   · have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hC2_0;omega,rfl⟩))))
     have h56:=_aa hw4 hv4 hndiv2 hdiv hgw hgv
     have hcard:f2 - 1≤ (Multiset.replicate (a - 1 - k) w).card+(Multiset.replicate (c - kc) v).card+1:=by
       simp only [card_replicate];clear * - hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 ha3;omega
     exact le_trans (Nat.mul_le_mul_left g hcard) (_bI (fun x hx => by rw [(mem_replicate.mp hx).2]) (fun y hy => by rw [(mem_replicate.mp hy).2])
       h56.1 h56.2.1 h56.2.2 (by dsimp [res];clear * - hdiff2 hvu hv4 hov;omega) hgres
       (Or.inl ⟨by simp only [sum_replicate,smul_eq_mul];clear * - hB12 ha_w hB_sum;omega,
                by simp only [res,sum_replicate,smul_eq_mul];clear * - hC12 hC_sum hdiff2 hvu hv4 hov;omega⟩))
 · exact _bc hf1 hf2 hdf hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
     hB_sum hC_sum hBCf hndiv2 hdiv hk_le_B hk_f hkc_le_C hov heq
 · have hA_ev:Even (w+k * w):=hw_ev.add (Even.mul_left hw_ev k)
   have hB_ev:Even ((u - 1)+kc * v):=by
     have hu1_ev:Even (u - 1):=by rcases hu_odd with ⟨ru,hru⟩;exact ⟨ru,by omega⟩
     exact hu1_ev.add (Even.mul_left hv_ev kc)
   have hB12:k * w+(a - 1 - k) * w=(a - 1) * w:=by rw [← Nat.add_mul,show k+(a - 1 - k)=a - 1 by clear * - hk_le_B;omega]
   have hC12:kc * v+(c - kc) * v=c * v:=by rw [← Nat.add_mul,show kc+(c - kc)=c by clear * - hkc_le_C;omega]
   have ha_w:w+(a - 1) * w=a * w:=by rw [show w+(a - 1) * w=(1+(a - 1)) * w by ring,show 1+(a - 1)=a by clear * - ha3;omega]
   have hdiff2:2≤ (w+k * w) - ((u - 1)+kc * v):=by rcases hA_ev with ⟨r1,hr1⟩;rcases hB_ev with ⟨r2,hr2⟩;clear * - hr1 hr2 hgt;omega
   have hC2_c1:1≤ c - kc:=by
     by_contra h0
     have h0':c - kc=0:=by omega
     rw [h0',zero_mul] at hC12;clear * - hC12 hC_sum hB12 ha_w hB_sum hgt hvu;omega
   have h2b2:4 * (a - 1 - k)≤ (a - 1 - k) * w:=by nlinarith only [hw4]
   have h2c2:4 * (c - kc)≤ (c - kc) * v:=by nlinarith only [hv4]
   have hB_cons:Multiset.replicate a w=w::ₘMultiset.replicate (a - 1) w:=by
     rw [← replicate_succ];congr 1;clear * - ha3;omega
   have hB_sum':1+w+(Multiset.replicate (a - 1) w).sum=d:=by
     simp only [sum_replicate,smul_eq_mul];clear * - ha_w hB_sum;omega
   have hC_sum':u+(Multiset.replicate c v).sum=d:=by simpa [smul_eq_mul] using hC_sum
   have hBsp:Multiset.replicate (a - 1) w=Multiset.replicate k w+Multiset.replicate (a - 1 - k) w:=by
     rw [← replicate_add];congr 1;clear * - hk_le_B;omega
   have hCsp:Multiset.replicate c v=Multiset.replicate kc v+Multiset.replicate (c - kc) v:=by
     rw [← replicate_add];congr 1;clear * - hkc_le_C;omega
   rw [hB_cons]
   refine _bq (w:=w) (v:=u) hf1 hf2 hdf (by clear * - hw4;omega) (by clear * - hv4 hvu;omega)
     (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨by clear * - hw4;omega,le_rfl⟩)
     (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨by clear * - hv4;omega,le_of_lt hvu⟩)
     hB_sum' hC_sum' (by simp only [card_replicate];clear * - hBCf ha3;omega) hBsp hCsp
     (by simp only [card_replicate];clear * - hk_f;omega)
     (card_pos.mp (by simp only [card_replicate];clear * - hC2_c1;omega))
     (by simp only [sum_replicate,smul_eq_mul];clear * - hov;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - h2b2 h2c2 hB12 ha_w hB_sum hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 hC12 hC_sum hdiff2 hvu;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - hov;omega)
     (by simp only [sum_replicate,smul_eq_mul];clear * - hdiff2 hw4;omega) ?_
   simp only [sum_replicate,smul_eq_mul];set res:=w - ((u - 1)+kc * v - 1 - k * w) - 1;set g:=((res::ₘMultiset.replicate (a - 1 - k) w)+Multiset.replicate (c - kc) v).gcd
   have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hC2_c1;omega,rfl⟩)))
   have hgres:g ∣ res:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   by_cases hB2_0:a - 1 - k=0
   · have hg_le_v:g≤ v:=Nat.le_of_dvd (by clear * - hv4;omega) hgv
     have hcard_eq:f2 - 1=c - kc:=by clear * - hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 hB2_0 ha3;omega
     have hd_eq_c:d - ((u - 1)+kc * v) - 1=(c - kc) * v:=by clear * - hC12 hC_sum hvu hv4;omega
     rw [hcard_eq,hd_eq_c,mul_comm (c - kc) v];exact Nat.mul_le_mul_right _ hg_le_v
   · have hgw:g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hB2_0;omega,rfl⟩))))
     have h56:=_aa hw4 hv4 hndiv2 hdiv hgw hgv
     have hcard:f2 - 1≤ (Multiset.replicate (a - 1 - k) w).card+(Multiset.replicate (c - kc) v).card+1:=by
       simp only [card_replicate];clear * - hBCf hk_le_B hkc_le_C hk_f hkc_eq hf1 hf2 ha3;omega
     exact le_trans (Nat.mul_le_mul_left g hcard) (_bI (fun x hx => by rw [(mem_replicate.mp hx).2]) (fun y hy => by rw [(mem_replicate.mp hy).2])
       h56.1 h56.2.1 h56.2.2 (by dsimp [res];clear * - hdiff2 hw4 hov;omega) hgres
       (Or.inr ⟨by simp only [sum_replicate,smul_eq_mul];clear * - hC12 hC_sum hvu hv4;omega,
                by simp only [res,sum_replicate,smul_eq_mul];clear * - hB12 ha_w hB_sum hdiff2 hw4 hov;omega⟩))

private lemma _br {d p q s w v u a c : ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hvu:v < u)
   (ha3:3≤ a) (hc3:3≤ c)
   (hB_sum:1+a * w=d) (hC_sum:u+c * v=d)
   (hBC:(a+1)+(c+1)=p+q)
   (hndiv2 : ¬ (w ∣ v)) (hdiv : ¬ (v ∣ w)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z:=by
 have hB_cons:Multiset.replicate a w=w::ₘMultiset.replicate (a - 1) w:=by
   rw [← replicate_succ,show a - 1+1=a by omega]
 have hB_sum':1+w+(Multiset.replicate (a - 1) w).sum=d:=by
   have:=congrArg Multiset.sum hB_cons;rw [sum_cons,sum_replicate,smul_eq_mul] at this;omega
 have hC_sum':u+(Multiset.replicate c v).sum=d:=by simpa [smul_eq_mul] using hC_sum
 rcases _bl (d:=d) (p:=p) (q:=q) (s:=s) (w:=w) (v:=u)
   (Bp:=Multiset.replicate (a - 1) w) (Cp:=Multiset.replicate c v)
   hp3 hpq hs2 hd_eq hw4 (by omega) (by omega)
   (fun x hx => by rw [(mem_replicate.mp hx).2];exact ⟨by omega,le_rfl⟩)
   (fun y hy => by rw [(mem_replicate.mp hy).2];exact ⟨by omega,le_of_lt hvu⟩)
   (Or.inr (fun y hy => by rw [(mem_replicate.mp hy).2];exact hvu))
   hB_sum' hC_sum' (by simp;omega) with ⟨k,hk1,hk2,hk3,hov⟩ | ⟨k,hk1,hk2,hk3,hov⟩
 · exact _aj hp3 (by omega) hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
     hB_sum hC_sum hBC hndiv2 hdiv (by simpa using hk1) hk2 (by simpa using hk3) hov
 · rcases _aj (s:=s) (f1:=q) (f2:=p) (by omega) hp3 (by omega) hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
     hB_sum hC_sum (by omega) hndiv2 hdiv (by simpa using hk1) hk2 (by simpa using hk3) hov with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _bg {d p q s w v u a c : ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hvu:v < u)
   (ha3:3≤ a) (hc3:3≤ c)
   (hB_sum:1+a * w=d) (hC_sum:u+c * v=d)
   (hBC:(a+1)+(c+1)=p+q)
   (kj : ℕ) (hkj_lt:kj < a - 1) (hkcj_pos:1≤ p - 2 - kj) (hkcj_le:p - 2 - kj≤ c - 1)
   (hjp:w+_f ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) kj < 1+_g ((Multiset.replicate (c - 1) v).sort (· ≤ ·)) (p - 2 - kj))
   (hjq:(v - 1)+_f ((Multiset.replicate (c - 1) v).sort (· ≤ ·)) (p - 2 - kj - 1) < 2+_g ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) (kj+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z:=by
 have hrep_b:(Multiset.replicate (a - 1) w).sort (· ≤ ·)=List.replicate (a - 1) w:=by
   apply eq_replicate_iff.mpr;refine ⟨by simp,fun x hx => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hx)).2⟩
 have hrep_c:(Multiset.replicate (c - 1) v).sort (· ≤ ·)=List.replicate (c - 1) v:=by
   apply eq_replicate_iff.mpr;refine ⟨by simp,fun y hy => (mem_replicate.mp ((mem_sort (· ≤ ·)).mp hy)).2⟩
 rw [hrep_b,hrep_c] at hjp hjq;set kcj:=p - 2 - kj
 have hj_bd:(kj+1) * w≤ kcj * v∧kcj * v≤ (kj+1) * w+2:=by
   simp only [_f,_g,length_replicate,List.drop_replicate,List.take_replicate,
     List.sum_replicate,smul_eq_mul,show a - 1 - (a - 1 - kj)=kj by omega,
     Nat.min_eq_left (by omega:kcj≤ c - 1),show c - 1 - (c - 1 - (kcj - 1))=kcj - 1 by omega,
     Nat.min_eq_left (by omega:kj+1≤ a - 1)] at hjp hjq
   have h1:w+kj * w=(kj+1) * w:=by ring
   have h2:v+(kcj - 1) * v=kcj * v:=by rw [show v+(kcj - 1) * v=(1+(kcj - 1)) * v by ring,show 1+(kcj - 1)=kcj by omega]
   omega

 by_cases hwv_div:w ∣ v
 · rcases hwv_div with ⟨r,hr⟩
   have hr1:1≤ r:=by nlinarith only [hr,hv4,hw4]
   have hacr:(c+1) * r≤ a:=by
     have h1:c * v=(c * r) * w:=by rw [hr];ring
     have h2:(c+1) * r * w=(c * r) * w+r * w:=by ring
     rw [mul_comm w r] at hr;nlinarith only [h1,h2,hr,hB_sum,hC_sum,hvu,hw4]
   have hcr_le:c+1≤ a:=by nlinarith only [hacr,hr1]
   have hcr_a:c * r+1≤ a:=by nlinarith only [hacr,hr1]
   by_cases hcp:c+1≤ p
   · set L:=List.replicate (c+1) w;have hL_len:L.length=c+1:=length_replicate;let rb:Fin L.length→ ℕ := fun i => if i.val=0 then a - 1 - c * r else r - 1
     have hrb_sum:(∑ i:Fin L.length,rb i)=a - (c+1):=by
       let i0:Fin L.length:=⟨0,by rw [hL_len];omega⟩
       rw [← add_sum_erase _ _ (mem_univ i0)];simp only [rb,i0,↓reduceIte]
       have hsum_rb : ∑ j ∈ Finset.univ.erase i0,rb j = ∑ _j ∈ Finset.univ.erase i0,(r - 1) :=
         sum_congr rfl (fun j hj => by have:j.val≠ 0:=fun h => (mem_erase.mp hj).1 (Fin.ext h);dsimp only [rb];exact if_neg this)
       rw [hsum_rb,Finset.sum_const,Finset.card_erase_of_mem (mem_univ _),Finset.card_fin,smul_eq_mul,hL_len,Nat.add_sub_cancel]
       have:c * (r - 1)+c=c * r:=by
         rw [show c * (r - 1)+c=c * ((r - 1)+1) by ring,show r - 1+1=r by omega]
       omega
     rcases _an (d:=d) (p:=p) (q:=q) (s:=s) (mw:=w) (mc:=1) L
       (by rw [hL_len];omega) (by rw [hL_len];omega) hpq hd_eq
       (fun x hx => by rw [(List.mem_replicate.mp hx).2];omega) (by omega) le_rfl rb (fun _ => 0)
       (by simp only [sum_const_zero,zero_mul,add_zero,hrb_sum,L,List.sum_replicate,smul_eq_mul]
           have:(c+1) * w+(a - (c+1)) * w=a * w:=by rw [← Nat.add_mul,show c+1+(a - (c+1))=a by omega]
           omega)
       (by simp only [sum_const_zero,add_zero,hrb_sum,hL_len];omega) with
       ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
     · rw [hfy,hrb_sum]
       have hfn:ofFn (fun i:Fin L.length => L[i.val]+0 * 1)=List.replicate (c+1) w :=
         ext_getElem (by simp only [List.length_ofFn,length_replicate,hL_len])
           (fun i hi _ => by simp only [getElem_ofFn,List.getElem_replicate,L,zero_mul,add_zero])
       rw [hfn];congr 1;change Multiset.replicate (c+1) w+Multiset.replicate (a - (c+1)) w=Multiset.replicate a w;rw [← replicate_add];congr 1;omega
     · rw [hfz];simp only [sum_const_zero,replicate_zero,add_zero]
       have hfn:ofFn (fun i:Fin L.length => (if i.val=0 then L[i.val]+1 else L[i.val])+rb i * w) =
           u :: List.replicate c v:=by
         refine ext_getElem (by simp [hL_len]) (fun i hi _ => ?_)
         simp only [getElem_ofFn,rb]
         cases i with
         | zero =>
           simp only [↓reduceIte,List.getElem_cons_zero,List.getElem_replicate,L]
           have h1:w+(a - 1 - c * r) * w+(c * r) * w=a * w:=by
             rw [show w+(a - 1 - c * r) * w=(a - c * r) * w by
               rw [show w+(a - 1 - c * r) * w=(1+(a - 1 - c * r)) * w by ring,show 1+(a - 1 - c * r)=a - c * r by omega],
               ← Nat.add_mul,show a - c * r+c * r=a by omega]
           have h2:(c * r) * w=c * v:=by rw [hr];ring
           omega
         | succ j =>
           simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,List.getElem_cons_succ,List.getElem_replicate,L]
           have:w+(r - 1) * w=r * w:=by rw [show w+(r - 1) * w=(1+(r - 1)) * w by ring,show 1+(r - 1)=r by omega]
           rw [mul_comm w r] at hr;omega
       rw [hfn,← cons_coe];rfl
   · let rb:Fin p→ ℕ := fun i => if i.val=0 then 0 else r - 1
     have hrb_s:(∑ i:Fin p,rb i)=(p - 1) * (r - 1):=by
       let i0:Fin p:=⟨0,by omega⟩
       rw [← add_sum_erase _ _ (mem_univ i0)];simp only [rb,i0,↓reduceIte,zero_add]
       have hsum_rb : ∑ j ∈ Finset.univ.erase i0,rb j = ∑ _j ∈ Finset.univ.erase i0,(r - 1) :=
         sum_congr rfl (fun j hj => by have:j.val≠ 0:=fun h => (mem_erase.mp hj).1 (Fin.ext h);dsimp only [rb];exact if_neg this)
       rw [hsum_rb,Finset.sum_const,Finset.card_erase_of_mem (mem_univ _),Finset.card_fin,smul_eq_mul]
     have hused_a:p+(p - 1) * (r - 1)≤ a:=by
       have h1:(p - 1) * (r - 1)+(p - 1)=(p - 1) * r:=by
         rw [show (p - 1) * (r - 1)+(p - 1)=(p - 1) * ((r - 1)+1) by ring,show r - 1+1=r by omega]
       have h2:(p - 1) * r≤ c * r:=Nat.mul_le_mul_right r (by omega)
       omega
     rcases _aw (d:=d) (p:=p) (q:=q) (s:=s) (u:=u) (m:=w) (mw:=w) (mc:=1)
       (B_rem:=Multiset.replicate (a - (p+(p - 1) * (r - 1))) w)
       (C_rem:=Multiset.replicate (c - (p - 1)) v)
       hp3 hpq hd_eq (by omega) (by omega) le_rfl (by nlinarith only [hr,hr1,hvu,hw4]) rb (fun _ => 0) rfl
       (fun x hx => by rw [(mem_replicate.mp hx).2];omega)
       (fun y hy => by rw [(mem_replicate.mp hy).2];omega)
       (by simp only [sum_const_zero,zero_mul,add_zero,hrb_s,sum_replicate,smul_eq_mul]
           have:p * w+(p - 1) * (r - 1) * w+(a - (p+(p - 1) * (r - 1))) * w=a * w:=by
             rw [← Nat.add_mul,← Nat.add_mul,show p+(p - 1) * (r - 1)+(a - (p+(p - 1) * (r - 1)))=a by omega]
           omega)
       (by simp only [sum_const_zero,zero_mul,add_zero,hrb_s,sum_replicate,smul_eq_mul]
           have h1:(p - 1) * w+(p - 1) * (r - 1) * w=(p - 1) * v:=by
             rw [← Nat.add_mul,show (p - 1)+(p - 1) * (r - 1)=(p - 1) * r by
               rw [show (p - 1)+(p - 1) * (r - 1)=(p - 1) * (1+(r - 1)) by ring,show 1+(r - 1)=r by omega],
               mul_assoc,mul_comm r w,← hr]
           have h2:(p - 1) * v+(c - (p - 1)) * v=c * v:=by rw [← Nat.add_mul,show p - 1+(c - (p - 1))=c by omega]
           omega)
       (by simp only [sum_const_zero,add_zero,hrb_s,card_replicate];omega) with
       ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
     · rw [hfy,hrb_s];simp only [zero_mul,add_zero]
       have h1:ofList (ofFn fun _:Fin p => w)=Multiset.replicate p w:=by
         have:ofFn (fun _:Fin p => w)=List.replicate p w:=by apply ext_getElem;simp;intro i hi _;simp
         rw [this];rfl
       rw [h1,← replicate_add,← replicate_add,show p+(p - 1) * (r - 1)+(a - (p+(p - 1) * (r - 1)))=a by omega]
     · rw [hfz];simp only [sum_const_zero,replicate_zero,add_zero]
       have h1:ofList (ofFn fun i:Fin (p - 1) => w+rb ⟨i.val+1,by omega⟩ * w)=Multiset.replicate (p - 1) v:=by
         have hfn:ofFn (fun i:Fin (p - 1) => w+rb ⟨i.val+1,by omega⟩ * w)=List.replicate (p - 1) v:=by
           apply ext_getElem;simp;intro i hi _;simp only [getElem_ofFn,List.getElem_replicate,rb,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte]
           have:w+(r - 1) * w=r * w:=by rw [show w+(r - 1) * w=(1+(r - 1)) * w by ring,show 1+(r - 1)=r by omega]
           rw [mul_comm w r] at hr;omega
         rw [hfn];rfl
       rw [h1,← replicate_add,show p - 1+(c - (p - 1))=c by omega]
 by_cases hdiv:v ∣ w
 · rcases hdiv with ⟨r,hr⟩
   have hr2:2≤ r:=by
     rcases eq_or_lt_of_le (show 1≤ r by nlinarith only [hr,hw4,hv4]) with rfl | hlt
     · rw [mul_one] at hr;exact (hwv_div ⟨1,by omega⟩).elim
     · exact hlt
   have hrc_le:r≤ c - 1:=by
     have h1:((kj+1) * r) * v=(kj+1) * w:=by rw [hr];ring
     have h2:(kj+1) * r≤ kcj:=by nlinarith only [h1,hj_bd.1,hv4]
     have h3:r≤ (kj+1) * r:=Nat.le_mul_of_pos_left r (by omega)
     omega
   exact _bs hp3 hpq hd_eq hw4 hv4 hvu ha3 hc3 hB_sum hC_sum hBC hr hr2 hrc_le
 · exact _br hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3 hB_sum hC_sum hBC hwv_div hdiv

def H1 : Prop :=
 ∀ (d p q s w u a kj : ℕ) (Cp1:Multiset ℕ),
   3≤ p→ p≤ q→ p+q+s=d →
   Even w→ 4≤ w→ Odd u→ 4 < u →
   3≤ a→ 3≤ Cp1.card+1 →
   (∀ y ∈ Cp1,y=4∨y=2)→ 2 ∈ Cp1→ 4 ∈ Cp1 →
   1+a * w=d→ u+4+Cp1.sum=d→ (a+1)+(Cp1.card+2)=p+q →
   kj < a - 1→ (kj+1) * w=((Cp1.sort (· ≤ ·)).take (p - 2 - kj)).sum →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘ4::ₘCp1 ∧
     x * y * z=1∧Transitive x y z

def H2 : Prop :=
 ∀ (d p q s w v u a : ℕ) (Cp1:Multiset ℕ),
   3≤ p→ p≤ q→ p+q+s=d →
   Even w→ 4≤ w→ Even v→ 4≤ v→ Odd u→ v < u →
   3≤ a→ 3≤ Cp1.card+1 →
   (∀ y ∈ Cp1,y=v∨y=v - 2)→ v - 2 ∈ Cp1→ ¬ (v=4∧4 ∈ Cp1) →
   1+a * w=d→ u+v+Cp1.sum=d→ (a+1)+(Cp1.card+2)=p+q →
   (Cp1.card+2≤ p→ 2+(p - 1 - (Cp1.card+1)) * w≤ (v - 1)+Cp1.sum) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate a w ∧
     fullCycleType z=u::ₘv::ₘCp1 ∧
     x * y * z=1∧Transitive x y z

def H3 : Prop :=
 ∀ (d p q s w v u c kj : ℕ) (Bp0:Multiset ℕ),
   3≤ p→ p≤ q→ p+q+s=d →
   Even w→ 4≤ w→ Even v→ 4≤ v→ Odd u→ v < u →
   3≤ Bp0.card+1→ 3≤ c →
   (∀ x ∈ Bp0,x=w∨x=w - 2)→ w - 2 ∈ Bp0 →
   1+w+Bp0.sum=d→ u+c * v=d→ (Bp0.card+2)+(c+1)=p+q →
   kj < Bp0.card→ 1≤ p - 2 - kj→ p - 2 - kj≤ c - 1 →
   w+((Bp0.sort (· ≤ ·)).drop ((Bp0.sort (· ≤ ·)).length - kj)).sum < 1+(p - 2 - kj) * v →
   (v - 1)+(p - 2 - kj - 1) * v < 2+((Bp0.sort (· ≤ ·)).take (kj+1)).sum →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=u::ₘMultiset.replicate c v ∧
     x * y * z=1∧Transitive x y z

theorem main :
   H1→ H2→ H3→ OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2:=by
 intro h1 h2 h3 d p q s w v u Bp0 Cp1 hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu
   hBp_ev hCp_ev ha3 hc3 hB_sum hC_sum hBC
 set a:=Bp0.card+1;set c:=Cp1.card+1
 set Lb:=Bp0.sort (· ≤ ·);set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=a - 1:=by simp [Lb,a]
 have hLc_len:Lc.length=c - 1:=by simp [Lc,c]
 have hLb_coe:(Lb:Multiset ℕ)=Bp0:=sort_eq Bp0 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp1:=sort_eq Cp1 (· ≤ ·)
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2.1
 have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2.1
 have hLb_sum:1+w+(0:Multiset ℕ).sum+Lb.sum=d:=by rw [sum_zero,add_zero,← sum_coe,hLb_coe];exact hB_sum
 have hLc_sum:v+({u}:Multiset ℕ).sum+Lc.sum=d:=by rw [sum_singleton,← sum_coe,hLc_coe];omega
 have hP_hi :
     (1+_g Lc (p - 2 - min Lb.length (p - 2))≤ w+_f Lb (min Lb.length (p - 2))) ∧
     (p≤ w+_f Lb (min Lb.length (p - 2))) ∧
     (1+_g Lc (p - 2 - min Lb.length (p - 2))≤ d - q):=by
   by_cases hhiB:p - 2≤ Lb.length
   · have hmin:min Lb.length (p - 2)=p - 2:=Nat.min_eq_right hhiB;rw [hmin,Nat.sub_self];simp only [_g,List.take_zero,List.sum_nil];have h2':=_t hLb2 (k:=p - 2) hhiB;omega
   · have hmin:min Lb.length (p - 2)=Lb.length:=Nat.min_eq_left (by omega)
     rw [hmin]
     have hmax_all:_f Lb Lb.length=Lb.sum:=by simp [_f]
     have hcomp:=_l Lc (k:=p - 2 - Lb.length) (by omega)
     have hrem:Lc.length - (p - 2 - Lb.length)=q - 2:=by omega
     rw [hrem] at hcomp
     have h2c:=_t hLc2 (k:=q - 2) (by omega)
     have h2b:=_at hLb2
     have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
     have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
     omega
 by_cases hQ_lo :
     (2+_g Lb (max 0 (p - 2 - Lc.length))≤ (v - 1)+_f Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_g Lb (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_f Lc (p - 2 - max 0 (p - 2 - Lc.length)))
 · rcases _aW (B_res:=0) (C_res:={u}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
     (by omega) (by omega) (by omega) (by simp;omega)
     (fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2)
     (fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2)
     hLb_sum hLc_sum (by simp;omega) (by simp;omega) hP_hi hQ_lo with
     ⟨k,hk1,hk2,hk3,hov⟩ | ⟨kj,hkj_lt,hkcj_pos,hkcj_le,hjp,hjq⟩
   · rw [cons_swap u v Cp1]
     simpa using _ag (B_res:=0) (C_res:={u}) (Bp:=Bp0) (Cp:=Cp1) (k:=k)
       hp3 (by omega) hd_eq hw_ev hw4 hv_ev hv4 hu_odd (by omega) (Or.inr ⟨rfl,rfl⟩)
       hBp_ev hCp_ev (by simpa using hB_sum) (by simp;omega) (by simp;omega) (by omega) hk2 (by omega) hov
   · rcases _be hsort_b hsort_c hw_ev hv_ev
       (fun x hx => ⟨(hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).1,(hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2.2⟩)
       (fun y hy => ⟨(hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).1,(hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2.2⟩)
       hkj_lt hkcj_pos hkcj_le hjp hjq with ⟨hLb_w,hLc_sub⟩ | ⟨hLc_v,hLb_sub⟩
     · have hBp_const:Bp0=Multiset.replicate (a - 1) w:=by
         apply eq_replicate.mpr;refine ⟨by omega,fun x hx => hLb_w x ((mem_sort (· ≤ ·)).mpr hx)⟩
       have hB_const:w::ₘBp0=Multiset.replicate a w:=by
         rw [hBp_const,← replicate_succ,show a - 1+1=a by omega]
       have hB_sum_eq:1+a * w=d:=by
         have:=congrArg Multiset.sum hB_const;rw [sum_cons,sum_replicate,smul_eq_mul] at this;omega
       have hLb_rep:Lb=List.replicate (a - 1) w:=by
         apply eq_replicate_iff.mpr;refine ⟨hLb_len,fun x hx => hLb_w x hx⟩
       have hQ_lo_w:Cp1.card+2≤ p→ 2+(p - 1 - (Cp1.card+1)) * w≤ (v - 1)+Cp1.sum:=fun hle => by
         have h1':=hQ_lo.1
         have hmax_lo:max 0 (p - 2 - Lc.length)=p - 1 - c:=by omega
         rw [hmax_lo,show p - 2 - (p - 1 - c)=Lc.length by omega,hLb_rep] at h1'
         have hmax_all:_f Lc Lc.length=Cp1.sum:=by simp [_f,← sum_coe,hLc_coe]
         rw [hmax_all] at h1'
         simp only [_g,List.take_replicate,List.sum_replicate,smul_eq_mul,
           Nat.min_eq_left (by omega:p - 1 - c≤ a - 1)] at h1'
         exact h1'
       by_cases hC_nc:v - 2 ∈ Cp1
       · rw [hB_const]
         by_cases hv4_in:v=4∧4 ∈ Cp1
         · rcases hv4_in with ⟨rfl,h4in⟩
           have hmaxB_j:_f Lb kj=kj * w:=by
             simp only [_f,hLb_rep,length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul,
               show a - 1 - (a - 1 - kj)=kj by omega]
           have hminB_j:_g Lb (kj+1)=(kj+1) * w:=by
             simp only [_g,hLb_rep,List.take_replicate,List.sum_replicate,smul_eq_mul,
               Nat.min_eq_left (by omega:kj+1≤ a - 1)]
           rw [hmaxB_j] at hjp;rw [hminB_j] at hjq
           have hlist_ev_s : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
             induction L with
             | nil => intro _;exact ⟨0,rfl⟩
             | cons x t ih => intro h;rw [List.sum_cons];exact (h x (by simp)).add (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
           have hminC_ev:Even (_g Lc (p - 2 - kj)):=hlist_ev_s _ (fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))).1)
           have hmaxC_ev:Even (_f Lc (p - 2 - kj - 1)):=hlist_ev_s _ (fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1)
           have hLc0:Lc[0]'(by omega)=2:=by
             have hmem:2 ∈ Lc:=(mem_sort (· ≤ ·)).mpr hC_nc
             rcases List.getElem_of_mem hmem with ⟨i,hi,hi_eq⟩;have hi':i < Lc.length:=hi
             have hle:Lc[0]'(by omega)≤ 2:=by
               by_cases hi0:i=0;subst hi0;rw [hi_eq]
               exact hi_eq ▸ List.pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi' (by omega)
             have hge:2≤ Lc[0]'(by omega):=hLc2 _ (getElem_mem (by omega))
             omega
           have hstep_c:_g Lc (p - 2 - kj)≤ 2+_f Lc (p - 2 - kj - 1):=by
             have h:=_K hsort_c (k:=p - 2 - kj - 1) (by omega)
             rw [show p - 2 - kj - 1+1=p - 2 - kj by omega,hLc0] at h;exact h
           have hj_eq:(kj+1) * w=_g Lc (p - 2 - kj):=by
             have hkw_ev:Even ((kj+1) * w):=Even.mul_left hw_ev (kj+1)
             have h1':(kj+1) * w=w+kj * w:=by ring
             rcases hkw_ev with ⟨r1,hr1⟩;rcases hminC_ev with ⟨r2,hr2⟩;rcases hmaxC_ev with ⟨r3,hr3⟩;omega
           exact h1 d p q s w u a kj Cp1 hp3 hpq hd_eq hw_ev hw4 hu_odd hvu ha3 hc3
             (fun y hy => hLc_sub y ((mem_sort (· ≤ ·)).mpr hy)) hC_nc h4in hB_sum_eq hC_sum (by omega) (by omega) hj_eq
         · exact h2 d p q s w v u a Cp1 hp3 hpq hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
             (fun y hy => hLc_sub y ((mem_sort (· ≤ ·)).mpr hy)) hC_nc hv4_in hB_sum_eq hC_sum (by omega) hQ_lo_w
       · have hCp_const:Cp1=Multiset.replicate (c - 1) v:=by
           apply eq_replicate.mpr
           refine ⟨by omega,fun y hy => (hLc_sub y ((mem_sort (· ≤ ·)).mpr hy)).resolve_right (fun h => hC_nc (h ▸ hy))⟩
         have hC_const:v::ₘCp1=Multiset.replicate c v:=by
           rw [hCp_const,← replicate_succ,show c - 1+1=c by omega]
         rw [hB_const,hC_const]
         exact _bg hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3 hB_sum_eq
           (by have:=congrArg Multiset.sum hC_const;rw [sum_cons,sum_replicate,smul_eq_mul] at this;omega)
           (by omega) kj (by omega) hkcj_pos (by omega)
           (by simpa [Lb,Lc,hBp_const,hCp_const] using hjp) (by simpa [Lb,Lc,hBp_const,hCp_const] using hjq)
     · have hCp_const:Cp1=Multiset.replicate (c - 1) v:=by
         apply eq_replicate.mpr;refine ⟨by omega,fun y hy => hLc_v y ((mem_sort (· ≤ ·)).mpr hy)⟩
       have hC_const:v::ₘCp1=Multiset.replicate c v:=by
         rw [hCp_const,← replicate_succ,show c - 1+1=c by omega]
       have hC_sum_eq:u+c * v=d:=by
         have:=congrArg Multiset.sum hC_const;rw [sum_cons,sum_replicate,smul_eq_mul] at this;omega
       by_cases hB_nc:w - 2 ∈ Bp0
       · have hLc_rep:Lc=List.replicate (c - 1) v:=by
           apply eq_replicate_iff.mpr;refine ⟨hLc_len,fun y hy => hLc_v y hy⟩
         have hminC_j:_g Lc (p - 2 - kj)=(p - 2 - kj) * v:=by
           simp only [_g,hLc_rep,List.take_replicate,List.sum_replicate,smul_eq_mul,
             Nat.min_eq_left (by omega:p - 2 - kj≤ c - 1)]
         have hmaxC_j:_f Lc (p - 2 - kj - 1)=(p - 2 - kj - 1) * v:=by
           simp only [_f,hLc_rep,length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul,
             show c - 1 - (c - 1 - (p - 2 - kj - 1))=p - 2 - kj - 1 by omega]
         rw [hC_const]
         exact h3 d p q s w v u c kj Bp0 hp3 hpq hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
           (fun x hx => hLb_sub x ((mem_sort (· ≤ ·)).mpr hx)) hB_nc hB_sum hC_sum_eq hBC
           (by omega) hkcj_pos (by omega) (by rw [hminC_j] at hjp;exact hjp) (by rw [hmaxC_j] at hjq;exact hjq)
       · have hBp_const:Bp0=Multiset.replicate (a - 1) w:=by
           apply eq_replicate.mpr
           refine ⟨by omega,fun x hx => (hLb_sub x ((mem_sort (· ≤ ·)).mpr hx)).resolve_right (fun h => hB_nc (h ▸ hx))⟩
         have hB_const:w::ₘBp0=Multiset.replicate a w:=by
           rw [hBp_const,← replicate_succ,show a - 1+1=a by omega]
         rw [hB_const,hC_const]
         exact _bg hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu ha3 hc3
           (by have:=congrArg Multiset.sum hB_const;rw [sum_cons,sum_replicate,smul_eq_mul] at this;omega)
           hC_sum_eq (by omega) kj (by omega) hkcj_pos (by omega)
           (by simpa [Lb,Lc,hBp_const,hCp_const] using hjp) (by simpa [Lb,Lc,hBp_const,hCp_const] using hjq)
 · exact _bH hp3 hpq hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu hBp_ev hCp_ev ha3 hc3 hB_sum hC_sum hBC hQ_lo

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
