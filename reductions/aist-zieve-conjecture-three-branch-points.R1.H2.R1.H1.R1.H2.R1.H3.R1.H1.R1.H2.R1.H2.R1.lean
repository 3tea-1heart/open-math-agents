import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234
--
-- Lossless 2-way terminal reduction of H2 (genus-0 single-leaf r = 2, all max >= 3,
-- odd(B) + odd(C) <= 2). Inside H2.R1 we unpack {A, B, C} = {a, b, c}, split by parity of d
-- (Case A: Even d, unique odd u in B\{1}; Case B: Odd d, unique odd u in C), discharge all
-- star-peels (star_peel_at_v_gen / star_peel_at_w_gen), and unconditionally prove four of the
-- six regimes directly: A_u2b (Beven = {2^b}), B_u2c (Ceven = {2^c}), A1a (u < w), and
-- B1a (u < v). Splits the remaining large-odd-anchor regimes into two clean unpacked children:
-- H1 (Case A1b): Even d, 4 <= w < u, non-star-peel.
-- H2 (Case B1b): Odd d, 4 <= v < u.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_erase_add_one card_erase_of_mem card_pos card_replicate card_singleton card_zero coe_add coe_card coe_eq_coe coe_singleton cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_pos eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on insert_eq_cons le_sum_of_mem length_sort map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_sort ofList pair_comm pairwise_sort replicate_add replicate_succ singleton_add singleton_ne_zero sort_eq sum_add sum_coe sum_cons sum_erase sum_replicate sum_singleton sum_zero)
open List (ext_getElem getElem_drop getElem_mem getElem_of_mem length_drop length_take mem_of_mem_drop mem_of_mem_take ofFn pairwise_iff_getElem sum_append sum_nil take_append_drop take_succ_eq_append_getElem take_zero)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_range mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aN {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bk {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _an {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _Y {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _b {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _ae {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ao {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _b hxb;have h2:c.card * x≤ d:=hcsum ▸ _b hxc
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

private lemma _B {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _u {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _w (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _q (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_w,_w,cons_swap]

private lemma _bL {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _ak {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private def _bU (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _a (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _d (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _I {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _ax {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_a L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_a]
 | cons a t ih =>
   cases k with
   | zero => simp [_a]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_a] using ih hk'
     rw [_a,List.take_succ_cons,List.sum_cons,← hih]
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

private lemma _b7 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _d L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_ax (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_a,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_ax (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (take_append_drop (L.length - k) L);rw [sum_append] at htd;rw [_a] at hsum;rw [_d];omega

private lemma _aW {n k : ℕ} (hk:k≤ n) :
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

private lemma _aV {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aW (by omega:n - k≤ n)] at h
 omega

private lemma _bq {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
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
     have:=_aV (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aV hk,hcard]))

private lemma _al {L:List ℕ} (S:Finset (Fin L.length)) :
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

private lemma _b8 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bU G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_a L k≤ B) (hmax_ge:A≤ _d L k)
   (hstep:A≤ _a L k∨_d L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _al (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aW hk],by rw [hsum,_ax hk];exact hlo,
     by rw [hsum,_ax hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _al (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aV hk],by rw [hsum,_b7 hk];exact hmax_ge,
     by rw [hsum,_b7 hk];exact hhi⟩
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
           have:=hmax_ge;simp [_d] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_b7 hk] at hge;exact hge hmax_ge
         rcases _bq hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases hwalk (k * L.length) S0 (_aW hk) (by rw [_ax hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _al (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _e (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _a L k+_d L (L.length - k)=L.sum:=by
 rw [_a,_d,show L.length - (L.length - k)=k by omega,
   ← sum_append,take_append_drop]

private lemma _b1 (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_a L j≤ _a L k:=by
 rw [_a,_a]
 have h:(L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (take_append_drop j (L.take k));rw [sum_append] at this;omega

private lemma _ar (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_d L j≤ _d L k:=by
 rw [_d,_d]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [sum_append] at this;omega

private lemma _v {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _a L k≤ _d L k:=by
 have h1:_a L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_a]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply ext_getElem
     · simp [length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_d L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_d]
   have hd:L.drop (L.length - k)=(List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega)):=by
     apply ext_getElem
     · simp [length_drop];omega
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
   exact _I hsort (by omega) (by omega))

private lemma _bX {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   L.length * _a L k≤ k * L.sum:=by
 by_cases hk0:k=0
 · subst hk0;simp [_a]
 · by_cases hkl:k=L.length
   · subst hkl;simp [_a]
   · set A:=L.take k;set B:=L.drop k
     have hAlen:A.length=k:=by simp [A,length_take,Nat.min_eq_left hk]
     have hBlen:B.length=L.length - k:=by simp [B,length_drop]
     have hAB:A.sum+B.sum=L.sum:=by
       rw [← sum_append,take_append_drop]
     have hle : ∀ a ∈ A,∀ b ∈ B,a≤ b:=by
       intro a ha b hb;rcases getElem_of_mem ha with ⟨i,hi,rfl⟩;rcases getElem_of_mem hb with ⟨j,hj,rfl⟩
       have h1:A[i]=L[i]'(by omega):=List.getElem_take
       have h2:B[j]=L[k+j]'(by omega):=getElem_drop
       rw [h1,h2]
       exact _I hsort (by omega) (by omega)
     have hmid:L[k - 1]'(by omega) ∈ A∧(∀ a ∈ A,a≤ L[k - 1]'(by omega)) ∧
         (∀ b ∈ B,L[k - 1]'(by omega)≤ b):=by
       refine ⟨?_,?_,?_⟩
       · have:A[k - 1]'(by omega)=L[k - 1]'(by omega):=List.getElem_take
         rw [← this];exact getElem_mem (by omega)
       · intro a ha;rcases getElem_of_mem ha with ⟨i,hi,rfl⟩;rw [List.getElem_take]
         exact _I hsort (by omega) (by omega)
       · intro b hb;rcases getElem_of_mem hb with ⟨j,hj,rfl⟩;rw [getElem_drop]
         exact _I hsort (by omega) (by omega)
     have hlist_le : ∀ (l:List ℕ) (m : ℕ),(∀ x ∈ l,x≤ m)→ l.sum≤ l.length * m:=by
       intro l m hm;induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
         have:=hm x (by simp);have:=ih (fun y hy => hm y (by simp [hy]));omega
     have hlist_ge : ∀ (l:List ℕ) (m : ℕ),(∀ x ∈ l,m≤ x)→ l.length * m≤ l.sum:=by
       intro l m hm;induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
         have:=hm x (by simp);have:=ih (fun y hy => hm y (by simp [hy]));omega
     have hA_le:=hlist_le A (L[k - 1]'(by omega)) hmid.2.1
     have hB_ge:=hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
     rw [hAlen] at hA_le;rw [hBlen] at hB_ge
     have hcross:(L.length - k) * A.sum≤ k * B.sum:=by
       calc (L.length - k) * A.sum
           ≤ (L.length - k) * (k * L[k - 1]'(by omega)):=Nat.mul_le_mul_left _ hA_le
         _=k * ((L.length - k) * L[k - 1]'(by omega)):=by ring
         _≤ k * B.sum:=Nat.mul_le_mul_left _ hB_ge
     have hlen:L.length=(L.length - k)+k:=by omega
     change L.length * A.sum≤ k * L.sum
     calc L.length * A.sum
         = (L.length - k+k) * A.sum:=by rw [← hlen]
       _=(L.length - k) * A.sum+k * A.sum:=Nat.add_mul _ _ _
       _≤ k * B.sum+k * A.sum:=Nat.add_le_add_right hcross _
       _=k * (A.sum+B.sum):=by ring
       _=k * L.sum:=by rw [hAB]

private lemma _bB {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   k * L.sum≤ L.length * _d L k:=by
 have h1:=_bX hsort (show L.length - k≤ L.length by omega)
 have h2:=_e L (show L.length - k≤ L.length by omega)
 rw [show L.length - (L.length - k)=k by omega] at h2
 have hlen:L.length=(L.length - k)+k:=by omega
 nlinarith only [h1,h2,hlen]

private lemma _c2 {lo hi : ℕ} (hlohi:lo≤ hi)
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

private lemma _as {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk:k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _a L (k+1)≤ _d L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha:a≤ w:=hle a (by simp)
   have hk':k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort:t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin:_a (a :: t) (k+1)=a+_a t k:=by simp [_a]
   have hmax:_d (a :: t) k=_d t k:=by
     rw [_d,_d,List.length_cons]
     have hpos:t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_v ht_sort hk';omega

private lemma _o {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _d L k:=by
 have haux : ∀ (l:List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
   intro l hl
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.length_cons,List.sum_cons]
     have ha:=hl a (by simp)
     have ht:=ih (fun x hx => hl x (by simp [hx]))
     omega
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (mem_of_mem_drop hx))
 rw [length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _aF {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _bv {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _a L (k+1)≤ _d L k+L[0]'(by omega):=by
 have htake:L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_a,htake,List.sum_cons,_d]
 suffices h:((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1:((L.tail).take k).length=k:=by
   rw [length_take,List.length_tail];omega
 have hlen2:(L.drop (L.length - k)).length=k:=by
   rw [length_drop];omega
 apply _aF (by omega)
 intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,getElem_drop]
 exact _I hsort (by omega) (by omega)

private lemma _b5 {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k1 k2 : ℕ} (hsum_k:k1+k2+1=L.length) :
   _a L (k1+1)+_a L (k2+1)≤ L.sum+L[0]'(by omega):=by
 have hk1_lt:k1 < L.length:=by omega
 have htake1:_a L (k1+1)=_a L k1+L[k1]'hk1_lt:=by
   rw [_a,_a,take_succ_eq_append_getElem hk1_lt,sum_append,List.sum_singleton]
 have hcompl:_a L k1+_d L (k2+1)=L.sum:=by
   have h:=_e L (k:=k1) (by omega)
   rwa [show L.length - k1=k2+1 by omega] at h
 have hstep:_a L (k2+1)+L[k1]'hk1_lt≤ _d L (k2+1)+L[0]'(by omega):=by
   rw [_a,_d,show L.length - (k2+1)=k1 by omega]
   have hA:L.take (k2+1)=L[0]'(by omega) :: (L.tail).take k2:=by
     cases L with
     | nil => simp at hk1_lt
     | cons a t => simp
   have hB:L.drop k1=L[k1]'hk1_lt :: L.drop (k1+1):=by
     rw [List.drop_eq_getElem_cons hk1_lt]
   rw [hA,hB,List.sum_cons,List.sum_cons]
   suffices h:((L.tail).take k2).sum≤ (L.drop (k1+1)).sum by omega
   have hlen1:((L.tail).take k2).length=k2:=by
     rw [length_take,List.length_tail];omega
   have hlen2:(L.drop (k1+1)).length=k2:=by
     rw [length_drop];omega
   apply _aF (by omega)
   intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,getElem_drop]
   exact _I hsort (by omega) (by omega)
 omega

private lemma _A {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _a L k:=by
 have hlen:(L.take k).length=k:=by rw [length_take,Nat.min_eq_left hk]
 have htake2 : ∀ x ∈ L.take k,2≤ x:=fun x hx => h2 x (mem_of_mem_take hx)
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

private noncomputable def _U {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_U p a).card

private lemma _t {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _U p a↔p.SameCycle a x:=by
 classical
 simp [_U]

private lemma _bK {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _U p a :=
 _t.mpr (SameCycle.refl p a)

private lemma _br {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_U p a=_U p b:=by
 ext x
 simp only [_t];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b6 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_U p a) (_U p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_t.mp ha).trans (_t.mp hb).symm)

private lemma _ba {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_U p a={a}:=by
 ext x
 simp only [_t,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ai {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_U p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_t,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bV {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bK p a⟩

private lemma _P {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ai hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_ba h]

private lemma _af {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ai h]

private lemma _g {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_br h]

private lemma _a7 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_U p⁻¹ a=_U p a:=by
   ext x
   simp only [_t]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _ap {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _z {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _O {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _K {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _r {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _C {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_O p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_O p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_z p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_z p]
       exact _K h1
   exact _K (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_z p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_z p]
       exact (_K h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_z p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _K (by rw [hstep b n hr,hn])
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

private lemma _aH {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_K rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _K hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _K (by rw [hpow n,hn])

private lemma _n {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_z p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_C p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_C p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_z p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aH p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aX {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_U (swap a b * p) a=_U p a ∪ _U p b:=by
   ext x
   simp only [_t,mem_union];exact _C p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b6 hab)]

private lemma _a8 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_U (p * swap a b) a=_U p a ∪ _U p b:=by
   ext x
   simp only [_t,mem_union];exact _n p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b6 hab)]

private lemma _bi {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_U (swap a b * p) x=_U p x:=by
   ext y
   simp only [_t];exact _aH p ha hb
 simp [oL,horb]

private lemma _aB {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_U (p * swap a b) x=_U p x:=by
   ext y
   simp only [_t];exact _a1 p ha hb
 simp [oL,horb]

private def _m {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _N {m : ℕ} (p:Perm (Fin m)):_m p 0=0:=rfl

private lemma _H {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _m p i.succ=(p i).succ:=rfl

private lemma _bE {m : ℕ}:_m (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bc {m : ℕ} (p q:Perm (Fin m)):_m (p * q)=_m p * _m q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _c3 {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _m (p ^ k)=(_m p) ^ k:=by
 induction k with
 | zero => exact _bE
 | succ k ih => rw [pow_succ,pow_succ,_bc,ih]

private lemma _F {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_m p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _c3,_H] at hk;exact _K (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _K (by rw [← _c3,_H,hk])

private lemma _s {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_m p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_N p);exact Fin.succ_ne_zero i this.symm

private lemma _bd {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_m p)⁻¹ = _m p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_N]
   · rw [Perm.inv_eq_iff_eq];simp [_H]
 have hpow : ∀ n : ℤ,(_m p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _H,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_H,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _M {m : ℕ} (p:Perm (Fin m)):oL (_m p) 0=1 :=
 (_P (_m p) 0).mpr (_N p)

private lemma _D {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_m p) i.succ=oL p i:=by
 have hbij:_U (_m p) i.succ=(_U p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_t,_s]
   · simp only [_t,mem_image,_F,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bM {m : ℕ} (p:Perm (Fin m)) :
   (_m p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_m p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_N]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_H]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _G {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_m p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_m p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_H]
 have hqu:q u.succ=0:=by simp [q,t,_N]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_H]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_z] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _ad {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _m p)⁻¹ = _m p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _r,hinv_eq,_G,_r]

private def _f {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _V {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _f p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_f]

private lemma _a5 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _f p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_f]

private lemma _bj {d₁ d₂ : ℕ} :
   _f (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_f]

private lemma _b4 {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _f (p₁ * q₁) (p₂ * q₂)=_f p₁ p₂ * _f q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_f]

private lemma _aj {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_f p₁ p₂)⁻¹ = _f p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _b4,mul_inv_cancel,mul_inv_cancel,_bj])).symm

private lemma _aY {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_f p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_V,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aj,_V,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bn {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_f p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a5,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aj,_a5,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aS {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_f p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aY] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aY p₁ p₂ k a⟩

private lemma _aT {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_f p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bn] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bn p₁ p₂ k a⟩

private lemma _p {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_f p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aY] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _a0 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_f p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_U (_f p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_U p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image,_aS];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc (_p p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _ag {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_f p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_U (_f p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_U p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_p p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_t,mem_image,_aT];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _be {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _k {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _a6 {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _l {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aC {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _at {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_k,hx],by rw [_k,hz],
   by rw [_k,hy],?_,?_⟩
 · have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2:z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact hsub hg

private lemma _ac {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_z p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_z p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_z p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_z p]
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
 have horb_q:_U q a=_U p a ∪ _U p b:=by
   ext x
   simp only [_t,mem_union];exact _C p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_C p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _ai hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_b6 hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_C p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_C p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_C p hab (p x)).mp h with h1 | h2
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_P p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_af hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_ap q;have hple:=_ap p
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

private lemma _S {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_be];exact _ac p hab

private lemma _aP {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_P p u).mpr hpu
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
   have horb:_U p u=Finset.univ:=by
     ext x
     simp only [_t,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _aJ {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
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
   · have hou:oL p u=1:=(_P p u).mpr hpu
     have hge2:1 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_P p v).mpr hv_mem⟩
   · have hge1:0 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_P p v).mpr hv_mem⟩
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
   · have hpu:p u≠ u:=fun h1 => by have:=(_P p u).mpr h1;omega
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
     · rw [_af hpv,hcv,hc_mem.2]
   · have hge1:1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have hk_mem:k ∈ p.cycleType:=count_pos.mp (by omega)
     rw [hct_def,mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov:oL p v=k:=by rw [_af hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_g hsc,hov]),hov⟩

private lemma _R {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_m p)=fullCycleType p+{1}:=by
 have hle:=_ap p;simp only [fullCycleType,_bM]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _E {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bV p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_P,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aN];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_P p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _af hu_ne];exact ho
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
       rw [_af hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _h {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _E];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _by {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_E p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _c4 {d : ℕ} {a:Multiset ℕ} (ha:Branch d a)
   (hr2:(a.filter (2≤ ·)).card=2) :
   ∃ p q : ℕ,2≤ p∧p≤ q∧a=p::ₘq::ₘMultiset.replicate (a.count 1) 1:=by
 have hne:a.filter (2≤ ·)≠ 0:=card_pos.mp (by omega)
 rcases _an hne with ⟨p,hp_f,hp_le⟩
 have her_card:((a.filter (2≤ ·)).erase p).card=1:=by
   rw [card_erase_of_mem hp_f,hr2];rfl
 rcases card_eq_one.mp her_card with ⟨q,hq_er⟩
 have hfilt_eq:a.filter (2≤ ·)=p::ₘ{q}:=by
   rw [← cons_erase hp_f,hq_er]
 have hq_f:q ∈ a.filter (2≤ ·):=by rw [hfilt_eq];simp
 have ha_lt2:a.filter (fun x => ¬ 2≤ x)=Multiset.replicate (a.count 1) 1:=by
   ext x;rw [Multiset.count_filter,Multiset.count_replicate]
   by_cases hx1:x=1
   · subst hx1;simp
   · simp only [if_neg (Ne.symm hx1)]
     split_ifs with h
     · rfl
     · exact count_eq_zero.mpr (fun hm => by have:=ha.1 x hm;omega)
 refine ⟨p,q,(Multiset.mem_filter.mp hp_f).2,hp_le q hq_f,?_⟩
 have h1:=Multiset.filter_add_not (2≤ ·) a
 rw [hfilt_eq,ha_lt2] at h1
 conv_lhs => rw [← h1]
 simp only [← singleton_add];abel

private lemma _a2 {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=b∧fullCycleType y=c∧fullCycleType z=a ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hxyz':y * z * x=1:=by
   calc y * z * x=x⁻¹ * (x * y * z) * x:=by group
     _=1:=by rw [hxyz];group
 have htr':Transitive y z x:=by
   have hset:({x,y,z}:Set (Perm (Fin d)))={y,z,x}:=by
     ext g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hset ▸ hg,hgi⟩
 exact ⟨y,z,x,hfy,hfz,hfx,hxyz',htr'⟩

private lemma _Z {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_f p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_E,_E,_E]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_f p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a0]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_ag]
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

private lemma _bl {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_f x₁ x₂ * swap j₁ j₂) * (_f y₁ y₂ * swap i₁ i₂) * _f z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _f y₁ y₂ = _f y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_V]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a5 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_V]
   | inr b =>
     simp only [Perm.mul_apply,_a5]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_V y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a5]
 calc (_f x₁ x₂ * swap j₁ j₂) * (_f y₁ y₂ * swap i₁ i₂) * _f z₁ z₂
     = _f x₁ x₂ * (swap j₁ j₂ * _f y₁ y₂) * swap i₁ i₂ * _f z₁ z₂ := by group
   _=_f x₁ x₂ * (_f y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _f z₁ z₂ := by rw [hcomm]
   _=_f x₁ x₂ * _f y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _f z₁ z₂ := by group
   _=_f x₁ x₂ * _f y₁ y₂ * _f z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_f (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_b4,_b4]
   _=1:=by rw [hxyz₁,hxyz₂,_bj]

private lemma _bm {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_f x₁ x₂ * swap j₁ j₂) (_f y₁ y₂ * swap i₁ i₂) (_f z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_bl hxyz₁ hxyz₂ u₁ u₂;rw [_l hxyz'];set y':=_f y₁ y₂ * swap i₁ i₂;set z':=_f z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_f y₁ y₂).SameCycle i₁ i₂ := _p y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_f y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_f y₁ y₂).SameCycle i₁ a
     · have hb1:(_f y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_n (_f y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_n (_f y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_f y₁ y₂).SameCycle i₂ a
       · have hb2:(_f y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_n (_f y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_n (_f y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_a1 (_f y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_l hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aS y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_V z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_z] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_l hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aT y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a5 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_z] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _f y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a5]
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

private lemma _c5 {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_m x * ty;let y':=_m y * t;let z':=_m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_m y * t=ty * _m y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_N,_H]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_N,_H]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_H,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * ty * (_m y * t) * _m z:=rfl
     _=_m x * ty * (ty * _m y) * _m z:=by rw [hty_conj]
     _=_m x * (ty * ty) * _m y * _m z:=by group
     _=_m x * _m y * _m z:=by simp [ty]
     _=_m (x * y * z):=by rw [← _bc,← _bc]
     _=1:=by rw [hxyz,_bE]
 have htr':Transitive x' y' z':=by
   rw [_l hmul];have htr_yz:=(_l hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_H]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_N,_H]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_H]⟩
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
       rw [← h',_O g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have hny : ¬ (_m y).SameCycle u.succ 0:=_s y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_S (_m x) hnx;rw [_R,_D,_M] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_S (_m y) hny;rw [_R,_D,_M] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_R z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_n (_m y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _g hy_sc0,_a8 (_m y) hny,_D,_M]
 have hoL_z0:oL z' 0=1:=_M z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_F y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_aB (_m y) h1 h2,_D],fun hsc => ?_⟩
   rcases (_n (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m y).SameCycle u.succ e.succ:=(_F y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_n (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_a8 (_m y) hny,_D,_M,
     _g hse]
 · intro e;exact ⟨_D z e,fun f => _F z e f⟩

private lemma _bx {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_m x * ty;let y':=_m y;let z':=t * _m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _m y=_m y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_N,_H]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_N,_H]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_H,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * (ty * _m y) * (t * _m z):=by simp [x',y',z',mul_assoc]
     _=_m x * (_m y * t) * (t * _m z):=by rw [hty_conj]
     _=_m x * _m y * (t * t) * _m z:=by group
     _=_m x * _m y * _m z:=by simp [t]
     _=_m (x * y * z):=by rw [← _bc,← _bc]
     _=1:=by rw [hxyz,_bE]
 have htr':Transitive x' y' z':=by
   rw [_l hmul];have htr_yz:=(_l hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_N]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_H,_N,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_H,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_O g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have hnz : ¬ (_m z).SameCycle u.succ 0:=_s z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_S (_m x) hnx;rw [_R,_D,_M] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_R y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ac (_m z) hnz;rw [_R,_D,_M] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_C (_m z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_M y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _g hz_sc0,_aX (_m z) hnz,_D,_M]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_F z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_bi (_m z) h1 h2,_D],fun hsc => ?_⟩
   rcases (_C (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m z).SameCycle u.succ e.succ:=(_F z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_C (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_aX (_m z) hnz,_D,_M,
     _g hse]
 · intro e;exact ⟨_D y e,fun f => _F y e f⟩

private lemma _bT {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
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
   calc x' * y' * z'=t * _m x * (t * t) * _m y * _m z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_m x * _m y * _m z) * t:=by simp [t,mul_assoc]
     _=t * _m (x * y * z) * t:=by rw [← _bc,← _bc]
     _=1:=by rw [hxyz,_bE,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_l hmul];have htr_yz:=(_l hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_N]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_H,_N,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_H,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_N,_H]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_H]⟩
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
       rw [← h',_O g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_m y).SameCycle u.succ 0:=_s y u;have hnz : ¬ (_m z).SameCycle u.succ 0:=_s z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _m x * t⁻¹ by rw [← htinv],_be,_R]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ac (_m y) hny;rw [_R,_D,_M] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_S (_m z) hnz;rw [_R,_D,_M] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_F y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_bi (_m y) h1 h2,_D],fun hsc => ?_⟩
   rcases (_C (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m y).SameCycle u.succ e.succ:=(_F y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_C (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_aX (_m y) hny,_D,_M,
     _g hse]
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_F z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_aB (_m z) h1 h2,_D],fun hsc => ?_⟩
   rcases (_n (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m z).SameCycle u.succ e.succ:=(_F z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_n (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_a8 (_m z) hnz,_D,_M,
     _g hse]

private def _i (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a3 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_i d b c):_i d' b c:=by
 subst h;exact ht

private lemma _J {d : ℕ} {b c:Multiset ℕ}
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
   intro w;rw [_r,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_t];exact _r x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_k,hfx,add_comm]
 · rw [_k,hfz]
 · rw [_k,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bC:_i 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_ba (rfl:(1:Perm (Fin 1)) 0=0)]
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bT hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_m x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _m x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_U x' g').card=(_U (_m x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_t] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_t] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_t,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_D,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _m x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_H]
     rw [h1,h2,_bd];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_N]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_N]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ad y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ad y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_G z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_G z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _T {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_i d b ((y0 - m)::ₘc)) :
   _i (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _h hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _g hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _g hu_face,hgoL]
 rcases _bx hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_m x * swap (y u).succ (0:Fin (d+1));let y1:=_m y;let z1:=swap u.succ (0:Fin (d+1)) * _m z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_G x (y u) g (y u)).mpr hu_face;rw [_g hsc_gu];have hns : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have ho:=_a8 (_m x) hns;rw [_D,_M,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_G x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_N]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_N] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bd y e w).mpr hw1,
       by simpa [y1,_H] using (_G x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_N] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ad z u e w).mpr hw1,
       by simpa [y1,_H] using (_G x (y u) g (y w)).mpr hw2⟩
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
 exact _a3 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bH {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_O,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_z,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_O,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_z,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_z]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_z]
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
   rw [_l hXYZ'];have htr_yz:=(_l hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_t] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_t,hsc_congr];exact _t.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_U Yp (e,k)=_U y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_U Zp (e,k)=_U z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_t,hXp_sc0] at h;exact _t.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_t,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_t.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_t.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_P Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _h h with ⟨u,hu⟩;exact (_bV _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _h hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _bV p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_E]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _E]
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
         rcases _h h with ⟨u,hu⟩;exact (_bV _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _h h with ⟨u,hu⟩;exact (_bV _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_E,count_add,mul_add,_E]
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_ap x;omega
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

private lemma _ay {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _ao (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_ae (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_ae (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bL hyc_in hy2_er))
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
       apply _b;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _b;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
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

private lemma _y (n : ℕ) :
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
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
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
             _b (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_J hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_b (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_T (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_J (_a3 (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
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
             _b (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_b (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_T (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a3 (d':=d) (by omega) hatt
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
           rcases _Y hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
                 _b (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_b (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_T (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a3 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _an hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _ao (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _i d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_J hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_T (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_J (_a3 (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_ae (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _b (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_b (s:=c_er.erase z) (m:=g1)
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
                   rw [← hcer_sum];exact _b (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_ae (by simp) (fun z hz => by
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
               have hsub_s:=_J hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_T (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_J (_a3 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _J (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _an hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _an hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _Y hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _Y hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _ay hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ao hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_T (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a3 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _ay hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ao hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_T (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_J (_a3 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_ae hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bk hg_pos hgb;have hdc:=_bk hg_pos hgc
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
     have hpos':0 < (b'+c').gcd:=_ae (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bH hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a3 (Nat.div_mul_cancel hdg) hinf

private def _j (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _aZ {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_j d b c w v):_j d' b c w v:=by
 subst h;exact ht

private lemma _aM {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_j d b c w v):_j d c b v w:=by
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
 · rw [_k,hfx,add_comm c.card b.card]
 · rw [_k,hfz]
 · rw [_k,hfy]
 · rw [_a7,hzu]
 · rw [_a7,hyu]

private lemma _bs {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_f x₁ x₂) (_f y₁ y₂ * τ) (τ * _f z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_f x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_f y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _f z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_f x₁ x₂ * _f y₁ y₂ * (τ * τ) * _f z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_f (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b4]
     _=1:=by rw [hxyz₁,hxyz₂,_bj]
 rw [_aC hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_f y₁ y₂).SameCycle e₁ e₂ := _p y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_n (_f y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_n (_f y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _V y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_n (_f y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a5 y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_V]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_f x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_aj,_V,_O]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _f y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_V]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _f y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_aj]
           rw [hinv,Perm.mul_apply,_V,_O,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aC hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a5]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_f x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_aj,_a5,_O]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _f y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a5]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _f y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_aj]
           rw [hinv,Perm.mul_apply,_a5,_O,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aC hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_O,hgbe]

private lemma _b0 {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _j d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _j d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_f x₁ x₂;let y':=_f y₁ y₂ * τ;let z' := τ * _f z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_f x₁ x₂ * _f y₁ y₂ * (τ * τ) * _f z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_f (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b4]
     _=1:=by rw [hxyz₁,hxyz₂,_bj]
 have htr':Transitive x' y' z' :=
   _bs hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_Z,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_S (_f y₁ y₂) (_p y₁ y₂ u₁ u₂);rw [_a0,_ag,hyu₁,hyu₂,_Z,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_w,
             cons_add,add_cons,_w]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_ac (_f z₁ z₂) (_p z₁ z₂ u₁ u₂);rw [_a0,_ag,hzu₁,hzu₂,_Z,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_w,
             cons_add,add_cons,_w]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bb {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _j d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _B;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_i (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _y (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _h (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _g hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _g hxu₁,hgoL,hcard_sub]
 have hlift:=_bx hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_w]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _aZ hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aL {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _j d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _B;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_i d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _y ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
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
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _h (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _by y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_P y u).mp (hall1 _ hbr)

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
   rcases _h (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_l hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_P y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _g hsc,hu₀]⟩

private lemma _bh {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _j d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _B (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_i (d - 2) (1::ₘb_sub) c_rem:=by
   apply _y ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _h (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _g hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_P y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _g hxu₁,hgoL,hcard0]

 have hW:=_c5 hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _m x₀ * swap (y₀ u₁).succ 0;let y₁ := _m y₀ * swap u₁.succ 0;let z₁ := _m z₀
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
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_w]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_H,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _m x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_a8 (_m x₀) (_s x₀ u₁),
     _D,_M]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_bx hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _m x₁ * swap (y₁ 0).succ 0;let y₂ := _m y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _m z₁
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
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_w,cons_swap]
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
 apply _aZ hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _a4 :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _j d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _bb (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _aM (_bb (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aL hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _aM (_aL hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_u hx_big_mem;have hcr_ne:c_rem≠ 0:=_u hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_u hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_u hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_j (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_bT hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _m x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _m y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_m z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _aZ hdim
       refine ⟨swap u₀.succ 0 * _m x₀ * swap u₀.succ 0,swap u₀.succ 0 * _m y₀,
         _m z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bh hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _aM (_bh (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _j d (w'::ₘbr) (v'::ₘcr) w' v':=by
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
       have hprev:_j (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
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
         rw [hfx₀,hcard0,Nat.sub_self,Multiset.replicate_zero];rfl
       have hfz0_form:fullCycleType z₀ = oL z₀ u_edge::ₘ(yb - 1)::ₘ(cr.erase yb):=by
         rw [hzu,hfz₀]
       rcases _aJ z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_aP hfx0_sing (y₀ u₀);have hB:=_bx hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_m y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_w,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _m z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_q]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _aZ hdim
       refine ⟨_m x₀ * swap (y₀ u₀).succ 0,_m y₀,swap u₀.succ 0 * _m z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,Multiset.replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _aM (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _b2 {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_i (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _j d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _h (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _g hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _g hxu₁,hgoL,hcard_sub]
 rcases _bx hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_w]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _aZ hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _b3 {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_i (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _j d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _aM (_b2 hw2 hd1 (by omega) (_J hmt))

private lemma _aO {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_ap p;omega

private lemma _b9 {d₁ w₀ v₀ : ℕ} {B₁ C₁ : Multiset ℕ}
   (ht:_j d₁ (w₀ ::ₘ B₁) (v₀ ::ₘ C₁) w₀ v₀) :
   ∃ (x y z:Perm (Fin (d₁ + 1))) (u₀ : Fin (d₁ + 1)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1 ∧
     fullCycleType y=(w₀ + 1)::ₘB₁ ∧
     fullCycleType z=(v₀ + 1)::ₘC₁ ∧
     oL z u₀ = v₀ + 1∧oL x (y u₀)=1:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w₀ ::ₘ B₁).card+(v₀ ::ₘ C₁).card - 1=B₁.card+C₁.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _bT hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,hz_same⟩;let t:=swap u.succ (0:Fin (d₁ + 1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
 have hfx_eq:fullCycleType x' =
     (B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add,add_comm (Multiset.replicate _ 1) {1},singleton_add]
 have hfy_eq:fullCycleType y'=(w₀ + 1)::ₘB₁ := by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   have h2:fullCycleType y'+{w₀}=((w₀ + 1)::ₘB₁)+{w₀}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz_eq:fullCycleType z'=(v₀ + 1)::ₘC₁ := by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   have h2:fullCycleType z'+{v₀}=((v₀ + 1)::ₘC₁)+{v₀}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0:oL z' 0=v₀ + 1:=by
   have hsc:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_N]⟩
   rw [← _g hsc,(hz_same u (SameCycle.refl _ _)).1,hzu]
 have hx0:oL x' (y' 0)=1:=by
   have hy0:y' 0=u.succ:=by simp [y',t,_N]
   rw [hy0]
   exact (_P x' u.succ).mpr (by simp [x',t,_N])
 exact ⟨x',y',z',0,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hz0,hx0⟩

private lemma _bw {d f1 f2 s w v k : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (_hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (_hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hk_lt_B:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le_C:f1 - 2 - k≤ Lc.length)
   (hno_j11:w+_d Lb k < 1+_a Lc (f1 - 2 - k) →
     2+_a Lb (k+1)≤ (v - 1)+_d Lc (f1 - 2 - k - 1)) :
   (¬ (1+_a Lc (f1 - 2 - k)≤ w+_d Lb k) →
     2+_a Lb (k+1)≤ (v - 1)+_d Lc (f1 - 2 - (k+1)) ∧
     2+_a Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_d Lc (f1 - 2 - (k+1))) ∧
   (¬ (f1≤ w+_d Lb k) →
     2+_a Lb (k+1)≤ (v - 1)+_d Lc (f1 - 2 - (k+1)) ∧
     2+_a Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_d Lc (f1 - 2 - (k+1))) ∧
   (¬ (1+_a Lc (f1 - 2 - k)≤ d - f2) →
     2+_a Lb (k+1)≤ (v - 1)+_d Lc (f1 - 2 - (k+1)) ∧
     2+_a Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_d Lc (f1 - 2 - (k+1))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2;set kc:=f1 - 2 - k
 have hkc1_eq:f1 - 2 - (k+1)=kc - 1:=by omega
 have hstep_b:=_as hsort_b hk_lt_B hLb_le
 have hstep_c:_a Lc kc≤ _d Lc (kc - 1)+v:=by
   have h:=_as hsort_c (k:=kc - 1) (by omega) hLc_le
   rwa [show kc - 1+1=kc by omega] at h
 have hmax_b_2:=_o hLb2 (k:=k) (by omega)
 have hmax_c_2:=_o hLc2 (k:=kc - 1) (by omega)
 have hcompl_b:=_e Lb (k:=k+1) (by omega)
 have hcompl_c:=_e Lc (k:=kc) hkc_le_C
 have hrem_b:=_o hLb2 (k:=Lb.length - (k+1)) (by omega)
 have hrem_c:=_o hLc2 (k:=Lc.length - kc) (by omega)
 rw [hkc1_eq]
 have hj11:w+_d Lb k < 1+_a Lc kc →
     2+_a Lb (k+1)≤ (v - 1)+_d Lc (kc - 1):=hno_j11
 clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
 refine ⟨fun hnp1 => ⟨hj11 (by omega),by omega,by omega⟩,
   fun hnp2 => ⟨by omega,by omega,by omega⟩,
   fun hnp3 => ⟨by omega,by omega,by omega⟩⟩

private lemma _aI {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hP_hi :
     (1+_a Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_d Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_d Lb (min Lb.length (f1 - 2))) ∧
     (1+_a Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2))
   (hQ_lo :
     (2+_a Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_d Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_a Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_d Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))) :
   (∃ k,k≤ Lb.length∧k≤ f1 - 2∧f1 - 2 - k≤ Lc.length ∧
     max (max (2+_a Lb k) (1+_a Lc (f1 - 2 - k))) f1 ≤
     min (min (w+_d Lb k) ((v - 1)+_d Lc (f1 - 2 - k))) (d - f2)) ∨
   (∃ k,k < Lb.length∧1≤ f1 - 2 - k∧f1 - 2 - k≤ Lc.length ∧
     w+_d Lb k < 1+_a Lc (f1 - 2 - k) ∧
     (v - 1)+_d Lc (f1 - 2 - k - 1) < 2+_a Lb (k+1)):=by
 by_contra hneither
 push Not at hneither;rcases hneither with ⟨hno_ov,hno_j11⟩
 have hlohi:max 0 (f1 - 2 - Lc.length)≤ min Lb.length (f1 - 2):=by omega
 have hnojump:=fun k (hlo_k:max 0 (f1 - 2 - Lc.length)≤ k) (hk_hi:k < min Lb.length (f1 - 2)) =>
   _bw hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hres_sum
     hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
     (hno_j11 k (by omega) (by omega) (by omega))
 rcases _c2 hlohi
   (fun k => 1+_a Lc (f1 - 2 - k)≤ w+_d Lb k)
   (fun k => f1≤ w+_d Lb k)
   (fun k => 1+_a Lc (f1 - 2 - k)≤ d - f2)
   (fun k => 2+_a Lb k≤ (v - 1)+_d Lc (f1 - 2 - k))
   (fun k => 2+_a Lb k≤ d - f2)
   (fun k => f1≤ (v - 1)+_d Lc (f1 - 2 - k))
   hP_hi hQ_lo hnojump with ⟨k,hlo_k,hk_hi,hp1,hp2,hp3',hq1,hq2,hq3⟩
 have hle_b:=_v hsort_b (k:=k) (by omega)
 have hle_c:=_v hsort_c (k:=f1 - 2 - k) (by omega)
 exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

private lemma _bu {d p q w v rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (_hw3:3≤ w) (hv3:3≤ v) (hrC2:2≤ rC) (hbound:rC+4≤ w+v)
   (hLb_le : ∀ x ∈ Lb,x≤ w) (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 4)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_d Lb k1 < 1+_a Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_d Lc (q - 2 - k1 - 1) < 2+_a Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_d Lb k2 < 1+_a Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_d Lc (p - 2 - k2 - 1) < 2+_a Lb (k2+1)) :
   False:=by
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C:=by omega
 by_cases hge_B:B≤ k1+k2
 · have hmax_b_sum:Lb.sum≤ _d Lb k1+_d Lb k2:=by
     have h1:=_ar Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_v hsort_b (k:=k2) (by omega)
     have h3:=_e Lb (k:=k2) (by omega);omega
   have hmin_c_sum:_a Lc kc1+_a Lc kc2≤ Lc.sum:=by
     have h1:=_b1 Lc (show kc1≤ Lc.length - kc2 by omega)
     have h2:=_v hsort_c (k:=kc2) (by omega)
     have h3:=_e Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
   omega
 by_cases hle_B2:k1+k2+2≤ B
 · have hmax_c_sum:Lc.sum≤ _d Lc (kc1 - 1)+_d Lc (kc2 - 1):=by
     have h1:=_ar Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_v hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_e Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b_sum:_a Lb (k1+1)+_a Lb (k2+1)≤ Lb.sum:=by
     have h1:=_b1 Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_v hsort_b (k:=k2+1) (by omega)
     have h3:=_e Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega

 have hsum_B:k1+k2+1=B:=by omega
 have hsum_C:(kc1 - 1)+(kc2 - 1)+1=C:=by omega
 have hmin_c_succ:_a Lc kc1+_a Lc kc2≤ Lc.sum+Lc[0]'(by omega):=by
   have h:=_b5 hsort_c hsum_C
   rwa [show kc1 - 1+1=kc1 by omega,show kc2 - 1+1=kc2 by omega] at h
 have hmax_b_lo:Lb.sum≤ _d Lb k1+_d Lb k2+Lb[0]'(by omega):=by
   have h1:=_e Lb (k:=k1+1) (by omega)
   rw [show Lb.length - (k1+1)=k2 by omega] at h1
   have h2:=_bv hsort_b hk1_lt;omega
 have hb0_le:Lb[0]'(by omega)≤ w:=hLb_le _ (getElem_mem (by omega))
 have hc0_le:Lc[0]'(by omega)≤ v:=hLc_le _ (getElem_mem (by omega))
 omega

private lemma _aR {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hCp_sp:Cp=C1+C2_rem)
   (hB1c:B1.card=k) (hC1c:C1.card=f1 - 2 - k) (hk_f:k≤ f1 - 2)
   (hw1:1≤ w1) (hv1:1≤ v1) (hwv1:3≤ w1+v1) (hww:w1+w2=w) (hvv:v1+v2=v)
   (hB1s:w1+1+B1.sum=d1) (hC1s:v1+C1.sum=d1) (hd1_lo:f1≤ d1) (hd1_hi:d1+f2≤ d)
   (hT2:_j (d - d1) (w2::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) w2 v2) :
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
 have hT1:_j d1 (w1::ₘ1::ₘB1) (v1::ₘC1) w1 v1:=by
   apply _a4 d1 (by simp only [card_cons,hB1c,hC1c];omega)
     hw1 hv1 hwv1
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hB1_pos x hxb
   · exact hC1_pos
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons,hB1c,hC1c];omega
   · exact Or.inl (mem_cons_self 1 B1)
 rcases _b0 hT1 hT2 with ⟨x_p,y_p,z_p,hfx,hfy,hfz,hxyz,htr⟩
 apply _a6 (show d1+(d - d1)=d by omega)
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

private lemma _ab {d f1 f2 s w v k : ℕ}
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
   (hov_lo1:1+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k)≤ w+B1.sum)
   (hov_f1:f1≤ w+B1.sum)
   (hlt1:w+B1.sum < (v - 1)+_d (Cp.sort (· ≤ ·)) (f1 - 2 - k))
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
 have hgap_c:_bU (v - 2) Lc:=by
   intro i hi
   have hi':i < Lc.length:=by omega
   have h1:=hCp_bd Lc[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hCp_bd Lc[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=w+B1.sum
 have hstep_c:d1+1 - (v - 1)≤ _a Lc kc∨_d Lc kc≤ d1 - 1 ∨
     v - 2≤ (d1 - 1) - (d1+1 - (v - 1))+1:=by
   by_cases h0:d1+1 - (v - 1)=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b8 hsort_c hgap_c (by omega:kc≤ Lc.length) (by omega) (by omega)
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
   apply _y f2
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
 have hT2:_j (d - d1) (1::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) 1 v2 :=
   _b2 (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _aR (w1:=w - 1) (v1:=v1) (w2:=1) (v2:=v2)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hw3;omega) (by clear * - hSC_hi hw3 v1 d1;omega)
   (by clear * - hw3 hSC_hi v1 d1;omega) (by clear * - hw3;omega)
   (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1;omega) (by clear * - hw3 d1;omega)
   (by clear * - hSC_hi hw3 v1 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _aw {d f1 f2 s w v k : ℕ}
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
   (hov_lo2:2+_a (Bp.sort (· ≤ ·)) k≤ (v - 1)+C1.sum)
   (hov_f1:f1≤ (v - 1)+C1.sum)
   (hlt2:(v - 1)+C1.sum < w+_d (Bp.sort (· ≤ ·)) k)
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
 have hgap_b:_bU (w - 2) Lb:=by
   intro i hi
   have hi':i < Lb.length:=by omega
   have h1:=hBp_bd Lb[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hBp_bd Lb[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=(v - 1)+C1.sum
 have hstep_b:d1+1 - w≤ _a Lb k∨_d Lb k≤ d1 - 2 ∨
     w - 2≤ (d1 - 2) - (d1+1 - w)+1:=by
   by_cases h0:d1+1 - w=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b8 hsort_b hgap_b (by omega:k≤ Lb.length) (by omega) (by omega)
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
   apply _y f2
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
 have hT2:_j (d - d1) (w2::ₘ(B_res+B2_rem)) (1::ₘ(C_res+C2_rem)) w2 1 :=
   _b3 (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _aR (w1:=w1) (v1:=v - 1) (w2:=w2) (v2:=1)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hv3;omega)
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
   (by clear * - hv3;omega) (by clear * - hSB_hi hv3 w1 d1;omega)
   (by clear * - hv3 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _Q {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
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
 rcases _h hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _g hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _g hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_l hxyz₁'];rw [_l hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_l hxyz₂'];rw [_l hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_f x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_f z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_f y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_bl hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_bm hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_l hxyz];rw [_l halg'] at htr'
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
 have hnot_x : ¬ (_f x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _p x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _p z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_S (_f x₁⁻¹ x₂⁻¹) hnot_x
   rw [_Z,_a0,_ag,_k,_k,
     _a7,_a7,hfx₁,hfx₂,hfT_eq,_g hsc_x_z1,hxyu₀,
     _g hsc_x_z2,hxyu₂] at h
   rw [← _k X'] at h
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
 have hy_eq:y=_f y₁ y₂ := by simp [y,Y',_aj]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_Z,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_S (_f z₁⁻¹ z₂⁻¹) hnot_z
   rw [_Z,_a0,_ag,_k,_k,
     _a7,_a7,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _k Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_f p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_f p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_V,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_aj,_V,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_f p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_V,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_aj,_V,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_V]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_n (_f z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_n (_f z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _p z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_a1 (_f z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _p z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_a1 (_f z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_f z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _p z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_a7,_aB (_f z₁⁻¹ z₂⁻¹) hw1 hw2,
     _a0,_a7]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_n (_f z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_a7,← _g hsc,
     _a8 (_f z₁⁻¹ z₂⁻¹) hnot_z,_a0,_ag,
     _a7,_a7,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_f x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_f x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _p x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a7,_aB (_f x₁⁻¹ x₂⁻¹) hw1 hw2,
       _a0,_a7]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a7,← _g hjw,
       _a8 (_f x₁⁻¹ x₂⁻¹) hnot_x,_a0,_ag,
       _a7,_a7,_g hsc_x_z1,hxyu₀,_g hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_n (_f x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_f x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_f x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _p x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_a1 (_f x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_a0]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _aG {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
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
     (∀ w₀ : Fin d₁,¬ z₁.SameCycle u₀ w₀ → ¬ x₁.SameCycle (y₁ u₀) (y₁ w₀) →
       oL z (finSumFinEquiv (Sum.inl w₀))=oL z₁ w₀ ∧
       oL x (y (finSumFinEquiv (Sum.inl w₀)))=oL x₁ (y₁ w₀)):=by
 rcases _Q x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxyu₀ ht with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,hzo,_,hxo,_,_,_,_⟩
 exact ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,fun w₀ hz hx => ⟨hzo w₀ hz,(hxo w₀ hx).1⟩⟩

private lemma _au {d f1 f2 s v : ℕ} {Bno1 B_leaves B_rem Cp0:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd:f1+f2+s=d)
   (hB_sp:B_leaves+B_rem=Bno1)
   (hBl_card:B_leaves.card=f1 - 1) (_hBr_ne:B_rem≠ 0)
   (hBC:Bno1.card+1+(Cp0.card+1)=f1+f2)
   (hB_ge2 : ∀ x ∈ Bno1,2≤ x) (hC_ge2 : ∀ y ∈ Cp0,2≤ y)
   (hB_sum:1+Bno1.sum=d) (hC_sum:v+Cp0.sum=d)
   (hv_ge:B_leaves.sum+2≤ v) (hd_ge:B_leaves.sum+f2+1≤ d)
   (hbx3 : ∃ bx ∈ B_rem,3≤ bx∨3≤ v - B_leaves.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hbx3 with ⟨bx,hbx_mem,hbx_cond⟩
 have hBs:B_leaves.sum+B_rem.sum=Bno1.sum:=by
   have:=congrArg Multiset.sum hB_sp;rwa [sum_add] at this
 have hBc:B_leaves.card+B_rem.card=Bno1.card:=by
   have:=congrArg Multiset.card hB_sp;rwa [card_add] at this
 have hbx_ge2:2≤ bx:=hB_ge2 bx (hB_sp ▸ mem_add.mpr (Or.inr hbx_mem));have hBre_card:(B_rem.erase bx).card+1=B_rem.card:=card_erase_add_one hbx_mem
 have hBre_sum:(B_rem.erase bx).sum+bx=B_rem.sum:=by
   have:=sum_erase hbx_mem;omega
 set S:=B_leaves.sum
 have hE1:_j (d - S - 1)
     ((bx - 1)::ₘ1::ₘB_rem.erase bx) ((v - S - 1)::ₘCp0) (bx - 1) (v - S - 1):=by
   apply _a4
   · simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hf1 hf2;omega
   · clear * - hbx_ge2;omega
   · clear * - hv_ge;omega
   · clear * - hbx_ge2 hv_ge hbx_cond;omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inr (mem_of_mem_erase hx')));omega
   · intro y hy;have:=hC_ge2 y hy;omega
   · simp only [sum_cons];clear * - hB_sum hBs hBre_sum hbx_ge2 hd_ge;omega
   · clear * - hC_sum hv_ge hd_ge;omega
   · simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hd_ge hf1;omega
   · exact Or.inl (mem_cons_self _ _)
 rcases _b9 hE1 with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
 have hcard_q:(1::ₘB_rem.erase bx).card+Cp0.card+1=f2:=by
   simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hf1;omega
 rw [hcard_q] at hfx₁
 have hBl_ne:B_leaves≠ 0:=card_pos.mp (by clear * - hBl_card hf1;omega)
 have hS_ge:2 * (f1 - 1)≤ S:=by
   have h2:B_leaves.card * 2≤ S:=_b (s:=B_leaves) (m:=2)
     (fun x hx => hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx)))
   clear * - h2 hBl_card;omega
 have hS_pos:1≤ S:=by clear * - hS_ge hf1;omega
 have hT_star:_i S B_leaves {S}:=by
   apply _y f1
   · simp only [hBl_card,card_singleton];clear * - hf1;omega
   · exact hBl_ne
   · exact singleton_ne_zero _
   · intro x hx;have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx));omega
   · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
   · rfl
   · simp
   · set g:=(B_leaves+{S}).gcd
     have hge_g : ∀ x ∈ B_leaves,g≤ x:=fun x hx =>
       _ak (by have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx));omega)
         (gcd_dvd (mem_add.mpr (Or.inl hx)))
     have hmul:B_leaves.card * g≤ S:=_b (s:=B_leaves) (m:=g) hge_g;rw [hBl_card] at hmul;simp only [hBl_card,card_singleton]
     have hsub:f1 - 1+1 - 1=f1 - 1:=by omega
     rw [hsub];have:g * (f1 - 1)=(f1 - 1) * g:=mul_comm _ _;clear * - hmul this hf1;omega
 rcases _aG x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT_star with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 apply _a6 (by clear * - hd_ge hf1 hf2;omega:(d - S - 1+1)+S=d)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,cons_swap]
   have hcp:1+(B_leaves.card+(0:Multiset ℕ).card)=f1:=by
     simp only [hBl_card,card_zero];clear * - hf1;omega
   rw [hcp]
   have hs_eq:(d - S - 1 - f2)+(S - (B_leaves.card+(0:Multiset ℕ).card))=s:=by
     simp only [hBl_card,card_zero];clear * - hd hd_ge hS_ge hf1 hf2;omega
   rw [hs_eq]
 · rw [hfy,← hB_sp,show bx - 1+1=bx by clear * - hbx_ge2;omega]
   have hce:=cons_erase hbx_mem
   calc (bx::ₘ1::ₘB_rem.erase bx)+B_leaves
       = 1::ₘ(B_leaves+(bx::ₘB_rem.erase bx)):=by simp only [← singleton_add];abel
     _=1::ₘ(B_leaves+B_rem):=by rw [hce]
 · rw [hfz,show v - S - 1+1+S=v by clear * - hv_ge;omega,add_zero]

private lemma _av {d f1 f2 s w : ℕ} {Bp0 C C_leaves C_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd:f1+f2+s=d)
   (hC_sp:C_leaves+C_rem=C)
   (hCl_card:C_leaves.card=f1 - 1) (_hCr_ne:C_rem≠ 0)
   (hBC:(Bp0.card+2)+C.card=f1+f2)
   (hB_ge2 : ∀ x ∈ Bp0,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:C.sum=d)
   (hw_ge:C_leaves.sum+2≤ w) (hd_ge:C_leaves.sum+f2+1≤ d)
   (hcy3 : ∃ cy ∈ C_rem,3≤ cy∨3≤ w - C_leaves.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hcy3 with ⟨cy,hcy_mem,hcy_cond⟩
 have hCs:C_leaves.sum+C_rem.sum=C.sum:=by
   have:=congrArg Multiset.sum hC_sp;rwa [sum_add] at this
 have hCc:C_leaves.card+C_rem.card=C.card:=by
   have:=congrArg Multiset.card hC_sp;rwa [card_add] at this
 have hcy_ge2:2≤ cy:=hC_ge2 cy (hC_sp ▸ mem_add.mpr (Or.inr hcy_mem));have hCre_card:(C_rem.erase cy).card+1=C_rem.card:=card_erase_add_one hcy_mem
 have hCre_sum:(C_rem.erase cy).sum+cy=C_rem.sum:=by
   have:=sum_erase hcy_mem;omega
 set S:=C_leaves.sum
 have hE1:_j (d - S - 1)
     ((w - S - 1)::ₘ1::ₘBp0) ((cy - 1)::ₘC_rem.erase cy) (w - S - 1) (cy - 1):=by
   apply _a4
   · simp only [card_cons];clear * - hBC hCc hCl_card hCre_card hf1 hf2;omega
   · clear * - hw_ge;omega
   · clear * - hcy_ge2;omega
   · clear * - hcy_ge2 hw_ge hcy_cond;omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=hB_ge2 x hx';omega
   · intro y hy;have:=hC_ge2 y (hC_sp ▸ mem_add.mpr (Or.inr (mem_of_mem_erase hy)));omega
   · simp only [sum_cons];clear * - hB_sum hw_ge hd_ge;omega
   · clear * - hC_sum hCs hCre_sum hcy_ge2 hd_ge;omega
   · simp only [card_cons];clear * - hBC hCc hCl_card hCre_card hd_ge hf1;omega
   · exact Or.inl (mem_cons_self _ _)
 rcases _b9 (_aM hE1) with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
 have hcard_q:(C_rem.erase cy).card+(1::ₘBp0).card+1=f2:=by
   simp only [card_cons];clear * - hBC hCc hCl_card hCre_card hf1;omega
 rw [hcard_q] at hfx₁
 have hCl_ne:C_leaves≠ 0:=card_pos.mp (by clear * - hCl_card hf1;omega)
 have hS_ge:2 * (f1 - 1)≤ S:=by
   have h2:C_leaves.card * 2≤ S:=_b (s:=C_leaves) (m:=2)
     (fun y hy => hC_ge2 y (hC_sp ▸ mem_add.mpr (Or.inl hy)))
   clear * - h2 hCl_card;omega
 have hS_pos:1≤ S:=by clear * - hS_ge hf1;omega
 have hT_star:_i S C_leaves {S}:=by
   apply _y f1
   · simp only [hCl_card,card_singleton];clear * - hf1;omega
   · exact hCl_ne
   · exact singleton_ne_zero _
   · intro y hy;have:=hC_ge2 y (hC_sp ▸ mem_add.mpr (Or.inl hy));omega
   · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
   · rfl
   · simp
   · set g:=(C_leaves+{S}).gcd
     have hge_g : ∀ y ∈ C_leaves,g≤ y:=fun y hy =>
       _ak (by have:=hC_ge2 y (hC_sp ▸ mem_add.mpr (Or.inl hy));omega)
         (gcd_dvd (mem_add.mpr (Or.inl hy)))
     have hmul:C_leaves.card * g≤ S:=_b (s:=C_leaves) (m:=g) hge_g;rw [hCl_card] at hmul;simp only [hCl_card,card_singleton]
     have hsub:f1 - 1+1 - 1=f1 - 1:=by omega
     rw [hsub];have:g * (f1 - 1)=(f1 - 1) * g:=mul_comm _ _;clear * - hmul this hf1;omega
 rcases _aG x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT_star with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 apply _at
 apply _a6 (by clear * - hd_ge hf1 hf2;omega:(d - S - 1+1)+S=d)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,cons_swap]
   have hcp:1+(C_leaves.card+(0:Multiset ℕ).card)=f1:=by
     simp only [hCl_card,card_zero];clear * - hf1;omega
   rw [hcp]
   have hs_eq:(d - S - 1 - f2)+(S - (C_leaves.card+(0:Multiset ℕ).card))=s:=by
     simp only [hCl_card,card_zero];clear * - hd hd_ge hS_ge hf1 hf2;omega
   rw [hs_eq]
 · rw [hfy,← hC_sp,show cy - 1+1=cy by clear * - hcy_ge2;omega]
   have hce:=cons_erase hcy_mem
   calc (cy::ₘC_rem.erase cy)+C_leaves
       = C_leaves+(cy::ₘC_rem.erase cy):=add_comm _ _
     _=C_leaves+C_rem:=by rw [hce]
 · rw [hfz,show w - S - 1+1+S=w by clear * - hw_ge;omega,add_zero,cons_swap]

private lemma _ah {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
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
   rw [_l hxyz₁'];rw [_l hxyz₁] at htr₁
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
   intro a b;rw [_r,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_a7,hz1_eq w]
   exact (_g (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _Q x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_k,hfx₁]) (by rw [_k,hfz₁])
   (by rw [_k,hfy₁]) (by rw [_a7,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_J ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_l hxyz];rw [_l hXYZ] at htrX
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
   rw [_a7];exact (_g (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_r]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_k,hfx,hcard_comm]
 · rw [_k,hfz]
 · rw [_k,hfy]
 · intro a b hab;rw [_r];exact hzsc a b ((_r _ _ _).mpr hab)
 · intro a b h1 h3;rw [_r];exact hzdisj a b (mt (_r _ _ _).mp h1) (mt (_r _ _ _).mp h3)
 · intro w hw;rw [_a7,hzo_out w (mt (_r _ _ _).mp hw),_a7]
 · intro w hw;rw [_a7,hzo_in w ((_r _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_a7,hyo w,_a7]
 · intro a b;rw [_r,hysc a b,_r]

private lemma _aQ {u a D : ℕ} {R:Multiset ℕ}
   (hu_odd:Odd u) (hu3:3≤ u) (ha_odd:Odd a) (ha1:1≤ a)
   (hR : ∀ x ∈ R,Even x∧2≤ x)
   (hsum:(u::ₘa::ₘR).sum=2 * D) :
   (u::ₘa::ₘR).gcd * (R.card+1)≤ D:=by
 have _:=ha_odd;set S:=u::ₘa::ₘR;set g:=S.gcd;have hg_dvd_u:g ∣ u:=gcd_dvd (mem_cons_self _ _);have hg_dvd_a:g ∣ a:=gcd_dvd (mem_cons_of_mem (mem_cons_self _ _));have hg_odd:Odd g:=Odd.of_dvd_nat hu_odd hg_dvd_u
 have hg_pos:0 < g:=by rcases hg_odd with ⟨k,hk⟩;omega
 by_cases hg1:g=1
 · rw [hg1,one_mul];have hR2:R.card * 2≤ R.sum:=_b (s:=R) (m:=2) (fun x hx => (hR x hx).2);simp only [S,sum_cons] at hsum;omega
 · have hg3:3≤ g:=by rcases hg_odd with ⟨k,hk⟩;omega
   have hu_ge:g≤ u:=_ak (by omega) hg_dvd_u
   have ha_ge:g≤ a:=_ak (by omega) hg_dvd_a
   have hcop:Nat.Coprime 2 g:=by
     rw [Nat.coprime_two_left];exact hg_odd
   have hR_2g : ∀ x ∈ R,2 * g≤ x:=fun x hx => by
     have h2x:2 ∣ x:=even_iff_two_dvd.mp (hR x hx).1;have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem (mem_cons_of_mem hx));have h2gx:2 * g ∣ x:=hcop.mul_dvd_of_dvd_of_dvd h2x hgx
     exact _ak (by have:=(hR x hx).2;omega) h2gx
   have hR_sum:R.card * (2 * g)≤ R.sum:=_b (s:=R) (m:=2 * g) hR_2g;simp only [S,sum_cons] at hsum
   have hmul:g * (R.card+1) * 2=g+g+R.card * (2 * g):=by ring
   omega

private lemma _x {L:List ℕ} (hL : ∀ x ∈ L,2≤ x) :
   2 * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.length_cons,List.sum_cons]
   have ha:=hL a (by simp)
   have ht:=ih (fun x hx => hL x (List.mem_cons_of_mem _ hx));omega

private lemma _L (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_d (M.sort (· ≤ ·)) k ∧
     M2.sum=_a (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,coe_add,take_append_drop,hcoe]
 · simp [length_drop];omega
 · simp [_d]
 · simp [_a,hlen]
 · simp [hlen]

private lemma _W (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_a (M.sort (· ≤ ·)) k ∧
     M2.sum=_d (M.sort (· ≤ ·)) (M.card - k) ∧
     (M1:Multiset ℕ)=((M.sort (· ≤ ·)).take k:List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.take k:List ℕ):Multiset ℕ),
   ((L.drop k:List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [coe_add,take_append_drop,hcoe]
 · simp [length_take];omega
 · simp [_a]
 · simp only [_d,hlen];rw [show M.card - (M.card - k)=k by omega];simp
 · rfl

private lemma _X {d f1 f2 s w v u k : ℕ}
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
   (hov:max (max (2+_a (Bp.sort (· ≤ ·)) k) (1+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_d (Bp.sort (· ≤ ·)) k) ((v - 1)+_d (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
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
 have hov':max (max (2+_a Lb k) (1+_a Lc kc)) f1 ≤
     min (min (w+_d Lb k) ((v - 1)+_d Lc kc)) (d - f2):=hov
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

 have hmaxB_ev:Even (_d Lb k):=by
   rcases _L Bp k hk_le_B with ⟨B1,_,hsp,_,hB1s,_,_⟩;rw [← hB1s];exact hmult_even_sum B1 (fun x hx => (hBp_ev x (hsp ▸ mem_add.mpr (Or.inl hx))).1)
 have hmaxC_ev:Even (_d Lc kc):=by
   rcases _L Cp kc hkc_le_C with ⟨C1,_,hsp,_,hC1s,_,_⟩;rw [← hC1s];exact hmult_even_sum C1 (fun y hy => (hCp_ev y (hsp ▸ mem_add.mpr (Or.inl hy))).1)
 have hne_par:w+_d Lb k≠ (v - 1)+_d Lc kc:=by
   rcases hw_ev with ⟨rw_,hrw⟩;rcases hv_ev with ⟨rv_,hrv⟩;rcases hmaxB_ev with ⟨rb,hrb⟩;rcases hmaxC_ev with ⟨rc,hrc⟩;omega
 have hres_sum:2 * (B_res.card+C_res.card)+1≤ B_res.sum+C_res.sum:=by
   rcases hres_eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (simp;omega)
 have hmin_le:min (w+_d Lb k) ((v - 1)+_d Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_e Lb (k:=Lb.length - k) (by omega)
   rw [show Lb.length - (Lb.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_e Lc (k:=Lc.length - kc) (by omega)
   rw [show Lc.length - (Lc.length - kc)=kc by omega] at hcomp_c
   have h2b:=_A (L:=Lb) (k:=Lb.length - k)
     (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1) (by omega)
   have h2c:=_A (L:=Lc) (k:=Lc.length - kc)
     (fun y hy => (hCp_bd y ((mem_sort (· ≤ ·)).mp hy)).1) (by omega)
   have hLb_s:Lb.sum=Bp.sum:=by rw [← sum_coe,hLb_coe]
   have hLc_s:Lc.sum=Cp.sum:=by rw [← sum_coe,hLc_coe]
   clear * - hcomp_b hcomp_c h2b h2c hLb_s hLc_s hLb_len hLc_len hB_sum hC_sum hBC hres_card hres_sum hk_le_B hkc_le_C hk_f hkc_def hf1 hf2 hv4;omega
 rcases lt_or_gt_of_ne hne_par with hlt | hgt
 ·
   rcases _L Bp k hk_le_B with ⟨B1,B2,hBp_sp,hB1c,hB1s,_,_⟩;have hB1s':B1.sum=_d Lb k:=hB1s
   have hB2_card:B2.card=Bp.card - k:=by
     have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
   have hB2_sum:B1.sum+B2.sum=Bp.sum:=by
     have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
   have hd1_le:(w+B1.sum)+f2+1≤ d:=by
     rw [hB1s'];clear * - hmin_le hlt;omega
   have hB2_ne:B_res+B2≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;clear * - hB_sum hB2_sum hs0 hd1_le hf2;omega
   exact _ab hf1 hf2 hd_eq (by omega) (by omega)
     hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hBp_sp hB1c hk_f hkc_le_C hB2_ne hd1_le
     (by change 1+_a Lc kc≤ w+B1.sum;rw [hB1s'];clear * - hov' hlt;omega)
     (by rw [hB1s'];clear * - hov' hlt;omega)
     (by change w+B1.sum < (v - 1)+_d Lc kc;rw [hB1s'];exact hlt)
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
       apply _aQ hu_odd hu3 hv2m1_odd (by omega)
       · intro x hx;rcases mem_add.mp hx with hb | hc;exact hB2_ev x hb;exact hC2_ev x hc
       · have hsum_B2:(B_res+B2).sum=d - (w+B1.sum) - 1:=by
           rw [sum_add];clear * - hB_sum hB2_sum hd1_le;omega
         have hsum_eq:(u::ₘ(v2 - 1)::ₘ(B2+C2_rem)).sum =
             ((B_res+B2)+((v2 - 1)::ₘ(C_res+C2_rem))).sum:=by rw [← hS_eq]
         rw [hsum_eq,sum_add,hsum_B2,sum_cons,sum_add]
         clear * - hv2 hv2sum hd1_le;omega)
 ·
   rcases _L Cp kc hkc_le_C with ⟨C1,C2,hCp_sp,hC1c,hC1s,_,_⟩;have hC1s':C1.sum=_d Lc kc:=hC1s
   have hC2_card:C2.card=Cp.card - kc:=by
     have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
   have hC2_sum:C1.sum+C2.sum=Cp.sum:=by
     have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
   have hd1_le:((v - 1)+C1.sum)+f2+1≤ d:=by
     rw [hC1s'];clear * - hmin_le hgt;omega
   have hC2_ne:C_res+C2≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;clear * - hC_sum hC2_sum hs0 hd1_le hf2;omega
   exact _aw hf1 hf2 hd_eq (by omega) (by omega)
     hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hCp_sp hk_le_B hk_f hC1c hC2_ne hd1_le
     (by change 2+_a Lb k≤ (v - 1)+C1.sum;rw [hC1s'];clear * - hov' hgt;omega)
     (by rw [hC1s'];clear * - hov' hgt;omega)
     (by change (v - 1)+C1.sum < w+_d Lb k;rw [hC1s'];exact hgt)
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
       apply _aQ hu_odd hu3 hw2m1_odd (by omega)
       · intro x hx;rcases mem_add.mp hx with hb | hc;exact hB2_ev x hb;exact hC2_ev x hc
       · have hsum_C2:(C_res+C2).sum=d - ((v - 1)+C1.sum) - 1:=by
           rw [sum_add];clear * - hC_sum hC2_sum hd1_le hv4;omega
         have hsum_eq:(u::ₘ(w2 - 1)::ₘ(B2_rem+C2)).sum =
             (((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2)).sum:=by rw [← hS_eq]
         rw [hsum_eq,sum_add,sum_cons,sum_add,hsum_C2]
         clear * - hw2 hw2sum hd1_le;omega)

private lemma _aq {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _a L (k+1)≤ L[0]'(by omega)+_d L k:=by
 have h1:_a L (k+1)=L[0]'(by omega)+(L.tail.take k).sum:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp [_a,List.take_succ_cons,List.sum_cons]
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
     rw [getElem_drop]
   rw [hget1,hget2]
   have hle_idx:i+1≤ L.length - k+i:=by omega
   rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
   · simp only [heq];exact le_rfl
   · exact pairwise_iff_getElem.mp hsort (i+1) (L.length - k+i) hlt1 hlt2 hlt_idx
 unfold _d;omega

private lemma _bW (k : ℕ) (hk:2≤ k) :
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
   rw [_aC hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_O,hgeb]⟩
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
   · intro w hw;rw [_t] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_t];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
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
     rcases _h hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aO y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _h hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aO z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _h hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aO x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _a9 {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _i L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=sum_erase ha;have:=hL_pos a ha;omega
 apply _y (L.card+1)
 · simp
 · exact hL_ne
 · exact singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _ak (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_b (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _az {k : ℕ} (hk:2≤ k) (L:List ℕ) (hlen:L.length=k)
   (hL : ∀ x ∈ L,Even x∧2≤ x) {t1 t2 : ℕ} (ht:t1+t2+k=L.sum / 2) :
   ∃ (x y z:Perm (Fin L.sum)) (uY1 uY2:Fin L.sum),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(k+t1)::ₘ(k+t2)::ₘMultiset.replicate (L.sum - 2 * k - (t1+t2)) 1 ∧
     fullCycleType y=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2 ∧
     fullCycleType z=(L:Multiset ℕ) ∧
     oL y uY1=2∧oL y uY2=2∧y.SameCycle uY1 uY2 ∧
     oL x (y uY1)=k+t1∧oL x (y uY2)=k+t2 ∧ ¬ x.SameCycle (y uY1) (y uY2):=by
 have hk0:0 < k:=by omega
 have hL_ev_sum:Even L.sum:=by
   have : ∀ M:List ℕ,(∀ a ∈ M,Even a)→ Even M.sum:=fun M => by
     induction M with
     | nil => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
   exact this L (fun a ha => (hL a ha).1)
 have hL_2k:2 * k≤ L.sum:=by
   have:=_x (L:=L) (fun a ha => (hL a ha).2);omega

 have hglue_2s : ∀ {d f1 f2 s v0 m : ℕ} {B C_rem:Multiset ℕ}
     (x y z:Perm (Fin d)) (u:Fin d),
     x * y * z=1→ Transitive x y z →
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 →
     fullCycleType y=B →
     fullCycleType z=v0::ₘC_rem →
     oL z u=v0→ oL x (y u)=f2 →
     ∃ (x' y' z':Perm (Fin (d+2 * m))) (emb:Fin d→ Fin (d+2 * m)),
       x' * y' * z'=1∧Transitive x' y' z' ∧
       fullCycleType x'=f1::ₘ(f2+m)::ₘMultiset.replicate (s+m) 1 ∧
       fullCycleType y'=B+Multiset.replicate m 2 ∧
       fullCycleType z'=(v0+2 * m)::ₘC_rem ∧
       (∀ a b,z.SameCycle a b→ z'.SameCycle (emb a) (emb b)) ∧
       (∀ a b,¬ z.SameCycle u a→ ¬ z.SameCycle a b→ ¬ z'.SameCycle (emb a) (emb b)) ∧
       (∀ w,¬ z.SameCycle u w→ oL z' (emb w)=oL z w) ∧
       (∀ w,z.SameCycle u w→ oL z' (emb w)=v0+2 * m) ∧
       (∀ w,¬ x.SameCycle (y u) (y w)→ oL x' (y' (emb w))=oL x (y w) ∧ ¬ x'.SameCycle (y' (emb u)) (y' (emb w))) ∧
       (∀ w,x.SameCycle (y u) (y w)→ oL x' (y' (emb w))=f2+m∧x'.SameCycle (y' (emb u)) (y' (emb w))) ∧
       (∀ a b,x.SameCycle (y a) (y b)→ x'.SameCycle (y' (emb a)) (y' (emb b))) ∧
       (∀ w,oL y' (emb w)=oL y w) ∧
       (∀ a b,y.SameCycle a b→ y'.SameCycle (emb a) (emb b)):=by
   intro d f1 f2 s v0 m B C_rem x y z u hxyz htr hfx hfy hfz hzu hxyu
   by_cases hm0:m=0
   · subst hm0
     exact ⟨x,y,z,id,hxyz,htr,by simpa using hfx,by simpa using hfy,by simpa using hfz,
       fun _ _ h => h,fun _ _ _ h => h,fun _ _ => rfl,fun w hw => by dsimp only [id];rw [← _g hw,hzu];simp,
       fun w hw => ⟨rfl,hw⟩,fun w hw => ⟨by dsimp only [id];rw [← _g hw,hxyu];simp,hw⟩,
       fun _ _ h => h,fun _ => rfl,fun _ _ h => h⟩
   · have hm_pos:1≤ m:=by omega
     have hT:_i (2 * m) (Multiset.replicate m 2) {2 * m}:=by
       have h1:=_a9 (L:=Multiset.replicate m 2) (card_pos.mp (by simp;omega))
         (fun a ha => by rw [(mem_replicate.mp ha).2];omega)
       simpa [sum_replicate,smul_eq_mul,mul_comm] using h1
     rcases _Q x y z u hxyz htr hfx hfy hfz hzu hxyu hT with
       ⟨x',y',z',hfx',hfy',hfz',hxyz',htr',hzsc,hzdisj,hzo_out,hzo_in,hxo_out,hxo_in,hxsc,hyo,hysc⟩
     have hc:(Multiset.replicate m 2).card+(0:Multiset ℕ).card=m:=by simp
     rw [hc,show 2 * m - m=m by omega] at hfx'
     rw [add_zero] at hfz';rw [hc] at hxo_in
     exact ⟨x',y',z',fun w => finSumFinEquiv (Sum.inl w),hxyz',htr',hfx',hfy',hfz',
       hzsc,hzdisj,hzo_out,hzo_in,hxo_out,hxo_in,hxsc,hyo,fun a b hab => (hysc a b).mpr hab⟩

 let r:Fin k→ ℕ := fun i => (L[i.val]'(by omega) - 2) / 2
 have hsum_r:(∑ i:Fin k,r i)=t1+t2:=by
   have h2 : ∀ i:Fin k,2 * r i+2=L[i.val]'(by omega):=fun i => by
     have hi:=hL (L[i.val]'(by omega)) (getElem_mem (by omega))
     rcases hi.1 with ⟨m,hm⟩;dsimp [r];omega
   have hsumL:(∑ i:Fin k,L[i.val]'(by omega))=L.sum:=by
     have:L=ofFn (fun i:Fin k => L[i.val]'(by omega)):=by
       apply ext_getElem;simp [hlen];intro i hi _;simp
     conv_rhs => rw [this,List.sum_ofFn]
   have hsum2:(∑ i:Fin k,(2 * r i+2))=L.sum:=by
     rw [← hsumL];exact sum_congr rfl (fun i _ => h2 i)
   rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_fin,smul_eq_mul] at hsum2;rcases hL_ev_sum with ⟨m,hm⟩;omega

 let pref : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r i else 0;let r1:Fin k→ ℕ := fun i => min (r i) (t1 - pref i.val);let r2:Fin k→ ℕ := fun i => r i - r1 i
 have hr12 : ∀ i:Fin k,r1 i+r2 i=r i:=fun i => by dsimp [r1,r2];omega
 have hpref_succ : ∀ n (hn:n < k),pref (n+1)=pref n+r ⟨n,hn⟩:=fun n hn => by
   dsimp [pref];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r i else 0) (mem_univ ⟨n,hn⟩)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r i else 0) (mem_univ ⟨n,hn⟩)).symm;rw [h1,h2]
   have h3 : ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n+1 then r x else 0) =
       ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n then r x else 0):=by
     apply sum_congr rfl;intro x hx;have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
     by_cases hlt:x.val < n
     · simp [hlt,Nat.lt_succ_of_lt hlt]
     · have hnot : ¬ (x.val < n+1):=by omega
       simp [hlt,hnot]
   rw [h3];simp;omega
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
       · have hnot : ¬ (x.val < n+1):=by omega
         simp [hlt,hnot]
     have hih:=ih (by omega)
     rw [h1,h3,show ∑ x ∈ Finset.univ.erase ⟨n,hn⟩,(if x.val < n then r1 x else 0)=min t1 (pref n) by
       rw [h2] at hih;simp at hih;exact hih]
     rw [hpref_succ n hn];simp only [Nat.lt_succ_self,↓reduceIte,r1];omega
 have hpref_k:pref k=t1+t2:=by
   have:pref k = ∑ i:Fin k,r i:=sum_congr rfl (fun i _ => by simp [i.isLt])
   rw [this,hsum_r]
 have hsum_r1:(∑ i:Fin k,r1 i)=t1:=by
   have h1:=hsum_r1_pref k le_rfl
   have h2:(∑ i:Fin k,if i.val < k then r1 i else 0) = ∑ i:Fin k,r1 i :=
     sum_congr rfl (fun i _ => by simp [i.isLt])
   rw [h2,hpref_k] at h1;omega
 have hsum_r2:(∑ i:Fin k,r2 i)=t2:=by
   have h1:(∑ i:Fin k,r1 i)+(∑ i:Fin k,r2 i) = ∑ i:Fin k,r i:=by
     rw [← Finset.sum_add_distrib];exact sum_congr rfl (fun i _ => hr12 i)
   omega

 let S1 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r1 i else 0;let S2 : ℕ → ℕ := fun n => ∑ i:Fin k,if i.val < n then r2 i else 0
 let zdeg : ℕ → Fin k→ ℕ := fun n i => if i.val < n then L[i.val]'(by omega) else 2
 have hind : ∀ n (hn:n≤ k),
     let Dn:=2 * k+2 * (S1 n+S2 n)
     ∃ (x y z:Perm (Fin Dn)) (uE uO:Fin k→ Fin Dn),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=(k+S1 n)::ₘ(k+S2 n)::ₘMultiset.replicate (S1 n+S2 n) 1 ∧
       fullCycleType y=Multiset.replicate (k+(S1 n+S2 n)) 2 ∧
       fullCycleType z=ofList (ofFn (zdeg n)) ∧
       (∀ i:Fin k,oL z (uE i)=zdeg n i∧oL z (uO i)=zdeg n i∧z.SameCycle (uE i) (uO i)) ∧
       (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
       (∀ i:Fin k,oL x (y (uO i))=k+S1 n∧oL x (y (uE i))=k+S2 n ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
       (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))) ∧
       (oL y (uO ⟨k - 1,by omega⟩)=2∧oL y (uE ⟨0,hk0⟩)=2 ∧
         y.SameCycle (uE ⟨0,hk0⟩) (uO ⟨k - 1,by omega⟩)):=by
   intro n;induction n with
   | zero =>
     intro _
     have hS10:S1 0=0:=by simp [S1]
     have hS20:S2 0=0:=by simp [S2]
     have hZ0:ofList (ofFn (zdeg 0))=Multiset.replicate k 2:=by
       have:ofFn (zdeg 0)=List.replicate k 2:=by apply ext_getElem;simp;intro i hi _;simp [zdeg]
       rw [this];rfl
     dsimp only;rw [hS10,hS20,hZ0];simp only [add_zero];rcases _bW k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,_,hzd,hxsc⟩
     refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,fun i => by simpa [zdeg] using hz1 i,hzd,hx1,hxsc,?_⟩
     have h0:=hy1 ⟨k - 1,by omega⟩
     have hmod:(⟨(k - 1+1) % k,Nat.mod_lt _ hk0⟩:Fin k)=⟨0,hk0⟩:=by
       apply Fin.ext;simp [show k - 1+1=k by omega]
     rw [hmod] at h0;exact ⟨h0.2.1,(hy1 ⟨0,hk0⟩).1,h0.2.2⟩
   | succ n ih =>
     intro hnk
     rcases ih (by omega) with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hz0,hzd0,hx0,hxsc0,hy0⟩
     let i0:Fin k:=⟨n,hnk⟩
     have hS1s:S1 (n+1)=S1 n+r1 i0:=by
       dsimp [S1];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r1 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r1 i else 0) (mem_univ i0)).symm
       have h3 : ∑ x ∈ Finset.univ.erase i0,(if x.val < n+1 then r1 x else 0) =
           ∑ x ∈ Finset.univ.erase i0,(if x.val < n then r1 x else 0):=by
         apply sum_congr rfl;intro x hx;have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
         by_cases hlt:x.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · have hnot : ¬ (x.val < n+1):=by omega
           simp [hlt,hnot]
       rw [h1,h2,h3];simp [i0];omega
     have hS2s:S2 (n+1)=S2 n+r2 i0:=by
       dsimp [S2];have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n+1 then r2 i else 0) (mem_univ i0)).symm;have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun i:Fin k => if i.val < n then r2 i else 0) (mem_univ i0)).symm
       have h3 : ∑ x ∈ Finset.univ.erase i0,(if x.val < n+1 then r2 x else 0) =
           ∑ x ∈ Finset.univ.erase i0,(if x.val < n then r2 x else 0):=by
         apply sum_congr rfl;intro x hx;have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
         by_cases hlt:x.val < n
         · simp [hlt,Nat.lt_succ_of_lt hlt]
         · have hnot : ¬ (x.val < n+1):=by omega
           simp [hlt,hnot]
       rw [h1,h2,h3];simp [i0];omega
     have hz_erase : ∃ R:Multiset ℕ,
         ofList (ofFn (zdeg n))=2::ₘR ∧
         ofList (ofFn (zdeg (n+1)))=L[n]'(by omega)::ₘR:=by
       have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=by
         intro h;rw [List.ofFn_eq_map];rfl
       rw [hcoe,hcoe]
       have huniv:(Finset.univ:Finset (Fin k)).val=i0::ₘ(Finset.univ.erase i0).val :=
         (cons_erase (mem_univ i0)).symm
       refine ⟨(Finset.univ.erase i0).val.map (zdeg n),?_,?_⟩
       · rw [huniv,map_cons];simp [zdeg,i0]
       · rw [huniv,map_cons];simp only [zdeg,i0,Nat.lt_succ_self,↓reduceIte];congr 1
         exact Multiset.map_congr rfl (fun x hx => by
           have hne:x.val≠ n:=fun h => (mem_erase.mp (show x ∈ Finset.univ.erase i0 from hx)).1 (Fin.ext h)
           by_cases hlt:x.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · have hnot : ¬ (x.val < n+1):=by omega
             simp [hlt,hnot])
     rcases hz_erase with ⟨Rz,hRz0,hRz1⟩

     rcases hglue_2s (f1:=k+S2 n) (f2:=k+S1 n) (m:=r1 i0) x0 y0 z0 (uO0 i0)
       hxyz0 htr0 (by rw [hfx0,cons_swap]) hfy0 (hfz0.trans hRz0)
       (by simpa [zdeg,i0] using (hz0 i0).2.1) (hx0 i0).1 with
       ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hzsc1,hzdisj1,hzo_out1,hzo_in1,hxo_out1,hxo_in1,hxsc1,hyo1,hysc1⟩

     have hsc_x1 : ¬ x0.SameCycle (y0 (uO0 i0)) (y0 (uE0 i0)):=(hx0 i0).2.2
     have h1_uE_x:oL x1 (y1 (emb1 (uE0 i0)))=k+S2 n:=by
       rw [(hxo_out1 (uE0 i0) hsc_x1).1,(hx0 i0).2.1]
     rcases hglue_2s (f1:=k+S1 n+r1 i0) (f2:=k+S2 n) (m:=r2 i0) x1 y1 z1 (emb1 (uE0 i0))
       hxyz1 htr1 (by rw [hfx1,cons_swap]) hfy1 hfz1
       (hzo_in1 (uE0 i0) (hz0 i0).2.2.symm) h1_uE_x with
       ⟨x2,y2,z2,emb2,hxyz2,htr2,hfx2,hfy2,hfz2,hzsc2,hzdisj2,hzo_out2,hzo_in2,hxo_out2,hxo_in2,hxsc2,hyo2,hysc2⟩
     have h2L_eq:2+2 * r1 i0+2 * r2 i0=L[n]'(by omega):=by
       have h1:r1 i0+r2 i0=(L[n]'(by omega) - 2) / 2:=hr12 i0
       have hi:=hL (L[n]'(by omega)) (getElem_mem (by omega))
       rcases hi.1 with ⟨m,hm⟩;omega
     have hD_eq:2 * k+2 * (S1 n+S2 n)+2 * r1 i0+2 * r2 i0=2 * k+2 * (S1 (n+1)+S2 (n+1)):=by
       omega
     let emb:=fun w => emb2 (emb1 w)
     have hcast : ∀ {D1 D2 : ℕ} (hD:D1=D2) (x y z:Perm (Fin D1)) (uE uO:Fin k→ Fin D1),
         x * y * z=1→ Transitive x y z →
         fullCycleType x=(k+S1 (n+1))::ₘ(k+S2 (n+1))::ₘMultiset.replicate (S1 (n+1)+S2 (n+1)) 1 →
         fullCycleType y=Multiset.replicate (k+(S1 (n+1)+S2 (n+1))) 2 →
         fullCycleType z=ofList (ofFn (zdeg (n+1))) →
         (∀ i:Fin k,oL z (uE i)=zdeg (n+1) i∧oL z (uO i)=zdeg (n+1) i∧z.SameCycle (uE i) (uO i)) →
         (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) →
         (∀ i:Fin k,oL x (y (uO i))=k+S1 (n+1)∧oL x (y (uE i))=k+S2 (n+1) ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) →
         (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))) →
         (oL y (uO ⟨k - 1,by omega⟩)=2∧oL y (uE ⟨0,hk0⟩)=2 ∧
           y.SameCycle (uE ⟨0,hk0⟩) (uO ⟨k - 1,by omega⟩)) →
         ∃ (x' y' z':Perm (Fin D2)) (uE' uO':Fin k→ Fin D2),
           x' * y' * z'=1∧Transitive x' y' z' ∧
           fullCycleType x'=(k+S1 (n+1))::ₘ(k+S2 (n+1))::ₘMultiset.replicate (S1 (n+1)+S2 (n+1)) 1 ∧
           fullCycleType y'=Multiset.replicate (k+(S1 (n+1)+S2 (n+1))) 2 ∧
           fullCycleType z'=ofList (ofFn (zdeg (n+1))) ∧
           (∀ i:Fin k,oL z' (uE' i)=zdeg (n+1) i∧oL z' (uO' i)=zdeg (n+1) i∧z'.SameCycle (uE' i) (uO' i)) ∧
           (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
           (∀ i:Fin k,oL x' (y' (uO' i))=k+S1 (n+1)∧oL x' (y' (uE' i))=k+S2 (n+1) ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
           (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j))) ∧
           (oL y' (uO' ⟨k - 1,by omega⟩)=2∧oL y' (uE' ⟨0,hk0⟩)=2 ∧
             y'.SameCycle (uE' ⟨0,hk0⟩) (uO' ⟨k - 1,by omega⟩)):=by
       intro D1 D2 hD;subst hD;intro x y z uE uO h1 h2 h3 h4 h5 h6 h7 h8 h9 h10;exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
     apply hcast hD_eq x2 y2 z2 (fun i => emb (uE0 i)) (fun i => emb (uO0 i)) hxyz2 htr2
     · rw [hfx2,show k+S1 n+r1 i0=k+S1 (n+1) by omega,
         show k+S2 n+r2 i0=k+S2 (n+1) by omega,
         show S1 n+S2 n+r1 i0+r2 i0=S1 (n+1)+S2 (n+1) by omega]
     · rw [hfy2,← replicate_add,← replicate_add];congr 1;omega
     · rw [hfz2,h2L_eq,← hRz1]
     · intro i;have hsc:z2.SameCycle (emb (uE0 i)) (emb (uO0 i)):=hzsc2 _ _ (hzsc1 _ _ (hz0 i).2.2)
       have hoE:oL z2 (emb (uE0 i))=zdeg (n+1) i:=by
         by_cases hi:i=i0
         · subst hi;rw [hzo_in2 _ (SameCycle.refl _ _),h2L_eq];simp [zdeg,i0]
         · have hnot0 : ¬ z0.SameCycle (uO0 i0) (uE0 i):=fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h)
           have hnot1 : ¬ z1.SameCycle (emb1 (uE0 i0)) (emb1 (uE0 i)):=fun h =>
             hzdisj1 (uE0 i) (uE0 i0) hnot0 (fun h' => hzd0 i0 i (Ne.symm hi) h'.symm) h.symm
           rw [hzo_out2 _ hnot1,hzo_out1 _ hnot0,(hz0 i).1];have hne:i.val≠ n:=fun h => hi (Fin.ext h)
           by_cases hlt:i.val < n
           · simp [zdeg,hlt,Nat.lt_succ_of_lt hlt]
           · have hnot : ¬ (i.val < n+1):=by omega
             simp [zdeg,hlt,hnot]
       exact ⟨hoE,by rw [← _g hsc,hoE],hsc⟩
     · intro i j hij
       by_cases hi:i=i0
       · subst hi;have hnot0 : ¬ z0.SameCycle (uO0 i0) (uE0 j):=fun h => hzd0 i0 j hij ((hz0 i0).2.2.trans h)
         have hnot1 : ¬ z1.SameCycle (emb1 (uE0 i0)) (emb1 (uE0 j)):=fun h =>
           hzdisj1 (uE0 j) (uE0 i0) hnot0 (fun h' => hzd0 i0 j hij h'.symm) h.symm
         exact fun h => hzdisj2 (emb1 (uE0 j)) (emb1 (uE0 i0)) hnot1 (fun h' => hnot1 h'.symm) h.symm
       · have hnot0 : ¬ z0.SameCycle (uO0 i0) (uE0 i):=fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h)
         have hnot1_i : ¬ z1.SameCycle (emb1 (uE0 i0)) (emb1 (uE0 i)):=fun h =>
           hzdisj1 (uE0 i) (uE0 i0) hnot0 (fun h' => hzd0 i0 i (Ne.symm hi) h'.symm) h.symm
         have hnot1_ij : ¬ z1.SameCycle (emb1 (uE0 i)) (emb1 (uE0 j)) :=
           hzdisj1 (uE0 i) (uE0 j) hnot0 (hzd0 i j hij)
         exact hzdisj2 (emb1 (uE0 i)) (emb1 (uE0 j)) hnot1_i hnot1_ij
     · intro i
       have hnot_x1 : ¬ x1.SameCycle (y1 (emb1 (uE0 i0))) (y1 (emb1 (uO0 i))):=by
         have h1:=(hxo_out1 (uE0 i0) (hx0 i0).2.2).2;have h2:=(hxo_in1 (uO0 i) (hxsc0 i0 i).1).2;intro h;exact h1 (h2.trans h.symm)
       have hO:oL x2 (y2 (emb (uO0 i)))=k+S1 (n+1):=by
         rw [(hxo_out2 _ hnot_x1).1,(hxo_in1 (uO0 i) (hxsc0 i0 i).1).1];omega
       have hE:oL x2 (y2 (emb (uE0 i)))=k+S2 (n+1):=by
         have hscE:x1.SameCycle (y1 (emb1 (uE0 i0))) (y1 (emb1 (uE0 i))):=hxsc1 _ _ (hxsc0 i0 i).2;rw [(hxo_in2 _ hscE).1];omega
       have hnot_x2 : ¬ x2.SameCycle (y2 (emb (uO0 i))) (y2 (emb (uE0 i))):=by
         have h1:=(hxo_out2 _ hnot_x1).2;have h2:=(hxo_in2 _ (hxsc1 _ _ (hxsc0 i0 i).2)).2;intro h;exact h1 (h2.trans h.symm)
       exact ⟨hO,hE,hnot_x2⟩
     · intro i j;exact ⟨hxsc2 _ _ (hxsc1 _ _ (hxsc0 i j).1),hxsc2 _ _ (hxsc1 _ _ (hxsc0 i j).2)⟩
     · exact ⟨by rw [hyo2,hyo1,hy0.1],by rw [hyo2,hyo1,hy0.2.1],hysc2 _ _ (hysc1 _ _ hy0.2.2)⟩
 rcases hind k le_rfl with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,_,_,hx,hxsc,hy⟩
 have hZ_eq:ofList (ofFn (zdeg k))=(L:Multiset ℕ):=by
   have:ofFn (zdeg k)=L:=by
     apply ext_getElem;simp [hlen];intro i hi _;simp [zdeg]
   rw [this]
 have hD_eq:2 * k+2 * (S1 k+S2 k)=L.sum:=by
   have h1:S1 k=t1:=by rw [← hsum_r1];exact sum_congr rfl (fun i _ => by simp [i.isLt])
   have h2:S2 k=t2:=by rw [← hsum_r2];exact sum_congr rfl (fun i _ => by simp [i.isLt])
   rcases hL_ev_sum with ⟨m,hm⟩;omega
 have hS1k:S1 k=t1:=by rw [← hsum_r1];exact sum_congr rfl (fun i _ => by simp [i.isLt])
 have hS2k:S2 k=t2:=by rw [← hsum_r2];exact sum_congr rfl (fun i _ => by simp [i.isLt])
 have hrep_x:t1+t2=L.sum - 2 * k - (t1+t2):=by omega
 have hrep_y:Multiset.replicate (k+(t1+t2)) 2=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2:=by
   rw [← replicate_succ];congr 1;omega
 have hfx':fullCycleType x=(k+t1)::ₘ(k+t2)::ₘMultiset.replicate (L.sum - 2 * k - (t1+t2)) 1:=by
   rw [hfx,hS1k,hS2k,← hrep_x]
 have hfy':fullCycleType y=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2:=by
   rw [hfy,hS1k,hS2k,hrep_y]
 have hfz':fullCycleType z=(L:Multiset ℕ):=by rw [hfz,hZ_eq]
 have hx' : ∀ i:Fin k,oL x (y (uO i))=k+t1∧oL x (y (uE i))=k+t2 ∧ ¬ x.SameCycle (y (uO i)) (y (uE i)):=fun i =>
   ⟨(hx i).1.trans (by rw [hS1k]),(hx i).2.1.trans (by rw [hS2k]),(hx i).2.2⟩

 have hcast_fin : ∀ {D1 D2 : ℕ} (hD:D1=D2) (x y z:Perm (Fin D1)) (u1 u2:Fin D1),
     x * y * z=1→ Transitive x y z →
     fullCycleType x=(k+t1)::ₘ(k+t2)::ₘMultiset.replicate (L.sum - 2 * k - (t1+t2)) 1 →
     fullCycleType y=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2 →
     fullCycleType z=(L:Multiset ℕ) →
     oL y u1=2→ oL y u2=2→ y.SameCycle u1 u2 →
     oL x (y u1)=k+t1→ oL x (y u2)=k+t2→ ¬ x.SameCycle (y u1) (y u2) →
     ∃ (x' y' z':Perm (Fin D2)) (u1' u2':Fin D2),
       x' * y' * z'=1∧Transitive x' y' z' ∧
       fullCycleType x'=(k+t1)::ₘ(k+t2)::ₘMultiset.replicate (L.sum - 2 * k - (t1+t2)) 1 ∧
       fullCycleType y'=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2 ∧
       fullCycleType z'=(L:Multiset ℕ) ∧
       oL y' u1'=2∧oL y' u2'=2∧y'.SameCycle u1' u2' ∧
       oL x' (y' u1')=k+t1∧oL x' (y' u2')=k+t2 ∧ ¬ x'.SameCycle (y' u1') (y' u2'):=by
   intro D1 D2 hD;subst hD;intro x y z u1 u2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11;exact ⟨x,y,z,u1,u2,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
 have hx0':=hx' ⟨k - 1,by omega⟩
 have hx1':=hx' ⟨0,hk0⟩
 have hnot_sc : ¬ x.SameCycle (y (uO ⟨k - 1,by omega⟩)) (y (uE ⟨0,hk0⟩)):=fun h =>
   (hx' ⟨0,hk0⟩).2.2 ((hxsc ⟨0,hk0⟩ ⟨k - 1,by omega⟩).1.trans h)
 exact hcast_fin hD_eq x y z (uO ⟨k - 1,by omega⟩) (uE ⟨0,hk0⟩) hxyz htr hfx' hfy' hfz'
   hy.1 hy.2.1 hy.2.2.symm hx0'.1 hx1'.2.1 hnot_sc

private lemma _aK {k : ℕ} (hk:2≤ k) (L:List ℕ) (hlen:L.length=k)
   (hL : ∀ x ∈ L,Even x∧2≤ x) {t1 t2 : ℕ} (ht:t1+t2+k=L.sum / 2) :
   ∃ (x y z:Perm (Fin L.sum)) (uZ1 uZ2:Fin L.sum),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(k+t1)::ₘ(k+t2)::ₘMultiset.replicate (L.sum - 2 * k - (t1+t2)) 1 ∧
     fullCycleType y=(L:Multiset ℕ) ∧
     fullCycleType z=2::ₘMultiset.replicate (k - 1+(t1+t2)) 2 ∧
     oL z uZ1=2∧oL z uZ2=2∧z.SameCycle uZ1 uZ2 ∧
     oL x (y uZ1)=k+t1∧oL x (y uZ2)=k+t2 ∧ ¬ x.SameCycle (y uZ1) (y uZ2):=by
 rcases _az hk L hlen hL ht with
   ⟨X,Y,Z,u1,u2,hXYZ,htrX,hfx,hfy,hfz,hy1,hy2,hysc,hx1,hx2,hxnot⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_l hxyz];rw [_l hXYZ] at htrX
   have hle:Subgroup.closure ({Y,Z}:Set (Perm (Fin L.sum))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin L.sum))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqY | hq'
     · rw [hqY,← inv_inv Y];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Z]
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htrX a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hy_eq : ∀ w:Fin L.sum,y w=X (Y w):=fun w => by
   have h1:Z⁻¹ = X * Y:=by
     calc Z⁻¹ = (X * Y * Z) * Z⁻¹ := by rw [hXYZ,one_mul]
       _=X * Y:=by group
   change Z⁻¹ w=X (Y w);rw [h1,Perm.mul_apply]
 have hoL_x : ∀ w:Fin L.sum,oL x (y w)=oL X (Y w):=fun w => by
   rw [hy_eq w];change oL X⁻¹ (X (Y w))=oL X (Y w)
   rw [_a7];exact (_g (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin L.sum,x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=fun a b => by
   rw [hy_eq a,hy_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_r]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 exact ⟨x,y,z,u1,u2,hxyz,htr,by rw [_k,hfx],by rw [_k,hfz],
   by rw [_k,hfy],by rw [_a7,hy1],by rw [_a7,hy2],
   (_r _ _ _).mpr hysc,by rw [hoL_x,hx1],by rw [hoL_x,hx2],mt (hsc_x u1 u2).mp hxnot⟩

private lemma _bZ {d p q s w v u : ℕ} {Bp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hu3:3≤ u) (hu_lt_v:u < v)
   (hBp_ev : ∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+u+Cp1.sum=d)
   (hBC:Bp0.card+Cp1.card+4=p+q)
   (hC4:4≤ Cp1.card+2)
   (hloC : ¬ (p - 2≤ (Cp1.sort (· ≤ ·)).length))
   (hno_star_vq:q≤ Bp0.card+1 →
     v≤ _a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+1 ∨
     d < _a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+p+1) :
   u+2≤ w+_d (Bp0.sort (· ≤ ·)) (q - 2):=by
 have _:=hv4;have _:=hu3
 set Lb:=Bp0.sort (· ≤ ·);set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp0:=sort_eq Bp0 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp1:=sort_eq Cp1 (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2
 have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2.1
 have h2c:=_x hLc2
 have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
 set Bno1:=w::ₘBp0
 have hBno1_2 : ∀ x ∈ Bno1,2≤ x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | hx';omega;exact (hBp_ev x hx').2.1
 have hBno1_ev : ∀ x ∈ Bno1,Even x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | hx';exact hw_ev;exact (hBp_ev x hx').1
 set LB:=Bno1.sort (· ≤ ·)
 have hLB_len:LB.length=Bp0.card+1:=by simp [LB,Bno1]
 have hLB_coe:(LB:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hLB_sort:LB.Pairwise (· ≤ ·):=pairwise_sort Bno1 (· ≤ ·)
 have hLB_sum:LB.sum=w+Bp0.sum:=by
   rw [← sum_coe,hLB_coe];simp [Bno1]
 have hLB_eq:LB=Lb ++ [w]:=by
   have h1:(Lb ++ [w]).Pairwise (· ≤ ·):=by
     rw [List.pairwise_append]
     exact ⟨hsort_b,List.pairwise_singleton _ _,fun x hx y hy => by
       rw [List.mem_singleton.mp hy];exact (hLb_bd x hx).2⟩
   have hperm:(Lb ++ [w]).Perm LB:=by
     rw [← coe_eq_coe,← coe_add,hLb_coe,hLB_coe];change Bp0+{w}=w::ₘBp0;rw [add_comm,singleton_add]
   exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1 hLB_sort hperm).symm
 have hmax_Bno1:_d LB (q - 1)=w+_d Lb (q - 2):=by
   rw [_d,hLB_eq,List.length_append,List.length_singleton]
   have hdrop:(Lb ++ [w]).drop (Lb.length+1 - (q - 1))=Lb.drop (Lb.length - (q - 2)) ++ [w]:=by
     rw [List.drop_append_of_le_length (by omega)];congr 2;omega
   rw [hdrop,sum_append,List.sum_singleton,_d];omega
 rcases hno_star_vq (by omega) with hv_le | hd_lt
 · have hmin_ev:Even (_a LB (q - 1)):=by
     have hL_ev : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=by
       intro L hL;induction L with
       | nil => exact ⟨0,rfl⟩
       | cons a t ih => rw [List.sum_cons];exact (hL a (by simp)).add (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
     exact hL_ev _ (fun x hx => hBno1_ev x ((mem_sort (· ≤ ·)).mp (mem_of_mem_take hx)))
   have hv_le_min:v≤ _a LB (q - 1):=by
     rcases hv_ev with ⟨rv,hrv⟩;rcases hmin_ev with ⟨rm,hrm⟩;omega
   have hmin_le_max:_a LB (q - 1)≤ _d LB (q - 1) :=
     _v hLB_sort (by omega)
   by_cases hlt_um:u+2≤ _d LB (q - 1)
   · omega
   · exfalso
     have hmul:=_bB hLB_sort (k:=q - 1) (by omega)
     have hCp1_sum:4≤ Cp1.sum:=by
       have:=_b (s:=Cp1) (m:=2) (fun y hy => (hCp_ev y hy).2.1);omega
     have hge2v:2 * v+2≤ LB.sum:=by
       rcases hu_odd with ⟨ru,hru⟩;rcases hv_ev with ⟨rv,hrv⟩;omega
     have hmax_eq:_d LB (q - 1)=v:=by
       rcases hu_odd with ⟨ru,hru⟩;rcases hv_ev with ⟨rv,hrv⟩;omega
     rw [hmax_eq] at hmul;have h1:(q - 1) * (2 * v+2)≤ LB.length * v:=le_trans (Nat.mul_le_mul_left _ hge2v) hmul
     have h2:LB.length≤ 2 * q - 2:=by omega
     have h3:(2 * q - 2) * v < (q - 1) * (2 * v+2):=by
       have hq2:2 * q - 2=(q - 1) * 2:=by omega
       have hq1:1≤ q - 1:=by omega
       rw [hq2,mul_assoc];nlinarith only [hq1]
     have h4:LB.length * v≤ (2 * q - 2) * v:=Nat.mul_le_mul_right v h2;omega
 · have hcomp_LB:=_e LB (k:=q - 1) (by omega)
   have hr_eq:LB.length - (q - 1)=p - 2 - Lc.length:=by omega
   rw [hr_eq] at hcomp_LB
   have hmax_LB_ge:w+2 * (p - 3 - Lc.length)≤ _d LB (p - 2 - Lc.length):=by
     have hdrop_sum:_d LB (p - 2 - Lc.length)=(LB.drop (q - 1)).sum:=by
       simp only [_d];congr 2;omega
     rw [hdrop_sum]
     have hlast:w ∈ LB.drop (q - 1):=by
       rw [hLB_eq,List.drop_append_of_le_length (by omega)];simp
     have hge2_drop : ∀ x ∈ LB.drop (q - 1),2≤ x:=fun x hx =>
       hBno1_2 x ((mem_sort (· ≤ ·)).mp (mem_of_mem_drop hx))
     have hM:=_b (s:=((LB.drop (q - 1):List ℕ):Multiset ℕ).erase w) (m:=2)
       (fun x hx => hge2_drop x (mem_of_mem_erase hx))
     have hcard_e:=card_erase_add_one (a:=w) (s:=((LB.drop (q - 1):List ℕ):Multiset ℕ)) hlast;have hsum_e:=sum_erase (a:=w) (s:=((LB.drop (q - 1):List ℕ):Multiset ℕ)) hlast
     have hlen_d:(LB.drop (q - 1)).length=p - 2 - Lc.length:=by simp [length_drop];omega
     simp only [coe_card,sum_coe] at hcard_e hsum_e;omega
   have hmin_le_max:_a LB (q - 1)≤ _d LB (q - 1):=_v hLB_sort (by omega)
   omega

private lemma _bJ {d p q s w v u : ℕ} {Bp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hu3:3≤ u) (hu_lt_v:u < v)
   (hBp_ev : ∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+u+Cp1.sum=d)
   (hBC:Bp0.card+Cp1.card+4=p+q)
   (hC4:4≤ Cp1.card+2)
   (hno_star_vq:q≤ Bp0.card+1 →
     v≤ _a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+1 ∨
     d < _a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+p+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘu::ₘCp1 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp0.sort (· ≤ ·);set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp0:=sort_eq Bp0 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp1:=sort_eq Cp1 (· ≤ ·)
 have hLb_sum:1+w+(0:Multiset ℕ).sum+Lb.sum=d:=by
   rw [← sum_coe,hLb_coe];simpa using hB_sum
 have hLc_sum:v+({u}:Multiset ℕ).sum+Lc.sum=d:=by
   rw [← sum_coe,hLc_coe];simpa using hC_sum
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2
 have hBC':Lb.length+Lc.length+(0:Multiset ℕ).card+({u}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_zero,card_singleton];omega
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1

 have hP_hi_p :
     (1+_a Lc (p - 2 - min Lb.length (p - 2))≤ w+_d Lb (min Lb.length (p - 2))) ∧
     (p≤ w+_d Lb (min Lb.length (p - 2))) ∧
     (1+_a Lc (p - 2 - min Lb.length (p - 2))≤ d - q):=by
   by_cases hhiB:p - 2≤ Lb.length
   · have hmin:min Lb.length (p - 2)=p - 2:=Nat.min_eq_right hhiB;rw [hmin,Nat.sub_self,_a,take_zero,sum_nil];have h2:=_o hLb2 (k:=p - 2) hhiB;omega
   · have hmin:min Lb.length (p - 2)=Lb.length:=Nat.min_eq_left (by omega)
     rw [hmin]
     have hmax_all:_d Lb Lb.length=Lb.sum:=by simp [_d]
     have hcomp:=_e Lc (k:=p - 2 - Lb.length) (by omega)
     have hrem_eq:Lc.length - (p - 2 - Lb.length)=q - 2:=by omega
     rw [hrem_eq] at hcomp
     have h2c:=_o hLc2 (k:=q - 2) (by omega)
     have h2b:=_x hLb2
     have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
     have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
     omega
 have hQ_lo_p :
     (2+_a Lb (max 0 (p - 2 - Lc.length))≤ (v - 1)+_d Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_a Lb (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_d Lc (p - 2 - max 0 (p - 2 - Lc.length))):=by
   by_cases hloC:p - 2≤ Lc.length
   · have hmax0:max 0 (p - 2 - Lc.length)=0:=by omega
     rw [hmax0,_a,take_zero,sum_nil,Nat.sub_zero];have h2:=_o hLc2 (k:=p - 2) hloC;omega
   · have hmax0:max 0 (p - 2 - Lc.length)=p - 2 - Lc.length:=by omega
     rw [hmax0,show p - 2 - (p - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_d Lc Lc.length=Lc.sum:=by simp [_d]
     have hcomp:=_e Lb (k:=p - 2 - Lc.length) (by omega)
     have hrem_eq:Lb.length - (p - 2 - Lc.length)=q - 2:=by omega
     rw [hrem_eq] at hcomp
     have h2b:=_o hLb2 (k:=q - 2) (by omega)
     have h2c:=_x hLc2
     have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
     have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
     have hu2_le:u+2≤ w+_d Lb (q - 2) :=
       _bZ hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hu3 hu_lt_v
         hBp_ev hCp_ev hB_sum hC_sum hBC hC4 hloC hno_star_vq
     omega

 rcases _aI (f1:=p) (f2:=q) (s:=s) (B_res:=0) (C_res:={u}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
   (by omega) (by omega) (by omega) (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];omega)
   hLb_bd hLc_bd hLb_sum hLc_sum hBC'
   (by simp only [card_zero,card_singleton];omega) hP_hi_p hQ_lo_p with
   ⟨k,hk_le,hk_f,hkc_le,hov⟩ | ⟨k2,hk2_lt,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rcases _X (f1:=p) (f2:=q) (s:=s) (B_res:=0) (C_res:={u}) hp3 (by omega) hd_eq
       hw_ev hw4 hv_ev hv4 hu_odd hu3 (Or.inr ⟨rfl,rfl⟩) hBp_ev hCp_ev
       (by simp only [sum_zero,add_zero];exact hB_sum)
       (by simp only [sum_singleton];exact hC_sum)
       (by simp only [card_zero,card_singleton];omega)
       (by omega) hk_f (by omega) hov with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,hfx,by simpa only [zero_add] using hfy,by simpa only [singleton_add] using hfz,hxyz,htr⟩
 ·
   have hP_hi_q :
       (1+_a Lc (q - 2 - min Lb.length (q - 2))≤ w+_d Lb (min Lb.length (q - 2))) ∧
       (q≤ w+_d Lb (min Lb.length (q - 2))) ∧
       (1+_a Lc (q - 2 - min Lb.length (q - 2))≤ d - p):=by
     by_cases hhiB:q - 2≤ Lb.length
     · rw [Nat.min_eq_right hhiB,Nat.sub_self,_a,take_zero,sum_nil];have h2:=_o hLb2 (k:=q - 2) hhiB;omega
     · rw [Nat.min_eq_left (by omega:Lb.length≤ q - 2)]
       have hmax_all:_d Lb Lb.length=Lb.sum:=by simp [_d]
       have hcomp:=_e Lc (k:=q - 2 - Lb.length) (by omega)
       rw [show Lc.length - (q - 2 - Lb.length)=p - 2 by omega] at hcomp
       have h2c:=_o hLc2 (k:=p - 2) (by omega)
       have h2b:=_x hLb2
       have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]
       have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
       omega
   have hQ_lo_q :
       (2+_a Lb (max 0 (q - 2 - Lc.length))≤ (v - 1)+_d Lc (q - 2 - max 0 (q - 2 - Lc.length))) ∧
       (2+_a Lb (max 0 (q - 2 - Lc.length))≤ d - p) ∧
       (q≤ (v - 1)+_d Lc (q - 2 - max 0 (q - 2 - Lc.length))):=by
     by_cases hloC:q - 2≤ Lc.length
     · rw [show max 0 (q - 2 - Lc.length)=0 by omega,_a,take_zero,sum_nil,Nat.sub_zero]
       have h2:=_o hLc2 (k:=q - 2) hloC;omega
     · rw [show max 0 (q - 2 - Lc.length)=q - 2 - Lc.length by omega,
         show q - 2 - (q - 2 - Lc.length)=Lc.length by omega]
       have hmax_all:_d Lc Lc.length=Lc.sum:=by simp [_d]
       have hcomp:=_e Lb (k:=q - 2 - Lc.length) (by omega)
       rw [show Lb.length - (q - 2 - Lc.length)=p - 2 by omega] at hcomp
       have h2b:=_o hLb2 (k:=p - 2) (by omega)
       have h2b_all:=_x hLb2;have h2c:=_x hLc2
       have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,hLb_coe]
       have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,hLc_coe]

       have hle_m1:_a Lb (k2+1)≤ _d Lb (k2+1):=_v hsort_b (by omega)
       have hle_m2:_d Lb (k2+1)≤ _d Lb (p - 2):=_ar Lb (by omega)
       omega
   rcases _aI (f1:=q) (f2:=p) (s:=s) (B_res:=0) (C_res:={u}) hsort_b hsort_c (by omega) hp3 hs2 (by omega)
     (by omega) (by omega) (by omega) (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];omega)
     hLb_bd hLc_bd hLb_sum hLc_sum (by omega)
     (by simp only [card_zero,card_singleton];omega) hP_hi_q hQ_lo_q with
     ⟨k,hk_le,hk_f,hkc_le,hov⟩ | ⟨k1,hk1_lt,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · have hres:=_X (f1:=q) (f2:=p) (s:=s) (B_res:=0) (C_res:={u}) (by omega) hp3 (by omega)
       hw_ev hw4 hv_ev hv4 hu_odd hu3 (Or.inr ⟨rfl,rfl⟩) hBp_ev hCp_ev
       (by simp only [sum_zero,add_zero];exact hB_sum)
       (by simp only [sum_singleton];exact hC_sum)
       (by simp only [card_zero,card_singleton];omega)
       (by omega) hk_f (by omega) hov
     rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [cons_swap] at hfx;exact hfx,
       by simpa only [zero_add] using hfy,by simpa only [singleton_add] using hfz,hxyz,htr⟩
   ·
     exfalso
     exact _bu (rC:=u) hsort_b hsort_c (by omega) (by omega) (by omega) (by omega)
       (fun x hx => (hLb_bd x hx).2) (fun y hy => (hLc_bd y hy).2)
       (by simp only [sum_zero,add_zero] at hLb_sum;exact hLb_sum)
       (by simp only [sum_singleton] at hLc_sum;exact hLc_sum) (by omega)
       hk1_lt hkc1_pos hkc1_le hj1_p hj1_q hk2_lt hkc2_pos hkc2_le hj2_p hj2_q

private lemma _bf {d p q s w v a b k1 k2 kc1 kc2 : ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv4:4≤ v)
   (hB_sum:4+a * w=d) (hC_sum:b * v=d) (hBC:a+2+b=p+q)
   (hk12:k1+k2+2=a) (hkc12:kc1+kc2=b)
   (hkp:k2+kc2=p - 2) (hkc1_pos:1≤ kc1) (hkc2_pos:1≤ kc2)
   (heq2:kc2 * v=(k2+1) * w+2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘMultiset.replicate a w ∧
     fullCycleType z=Multiset.replicate b v ∧
     x * y * z=1∧Transitive x y z:=by
 have heq1:kc1 * v=(k1+1) * w+2:=by
   have h1:(kc1+kc2) * v=b * v:=by rw [hkc12]
   have h2:(k1+1+(k2+1)) * w=a * w:=by congr 1;omega
   rw [Nat.add_mul] at h1 h2;omega
 set d1:=(k2+1) * w+1;set d2:=d - d1;have hd1_def:d1=(k2+1) * w+1:=rfl
 have hd2_eq:d2=kc1 * v+1:=by
   have h1:(kc1+kc2) * v=b * v:=by rw [hkc12]
   rw [Nat.add_mul] at h1;omega
 have hd1_lo:p≤ d1:=by
   have hk2c:k2+kc2+2=p:=by omega
   nlinarith only [hw4,hv4,heq2,hk2c,hd1_def,hp3]
 have hd2_lo:q+1≤ d2:=by
   have hkq:k1+1+kc1+1=q:=by omega
   nlinarith only [hw4,hv4,heq1,hd2_eq,hkq,hp3,hpq]

 have hT2_mt:_i (d2 - 1) (2::ₘMultiset.replicate (k1+1) w) (Multiset.replicate kc1 v):=by
   apply _y q
   · simp only [card_cons,card_replicate];omega
   · exact cons_ne_zero
   · exact card_pos.mp (by simp;omega)
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · rw [mem_replicate.mp hx' |>.2];omega
   · intro y hy;rw [(mem_replicate.mp hy).2];omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · simp only [sum_replicate,smul_eq_mul];omega
   · set g:=((2::ₘMultiset.replicate (k1+1) w)+Multiset.replicate kc1 v).gcd
     have hg_le2:g≤ 2:=_ak (by omega)
       (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
     have hcard_eq:(2::ₘMultiset.replicate (k1+1) w).card+(Multiset.replicate kc1 v).card - 1=q - 1:=by
       simp only [card_cons,card_replicate];omega
     rw [hcard_eq]
     have hkq:k1+1+kc1+1=q:=by omega
     have h2q':2 * (k1+1+kc1)+1≤ d2:=by nlinarith only [hw4,hv4,heq1,hd2_eq]
     have h2q:2 * (q - 1)≤ d2 - 1:=by omega
     exact le_trans (Nat.mul_le_mul_right _ hg_le2) h2q
 have hT2:_j d2 (3::ₘMultiset.replicate (k1+1) w) (1::ₘMultiset.replicate kc1 v) 3 1 :=
   _b3 (by omega) (by omega)
     (by simp only [card_replicate];omega) (by simpa using hT2_mt)
 have hT1:_j d1 ((w - 3)::ₘ1::ₘ3::ₘMultiset.replicate k2 w)
     ((v - 1)::ₘMultiset.replicate (kc2 - 1) v) (w - 3) (v - 1):=by
   apply _a4 d1
   · simp only [card_cons,card_replicate];omega
   · omega
   · omega
   · omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · omega
     · rcases mem_cons.mp hx1 with rfl | hx2
       · omega
       · rw [(mem_replicate.mp hx2).2];omega
   · intro y hy;rw [(mem_replicate.mp hy).2];omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul]
     have:(k2+1) * w=w+k2 * w:=by ring
     omega
   · simp only [sum_replicate,smul_eq_mul]
     have:kc2 * v=v+(kc2 - 1) * v:=by
       have h1:kc2=1+(kc2 - 1):=by omega
       conv_lhs => rw [h1,Nat.add_mul,one_mul]
     omega
   · simp only [card_cons,card_replicate];omega
   · exact Or.inl (mem_cons_self _ _)
 rcases _b0 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 apply _a6 (show d1+d2=d by omega)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:(1::ₘ3::ₘMultiset.replicate k2 w).card+(Multiset.replicate (kc2 - 1) v).card+1=p:=by
     simp only [card_cons,card_replicate];omega
   have h2:(Multiset.replicate (k1+1) w).card+(Multiset.replicate kc1 v).card+1=q:=by
     simp only [card_replicate];omega
   rw [h1,h2]
   have hs_eq:(d1 - p)+(d2 - q)=s:=by omega
   rw [← hs_eq,replicate_add];simp only [← singleton_add];abel
 · rw [hfy,show w - 3+3=w by omega]
   have hrep:w::ₘ(Multiset.replicate k2 w+Multiset.replicate (k1+1) w)=Multiset.replicate a w:=by
     rw [← replicate_add,← replicate_succ];congr 1;omega
   calc w::ₘ((1::ₘ3::ₘMultiset.replicate k2 w)+Multiset.replicate (k1+1) w)
       = 1::ₘ3::ₘ(w::ₘ(Multiset.replicate k2 w+Multiset.replicate (k1+1) w)):=by
           simp only [← singleton_add];abel
     _=1::ₘ3::ₘMultiset.replicate a w:=by rw [hrep]
 · rw [hfz,show v - 1+1=v by omega,← replicate_add,← replicate_succ]
   congr 1;omega

private lemma _bY {d p q s w v u : ℕ} {Bp1 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hu3:3≤ u) (hu_lt_w:u < w)
   (hBp_ev : ∀ x ∈ Bp1,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+u+Bp1.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp1.card+Cp0.card+4=p+q)
   (hB4:4≤ Bp1.card+3)
   (hhiB : ¬ (p - 2≤ (Bp1.sort (· ≤ ·)).length))
   (hno_star_wq:q≤ Cp0.card+1 →
     w≤ _a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+1 ∨
     d < _a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+p+1) :
   u+2≤ v+_d (Cp0.sort (· ≤ ·)) (q - 2):=by
 have _:=hw4;have _:=hu3
 set Lb:=Bp1.sort (· ≤ ·);set Lc:=Cp0.sort (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp1:=sort_eq Bp1 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp0:=sort_eq Cp0 (· ≤ ·)
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2.1
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2
 have h2b:=_x hLb2
 have hLb_s:Lb.sum=Bp1.sum:=by rw [← sum_coe,hLb_coe]
 set Cfull:=v::ₘCp0
 set LC:=Cfull.sort (· ≤ ·)
 have hLC_len:LC.length=Cp0.card+1:=by simp [LC,Cfull]
 have hLC_coe:(LC:Multiset ℕ)=Cfull:=sort_eq Cfull (· ≤ ·)
 have hLC_sort:LC.Pairwise (· ≤ ·):=pairwise_sort Cfull (· ≤ ·)
 have hLC_sum:LC.sum=v+Cp0.sum:=by rw [← sum_coe,hLC_coe];simp [Cfull]
 have hCfull_2 : ∀ y ∈ Cfull,2≤ y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hy';omega;exact (hCp_ev y hy').2.1
 have hCfull_ev : ∀ y ∈ Cfull,Even y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hy';exact hv_ev;exact (hCp_ev y hy').1
 have hLC_eq:LC=Lc ++ [v]:=by
   have h1:(Lc ++ [v]).Pairwise (· ≤ ·):=by
     rw [List.pairwise_append]
     exact ⟨hsort_c,List.pairwise_singleton _ _,fun x hx y hy => by
       rw [List.mem_singleton.mp hy];exact (hLc_bd x hx).2⟩
   have hperm:(Lc ++ [v]).Perm LC:=by
     rw [← coe_eq_coe,← coe_add,hLc_coe,hLC_coe];change Cp0+{v}=v::ₘCp0;rw [add_comm,singleton_add]
   exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1 hLC_sort hperm).symm
 have hmax_Cfull:_d LC (q - 1)=v+_d Lc (q - 2):=by
   rw [_d,hLC_eq,List.length_append,List.length_singleton]
   have hdrop:(Lc ++ [v]).drop (Lc.length+1 - (q - 1))=Lc.drop (Lc.length - (q - 2)) ++ [v]:=by
     rw [List.drop_append_of_le_length (by omega)];congr 2;omega
   rw [hdrop,sum_append,List.sum_singleton,_d];omega
 rcases hno_star_wq (by omega) with hw_le | hd_lt
 · have hmin_ev:Even (_a LC (q - 1)):=by
     have hL_ev : ∀ L:List ℕ,(∀ y ∈ L,Even y)→ Even L.sum:=by
       intro L hL;induction L with
       | nil => exact ⟨0,rfl⟩
       | cons a t ih => rw [List.sum_cons];exact (hL a (by simp)).add (ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)))
     exact hL_ev _ (fun y hy => hCfull_ev y ((mem_sort (· ≤ ·)).mp (mem_of_mem_take hy)))
   have hw_le_min:w≤ _a LC (q - 1):=by
     rcases hw_ev with ⟨rw_,hrw⟩;rcases hmin_ev with ⟨rm,hrm⟩;omega
   have hmin_le_max:_a LC (q - 1)≤ _d LC (q - 1):=_v hLC_sort (by omega)
   by_cases hlt_um:u+2≤ _d LC (q - 1)
   · omega
   · exfalso
     have hmul:=_bB hLC_sort (k:=q - 1) (by omega)
     have hBp1_sum:2≤ Bp1.sum:=by
       have:=_b (s:=Bp1) (m:=2) (fun x hx => (hBp_ev x hx).2.1);omega
     have hge2w:2 * w+2≤ LC.sum:=by
       rcases hu_odd with ⟨ru,hru⟩;rcases hw_ev with ⟨rw_,hrw⟩;omega
     have hmax_eq:_d LC (q - 1)=w:=by
       rcases hu_odd with ⟨ru,hru⟩;rcases hw_ev with ⟨rw_,hrw⟩;omega
     rw [hmax_eq] at hmul;have h1:(q - 1) * (2 * w+2)≤ LC.length * w:=le_trans (Nat.mul_le_mul_left _ hge2w) hmul
     have h2:LC.length≤ 2 * q - 2:=by omega
     have h3:(2 * q - 2) * w < (q - 1) * (2 * w+2):=by
       have hq2:2 * q - 2=(q - 1) * 2:=by omega
       have hq1:1≤ q - 1:=by omega
       rw [hq2,mul_assoc];nlinarith only [hq1]
     have h4:LC.length * w≤ (2 * q - 2) * w:=Nat.mul_le_mul_right w h2;omega
 · have hcomp_LC:=_e LC (k:=q - 1) (by omega)
   have hr_eq:LC.length - (q - 1)=p - 2 - Lb.length:=by omega
   rw [hr_eq] at hcomp_LC
   have hmax_LC_ge:v+2 * (p - 3 - Lb.length)≤ _d LC (p - 2 - Lb.length):=by
     have hdrop_sum:_d LC (p - 2 - Lb.length)=(LC.drop (q - 1)).sum:=by
       simp only [_d];congr 2;omega
     rw [hdrop_sum]
     have hlast:v ∈ LC.drop (q - 1):=by
       rw [hLC_eq,List.drop_append_of_le_length (by omega)];simp
     have hge2_drop : ∀ y ∈ LC.drop (q - 1),2≤ y:=fun y hy =>
       hCfull_2 y ((mem_sort (· ≤ ·)).mp (mem_of_mem_drop hy))
     have hM:=_b (s:=((LC.drop (q - 1):List ℕ):Multiset ℕ).erase v) (m:=2)
       (fun y hy => hge2_drop y (mem_of_mem_erase hy))
     have hcard_e:=card_erase_add_one (a:=v) (s:=((LC.drop (q - 1):List ℕ):Multiset ℕ)) hlast;have hsum_e:=sum_erase (a:=v) (s:=((LC.drop (q - 1):List ℕ):Multiset ℕ)) hlast
     have hlen_d:(LC.drop (q - 1)).length=p - 2 - Lb.length:=by simp [length_drop];omega
     simp only [coe_card,sum_coe] at hcard_e hsum_e;omega
   have hmin_le_max:_a LC (q - 1)≤ _d LC (q - 1):=_v hLC_sort (by omega)
   omega

private lemma _bF {d p q s w v u k1 k2 : ℕ} {Bp1 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu3:3≤ u) (hu_lt_w:u < w)
   (hBp_ev : ∀ x ∈ Bp1,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+u+Bp1.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp1.card+Cp0.card+4=p+q)
   (hk1_lt:k1 < (Bp1.sort (· ≤ ·)).length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp0.sort (· ≤ ·)).length)
   (hj1_p:w+_d (Bp1.sort (· ≤ ·)) k1 < 1+_a (Cp0.sort (· ≤ ·)) (q - 2 - k1))
   (hj1_q:(v - 1)+_d (Cp0.sort (· ≤ ·)) (q - 2 - k1 - 1) < 2+_a (Bp1.sort (· ≤ ·)) (k1+1))
   (hk2_lt:k2 < (Bp1.sort (· ≤ ·)).length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp0.sort (· ≤ ·)).length)
   (hj2_p:w+_d (Bp1.sort (· ≤ ·)) k2 < 1+_a (Cp0.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_d (Cp0.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_a (Bp1.sort (· ≤ ·)) (k2+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘu::ₘBp1 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·);set Lc:=Cp0.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp1:=sort_eq Bp1 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp0:=sort_eq Cp0 (· ≤ ·)
 have hLb_sum:1+w+u+Lb.sum=d:=by rw [← sum_coe,hLb_coe];exact hB_sum
 have hLc_sum:v+Lc.sum=d:=by rw [← sum_coe,hLc_coe];exact hC_sum
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2
 set B_len:=Lb.length;set C_len:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2;have hB_len_def:B_len=Lb.length:=rfl;have hC_len_def:C_len=Lc.length:=rfl;have hkc1_def:kc1=q - 2 - k1:=rfl;have hkc2_def:kc2=p - 2 - k2:=rfl
 have hlist_ev_sum : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=by
   intro L hL;induction L with
   | nil => exact ⟨0,rfl⟩
   | cons a t ih => rw [List.sum_cons];exact (hL a (by simp)).add (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
 have hLb_ev' : ∀ x ∈ Lb,Even x:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).1
 have hLc_ev' : ∀ y ∈ Lc,Even y:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).1
 have hj1_p':w+_d Lb k1≤ _a Lc kc1:=by
   have h1:Even (_d Lb k1):=hlist_ev_sum (Lb.drop (Lb.length - k1)) (fun x hx => hLb_ev' x (mem_of_mem_drop hx));have h2:Even (_a Lc kc1):=hlist_ev_sum (Lc.take kc1) (fun y hy => hLc_ev' y (mem_of_mem_take hy));rcases hw_ev with ⟨rw_,hrw⟩;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
 have hj2_p':w+_d Lb k2≤ _a Lc kc2:=by
   have h1:Even (_d Lb k2):=hlist_ev_sum (Lb.drop (Lb.length - k2)) (fun x hx => hLb_ev' x (mem_of_mem_drop hx));have h2:Even (_a Lc kc2):=hlist_ev_sum (Lc.take kc2) (fun y hy => hLc_ev' y (mem_of_mem_take hy));rcases hw_ev with ⟨rw_,hrw⟩;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
 have hj1_q':v+_d Lc (kc1 - 1)≤ 2+_a Lb (k1+1):=by
   have h1:Even (_d Lc (kc1 - 1)):=hlist_ev_sum (Lc.drop (Lc.length - (kc1 - 1))) (fun y hy => hLc_ev' y (mem_of_mem_drop hy));have h2:Even (_a Lb (k1+1)):=hlist_ev_sum (Lb.take (k1+1)) (fun x hx => hLb_ev' x (mem_of_mem_take hx));rcases hv_ev with ⟨rv,hrv⟩;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
 have hj2_q':v+_d Lc (kc2 - 1)≤ 2+_a Lb (k2+1):=by
   have h1:Even (_d Lc (kc2 - 1)):=hlist_ev_sum (Lc.drop (Lc.length - (kc2 - 1))) (fun y hy => hLc_ev' y (mem_of_mem_drop hy));have h2:Even (_a Lb (k2+1)):=hlist_ev_sum (Lb.take (k2+1)) (fun x hx => hLb_ev' x (mem_of_mem_take hx));rcases hv_ev with ⟨rv,hrv⟩;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
 have hsum_idx:(k1+k2)+(kc1+kc2)=B_len+C_len:=by omega
 have hnot_ge : ¬ (B_len≤ k1+k2):=by
   intro hge
   have hmax_b:Lb.sum≤ _d Lb k1+_d Lb k2:=by
     have h1:=_ar Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_v hsort_b (k:=k2) (by omega)
     have h3:=_e Lb (k:=k2) (by omega);omega
   have hmin_c:_a Lc kc1+_a Lc kc2≤ Lc.sum:=by
     have h1:=_b1 Lc (show kc1≤ Lc.length - kc2 by omega)
     have h2:=_v hsort_c (k:=kc2) (by omega)
     have h3:=_e Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
   omega
 have hnot_le2 : ¬ (k1+k2+2≤ B_len):=by
   intro hle2
   have hmax_c:Lc.sum≤ _d Lc (kc1 - 1)+_d Lc (kc2 - 1):=by
     have h1:=_ar Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_v hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_e Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b:_a Lb (k1+1)+_a Lb (k2+1)≤ Lb.sum:=by
     have h1:=_b1 Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_v hsort_b (k:=k2+1) (by omega)
     have h3:=_e Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega
 have hsum_B:k1+k2+1=B_len:=by omega
 have hsum_C:(kc1 - 1)+(kc2 - 1)+1=C_len:=by omega
 have hmax_c_lo:Lc.sum≤ _d Lc (kc1 - 1)+_d Lc (kc2 - 1)+Lc[0]'(by omega):=by
   have h1:=_e Lc (k:=kc1) (by omega)
   rw [show Lc.length - kc1=kc2 - 1 by omega] at h1
   have h2:=_aq hsort_c (k:=kc1 - 1) (by omega)
   rw [show kc1 - 1+1=kc1 by omega] at h2;omega
 have hmin_b_hi:_a Lb (k1+1)+_a Lb (k2+1)≤ Lb.sum+Lb[0]'(by omega):=by
   have h1:=_e Lb (k:=k1+1) (by omega)
   rw [show Lb.length - (k1+1)=k2 by omega] at h1
   have h2:=_aq hsort_b (k:=k2) (by omega);omega
 have hb0_le:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
 have hc0_le:Lc[0]'(by omega)≤ v:=(hLc_bd _ (getElem_mem (by omega))).2
 have hu_eq3:u=3:=by omega
 have hb0_eq:Lb[0]'(by omega)=w:=by omega
 have hc0_eq:Lc[0]'(by omega)=v:=by omega
 have hBp1_all : ∀ x ∈ Bp1,x=w:=fun x hx => by
   have hxL:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases getElem_of_mem hxL with ⟨i,hi,rfl⟩
   have hge:w≤ Lb[i]'hi:=by
     by_cases hi0:i=0
     · subst hi0;omega
     · have:=pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega);omega
   have hle:=(hLb_bd _ hxL).2;omega
 have hCp0_all : ∀ y ∈ Cp0,y=v:=fun y hy => by
   have hyL:y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy
   rcases getElem_of_mem hyL with ⟨i,hi,rfl⟩
   have hge:v≤ Lc[i]'hi:=by
     by_cases hi0:i=0
     · subst hi0;omega
     · have:=pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi (by omega);omega
   have hle:=(hLc_bd _ hyL).2;omega
 have hBp1_rep:Bp1=Multiset.replicate Bp1.card w:=eq_replicate.mpr ⟨rfl,hBp1_all⟩;have hCp0_rep:Cp0=Multiset.replicate Cp0.card v:=eq_replicate.mpr ⟨rfl,hCp0_all⟩
 have hLb_rep:Lb=List.replicate Lb.length w :=
   ext_getElem (by simp) (fun i hi _ => by simp [hBp1_all _ ((mem_sort (· ≤ ·)).mp (getElem_mem hi))])
 have hLc_rep:Lc=List.replicate Lc.length v :=
   ext_getElem (by simp) (fun i hi _ => by simp [hCp0_all _ ((mem_sort (· ≤ ·)).mp (getElem_mem hi))])
 have hmin_b1:_a Lb (k1+1)=(k1+1) * w:=by
   rw [_a,hLb_rep,List.take_replicate,Nat.min_eq_left (by omega),List.sum_replicate,smul_eq_mul]
 have hmin_b2:_a Lb (k2+1)=(k2+1) * w:=by
   rw [_a,hLb_rep,List.take_replicate,Nat.min_eq_left (by omega),List.sum_replicate,smul_eq_mul]
 have hmax_c1:_d Lc (kc1 - 1)=(kc1 - 1) * v:=by
   rw [_d,hLc_rep,List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul];congr 1;omega
 have hmax_c2:_d Lc (kc2 - 1)=(kc2 - 1) * v:=by
   rw [_d,hLc_rep,List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul];congr 1;omega
 have heq_b_sum:4+(Bp1.card+1) * w=d:=by
   rw [hBp1_rep,sum_replicate,smul_eq_mul] at hB_sum
   have:(Bp1.card+1) * w=w+Bp1.card * w:=by ring
   omega
 have heq_c_sum:(Cp0.card+1) * v=d:=by
   rw [hCp0_rep,sum_replicate,smul_eq_mul] at hC_sum
   have:(Cp0.card+1) * v=v+Cp0.card * v:=by ring
   omega
 have hkc2_eq:kc2 * v=(k2+1) * w+2:=by
   have h1:kc1 * v=v+(kc1 - 1) * v:=by
     conv_lhs => rw [show kc1=1+(kc1 - 1) by omega,Nat.add_mul,one_mul]
   have h2:kc2 * v=v+(kc2 - 1) * v:=by
     conv_lhs => rw [show kc2=1+(kc2 - 1) by omega,Nat.add_mul,one_mul]
   have h3:(kc1+kc2) * v=(Cp0.card+1) * v:=by congr 1;omega
   have h4:(k1+1+(k2+1)) * w=(Bp1.card+1) * w:=by congr 1;omega
   rw [Nat.add_mul] at h3 h4;omega
 have hres:=_bf (a:=Bp1.card+1) (b:=Cp0.card+1)
   (k1:=k1) (k2:=k2) (kc1:=kc1) (kc2:=kc2)
   hp3 hpq hd_eq hw4 hv4 heq_b_sum heq_c_sum (by omega) (by omega) (by omega) (by omega)
   hkc1_pos hkc2_pos hkc2_eq
 rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
 · rw [hfy,hu_eq3,replicate_succ];conv_rhs => rw [hBp1_rep]
   simp only [← singleton_add];abel
 · rw [hfz,replicate_succ];conv_rhs => rw [hCp0_rep]

private lemma _bI {d p q s w v u : ℕ} {Bp1 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw_ev:Even w) (hw4:4≤ w) (hv_ev:Even v) (hv4:4≤ v)
   (hu_odd:Odd u) (hu3:3≤ u) (hu_lt_w:u < w)
   (hBp_ev : ∀ x ∈ Bp1,Even x∧2≤ x∧x≤ w)
   (hCp_ev : ∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v)
   (hB_sum:1+w+u+Bp1.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp1.card+Cp0.card+4=p+q)
   (hB4:4≤ Bp1.card+3)
   (hno_star_wq:q≤ Cp0.card+1 →
     w≤ _a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+1 ∨
     d < _a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+p+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘu::ₘBp1 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·);set Lc:=Cp0.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp1:=sort_eq Bp1 (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp0:=sort_eq Cp0 (· ≤ ·)
 have hLb_sum:1+w+({u}:Multiset ℕ).sum+Lb.sum=d:=by
   rw [← sum_coe,hLb_coe];simpa using hB_sum
 have hLc_sum:v+(0:Multiset ℕ).sum+Lc.sum=d:=by
   rw [← sum_coe,hLc_coe];simpa using hC_sum
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => (hBp_ev x ((mem_sort (· ≤ ·)).mp hx)).2
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => (hCp_ev y ((mem_sort (· ≤ ·)).mp hy)).2
 have hBC':Lb.length+Lc.length+({u}:Multiset ℕ).card+(0:Multiset ℕ).card=p+q - 3:=by
   simp only [card_zero,card_singleton];omega
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1

 have hQ_lo_p :
     (2+_a Lb (max 0 (p - 2 - Lc.length))≤ (v - 1)+_d Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_a Lb (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_d Lc (p - 2 - max 0 (p - 2 - Lc.length))):=by
   by_cases hloC:p - 2≤ Lc.length
   · rw [show max 0 (p - 2 - Lc.length)=0 by omega,_a,take_zero,sum_nil,Nat.sub_zero]
     have h2:=_o hLc2 (k:=p - 2) hloC;omega
   · rw [show max 0 (p - 2 - Lc.length)=p - 2 - Lc.length by omega,
       show p - 2 - (p - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_d Lc Lc.length=Lc.sum:=by simp [_d]
     have hcomp:=_e Lb (k:=p - 2 - Lc.length) (by omega)
     rw [show Lb.length - (p - 2 - Lc.length)=q - 2 by omega] at hcomp
     have h2b:=_o hLb2 (k:=q - 2) (by omega)
     have h2c:=_x hLc2
     have hLb_s:Lb.sum=Bp1.sum:=by rw [← sum_coe,hLb_coe]
     have hLc_s:Lc.sum=Cp0.sum:=by rw [← sum_coe,hLc_coe]
     omega
 have hP_hi_p :
     (1+_a Lc (p - 2 - min Lb.length (p - 2))≤ w+_d Lb (min Lb.length (p - 2))) ∧
     (p≤ w+_d Lb (min Lb.length (p - 2))) ∧
     (1+_a Lc (p - 2 - min Lb.length (p - 2))≤ d - q):=by
   by_cases hhiB:p - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self,_a,take_zero,sum_nil];have h2:=_o hLb2 (k:=p - 2) hhiB;omega
   · rw [Nat.min_eq_left (by omega:Lb.length≤ p - 2)]
     have hmax_all:_d Lb Lb.length=Lb.sum:=by simp [_d]
     have hcomp:=_e Lc (k:=p - 2 - Lb.length) (by omega)
     rw [show Lc.length - (p - 2 - Lb.length)=q - 2 by omega] at hcomp
     have h2c:=_o hLc2 (k:=q - 2) (by omega)
     have h2b:=_x hLb2
     have hLb_s:Lb.sum=Bp1.sum:=by rw [← sum_coe,hLb_coe]
     have hLc_s:Lc.sum=Cp0.sum:=by rw [← sum_coe,hLc_coe]
     have hu2_le:u+2≤ v+_d Lc (q - 2) :=
       _bY hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hu3 hu_lt_w
         hBp_ev hCp_ev hB_sum hC_sum hBC hB4 hhiB hno_star_wq
     omega

 rcases _aI (f1:=p) (f2:=q) (s:=s) (B_res:={u}) (C_res:=0) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
   (by omega) (by omega) (by omega) (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];omega)
   hLb_bd hLc_bd hLb_sum hLc_sum hBC'
   (by simp only [card_zero,card_singleton];omega) hP_hi_p hQ_lo_p with
   ⟨k,hk_le,hk_f,hkc_le,hov⟩ | ⟨k2,hk2_lt,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rcases _X (f1:=p) (f2:=q) (s:=s) (B_res:={u}) (C_res:=0) hp3 (by omega) hd_eq
       hw_ev hw4 hv_ev hv4 hu_odd hu3 (Or.inl ⟨rfl,rfl⟩) hBp_ev hCp_ev
       (by simp only [sum_singleton];exact hB_sum)
       (by simp only [sum_zero,add_zero];exact hC_sum)
       (by simp only [card_zero,card_singleton];omega)
       (by omega) hk_f (by omega) hov with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,hfx,by simpa only [singleton_add] using hfy,by simpa only [zero_add] using hfz,hxyz,htr⟩
 ·
   have hQ_lo_q :
       (2+_a Lb (max 0 (q - 2 - Lc.length))≤ (v - 1)+_d Lc (q - 2 - max 0 (q - 2 - Lc.length))) ∧
       (2+_a Lb (max 0 (q - 2 - Lc.length))≤ d - p) ∧
       (q≤ (v - 1)+_d Lc (q - 2 - max 0 (q - 2 - Lc.length))):=by
     by_cases hloC:q - 2≤ Lc.length
     · rw [show max 0 (q - 2 - Lc.length)=0 by omega,_a,take_zero,sum_nil,Nat.sub_zero]
       have h2:=_o hLc2 (k:=q - 2) hloC;omega
     · rw [show max 0 (q - 2 - Lc.length)=q - 2 - Lc.length by omega,
         show q - 2 - (q - 2 - Lc.length)=Lc.length by omega]
       have hmax_all:_d Lc Lc.length=Lc.sum:=by simp [_d]
       have hcomp:=_e Lb (k:=q - 2 - Lc.length) (by omega)
       rw [show Lb.length - (q - 2 - Lc.length)=p - 2 by omega] at hcomp
       have h2b:=_o hLb2 (k:=p - 2) (by omega)
       have h2c:=_x hLc2
       have hLb_s:Lb.sum=Bp1.sum:=by rw [← sum_coe,hLb_coe]
       have hLc_s:Lc.sum=Cp0.sum:=by rw [← sum_coe,hLc_coe]
       omega
   have hP_hi_q :
       (1+_a Lc (q - 2 - min Lb.length (q - 2))≤ w+_d Lb (min Lb.length (q - 2))) ∧
       (q≤ w+_d Lb (min Lb.length (q - 2))) ∧
       (1+_a Lc (q - 2 - min Lb.length (q - 2))≤ d - p):=by
     by_cases hhiB:q - 2≤ Lb.length
     · rw [Nat.min_eq_right hhiB,Nat.sub_self,_a,take_zero,sum_nil];have h2:=_o hLb2 (k:=q - 2) hhiB;omega
     · rw [Nat.min_eq_left (by omega:Lb.length≤ q - 2)]
       have hmax_all:_d Lb Lb.length=Lb.sum:=by simp [_d]
       have hcomp:=_e Lc (k:=q - 2 - Lb.length) (by omega)
       rw [show Lc.length - (q - 2 - Lb.length)=p - 2 by omega] at hcomp
       have h2c:=_o hLc2 (k:=p - 2) (by omega)
       have h2c_all:=_x hLc2;have h2b:=_x hLb2
       have hLb_s:Lb.sum=Bp1.sum:=by rw [← sum_coe,hLb_coe]
       have hLc_s:Lc.sum=Cp0.sum:=by rw [← sum_coe,hLc_coe]

       have hle_c1:_a Lc (p - 2 - k2)≤ _d Lc (p - 2 - k2):=_v hsort_c (by omega)
       have hle_c2:_d Lc (p - 2 - k2)≤ _d Lc (p - 2):=_ar Lc (by omega)

       omega
   rcases _aI (f1:=q) (f2:=p) (s:=s) (B_res:={u}) (C_res:=0) hsort_b hsort_c (by omega) hp3 hs2 (by omega)
     (by omega) (by omega) (by omega) (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];omega)
     hLb_bd hLc_bd hLb_sum hLc_sum (by omega)
     (by simp only [card_zero,card_singleton];omega) hP_hi_q hQ_lo_q with
     ⟨k,hk_le,hk_f,hkc_le,hov⟩ | ⟨k1,hk1_lt,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · have hres:=_X (f1:=q) (f2:=p) (s:=s) (B_res:={u}) (C_res:=0) (by omega) hp3 (by omega)
       hw_ev hw4 hv_ev hv4 hu_odd hu3 (Or.inl ⟨rfl,rfl⟩) hBp_ev hCp_ev
       (by simp only [sum_singleton];exact hB_sum)
       (by simp only [sum_zero,add_zero];exact hC_sum)
       (by simp only [card_zero,card_singleton];omega)
       (by omega) hk_f (by omega) hov
     rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [cons_swap] at hfx;exact hfx,
       by simpa only [singleton_add] using hfy,by simpa only [zero_add] using hfz,hxyz,htr⟩
   · exact _bF hp3 hpq hd_eq hw_ev hw4 hv_ev hv4 hu3 hu_lt_w
       hBp_ev hCp_ev hB_sum hC_sum hBC hk1_lt hkc1_pos hkc1_le hj1_p hj1_q hk2_lt hkc2_pos hkc2_le hj2_p hj2_q

private lemma _bo {d p q s u b : ℕ} {C_base C_rem:Multiset ℕ}
   (_hp3:3≤ p) (_hpq:p≤ q) (hd_eq:p+q+s=d)
   (_hu_odd:Odd u) (hu3:3≤ u)
   (hCb_ev : ∀ y ∈ C_base,Even y∧2≤ y) (hCr_ev : ∀ y ∈ C_rem,Even y∧2≤ y)
   (hk2:2≤ C_base.card) (hkp:C_base.card≤ p) (hCr_ne:C_rem≠ 0)
   (hCb_lo:2 * p≤ C_base.sum) (hCb_hi:C_base.sum≤ 2 * b+2)
   (hB_sum:1+u+2 * b=d) (hC_sum:C_base.sum+C_rem.sum=d)
   (hBC:b+2+(C_base.card+C_rem.card)=p+q) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C_base+C_rem ∧
     x * y * z=1∧Transitive x y z:=by
 set L:=C_base.sort (· ≤ ·)
 set k:=C_base.card
 have hlen:L.length=k:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=C_base:=sort_eq C_base (· ≤ ·)
 have hLs:L.sum=C_base.sum:=by rw [← sum_coe,hcoe]
 have hL_ev : ∀ y ∈ L,Even y∧2≤ y:=fun y hy => hCb_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCbs_ev:Even C_base.sum:=by
   have : ∀ M:Multiset ℕ,(∀ y ∈ M,Even y)→ Even M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact Even.zero
     | cons a t ih => intro h;rw [sum_cons];exact (h a (mem_cons_self _ _)).add (ih (fun b hb => h b (mem_cons_of_mem hb)))
   exact this C_base (fun y hy => (hCb_ev y hy).1)
 set T:=C_base.sum / 2 - k;set t1:=p - k;set t2:=T - t1
 have ht:t1+t2+k=L.sum / 2:=by rw [hLs];rcases hCbs_ev with ⟨m,hm⟩;omega
 rcases _az hk2 L hlen hL_ev ht with
   ⟨x1,y1,z1,uY1,uY2,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hy2,hysc,hx1,hx2,hxnot⟩
 rw [hcoe] at hfz1;set r2:=b+1 - C_base.sum / 2
 have hCr_sum_eq:C_rem.sum=(u - 2)+1+2 * r2:=by
   rcases hCbs_ev with ⟨m,hm⟩;omega
 have hCr_2:C_rem.card * 2≤ C_rem.sum :=
   _b (s:=C_rem) (m:=2) (fun y hy => (hCr_ev y hy).2)
 have hT_odd:_i C_rem.sum ((u - 2)::ₘ1::ₘMultiset.replicate r2 2) C_rem:=by
   apply _y ((2+r2)+C_rem.card)
   · simp only [card_cons,card_replicate];omega
   · exact cons_ne_zero
   · exact hCr_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · omega
     · rcases mem_cons.mp hx1 with rfl | hx2
       · omega
       · rw [(mem_replicate.mp hx2).2];omega
   · intro y hy;have:=(hCr_ev y hy).2;omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · rfl
   · have hg1:(((u - 2)::ₘ1::ₘMultiset.replicate r2 2)+C_rem).gcd=1 :=
       _B (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
     rw [hg1,one_mul];simp only [card_cons,card_replicate];omega
 rcases _ah x1 y1 z1 uY2 hxyz1 htr1 hfx1 hfy1 hfz1 hy2 hx2 hT_odd with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,_,_,_,_,_,_,_⟩
 apply _a6 (show L.sum+C_rem.sum=d by omega)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:k+t1=p:=by omega
   have h2:k+t2+((1::ₘMultiset.replicate r2 2).card+C_rem.card)=q:=by
     simp only [card_cons,card_replicate];rcases hCbs_ev with ⟨m,hm⟩;omega
   have h3:(L.sum - 2 * k - (t1+t2))+(C_rem.sum - ((1::ₘMultiset.replicate r2 2).card+C_rem.card))=s:=by
     simp only [card_cons,card_replicate];rcases hCbs_ev with ⟨m,hm⟩;omega
   rw [h1,h2,h3]
 · rw [hfy,show 2+(u - 2)=u by omega]
   have hrep:Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate r2 2=Multiset.replicate b 2:=by
     rw [← replicate_add];congr 1;rcases hCbs_ev with ⟨m,hm⟩;omega
   calc u::ₘ(Multiset.replicate (k - 1+(t1+t2)) 2+(1::ₘMultiset.replicate r2 2))
       = 1::ₘu::ₘ(Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate r2 2):=by
           simp only [← singleton_add];abel
     _=1::ₘu::ₘMultiset.replicate b 2:=by rw [hrep]
 · exact hfz

private lemma _aU {d f1 f2 s u b wR rR : ℕ} {C_base C_R C_L:Multiset ℕ}
   (_hf1:3≤ f1) (_hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (_hu_odd:Odd u) (hu5:5≤ u)
   (hCb_ev : ∀ y ∈ C_base,Even y∧2≤ y)
   (hCR_ev : ∀ y ∈ C_R,Even y∧2≤ y) (hCL_ev : ∀ y ∈ C_L,Even y∧2≤ y)
   (hk2:2≤ C_base.card) (_hCR_ne:C_R≠ 0) (hCL_ne:C_L≠ 0)
   (hCb_hi:C_base.sum≤ 2 * b+2)
   (hB_sum:1+u+2 * b=d) (hC_sum:C_base.sum+C_R.sum+C_L.sum=d)
   (hBC:b+2+(C_base.card+C_R.card+C_L.card)=f1+f2)
   (hwR_pos:2≤ wR) (hwR_hi:wR≤ u - 3) (hrR_le:rR≤ b+1 - C_base.sum / 2)
   (hTR_sum:wR+2 * rR=C_R.sum)
   (hTR:_i C_R.sum (wR::ₘMultiset.replicate rR 2) C_R)
   (hfR_lo:f1≤ C_base.sum / 2+(rR+C_R.card))
   (hfR_hi:C_base.card+(rR+C_R.card)≤ f1)
   (hCL_ge:1+(b+1 - C_base.sum / 2 - rR)+C_L.card≤ C_L.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C_base+C_R+C_L ∧
     x * y * z=1∧Transitive x y z:=by
 set L:=C_base.sort (· ≤ ·)
 set k:=C_base.card
 have hlen:L.length=k:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=C_base:=sort_eq C_base (· ≤ ·)
 have hLs:L.sum=C_base.sum:=by rw [← sum_coe,hcoe]
 have hL_ev : ∀ y ∈ L,Even y∧2≤ y:=fun y hy => hCb_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCbs_ev:Even C_base.sum:=by
   have : ∀ M:Multiset ℕ,(∀ y ∈ M,Even y)→ Even M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact Even.zero
     | cons a t ih => intro h;rw [sum_cons];exact (h a (mem_cons_self _ _)).add (ih (fun b hb => h b (mem_cons_of_mem hb)))
   exact this C_base (fun y hy => (hCb_ev y hy).1)
 set fR:=rR+C_R.card;set T:=C_base.sum / 2 - k;set t1:=f1 - k - fR;set t2:=T - t1
 have ht:t1+t2+k=L.sum / 2:=by rw [hLs];rcases hCbs_ev with ⟨m,hm⟩;omega
 rcases _az hk2 L hlen hL_ev ht with
   ⟨x1,y1,z1,uY1,uY2,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hy2,hysc,hx1,hx2,hxnot⟩
 rw [hcoe] at hfz1

 rcases _ah x1 y1 z1 uY1 hxyz1 htr1 (by rw [hfx1,cons_swap]) hfy1 hfz1
   hy1 hx1 hTR with ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,hy_in2,hxo2,_,_,_,_⟩

 set rL:=b+1 - C_base.sum / 2 - rR;set wL:=u - 2 - wR
 have hT_L:_i C_L.sum (wL::ₘ1::ₘMultiset.replicate rL 2) C_L:=by
   apply _y ((2+rL)+C_L.card)
   · simp only [card_cons,card_replicate];omega
   · exact cons_ne_zero
   · exact hCL_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1'
     · omega
     · rcases mem_cons.mp hx1' with rfl | hx2'
       · omega
       · rw [(mem_replicate.mp hx2').2];omega
   · intro y hy;have:=(hCL_ev y hy).2;omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];rcases hCbs_ev with ⟨m,hm⟩;omega
   · rfl
   · have hg1:((wL::ₘ1::ₘMultiset.replicate rL 2)+C_L).gcd=1 :=
       _B (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
     rw [hg1,one_mul];simp only [card_cons,card_replicate];omega
 have hfx2':fullCycleType x2=f1::ₘ(k+t2) ::ₘ
     Multiset.replicate ((L.sum - 2 * k - (t1+t2))+(C_R.sum - fR)) 1:=by
   rw [hfx2,cons_swap]
   have hcR:(Multiset.replicate rR 2).card+C_R.card=fR:=by simp [fR]
   rw [hcR,show k+t1+fR=f1 by omega]
 rcases _ah x2 y2 z2 (finSumFinEquiv (Sum.inl uY2)) hxyz2 htr2 hfx2' hfy2 hfz2
   (hy_in2 uY2 hysc) (by rw [(hxo2 uY2 hxnot).1,hx2]) hT_L with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,_,_,_,_,_,_,_⟩
 apply _a6 (show L.sum+C_R.sum+C_L.sum=d by omega)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:k+t2+((1::ₘMultiset.replicate rL 2).card+C_L.card)=f2:=by
     simp only [card_cons,card_replicate];rcases hCbs_ev with ⟨m,hm⟩;omega
   have h2:(L.sum - 2 * k - (t1+t2))+(C_R.sum - fR) +
       (C_L.sum - ((1::ₘMultiset.replicate rL 2).card+C_L.card))=s:=by
     simp only [card_cons,card_replicate];have hCR_2:C_R.card * 2≤ C_R.sum:=_b (s:=C_R) (m:=2) (fun y hy => (hCR_ev y hy).2)
     have hfR_le_CR:fR≤ C_R.sum:=by omega
     rcases hCbs_ev with ⟨m,hm⟩;omega
   rw [h1,h2]
 · rw [hfy,show 2+wR+wL=u by omega]
   have hrep:Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate rR 2+Multiset.replicate rL 2 =
       Multiset.replicate b 2:=by
     rw [← replicate_add,← replicate_add];congr 1;rcases hCbs_ev with ⟨m,hm⟩;omega
   calc u::ₘ(Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate rR 2+(1::ₘMultiset.replicate rL 2))
       = 1::ₘu::ₘ(Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate rR 2+Multiset.replicate rL 2):=by
           simp only [← singleton_add];abel
     _=1::ₘu::ₘMultiset.replicate b 2:=by rw [hrep]
 · exact hfz

private lemma _aA {M:Multiset ℕ} {v : ℕ}
   (hv_mem:v ∈ M) (hv_max : ∀ y ∈ M,y≤ v) :
   (M.sort (· ≤ ·))[M.card - 1]'(by rw [length_sort];exact Nat.sub_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨v,hv_mem⟩) Nat.one_pos)=v:=by
 set Ms:=M.sort (· ≤ ·)
 have hsort:Ms.Pairwise (· ≤ ·):=pairwise_sort M (· ≤ ·)
 have hlen:Ms.length=M.card:=length_sort (· ≤ ·)
 have hpos:0 < M.card:=Multiset.card_pos_iff_exists_mem.mpr ⟨v,hv_mem⟩
 have hv_in:v ∈ Ms:=(mem_sort (· ≤ ·)).mpr hv_mem
 rcases getElem_of_mem hv_in with ⟨i,hi,hvi⟩
 have hge:v≤ Ms[M.card - 1]'(by omega):=by
   by_cases heq:i=M.card - 1
   · subst heq;omega
   · have:=pairwise_iff_getElem.mp hsort i (M.card - 1) hi (by omega) (by omega);omega
 have hmem_last:Ms[M.card - 1]'(by omega) ∈ Ms:=getElem_mem _
 have hle:Ms[M.card - 1]'(by omega)≤ v:=hv_max _ ((mem_sort (· ≤ ·)).mp hmem_last)
 change Ms[M.card - 1]'(by omega)=v
 omega

private lemma _bP {d p q s u b v : ℕ} {C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (_hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu5:5≤ u) (hb2:2≤ b)
   (hC_ev : ∀ y ∈ C,Even y∧2≤ y) (hv_mem:v ∈ C) (hv4:4≤ v) (hv_max : ∀ y ∈ C,y≤ v)
   (hC4:4≤ C.card)
   (hB_sum:1+u+2 * b=d) (hC_sum:C.sum=d) (hBC:b+2+C.card=p+q)
   (hno_star_wp:p≤ C.card→ u≤ _a (C.sort (· ≤ ·)) (p - 1)+1 ∨
     d < _a (C.sort (· ≤ ·)) (p - 1)+q+1)
   (hk_lt2:2 * b+4≤ _a (C.sort (· ≤ ·)) 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set Cs:=C.sort (· ≤ ·)
 set m:=C.card
 have hsort:Cs.Pairwise (· ≤ ·):=pairwise_sort C (· ≤ ·)
 have hlen:Cs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Cs:Multiset ℕ)=C:=sort_eq C (· ≤ ·)
 have hCs_sum:Cs.sum=d:=by rw [← sum_coe,hcoe,hC_sum]
 have hCs_2 : ∀ y ∈ Cs,2≤ y:=fun y hy => (hC_ev y ((mem_sort (· ≤ ·)).mp hy)).2
 have hv_last:Cs[m - 1]'(by omega)=v:=_aA hv_mem hv_max
 have hmin2_eq:_a Cs 2=Cs[0]'(by omega)+Cs[1]'(by omega):=by
   have htake2:Cs.take 2=[Cs[0]'(by omega),Cs[1]'(by omega)]:=by
     refine ext_getElem (by simp [hlen];omega) (fun i hi _ => ?_)
     have hi2:i < 2:=by simp [hlen] at hi;omega
     interval_cases i <;> simp
   rw [_a,htake2];simp
 have hc1_ge:b+2≤ Cs[1]'(by omega):=by
   have h01:Cs[0]'(by omega)≤ Cs[1]'(by omega) :=
     pairwise_iff_getElem.mp hsort 0 1 (by omega) (by omega) (by omega)
   omega
 have hm_le_p:m≤ p:=by
   by_contra hlt_m
   have hp_le_m:p≤ m:=by omega
   have hrem_ge:(m - p+1) * (b+2)≤ _d Cs (m - p+1):=by
     have hM:=_b (s:=((Cs.drop (p - 1):List ℕ):Multiset ℕ)) (m:=b+2)
       (fun y hy => by
         rw [mem_coe] at hy;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;rw [getElem_drop]
         have h1_le:Cs[1]'(by omega)≤ Cs[p - 1+i]'(by simp [length_drop] at hi;omega) :=
           pairwise_iff_getElem.mp hsort 1 (p - 1+i) (by omega)
             (by simp [length_drop] at hi;omega) (by omega)
         omega)
     have hdrop_eq:(Cs.drop (p - 1)).sum=_d Cs (m - p+1):=by
       simp only [_d,hlen];congr 2;omega
     have hlen_d:(Cs.drop (p - 1)).length=m - p+1:=by simp [length_drop,hlen];omega
     simp only [coe_card,sum_coe,hlen_d,hdrop_eq] at hM;exact hM
   have hcomp_p:=_e Cs (k:=p - 1) (by omega)
   rw [hlen,show m - (p - 1)=m - p+1 by omega] at hcomp_p
   have hmax_ge_2b4:2 * b+4≤ _d Cs (m - p+1):=by
     have h2:2 * (b+2)≤ (m - p+1) * (b+2):=Nat.mul_le_mul_right _ (by omega)
     omega
   have hmax_ge_q1:q+1≤ _d Cs (m - p+1):=by
     have hdiff:q+1≤ (m - p+1) * (b+2):=by
       have:(m - p+1) * (b+2)=(m - p) * (b+1)+(m - p+b+2):=by ring
       have:1 * 3≤ (m - p) * (b+1):=Nat.mul_le_mul (by omega) (by omega)
       omega
     omega
   rcases hno_star_wp hp_le_m with hu_le | hd_lt
   · omega
   · omega
 have hp_le_b2:p≤ b+2:=by omega
 set Bp:Multiset ℕ := Multiset.replicate b 2;set Cp:Multiset ℕ := C.erase v;have hC_eq_v:C=v::ₘCp:=(cons_erase hv_mem).symm
 have hCp_eq:Cp=((Cs.take (m - 1):List ℕ):Multiset ℕ):=by
   have htake:Cs=Cs.take (m - 1) ++ [v]:=by
     have h1:=(take_append_drop (m - 1) Cs).symm
     have h2:Cs.drop (m - 1)=[v]:=by
       rw [List.drop_eq_getElem_cons (by omega:m - 1 < Cs.length),hv_last]
       have:Cs.drop m=[]:=List.drop_eq_nil_iff.mpr (by omega)
       rw [show m - 1+1=m by omega,this]
     rw [h2] at h1;exact h1
   have h3:v::ₘCp=v::ₘ((Cs.take (m - 1):List ℕ):Multiset ℕ):=by
     rw [← hC_eq_v,← hcoe]
     conv_lhs => rw [htake]
     rw [← coe_add,coe_singleton,add_comm,singleton_add]
   simp only [← singleton_add] at h3;exact add_left_cancel h3
 set c_sec:=Cs[m - 2]'(by omega)
 set C1:Multiset ℕ := {c_sec};set C2:Multiset ℕ := ((Cs.take (m - 2):List ℕ):Multiset ℕ)
 have hCp_sp:Cp=C1+C2:=by
   rw [hCp_eq,show m - 1=(m - 2)+1 by omega,
     take_succ_eq_append_getElem (by omega:m - 2 < Cs.length),
     ← coe_add,coe_singleton,add_comm]
 have hC2_card:C2.card=m - 2:=by simp [C2,hlen]
 have hC2_sum_ge:2 * b+2 * m - 4≤ C2.sum:=by
   have hsplit:Cs.take (m - 2)=Cs.take 2 ++ (Cs.take (m - 2)).drop 2:=by
     have h1:=(take_append_drop 2 (Cs.take (m - 2))).symm
     rwa [List.take_take,Nat.min_eq_left (by omega)] at h1
   have hdrop_2:2 * (m - 4)≤ ((Cs.take (m - 2)).drop 2).sum:=by
     have hM:=_b (s:=(((Cs.take (m - 2)).drop 2:List ℕ):Multiset ℕ)) (m:=2)
       (fun y hy => hCs_2 y (mem_of_mem_take (mem_of_mem_drop hy)))
     have hld:((Cs.take (m - 2)).drop 2).length=m - 4:=by simp [length_drop,hlen];omega
     simp only [coe_card,sum_coe,hld] at hM;omega
   have hs:C2.sum=_a Cs 2+((Cs.take (m - 2)).drop 2).sum:=by
     simp only [C2,sum_coe,_a];conv_lhs => rw [hsplit,sum_append]
   omega
 have hC2_sum_eq:C2.sum+c_sec+v=d:=by
   have h1:=congrArg Multiset.sum hC_eq_v;have h2:=congrArg Multiset.sum hCp_sp;simp only [sum_cons,sum_add,sum_singleton,C1] at h1 h2;omega
 have hcv_ge:2 * b+4≤ c_sec+v:=by
   have h1:Cs[0]'(by omega)≤ c_sec :=
     pairwise_iff_getElem.mp hsort 0 (m - 2) (by omega) (by omega) (by omega)
   have h2:Cs[1]'(by omega)≤ v:=by
     rw [← hv_last];exact pairwise_iff_getElem.mp hsort 1 (m - 1) (by omega) (by omega) (by omega)
   omega
 have hBp_sort:Bp.sort (· ≤ ·)=List.replicate b 2:=by
   have h1:(List.replicate b 2).Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
   have h2:(List.replicate b 2).Perm (Bp.sort (· ≤ ·)):=by
     rw [← coe_eq_coe,sort_eq];rfl
   exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1
     (pairwise_sort Bp (· ≤ ·)) h2).symm
 have hmin_Bp:_a (Bp.sort (· ≤ ·)) (p - 3)=2 * (p - 3):=by
   rw [hBp_sort,_a,List.take_replicate,Nat.min_eq_left (by omega),List.sum_replicate,smul_eq_mul];omega
 have hmax_Bp:_d (Bp.sort (· ≤ ·)) (p - 3)=2 * (p - 3):=by
   rw [hBp_sort,_d,List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul];omega
 have hres:=_aw (B_res:=0) (C_res:=0) (Bp:=Bp) (Cp:=Cp)
   (C1:=C1) (C2_rem:=C2) (w:=u) (v:=v) (k:=p - 3)
   hp3 (by omega) hd_eq (by omega) (by omega) (by simp) (by simp)
   (fun x hx => by rw [(mem_replicate.mp hx).2];omega)
   (fun y hy => ⟨(hC_ev y (mem_of_mem_erase hy)).2,hv_max y (mem_of_mem_erase hy)⟩)
   (by simp [Bp];omega)
   (by have:=congrArg Multiset.sum hC_eq_v;simp only [sum_cons] at this;simp;omega)
   (by have:=congrArg Multiset.card hC_eq_v;simp only [card_cons] at this;simp [Bp];omega)
   hCp_sp (by simp [Bp];omega) (by omega) (by simp [C1];omega)
   (card_pos.mp (by simp;omega))
   (by simp [C1];omega)
   (by rw [hmin_Bp];simp [C1];omega)
   (by simp [C1];omega)
   (by rw [hmax_Bp];simp [C1];omega)
   (fun B2_rem w2 hB2le _ _ _ hB2c => by
     have hB2_ne:B2_rem≠ 0:=card_pos.mp (by simp [Bp] at hB2c;omega)
     rcases exists_mem_of_ne_zero hB2_ne with ⟨x0,hx0⟩;have hx0_eq2:x0=2:=(mem_replicate.mp (mem_of_le hB2le hx0)).2
     have h2_mem:2 ∈ ((w2 - 1)::ₘ(0+B2_rem))+(0+C2):=by
       rw [zero_add,zero_add];exact mem_add.mpr (Or.inl (mem_cons_of_mem (hx0_eq2 ▸ hx0)))
     have hg_le2:(((w2 - 1)::ₘ(0+B2_rem))+(0+C2)).gcd≤ 2 :=
       Nat.le_of_dvd (by decide) (gcd_dvd h2_mem)
     have hmul:(((w2 - 1)::ₘ(0+B2_rem))+(0+C2)).gcd * (q - 1)≤ 2 * (q - 1) :=
       Nat.mul_le_mul_right (q - 1) hg_le2
     simp only [C1,sum_singleton];omega)
 simpa only [zero_add,← hC_eq_v] using hres

private lemma _bG {d p q s u b v : ℕ} {C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u) (_hb2:2≤ b)
   (hC_ev : ∀ y ∈ C,Even y∧2≤ y) (hv_mem:v ∈ C) (hv4:4≤ v) (hv_max : ∀ y ∈ C,y≤ v)
   (hC4:4≤ C.card)
   (hB_sum:1+u+2 * b=d) (hC_sum:C.sum=d) (hBC:b+2+C.card=p+q)
   (hno_star_vp:p≤ b+1→ v≤ 2 * p - 1∨d < 2 * (p - 1)+q+1)
   (hmp:C.card - 1 < p) (hp_le_b2:p≤ b+2)
   (_hsk_hi:_a (C.sort (· ≤ ·)) (C.card - 1)≤ 2 * b+2)
   (_hsk_lt:_a (C.sort (· ≤ ·)) (C.card - 1)≤ 2 * p - 2)
   (hdv_eq:_a (C.sort (· ≤ ·)) (C.card - 1)+v=d)
   (hnot_fail_a:2 * p≤ d - (C.sort (· ≤ ·))[C.card - 2]'(by rw [length_sort];omega))
   (hv_ge:u+1+2 * (p - C.card)≤ v) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set Cs:=C.sort (· ≤ ·)
 set m:=C.card
 have hsort:Cs.Pairwise (· ≤ ·):=pairwise_sort C (· ≤ ·)
 have hlen:Cs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Cs:Multiset ℕ)=C:=sort_eq C (· ≤ ·)
 have hCs_sum:Cs.sum=d:=by rw [← sum_coe,hcoe,hC_sum]
 have hCs_ev : ∀ y ∈ Cs,Even y∧2≤ y:=fun y hy => hC_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCs_2 : ∀ y ∈ Cs,2≤ y:=fun y hy => (hCs_ev y hy).2
 have hv_last:Cs[m - 1]'(by omega)=v:=_aA hv_mem hv_max
 change _a Cs (m - 1)+v=d at hdv_eq
 change 2 * p≤ d - Cs[m - 2]'(by omega) at hnot_fail_a
 change u+1+2 * (p - m)≤ v at hv_ge
 have hsk2_eq:_a Cs (m - 2)+Cs[m - 2]'(by omega)=_a Cs (m - 1):=by
   rw [_a,_a,show m - 1=(m - 2)+1 by omega,
     take_succ_eq_append_getElem (by omega:m - 2 < Cs.length),
     sum_append,List.sum_singleton]
 have hmax2_le:_d Cs 2≤ 2 * b+2:=by
   by_contra hgt2
   have hgt2':2 * b+4≤ _d Cs 2:=by
     have hev:Even (_d Cs 2):=by
       have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
         induction L with
         | nil => intro _;exact Even.zero
         | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
       exact this _ (fun x hx => (hCs_ev x (mem_of_mem_drop hx)).1)
     rcases hev with ⟨r,hr⟩;omega
   have hcomp2:=_e Cs (k:=m - 2) (by omega)
   rw [hlen,show m - (m - 2)=2 by omega] at hcomp2
   have h2m2:2 * (m - 2)≤ _a Cs (m - 2):=_A hCs_2 (k:=m - 2) (by omega)
   have h2m_le_u1:2 * m≤ u+1:=by omega
   by_cases hpb1:p≤ b+1
   · rcases hno_star_vp hpb1 with hv_le | hd_lt
     · omega
     · omega
   · have hpb2:p=b+2:=by omega
     have hmp2:m=b+2:=by omega
     have h2cm2:2≤ Cs[m - 2]'(by omega):=hCs_2 _ (getElem_mem _)
     omega
 let Sj:=(Finset.range m).filter (fun j => 2≤ j∧_d Cs j≤ 2 * b+2)
 have hSjne:Sj.Nonempty:=⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,hmax2_le⟩⟩
 set j:=Sj.max' hSjne;have hj_mem:=mem_filter.mp (Finset.max'_mem Sj hSjne);have hj2:2≤ j:=hj_mem.2.1
 have hjm:j≤ m - 1:=by have:=mem_range.mp hj_mem.1;omega
 have hj_hi:_d Cs j≤ 2 * b+2:=hj_mem.2.2
 have hj_lo:2 * p≤ _d Cs j:=by
   by_cases hjm_eq:j=m - 1
   · rw [hjm_eq]
     have hcomp1:=_e Cs (k:=1) (by omega)
     rw [hlen] at hcomp1
     have hmin1:_a Cs 1=Cs[0]'(by omega):=by
       rw [_a,show (1 : ℕ)=0+1 from rfl,take_succ_eq_append_getElem (by omega)];simp
     have hc0_le:Cs[0]'(by omega)≤ Cs[m - 2]'(by omega) :=
       pairwise_iff_getElem.mp hsort 0 (m - 2) (by omega) (by omega) (by omega)
     omega
   · have hnot:j+1 ∉ Sj:=fun h => by have:=Finset.le_max' Sj (j+1) h;omega
     have hgt:2 * b+4≤ _d Cs (j+1):=by
       have h1 : ¬ (_d Cs (j+1)≤ 2 * b+2):=fun hle =>
         hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hle⟩)
       have hev:Even (_d Cs (j+1)):=by
         have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
           induction L with
           | nil => intro _;exact Even.zero
           | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
         exact this _ (fun x hx => (hCs_ev x (mem_of_mem_drop hx)).1)
       rcases hev with ⟨r,hr⟩;omega
     have hcomp_j1:=_e Cs (k:=m - (j+1)) (by omega)
     rw [hlen,show m - (m - (j+1))=j+1 by omega] at hcomp_j1
     have h2rem:2 * (m - (j+1))≤ _a Cs (m - (j+1)):=_A hCs_2 (k:=m - (j+1)) (by omega)
     have hmax_ge_v:v+2 * (j - 1)≤ _d Cs j:=by
       rw [_d,hlen]
       have hld:(Cs.drop (m - j)).length=j:=by rw [length_drop,hlen];omega
       have hlast_in:v ∈ Cs.drop (m - j):=by
         rw [← hv_last]
         have hget:(Cs.drop (m - j))[j - 1]'(by omega)=Cs[m - 1]'(by omega):=by
           rw [getElem_drop];congr 1;omega
         rw [← hget];exact getElem_mem _
       have hM:=_b (s:=((Cs.drop (m - j):List ℕ):Multiset ℕ).erase v) (m:=2)
         (fun y hy => hCs_2 y (mem_of_mem_drop (mem_of_mem_erase hy)))
       have hce:=card_erase_add_one (a:=v) (s:=((Cs.drop (m - j):List ℕ):Multiset ℕ)) hlast_in;have hse:=sum_erase (a:=v) (s:=((Cs.drop (m - j):List ℕ):Multiset ℕ)) hlast_in;simp only [coe_card,sum_coe] at hce hse;omega
     omega
 rcases _L C j (by omega) with ⟨Cb,Cr,hCsp,hCbc,hCbs,_,_⟩
 change Cb.sum=_d Cs j at hCbs
 have hCr_ne:Cr≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hCbc] at this;omega)
 rw [hCsp]
 exact _bo hp3 hpq hd_eq hu_odd (by omega)
   (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inl hy)))
   (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inr hy)))
   (by omega) (by omega) hCr_ne (by omega) (by omega) hB_sum
   (by have:=congrArg Multiset.sum hCsp;rw [sum_add] at this;omega)
   (by have:=congrArg Multiset.card hCsp;rw [card_add] at this;omega)

private lemma _bN {d p q s u b v : ℕ} {C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (_hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u) (hb2:2≤ b)
   (hC_ev : ∀ y ∈ C,Even y∧2≤ y) (hv_mem:v ∈ C) (hv4:4≤ v) (hv_max : ∀ y ∈ C,y≤ v)
   (hC4:4≤ C.card)
   (hB_sum:1+u+2 * b=d) (hC_sum:C.sum=d) (hBC:b+2+C.card=p+q)
   (hno_star_vp:p≤ b+1→ v≤ 2 * p - 1∨d < 2 * (p - 1)+q+1)
   (hmp:C.card - 1 < p)
   (hsk_hi:_a (C.sort (· ≤ ·)) (C.card - 1)≤ 2 * b+2)
   (hsk_lt:_a (C.sort (· ≤ ·)) (C.card - 1)≤ 2 * p - 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set Cs:=C.sort (· ≤ ·)
 set m:=C.card
 have hsort:Cs.Pairwise (· ≤ ·):=pairwise_sort C (· ≤ ·)
 have hlen:Cs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Cs:Multiset ℕ)=C:=sort_eq C (· ≤ ·)
 have hCs_sum:Cs.sum=d:=by rw [← sum_coe,hcoe,hC_sum]
 have hCs_ev : ∀ y ∈ Cs,Even y∧2≤ y:=fun y hy => hC_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCs_2 : ∀ y ∈ Cs,2≤ y:=fun y hy => (hCs_ev y hy).2
 have hv_last:Cs[m - 1]'(by omega)=v:=_aA hv_mem hv_max
 have hdv_eq:_a Cs (m - 1)+v=d:=by
   have h1:=_e Cs (k:=m - 1) (by omega)
   rw [hlen,show m - (m - 1)=1 by omega] at h1
   have hmax1:_d Cs 1=v:=by
     rw [_d,hlen,← hv_last,List.drop_eq_getElem_cons (by omega:m - 1 < Cs.length)]
     have:Cs.drop m=[]:=List.drop_eq_nil_iff.mpr (by omega)
     rw [show m - 1+1=m by omega,this];simp
   omega
 have hp_le_b2:p≤ b+2:=by omega
 set k2:=m - 2
 have hsk2_eq:_a Cs k2+Cs[m - 2]'(by omega)=_a Cs (m - 1):=by
   rw [_a,_a,show m - 1=k2+1 by omega,take_succ_eq_append_getElem (by omega:k2 < Cs.length),
     sum_append,List.sum_singleton]
 have hsk2_ev:Even (_a Cs k2):=by
   have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
     induction L with
     | nil => intro _;exact Even.zero
     | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
   exact this _ (fun x hx => (hCs_ev x (mem_of_mem_take hx)).1)
 have hnot_fail_a:2 * p≤ d - Cs[m - 2]'(by omega):=by
   have hle_v:Cs[m - 2]'(by omega)≤ v:=by
     rw [← hv_last];exact pairwise_iff_getElem.mp hsort (m - 2) (m - 1) (by omega) (by omega) (by omega)
   have h2k2:2 * k2≤ _a Cs k2:=_A hCs_2 (k:=k2) (by omega)
   omega
 by_cases hv_lo:v≤ (u - 3)+2 * (p - m+1)
 · rcases _W C k2 (by omega) with ⟨Cb,Crem,hCsp,hCbc,hCbs,_,hCb_eq⟩
   change Cb.sum=_a Cs k2 at hCbs;change Cb=((Cs.take k2:List ℕ):Multiset ℕ) at hCb_eq
   have hv_in_Cr:v ∈ Crem:=by
     have hlen_d:(Cs.drop k2).length=2:=by simp [length_drop,hlen];omega
     have hCr_eq:Crem=((Cs.drop k2:List ℕ):Multiset ℕ):=by
       have h1:(Cs:Multiset ℕ)=Cb+((Cs.drop k2:List ℕ):Multiset ℕ):=by
         rw [hCb_eq,coe_add,take_append_drop]
       rw [hcoe] at h1;exact add_left_cancel (hCsp.symm.trans h1)
     rw [hCr_eq,mem_coe,← hv_last]
     have:Cs[m - 1]'(by omega)=(Cs.drop k2)[1]'(by omega):=by simp [getElem_drop];congr 1;omega
     rw [this];exact getElem_mem (by omega)
   set CL:=Crem.erase v
   have hC_sp3:C=Cb+{v}+CL:=by
     rw [hCsp,add_assoc,singleton_add,cons_erase hv_in_Cr]
   have hCL_eq_sum:CL.sum=Cs[m - 2]'(by omega):=by
     have h1:=congrArg Multiset.sum hC_sp3;simp only [sum_add,sum_singleton] at h1;omega
   have hCL_card:CL.card=1:=by
     have h1:=congrArg Multiset.card hC_sp3;simp only [card_add,card_singleton] at h1;omega
   set r2:=b+1 - Cb.sum / 2;set lo_r:=if v≤ u - 3 then 0 else (v - (u - 3)+1) / 2;set rR:=max lo_r (p - Cb.sum / 2 - 1);set wR:=v - 2 * rR;have hv_ev:Even v:=(hC_ev v hv_mem).1
   have hCbs_ev:Even Cb.sum:=by rw [hCbs];exact hsk2_ev
   have h2k2_cb:2 * k2≤ Cb.sum:=by rw [hCbs];exact _A hCs_2 (k:=k2) (by omega)
   have hrR_bounds:rR≤ r2∧2 * rR≤ v - 2∧wR≤ u - 3∧rR≤ p - k2 - 1:=by
     rcases hv_ev with ⟨rv,hrv⟩;rcases hu_odd with ⟨ru,hru⟩;rcases hCbs_ev with ⟨rcb,hrcb⟩
     have h2c:2≤ Cs[m - 2]'(by omega):=hCs_2 _ (getElem_mem (by omega))
     dsimp only [rR,lo_r,r2,wR];split_ifs <;> omega
   have hTR:_i ({v}:Multiset ℕ).sum (wR::ₘMultiset.replicate rR 2) {v}:=by
     have h1:=_a9 (L:=wR::ₘMultiset.replicate rR 2)
       cons_ne_zero (fun x hx => by
         rcases mem_cons.mp hx with rfl | hx'
         · omega
         · rw [(mem_replicate.mp hx').2];omega)
     have hs_eq:(wR::ₘMultiset.replicate rR 2).sum=v:=by
       simp only [sum_cons,sum_replicate,smul_eq_mul];omega
     simpa [hs_eq] using h1
   rw [hC_sp3]
   exact _aU hp3 (by omega) hd_eq hu_odd hu5
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hy)))))
     (fun y hy => by rw [mem_singleton.mp hy];exact hC_ev v hv_mem)
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inr hy)))
     (by omega) (singleton_ne_zero v) (card_pos.mp (by omega))
     (by omega) hB_sum
     (by have:=congrArg Multiset.sum hC_sp3;simp only [sum_add] at this;omega)
     (by have:=congrArg Multiset.card hC_sp3;simp only [card_add] at this;omega)
     (by omega) hrR_bounds.2.2.1 hrR_bounds.1 (by simp;omega) hTR
     (by simp;rcases hCbs_ev with ⟨rcb,hrcb⟩;omega)
     (by simp;omega)
     (by
       have h2c:2≤ CL.sum:=by rw [hCL_eq_sum];exact hCs_2 _ (getElem_mem (by omega))
       have hwR_def:wR+2 * rR=v:=by omega
       have hwR_le:wR≤ u - 3:=hrR_bounds.2.2.1;rcases hv_ev with ⟨rv,hrv⟩;rcases hu_odd with ⟨ru,hru⟩;rcases hCbs_ev with ⟨rcb,hrcb⟩
       omega)
 · have hv_ge:u+1+2 * (p - m)≤ v:=by
     have hv_ev:Even v:=(hC_ev v hv_mem).1;rcases hv_ev with ⟨rv,hrv⟩;rcases hu_odd with ⟨ru,hru⟩;omega
   exact _bG hp3 hpq hd_eq hu_odd hu5 hb2 hC_ev hv_mem hv4 hv_max hC4
     hB_sum hC_sum hBC hno_star_vp hmp hp_le_b2 hsk_hi hsk_lt hdv_eq hnot_fail_a hv_ge

private lemma _bO {d p q s u b v k : ℕ} {C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (_hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u) (_hb2:2≤ b)
   (hC_ev : ∀ y ∈ C,Even y∧2≤ y) (hv_mem:v ∈ C) (hv4:4≤ v) (hv_max : ∀ y ∈ C,y≤ v)
   (hC4:4≤ C.card)
   (hB_sum:1+u+2 * b=d) (hC_sum:C.sum=d) (hBC:b+2+C.card=p+q)
   (hk2:2≤ k) (hk_lt_p:k < p) (hkm:k < C.card - 1)
   (hsk_hi:_a (C.sort (· ≤ ·)) k≤ 2 * b+2)
   (_hsk_lt:_a (C.sort (· ≤ ·)) k≤ 2 * p - 2)
   (hk_next:2 * b+4≤ _a (C.sort (· ≤ ·)) (k+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set Cs:=C.sort (· ≤ ·)
 set m:=C.card
 have hsort:Cs.Pairwise (· ≤ ·):=pairwise_sort C (· ≤ ·)
 have hlen:Cs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Cs:Multiset ℕ)=C:=sort_eq C (· ≤ ·)
 have hCs_sum:Cs.sum=d:=by rw [← sum_coe,hcoe,hC_sum]
 have hCs_ev : ∀ y ∈ Cs,Even y∧2≤ y:=fun y hy => hC_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCs_2 : ∀ y ∈ Cs,2≤ y:=fun y hy => (hCs_ev y hy).2
 have hv_last:Cs[m - 1]'(by omega)=v:=_aA hv_mem hv_max
 have hsk_2k:2 * k≤ _a Cs k:=_A hCs_2 (k:=k) (by omega)
 have hsk_next:_a Cs (k+1)=_a Cs k+Cs[k]'(by omega):=by
   rw [_a,_a,take_succ_eq_append_getElem (by omega:k < Cs.length),
     sum_append,List.sum_singleton]
 have hsk_ev:Even (_a Cs k):=by
   have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
     induction L with
     | nil => intro _;exact Even.zero
     | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
   exact this _ (fun x hx => (hCs_ev x (mem_of_mem_take hx)).1)
 set r2:=b+1 - _a Cs k / 2
 have hCsk_ge:2 * r2+2≤ Cs[k]'(by omega):=by rcases hsk_ev with ⟨r,hr⟩;omega
 have hv_ge_Csk:Cs[k]'(by omega)≤ v:=by
   rw [← hv_last];exact pairwise_iff_getElem.mp hsort k (m - 1) (by omega) (by omega) (by omega)
 have hCsk_add_v:Cs[k]'(by omega)+v≤ d - _a Cs k:=by
   have h1:Cs[k]'(by omega)+Cs[m - 1]'(by omega)≤ (Cs.drop k).sum:=by
     have hlen_d:2≤ (Cs.drop k).length:=by simp [length_drop,hlen];omega
     have hfirst:(Cs.drop k)[0]'(by omega)=Cs[k]'(by omega):=by simp [getElem_drop]
     have hlast:(Cs.drop k)[(Cs.drop k).length - 1]'(by omega)=Cs[m - 1]'(by omega):=by
       simp [getElem_drop,length_drop,hlen];congr 1;omega
     have h2sum : ∀ (L:List ℕ) (hL2:2≤ L.length),L[0]'(by omega)+L[L.length - 1]'(by omega)≤ L.sum:=by
       intro L hL2
       cases L with
       | nil => simp at hL2
       | cons a t =>
         have htpos:0 < t.length:=by simp at hL2;omega
         have hmem:t[t.length - 1]'(by omega) ∈ t:=getElem_mem _
         have hle:=List.le_sum_of_mem hmem
         have hlast:(a :: t)[(a :: t).length - 1]'(by simp)=t[t.length - 1]'(by omega):=by
           cases t with | nil => simp at htpos | cons b bs => simp
         rw [hlast];simp only [List.sum_cons,List.getElem_cons_zero];omega
     have h2:=h2sum (Cs.drop k) hlen_d;rw [hfirst,hlast] at h2;exact h2
   have hcomp:=_e Cs (k:=k) (by omega)
   have hdrop:(Cs.drop k).sum=_d Cs (Cs.length - k):=by
     simp only [_d];congr 2;omega
   rw [hv_last] at h1;omega
 have hv_le_u3:v≤ u - 3:=by rcases hsk_ev with ⟨r,hr⟩;omega
 by_cases hpb2:p≤ b+2
 · rcases _W C k (by omega) with ⟨Cb,Crem,hCsp,hCbc,hCbs,_,hCb_eq⟩
   change Cb.sum=_a Cs k at hCbs;change Cb=((Cs.take k:List ℕ):Multiset ℕ) at hCb_eq
   have hv_in_Cr:v ∈ Crem:=by
     have hCr_eq:Crem=((Cs.drop k:List ℕ):Multiset ℕ):=by
       have h1:(Cs:Multiset ℕ)=Cb+((Cs.drop k:List ℕ):Multiset ℕ):=by
         rw [hCb_eq,coe_add,take_append_drop]
       rw [hcoe] at h1;exact add_left_cancel (hCsp.symm.trans h1)
     rw [hCr_eq,mem_coe,← hv_last]
     have:Cs[m - 1]'(by omega)=(Cs.drop k)[m - 1 - k]'(by simp [length_drop,hlen];omega):=by
       simp [getElem_drop];congr 1;omega
     rw [this];exact getElem_mem _
   set CL:=Crem.erase v
   have hC_sp3:C=Cb+{v}+CL:=by rw [hCsp,add_assoc,singleton_add,cons_erase hv_in_Cr]
   have hCL_card:CL.card=m - k - 1:=by
     have:=congrArg Multiset.card hC_sp3;simp only [card_add,card_singleton] at this;omega
   set rR:=p - Cb.sum / 2 - 1;set wR:=v - 2 * rR;have hv_ev:Even v:=(hC_ev v hv_mem).1
   have hTR:_i ({v}:Multiset ℕ).sum (wR::ₘMultiset.replicate rR 2) {v}:=by
     have h1:=_a9 (L:=wR::ₘMultiset.replicate rR 2)
       cons_ne_zero (fun x hx => by
         rcases mem_cons.mp hx with rfl | hx'
         · rcases hsk_ev with ⟨r,hr⟩;omega
         · rw [(mem_replicate.mp hx').2];omega)
     have hs_eq:(wR::ₘMultiset.replicate rR 2).sum=v:=by
       simp only [sum_cons,sum_replicate,smul_eq_mul];rcases hsk_ev with ⟨r,hr⟩;omega
     simpa [hs_eq] using h1
   rw [hC_sp3]
   exact _aU hp3 (by omega) hd_eq hu_odd hu5
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hy)))))
     (fun y hy => by rw [mem_singleton.mp hy];exact hC_ev v hv_mem)
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inr hy)))
     (by omega) (singleton_ne_zero v) (card_pos.mp (by omega))
     (by omega) hB_sum
     (by have:=congrArg Multiset.sum hC_sp3;simp only [sum_add] at this;omega)
     (by have:=congrArg Multiset.card hC_sp3;simp only [card_add] at this;omega)
     (by rcases hsk_ev with ⟨r,hr⟩;omega) (by omega) (by rcases hsk_ev with ⟨r,hr⟩;omega)
     (by simp;rcases hsk_ev with ⟨r,hr⟩;omega) hTR
     (by simp;rcases hsk_ev with ⟨r,hr⟩;omega)
     (by simp;rcases hsk_ev with ⟨r,hr⟩;omega)
     (by
       have hCL_2:CL.card * 2≤ CL.sum :=
         _b (s:=CL) (m:=2) (fun y hy => (hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inr hy))).2)
       have hCL_s:CL.sum=d - Cb.sum - v:=by
         have:=congrArg Multiset.sum hC_sp3;simp only [sum_add,sum_singleton] at this;omega
       rcases hsk_ev with ⟨r,hr⟩;omega)
 · set a:=p - _a Cs k / 2
   have ha_pos:1≤ a:=by rcases hsk_ev with ⟨r,hr⟩;omega
   have ha_lt:a < m - k:=by rcases hsk_ev with ⟨r,hr⟩;omega
   set Cb:Multiset ℕ := ((Cs.take k:List ℕ):Multiset ℕ);set CR:Multiset ℕ := (((Cs.drop k).take a:List ℕ):Multiset ℕ);set CL:Multiset ℕ := (((Cs.drop k).drop a:List ℕ):Multiset ℕ)
   have hC_sp3:C=Cb+CR+CL:=by
     rw [← hcoe,add_assoc];dsimp only [Cb,CR,CL];rw [coe_add,take_append_drop,coe_add,take_append_drop]
   have hCb_c:Cb.card=k:=by simp [Cb,hlen];omega
   have hCb_s:Cb.sum=_a Cs k:=by simp [Cb,_a]
   have hCR_c:CR.card=a:=by simp [CR,length_drop,hlen];omega
   have hCL_c:CL.card=m - k - a:=by simp [CL,length_drop,hlen];omega
   have hCL_ge_v:v≤ CL.sum:=by
     have hv_in:v ∈ (Cs.drop k).drop a:=by
       rw [List.drop_drop,← hv_last]
       have:Cs[m - 1]'(by omega)=(Cs.drop (k+a))[m - 1 - (k+a)]'(by simp [length_drop,hlen];omega):=by
         simp [getElem_drop];congr 1;omega
       rw [this];exact getElem_mem _
     exact List.le_sum_of_mem hv_in
   have hCR_sum_le:CR.sum≤ u - 3:=by
     have h1:=congrArg Multiset.sum hC_sp3;simp only [sum_add] at h1;rcases hsk_ev with ⟨r,hr⟩;omega
   have hCR_2:2≤ CR.sum:=by
     have:=_b (s:=CR) (m:=2)
       (fun y hy => (hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hy))))).2)
     omega
   have hTR:_i CR.sum (CR.sum::ₘMultiset.replicate 0 2) CR:=by
     simpa using _J (_a9 (L:=CR) (card_pos.mp (by omega))
       (fun y hy => by have:=(hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hy))))).2;omega))
   rw [hC_sp3]
   exact _aU (wR:=CR.sum) (rR:=0) hp3 (by omega) hd_eq hu_odd hu5
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hy)))))
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hy)))))
     (fun y hy => hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inr hy)))
     (by omega) (card_pos.mp (by omega)) (card_pos.mp (by omega))
     (by omega) hB_sum
     (by have:=congrArg Multiset.sum hC_sp3;simp only [sum_add] at this;omega)
     (by have:=congrArg Multiset.card hC_sp3;simp only [card_add] at this;omega)
     hCR_2 hCR_sum_le (Nat.zero_le _) (by omega) hTR
     (by rcases hsk_ev with ⟨r,hr⟩;omega)
     (by rcases hsk_ev with ⟨r,hr⟩;omega)
     (by
       have hCL_2:CL.card * 2≤ CL.sum :=
         _b (s:=CL) (m:=2) (fun y hy => (hC_ev y (hC_sp3 ▸ mem_add.mpr (Or.inr hy))).2)
       rcases hsk_ev with ⟨r,hr⟩;omega)

private lemma _bz {d p q s u b v : ℕ} {C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu3:3≤ u) (hb2:2≤ b)
   (hC_ev : ∀ y ∈ C,Even y∧2≤ y) (hv_mem:v ∈ C) (hv4:4≤ v) (hv_max : ∀ y ∈ C,y≤ v)
   (hC4:4≤ C.card)
   (hB_sum:1+u+2 * b=d) (hC_sum:C.sum=d) (hBC:b+2+C.card=p+q)
   (hno_star_vp:p≤ b+1→ v≤ 2 * p - 1∨d < 2 * (p - 1)+q+1)
   (hno_star_wp:p≤ C.card→ u≤ _a (C.sort (· ≤ ·)) (p - 1)+1 ∨
     d < _a (C.sort (· ≤ ·)) (p - 1)+q+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘMultiset.replicate b 2 ∧
     fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set Cs:=C.sort (· ≤ ·)
 set m:=C.card
 have hsort:Cs.Pairwise (· ≤ ·):=pairwise_sort C (· ≤ ·)
 have hlen:Cs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Cs:Multiset ℕ)=C:=sort_eq C (· ≤ ·)
 have hCs_sum:Cs.sum=d:=by rw [← sum_coe,hcoe,hC_sum]
 have hCs_ev : ∀ y ∈ Cs,Even y∧2≤ y:=fun y hy => hC_ev y ((mem_sort (· ≤ ·)).mp hy)
 have hCs_2 : ∀ y ∈ Cs,2≤ y:=fun y hy => (hCs_ev y hy).2
 have htry_suf : ∀ j,2≤ j→ j≤ p→ j≤ m - 1→ 2 * p≤ _d Cs j→ _d Cs j≤ 2 * b+2 →
     ∃ x y z:Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘu::ₘMultiset.replicate b 2∧fullCycleType z=C ∧
       x * y * z=1∧Transitive x y z:=fun j hj2 hjp hjm hlo hhi => by
   rcases _L C j (by omega) with ⟨Cb,Cr,hCsp,hCbc,hCbs,_,_⟩
   change Cb.sum=_d Cs j at hCbs
   have hCr_ne:Cr≠ 0:=card_pos.mp (by
     have:=congrArg Multiset.card hCsp;simp only [card_add,hCbc] at this;omega)
   rw [hCsp]
   exact _bo hp3 hpq hd_eq hu_odd hu3
     (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inl hy)))
     (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inr hy)))
     (by omega) (by omega) hCr_ne (by omega) (by omega) hB_sum
     (by have:=congrArg Multiset.sum hCsp;rw [sum_add] at this;omega)
     (by have:=congrArg Multiset.card hCsp;rw [card_add] at this;omega)
 have htry_pre : ∀ j,2≤ j→ j≤ p→ j≤ m - 1→ 2 * p≤ _a Cs j→ _a Cs j≤ 2 * b+2 →
     ∃ x y z:Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘu::ₘMultiset.replicate b 2∧fullCycleType z=C ∧
       x * y * z=1∧Transitive x y z:=fun j hj2 hjp hjm hlo hhi => by
   rcases _W C j (by omega) with ⟨Cb,Cr,hCsp,hCbc,hCbs,_,_⟩
   change Cb.sum=_a Cs j at hCbs
   have hCr_ne:Cr≠ 0:=card_pos.mp (by
     have:=congrArg Multiset.card hCsp;simp only [card_add,hCbc] at this;omega)
   rw [hCsp]
   exact _bo hp3 hpq hd_eq hu_odd hu3
     (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inl hy)))
     (fun y hy => hC_ev y (hCsp ▸ mem_add.mpr (Or.inr hy)))
     (by omega) (by omega) hCr_ne (by omega) (by omega) hB_sum
     (by have:=congrArg Multiset.sum hCsp;rw [sum_add] at this;omega)
     (by have:=congrArg Multiset.card hCsp;rw [card_add] at this;omega)

 by_cases hu_eq3:u=3
 · have hC0_le:4 * Cs[0]'(by omega)≤ d:=by
     have h1:m * Cs[0]'(by omega)≤ Cs.sum:=by
       have hmin : ∀ x ∈ Cs,Cs[0]'(by omega)≤ x:=fun x hx => by
         rcases getElem_of_mem hx with ⟨i,hi,rfl⟩
         by_cases hi0:i=0;subst hi0;exact le_rfl
         exact pairwise_iff_getElem.mp hsort 0 i (by omega) hi (by omega)
       have hM:=_b (s:=C) (m:=Cs[0]'(by omega))
         (fun x hx => hmin x ((mem_sort (· ≤ ·)).mpr hx))
       change m * Cs[0]'(by omega)≤ C.sum at hM
       omega
     have:4 * Cs[0]'(by omega)≤ m * Cs[0]'(by omega):=Nat.mul_le_mul_right _ hC4
     omega
   have hm_le:m≤ b+1:=by
     have h1:(C.erase v).card * 2≤ (C.erase v).sum :=
       _b (s:=C.erase v) (m:=2) (fun y hy => (hC_ev y (mem_of_mem_erase hy)).2)
     have h2:=card_erase_add_one hv_mem;have h3:=sum_erase hv_mem;omega
   have hcomp1:=_e Cs (k:=1) (by omega)
   have hmin1:_a Cs 1=Cs[0]'(by omega):=by
     rw [_a,show (1 : ℕ)=0+1 from rfl,take_succ_eq_append_getElem (by omega)];simp
   have hmax_m1_hi:_d Cs (m - 1)≤ 2 * b+2:=by
     have h0:2≤ Cs[0]'(by omega):=hCs_2 _ (getElem_mem (by omega))
     rw [hlen] at hcomp1;omega
   by_cases hmp:m - 1≤ p
   · have h2p_le:2 * p≤ _d Cs (m - 1):=by
       by_cases hc0:Cs[0]'(by omega)=2
       · rw [hlen] at hcomp1;omega
       · have hc0_4:4≤ Cs[0]'(by omega):=by
           have:=hCs_ev (Cs[0]'(by omega)) (getElem_mem (by omega))
           rcases this.1 with ⟨r,hr⟩;omega
         have hm4:4 * m≤ d:=by
           have hmin : ∀ x ∈ Cs,4≤ x:=fun x hx => by
             rcases getElem_of_mem hx with ⟨i,hi,rfl⟩
             by_cases hi0:i=0;subst hi0;omega
             have:=pairwise_iff_getElem.mp hsort 0 i (by omega) hi (by omega);omega
           have hM:=_b (s:=C) (m:=4) (fun x hx => hmin x ((mem_sort (· ≤ ·)).mpr hx))
           omega
         rw [hlen] at hcomp1;omega
     exact htry_suf (m - 1) (by omega) hmp le_rfl h2p_le hmax_m1_hi
   · have h2p:2 * p≤ _d Cs p:=_o hCs_2 (k:=p) (by omega)
     have hhi:_d Cs p≤ 2 * b+2:=le_trans (_ar Cs (by omega)) hmax_m1_hi
     exact htry_suf p (by omega) le_rfl (by omega) h2p hhi

 have hu5:5≤ u:=by rcases hu_odd with ⟨ru,hru⟩;omega
 by_cases hk_lt2:2 * b+4≤ _a Cs 2
 · exact _bP hp3 hpq hs2 hd_eq hu5 hb2 hC_ev hv_mem hv4 hv_max hC4 hB_sum hC_sum hBC hno_star_wp hk_lt2
 have hex_k : ∃ k,2≤ k∧k≤ p∧k≤ m - 1∧_a Cs k≤ 2 * b+2 ∧
     (k=p∨k=m - 1∨(k < m - 1∧2 * b+4≤ _a Cs (k+1))):=by
   have hP : ∃ k,2≤ k∧k≤ min p (m - 1)∧_a Cs k≤ 2 * b+2 :=
     ⟨2,le_rfl,by omega,by
       have h2ev:Even (_a Cs 2):=by
         have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
           induction L with
           | nil => intro _;exact Even.zero
           | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
         exact this _ (fun x hx => (hCs_ev x (mem_of_mem_take hx)).1)
       rcases h2ev with ⟨r,hr⟩;omega⟩
   let S:=(Finset.range (min p (m - 1)+1)).filter (fun k => 2≤ k∧_a Cs k≤ 2 * b+2)
   have hSne:S.Nonempty:=by
     rcases hP with ⟨k,hk2,hkm,hks⟩
     exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hk2,hks⟩⟩
   set k:=S.max' hSne;have hk_mem:=mem_filter.mp (Finset.max'_mem S hSne)
   have hk_le:k≤ min p (m - 1):=by have:=mem_range.mp hk_mem.1;omega
   refine ⟨k,hk_mem.2.1,by omega,by omega,hk_mem.2.2,?_⟩
   by_cases hkp:k=p
   · exact Or.inl hkp
   by_cases hkm:k=m - 1
   · exact Or.inr (Or.inl hkm)
   · right;right;refine ⟨by omega,?_⟩
     have hnot:k+1 ∉ S:=fun h => by
       have:=Finset.le_max' S (k+1) h;omega
     have hgt : ¬ (_a Cs (k+1)≤ 2 * b+2):=fun hle =>
       hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hle⟩)
     have hev:Even (_a Cs (k+1)):=by
       have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
         induction L with
         | nil => intro _;exact Even.zero
         | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
       exact this _ (fun x hx => (hCs_ev x (mem_of_mem_take hx)).1)
     rcases hev with ⟨r,hr⟩;omega
 rcases hex_k with ⟨k,hk2,hkp,hkm,hsk_hi,hk_case⟩
 by_cases hsk_ge:2 * p≤ _a Cs k
 · exact htry_pre k hk2 hkp hkm hsk_ge hsk_hi
 have hsk_lt:_a Cs k≤ 2 * p - 2:=by
   have hev:Even (_a Cs k):=by
     have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
       induction L with
       | nil => intro _;exact Even.zero
       | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
     exact this _ (fun x hx => (hCs_ev x (mem_of_mem_take hx)).1)
   rcases hev with ⟨r,hr⟩;omega
 have hsk_2k:2 * k≤ _a Cs k:=_A hCs_2 (k:=k) (by omega)
 have hk_lt_p:k < p:=by omega
 rcases hk_case with rfl | hkm_eq | ⟨hk_lt_m1,hk_next⟩
 · omega
 · subst hkm_eq
   exact _bN hp3 hpq hs2 hd_eq hu_odd hu5 hb2 hC_ev hv_mem hv4 hv_max hC4 hB_sum hC_sum hBC hno_star_vp
     hk_lt_p hsk_hi hsk_lt
 · exact _bO hp3 hpq hs2 hd_eq hu_odd hu5 hb2 hC_ev hv_mem hv4 hv_max hC4 hB_sum hC_sum hBC
     hk2 hk_lt_p hk_lt_m1 hsk_hi hsk_lt hk_next

private lemma _bp {d p q s u c : ℕ} {B_base B_rem:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu3:3≤ u)
   (hBb_ev : ∀ x ∈ B_base,Even x∧2≤ x) (hBr_ev : ∀ x ∈ B_rem,Even x∧2≤ x)
   (hk2:2≤ B_base.card) (hkp:B_base.card≤ p)
   (hBb_lo:2 * p≤ B_base.sum) (hBb_hi:B_base.sum≤ 2 * c+2)
   (hB_sum:1+B_base.sum+B_rem.sum=d) (hC_sum:u+2 * c=d)
   (hBC:B_base.card+B_rem.card+1+(c+1)=p+q) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ(B_base+B_rem) ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hp3;have _:=hpq;have _:=hu_odd
 set L:=B_base.sort (· ≤ ·)
 set k:=B_base.card
 have hlen:L.length=k:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=B_base:=sort_eq B_base (· ≤ ·)
 have hLs:L.sum=B_base.sum:=by rw [← sum_coe,hcoe]
 have hL_ev : ∀ x ∈ L,Even x∧2≤ x:=fun x hx => hBb_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBbs_ev:Even B_base.sum:=by
   have : ∀ M:Multiset ℕ,(∀ x ∈ M,Even x)→ Even M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [sum_cons];exact (h a (mem_cons_self _ _)).add (ih (fun b hb => h b (mem_cons_of_mem hb)))
   exact this B_base (fun x hx => (hBb_ev x hx).1)
 set T:=B_base.sum / 2 - k;set t1:=p - k;set t2:=T - t1
 have ht:t1+t2+k=L.sum / 2:=by rw [hLs];rcases hBbs_ev with ⟨m,hm⟩;omega
 rcases _aK hk2 L hlen hL_ev ht with
   ⟨x1,y1,z1,uZ1,uZ2,hxyz1,htr1,hfx1,hfy1,hfz1,hz1,hz2,hzsc,hx1,hx2,hxnot⟩
 rw [hcoe] at hfy1;set r2:=c+1 - B_base.sum / 2
 have hBr_sum_eq:1+B_rem.sum=(u - 2)+2 * r2:=by
   rcases hBbs_ev with ⟨m,hm⟩;omega
 have hBr_2:B_rem.card * 2≤ B_rem.sum :=
   _b (s:=B_rem) (m:=2) (fun x hx => (hBr_ev x hx).2)
 have hT_odd:_i (1+B_rem.sum) (1::ₘB_rem) ((u - 2)::ₘMultiset.replicate r2 2):=by
   apply _y ((1+B_rem.card)+(1+r2))
   · simp only [card_cons,card_replicate];omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · omega
     · have:=(hBr_ev x hx1).2;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy1
     · omega
     · rw [(mem_replicate.mp hy1).2];omega
   · simp only [sum_cons]
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have hg1:((1::ₘB_rem)+((u - 2)::ₘMultiset.replicate r2 2)).gcd=1 :=
       _B (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     rw [hg1,one_mul];simp only [card_cons,card_replicate];omega
 rcases _Q x1 y1 z1 uZ2 hxyz1 htr1 hfx1 hfy1 hfz1 hz2 hx2 hT_odd with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,_,_,_,_,_,_,_⟩
 apply _a6 (show L.sum+(1+B_rem.sum)=d by omega)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:k+t1=p:=by omega
   have h2:k+t2+((1::ₘB_rem).card+(Multiset.replicate r2 2).card)=q:=by
     simp only [card_cons,card_replicate];rcases hBbs_ev with ⟨m,hm⟩;omega
   have h3:(L.sum - 2 * k - (t1+t2))+((1+B_rem.sum) - ((1::ₘB_rem).card+(Multiset.replicate r2 2).card))=s:=by
     simp only [card_cons,card_replicate];rcases hBbs_ev with ⟨m,hm⟩;omega
   rw [h1,h2,h3]
 · rw [hfy];simp only [← singleton_add];abel
 · rw [hfz,show 2+(u - 2)=u by omega]
   have hrep:Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate r2 2=Multiset.replicate c 2:=by
     rw [← replicate_add];congr 1;rcases hBbs_ev with ⟨m,hm⟩;omega
   rw [hrep]

private lemma _aE {d f1 f2 s u c vR rR : ℕ} {B_base B_R B_L:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hu_odd:Odd u) (hu5:5≤ u)
   (hBb_ev : ∀ x ∈ B_base,Even x∧2≤ x)
   (hBR_ev : ∀ x ∈ B_R,Even x∧2≤ x) (hBL_ev : ∀ x ∈ B_L,Even x∧2≤ x)
   (hk2:2≤ B_base.card) (hBR_ne:B_R≠ 0)
   (hBb_hi:B_base.sum≤ 2 * c+2)
   (hB_sum:1+B_base.sum+B_R.sum+B_L.sum=d) (hC_sum:u+2 * c=d)
   (hBC:B_base.card+B_R.card+B_L.card+1+(c+1)=f1+f2)
   (hvR_pos:2≤ vR) (hvR_hi:vR≤ u - 3) (hrR_le:rR≤ c+1 - B_base.sum / 2)
   (hTR_sum:vR+2 * rR=B_R.sum)
   (hTR:_i B_R.sum B_R (vR::ₘMultiset.replicate rR 2))
   (hfR_lo:f1≤ B_base.sum / 2+(B_R.card+rR))
   (hfR_hi:B_base.card+(B_R.card+rR)≤ f1)
   (hBL_ge:1+B_L.card+(c+1 - B_base.sum / 2 - rR)≤ 1+B_L.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ(B_base+B_R+B_L) ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hf1;have _:=hf2;have _:=hu_odd;have _:=hBR_ne
 set L:=B_base.sort (· ≤ ·)
 set k:=B_base.card
 have hlen:L.length=k:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=B_base:=sort_eq B_base (· ≤ ·)
 have hLs:L.sum=B_base.sum:=by rw [← sum_coe,hcoe]
 have hL_ev : ∀ x ∈ L,Even x∧2≤ x:=fun x hx => hBb_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBbs_ev:Even B_base.sum:=by
   have : ∀ M:Multiset ℕ,(∀ x ∈ M,Even x)→ Even M.sum:=fun M => by
     induction M using induction_on with
     | empty => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [sum_cons];exact (h a (mem_cons_self _ _)).add (ih (fun b hb => h b (mem_cons_of_mem hb)))
   exact this B_base (fun x hx => (hBb_ev x hx).1)
 set fR:=B_R.card+rR;set T:=B_base.sum / 2 - k;set t1:=f1 - k - fR;set t2:=T - t1
 have ht:t1+t2+k=L.sum / 2:=by rw [hLs];rcases hBbs_ev with ⟨m,hm⟩;omega
 rcases _aK hk2 L hlen hL_ev ht with
   ⟨x1,y1,z1,uZ1,uZ2,hxyz1,htr1,hfx1,hfy1,hfz1,hz1,hz2,hzsc,hx1,hx2,hxnot⟩
 rw [hcoe] at hfy1
 rcases _Q x1 y1 z1 uZ1 hxyz1 htr1 (by rw [hfx1,cons_swap]) hfy1 hfz1
   hz1 hx1 hTR with ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,hz_in2,hxo2,_,_,_,_⟩
 set rL:=c+1 - B_base.sum / 2 - rR;set vL:=u - 2 - vR
 have hT_L:_i (1+B_L.sum) (1::ₘB_L) (vL::ₘMultiset.replicate rL 2):=by
   apply _y ((1+B_L.card)+(1+rL))
   · simp only [card_cons,card_replicate];omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1'
     · omega
     · have:=(hBL_ev x hx1').2;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy1'
     · omega
     · rw [(mem_replicate.mp hy1').2];omega
   · simp only [sum_cons]
   · simp only [sum_cons,sum_replicate,smul_eq_mul];rcases hBbs_ev with ⟨m,hm⟩;omega
   · have hg1:((1::ₘB_L)+(vL::ₘMultiset.replicate rL 2)).gcd=1 :=
       _B (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     rw [hg1,one_mul];simp only [card_cons,card_replicate];omega
 have hfx2':fullCycleType x2=f1::ₘ(k+t2) ::ₘ
     Multiset.replicate ((L.sum - 2 * k - (t1+t2))+(B_R.sum - fR)) 1:=by
   rw [hfx2,cons_swap]
   have hcR:B_R.card+(Multiset.replicate rR 2).card=fR:=by simp [fR]
   rw [hcR,show k+t1+fR=f1 by omega]
 rcases _Q x2 y2 z2 (finSumFinEquiv (Sum.inl uZ2)) hxyz2 htr2 hfx2' hfy2 hfz2
   (hz_in2 uZ2 hzsc) (by rw [(hxo2 uZ2 hxnot).1,hx2]) hT_L with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,_,_,_,_,_,_,_⟩
 apply _a6 (show L.sum+B_R.sum+(1+B_L.sum)=d by omega)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:k+t2+((1::ₘB_L).card+(Multiset.replicate rL 2).card)=f2:=by
     simp only [card_cons,card_replicate];rcases hBbs_ev with ⟨m,hm⟩;omega
   have h2:(L.sum - 2 * k - (t1+t2))+(B_R.sum - fR) +
       ((1+B_L.sum) - ((1::ₘB_L).card+(Multiset.replicate rL 2).card))=s:=by
     simp only [card_cons,card_replicate];have hBR_2:B_R.card * 2≤ B_R.sum:=_b (s:=B_R) (m:=2) (fun x hx => (hBR_ev x hx).2)
     have hfR_le_BR:fR≤ B_R.sum:=by omega
     rcases hBbs_ev with ⟨m,hm⟩;omega
   rw [h1,h2]
 · rw [hfy];simp only [← singleton_add];abel
 · rw [hfz,show 2+vR+vL=u by omega]
   have hrep:Multiset.replicate (k - 1+(t1+t2)) 2+Multiset.replicate rR 2+Multiset.replicate rL 2 =
       Multiset.replicate c 2:=by
     rw [← replicate_add,← replicate_add];congr 1;rcases hBbs_ev with ⟨m,hm⟩;omega
   rw [hrep]

private lemma _am {M:Multiset ℕ} {w : ℕ}
   (hw_mem:w ∈ M) (hw_max : ∀ x ∈ M,x≤ w) :
   (M.sort (· ≤ ·))[M.card - 1]'(by rw [length_sort];exact Nat.sub_lt (card_pos.mpr (by intro h;simp [h] at hw_mem)) Nat.one_pos)=w:=by
 set Ms:=M.sort (· ≤ ·)
 have hsort:Ms.Pairwise (· ≤ ·):=pairwise_sort M (· ≤ ·)
 have hlen:Ms.length=M.card:=length_sort (· ≤ ·)
 have hpos:0 < M.card:=card_pos.mpr (by intro h;simp [h] at hw_mem)
 have hw_in:w ∈ Ms:=(mem_sort (· ≤ ·)).mpr hw_mem
 rcases getElem_of_mem hw_in with ⟨i,hi,hwi⟩
 have hlt_len:M.card - 1 < Ms.length:=by omega
 have hge:w≤ Ms[M.card - 1]'hlt_len:=by
   by_cases heq:i=M.card - 1
   · subst heq;omega
   · have:=pairwise_iff_getElem.mp hsort i (M.card - 1) hi hlt_len (by omega);omega
 have hle:Ms[M.card - 1]'hlt_len≤ w:=hw_max _ ((mem_sort (· ≤ ·)).mp (getElem_mem hlt_len))
 exact le_antisymm hle hge

private lemma _bS {d p q s u c w : ℕ} {Bno1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu5:5≤ u) (hc2:2≤ c)
   (hB_ev : ∀ x ∈ Bno1,Even x∧2≤ x) (hw_mem:w ∈ Bno1) (hw4:4≤ w) (hw_max : ∀ x ∈ Bno1,x≤ w)
   (hB3:3≤ Bno1.card)
   (hB_sum:1+Bno1.sum=d) (hC_sum:u+2 * c=d) (hBC:Bno1.card+1+(c+1)=p+q)
   (hno_star_vp:p≤ Bno1.card→ u≤ _a (Bno1.sort (· ≤ ·)) (p - 1)+1 ∨
     d < _a (Bno1.sort (· ≤ ·)) (p - 1)+q+1)
   (hk_lt2:2 * c+4≤ _a (Bno1.sort (· ≤ ·)) 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hs2
 set Bs:=Bno1.sort (· ≤ ·)
 set m:=Bno1.card;change 2 * c+4≤ _a Bs 2 at hk_lt2
 have hsort:Bs.Pairwise (· ≤ ·):=pairwise_sort Bno1 (· ≤ ·)
 have hlen:Bs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Bs:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hBs_sum:1+Bs.sum=d:=by rw [← sum_coe,hcoe];exact hB_sum
 have hBs_2 : ∀ x ∈ Bs,2≤ x:=fun x hx => (hB_ev x ((mem_sort (· ≤ ·)).mp hx)).2
 have hw_last:Bs[m - 1]'(by omega)=w:=_am hw_mem hw_max
 have hmin2_eq:_a Bs 2=Bs[0]'(by omega)+Bs[1]'(by omega):=by
   rw [_a,take_succ_eq_append_getElem (by omega:1 < Bs.length),
     take_succ_eq_append_getElem (by omega:0 < Bs.length),take_zero]
   simp
 have hb1_ge:c+2≤ Bs[1]'(by omega):=by
   have h01:Bs[0]'(by omega)≤ Bs[1]'(by omega) :=
     pairwise_iff_getElem.mp hsort 0 1 (by omega) (by omega) (by omega)
   omega
 have hm_le_p:m≤ p:=by
   by_contra hlt_m
   have hp_le_m:p≤ m:=by omega
   have hrem_ge:(m - p+1) * (c+2)≤ _d Bs (m - p+1):=by
     have hM:=_b (s:=((Bs.drop (p - 1):List ℕ):Multiset ℕ)) (m:=c+2)
       (fun x hx => by
         rw [mem_coe] at hx;rcases getElem_of_mem hx with ⟨i,hi,rfl⟩;rw [getElem_drop]
         have h1_le:Bs[1]'(by omega)≤ Bs[p - 1+i]'(by simp [length_drop] at hi;omega) :=
           pairwise_iff_getElem.mp hsort 1 (p - 1+i) (by omega)
             (by simp [length_drop] at hi;omega) (by omega)
         omega)
     have hdrop_eq:(Bs.drop (p - 1)).sum=_d Bs (m - p+1):=by
       simp only [_d,hlen];congr 2;omega
     have hlen_d:(Bs.drop (p - 1)).length=m - p+1:=by simp [length_drop,hlen];omega
     simp only [coe_card,sum_coe] at hM;rw [hlen_d,hdrop_eq] at hM;exact hM
   have hcomp_p:=_e Bs (k:=p - 1) (by omega)
   rw [hlen,show m - (p - 1)=m - p+1 by omega] at hcomp_p
   have hmax_ge_2c4:2 * c+4≤ _d Bs (m - p+1):=by
     have h2:2 * (c+2)≤ (m - p+1) * (c+2):=Nat.mul_le_mul_right _ (by omega)
     omega
   have hmax_ge_q1:q+1≤ _d Bs (m - p+1):=by
     have hdiff:q+1≤ (m - p+1) * (c+2):=by
       have:(m - p+1) * (c+2)=(m - p) * (c+1)+(m - p+c+2):=by ring
       have:1 * 3≤ (m - p) * (c+1):=Nat.mul_le_mul (by omega) (by omega)
       omega
     omega
   rcases hno_star_vp hp_le_m with hu_le | hd_lt
   · omega
   · omega
 have hp_le_c2:p≤ c+2:=by omega
 set Bp:Multiset ℕ := Bno1.erase w;set Cp:Multiset ℕ := Multiset.replicate c 2;have hB_eq_w:Bno1=w::ₘBp:=(cons_erase hw_mem).symm
 have hBp_eq:Bp=((Bs.take (m - 1):List ℕ):Multiset ℕ):=by
   have htake:Bs=Bs.take (m - 1) ++ [w]:=by
     have h1:=(take_append_drop (m - 1) Bs).symm
     have h2:Bs.drop (m - 1)=[w]:=by
       rw [List.drop_eq_getElem_cons (by omega:m - 1 < Bs.length),hw_last]
       have:Bs.drop m=[]:=List.drop_eq_nil_iff.mpr (by omega)
       rw [show m - 1+1=m by omega,this]
     rw [h2] at h1;exact h1
   have h3:w::ₘBp=w::ₘ((Bs.take (m - 1):List ℕ):Multiset ℕ):=by
     conv_lhs => rw [← hB_eq_w,← hcoe,htake]
     rw [← coe_add,coe_singleton,add_comm,singleton_add]
   exact (Multiset.cons_inj_right w).mp h3
 have hCp_sort:Cp.sort (· ≤ ·)=List.replicate c 2:=by
   have h1:(List.replicate c 2).Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
   have h2:(List.replicate c 2).Perm (Cp.sort (· ≤ ·)):=by
     rw [← coe_eq_coe,sort_eq];rfl
   exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1
     (pairwise_sort Cp (· ≤ ·)) h2).symm
 by_cases hm3:m=3
 · have hp_le_c1:p≤ c+1:=by omega
   have hB_s_w:Bno1.sum=w+Bp.sum:=by have:=congrArg Multiset.sum hB_eq_w;simp only [sum_cons] at this;exact this
   have hBp_sum:Bp.sum=_a Bs 2:=by
     rw [hBp_eq,show m - 1=2 by omega];simp [_a]
   have hw_ge:c+2≤ w:=by
     have h1:Bs[1]'(by omega)≤ w:=by
       rw [← hw_last];exact pairwise_iff_getElem.mp hsort 1 (m - 1) (by omega) (by omega) (by omega)
     omega
   have hmin_Cp:_a (Cp.sort (· ≤ ·)) (p - 2)=2 * (p - 2):=by
     rw [hCp_sort,_a,List.take_replicate,Nat.min_eq_left (by omega),List.sum_replicate,smul_eq_mul];omega
   have hmax_Cp:_d (Cp.sort (· ≤ ·)) (p - 2)=2 * (p - 2):=by
     rw [hCp_sort,_d,List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul];omega
   have hres:=_ab (B_res:=0) (C_res:=0) (Bp:=Bp) (Cp:=Cp)
     (B1:=0) (B2_rem:=Bp) (w:=w) (v:=u) (k:=0)
     hp3 (by omega) hd_eq (by omega) (by omega) (by simp) (by simp)
     (fun x hx => ⟨(hB_ev x (mem_of_mem_erase hx)).2,hw_max x (mem_of_mem_erase hx)⟩)
     (fun y hy => by rw [(mem_replicate.mp hy).2];omega)
     (by have:=congrArg Multiset.sum hB_eq_w;simp only [sum_cons] at this;simp;omega)
     (by simp [Cp];omega)
     (by have:=congrArg Multiset.card hB_eq_w;simp only [card_cons] at this;simp [Cp];omega)
     (by simp) (by simp) (Nat.zero_le _) (by simp [Cp];omega)
     (card_pos.mp (by have:=congrArg Multiset.card hB_eq_w;simp only [card_cons] at this;simp;omega))
     (by simp;omega)
     (by simp only [Nat.sub_zero,sum_zero,add_zero,hmin_Cp];omega)
     (by simp;omega)
     (by simp only [Nat.sub_zero,sum_zero,add_zero,hmax_Cp];omega)
     (fun C2_rem v2 hC2le _ _ hC2c => by
       have hC2_ne:C2_rem≠ 0:=card_pos.mp (by simp [Cp] at hC2c;omega)
       rcases exists_mem_of_ne_zero hC2_ne with ⟨y0,hy0⟩;have hy0_eq2:y0=2:=(mem_replicate.mp (mem_of_le hC2le hy0)).2
       have h2_mem:2 ∈ (0+Bp)+((v2 - 1)::ₘ(0+C2_rem)):=by
         rw [zero_add,zero_add];exact mem_add.mpr (Or.inr (mem_cons_of_mem (hy0_eq2 ▸ hy0)))
       have hg_le2:((0+Bp)+((v2 - 1)::ₘ(0+C2_rem))).gcd≤ 2 :=
         Nat.le_of_dvd (by decide) (gcd_dvd h2_mem)
       have hmul:((0+Bp)+((v2 - 1)::ₘ(0+C2_rem))).gcd * (q - 1)≤ 2 * (q - 1) :=
         Nat.mul_le_mul_right (q - 1) hg_le2
       simp only [sum_zero,add_zero];omega)
   simpa only [zero_add,← hB_eq_w] using hres
 · have hm4:4≤ m:=by omega
   set b_sec:=Bs[m - 2]'(by omega)
   set B1:Multiset ℕ := {b_sec};set B2:Multiset ℕ := ((Bs.take (m - 2):List ℕ):Multiset ℕ)
   have hBp_sp:Bp=B1+B2:=by
     rw [hBp_eq,show m - 1=(m - 2)+1 by omega,
       take_succ_eq_append_getElem (by omega:m - 2 < Bs.length),
       ← coe_add,coe_singleton,add_comm]
   have hB2_card:B2.card=m - 2:=by simp [B2,hlen]
   have hB2_sum_ge:2 * c+2 * m - 4≤ B2.sum:=by
     have hsplit:Bs.take (m - 2)=Bs.take 2 ++ (Bs.take (m - 2)).drop 2:=by
       have h1:=(take_append_drop 2 (Bs.take (m - 2))).symm
       rwa [List.take_take,Nat.min_eq_left (by omega)] at h1
     have hdrop_2:2 * (m - 4)≤ ((Bs.take (m - 2)).drop 2).sum:=by
       have hM:=_b (s:=(((Bs.take (m - 2)).drop 2:List ℕ):Multiset ℕ)) (m:=2)
         (fun x hx => hBs_2 x (mem_of_mem_take (mem_of_mem_drop hx)))
       have hld:((Bs.take (m - 2)).drop 2).length=m - 4:=by simp [length_drop,hlen];omega
       simp only [coe_card,sum_coe] at hM;omega
     have hs:B2.sum=_a Bs 2+((Bs.take (m - 2)).drop 2).sum:=by
       simp only [B2,sum_coe,_a];conv_lhs => rw [hsplit,sum_append]
     omega
   have hB2_sum_eq:1+B2.sum+b_sec+w=d:=by
     have h1:=congrArg Multiset.sum hB_eq_w;have h2:=congrArg Multiset.sum hBp_sp;simp only [sum_cons,sum_add,sum_singleton,B1] at h1 h2;omega
   have hbw_ge:2 * c+4≤ b_sec+w:=by
     have h1:Bs[0]'(by omega)≤ b_sec :=
       pairwise_iff_getElem.mp hsort 0 (m - 2) (by omega) (by omega) (by omega)
     have h2:Bs[1]'(by omega)≤ w:=by
       rw [← hw_last];exact pairwise_iff_getElem.mp hsort 1 (m - 1) (by omega) (by omega) (by omega)
     omega
   have hmin_Cp:_a (Cp.sort (· ≤ ·)) (p - 3)=2 * (p - 3):=by
     rw [hCp_sort,_a,List.take_replicate,Nat.min_eq_left (by omega),List.sum_replicate,smul_eq_mul];omega
   have hmax_Cp:_d (Cp.sort (· ≤ ·)) (p - 3)=2 * (p - 3):=by
     rw [hCp_sort,_d,List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul];omega
   have hres:=_ab (B_res:=0) (C_res:=0) (Bp:=Bp) (Cp:=Cp)
     (B1:=B1) (B2_rem:=B2) (w:=w) (v:=u) (k:=1)
     hp3 (by omega) hd_eq (by omega) (by omega) (by simp) (by simp)
     (fun x hx => ⟨(hB_ev x (mem_of_mem_erase hx)).2,hw_max x (mem_of_mem_erase hx)⟩)
     (fun y hy => by rw [(mem_replicate.mp hy).2];omega)
     (by have:=congrArg Multiset.sum hB_eq_w;simp only [sum_cons] at this;simp;omega)
     (by simp [Cp];omega)
     (by have:=congrArg Multiset.card hB_eq_w;simp only [card_cons] at this;simp [Cp];omega)
     hBp_sp (by simp [B1]) (by omega) (by simp [Cp];omega)
     (card_pos.mp (by simp;omega))
     (by simp [B1];omega)
     (by rw [show p - 2 - 1=p - 3 by omega,hmin_Cp];simp [B1];omega)
     (by simp [B1];omega)
     (by rw [show p - 2 - 1=p - 3 by omega,hmax_Cp];simp [B1];omega)
     (fun C2_rem v2 hC2le _ _ hC2c => by
       have hC2_ne:C2_rem≠ 0:=card_pos.mp (by simp [Cp] at hC2c;omega)
       rcases exists_mem_of_ne_zero hC2_ne with ⟨y0,hy0⟩;have hy0_eq2:y0=2:=(mem_replicate.mp (mem_of_le hC2le hy0)).2
       have h2_mem:2 ∈ (0+B2)+((v2 - 1)::ₘ(0+C2_rem)):=by
         rw [zero_add,zero_add];exact mem_add.mpr (Or.inr (mem_cons_of_mem (hy0_eq2 ▸ hy0)))
       have hg_le2:((0+B2)+((v2 - 1)::ₘ(0+C2_rem))).gcd≤ 2 :=
         Nat.le_of_dvd (by decide) (gcd_dvd h2_mem)
       have hmul:((0+B2)+((v2 - 1)::ₘ(0+C2_rem))).gcd * (q - 1)≤ 2 * (q - 1) :=
         Nat.mul_le_mul_right (q - 1) hg_le2
       simp only [B1,sum_singleton];omega)
   simpa only [zero_add,← hB_eq_w] using hres

private lemma _bt {d p q s u c w : ℕ} {Bno1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u)
   (hB_ev : ∀ x ∈ Bno1,Even x∧2≤ x) (hw_mem:w ∈ Bno1) (hw4:4≤ w) (hw_max : ∀ x ∈ Bno1,x≤ w)
   (hB_sum:1+Bno1.sum=d) (hC_sum:u+2 * c=d) (hBC:Bno1.card+1+(c+1)=p+q)
   (hm4:4≤ Bno1.card) (hmp:Bno1.card - 1 < p)
   (hsk_hi:_a (Bno1.sort (· ≤ ·)) (Bno1.card - 1)≤ 2 * c+2)
   (hfail_a:2 * p≤ _a (Bno1.sort (· ≤ ·)) (Bno1.card - 2)+w)
   (hw_lo:w≤ (u - 3)+2 * (p - Bno1.card+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set Bs:=Bno1.sort (· ≤ ·)
 set m:=Bno1.card;set k2:=m - 2
 have hlen:Bs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Bs:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hBs_ev : ∀ x ∈ Bs,Even x∧2≤ x:=fun x hx => hB_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBs_2 : ∀ x ∈ Bs,2≤ x:=fun x hx => (hBs_ev x hx).2
 have hw_last:Bs[m - 1]'(by omega)=w:=_am hw_mem hw_max
 have h2k2:2 * k2≤ _a Bs k2:=_A hBs_2 (k:=k2) (by omega)
 have hsk2_le:_a Bs k2≤ _a Bs (m - 1):=_b1 Bs (by omega)
 have hsk2_ev:Even (_a Bs k2):=by
   have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
     induction L with
     | nil => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
   exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
 rcases _W Bno1 k2 (by omega) with ⟨Bb,Brem,hBsp,hBbc,hBbs,_,hBb_eq⟩
 change Bb.sum=_a Bs k2 at hBbs;change Bb=((Bs.take k2:List ℕ):Multiset ℕ) at hBb_eq
 have hw_in_Br:w ∈ Brem:=by
   have hBr_eq:Brem=((Bs.drop k2:List ℕ):Multiset ℕ):=by
     have h1:(Bs:Multiset ℕ)=Bb+((Bs.drop k2:List ℕ):Multiset ℕ):=by
       rw [hBb_eq,coe_add,take_append_drop]
     rw [hcoe] at h1;exact add_left_cancel (hBsp.symm.trans h1)
   rw [hBr_eq,mem_coe,← hw_last]
   have:Bs[m - 1]'(by omega)=(Bs.drop k2)[1]'(by simp [length_drop,hlen];omega):=by
     simp [getElem_drop];congr 1;omega
   rw [this];exact getElem_mem _
 set BL:=Brem.erase w
 have hB_sp3:Bno1=Bb+{w}+BL:=by
   rw [hBsp,add_assoc,singleton_add,cons_erase hw_in_Br]
 have hB_sum3:1+Bb.sum+w+BL.sum=d:=by
   have h1:=congrArg Multiset.sum hB_sp3;simp only [sum_add,sum_singleton] at h1;omega
 have hBL_card:BL.card=1:=by
   have h1:=congrArg Multiset.card hB_sp3;simp only [card_add,card_singleton] at h1;omega
 have hBL_2:2≤ BL.sum:=by
   have h1:=_b (s:=BL) (m:=2) (fun x hx => (hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx))).2);omega
 set r2:=c+1 - Bb.sum / 2;set lo_r:=if w≤ u - 3 then 0 else (w - (u - 3)+1) / 2;set rR:=max lo_r (p - Bb.sum / 2 - 1);set vR:=w - 2 * rR;have hw_ev:Even w:=(hB_ev w hw_mem).1
 have hBbs_ev:Even Bb.sum:=by rw [hBbs];exact hsk2_ev
 have hrR_bounds:rR≤ r2∧2 * rR≤ w - 2∧vR≤ u - 3∧rR≤ p - k2 - 1:=by
   rcases hw_ev with ⟨rw_,hrw⟩;rcases hu_odd with ⟨ru,hru⟩;rcases hBbs_ev with ⟨rbb,hrbb⟩;have hm_eq:m=Bno1.card:=rfl;have hk2_eq:k2=m - 2:=rfl
   have hBb_lo':2 * k2≤ Bb.sum:=by omega
   have hBb_hi':Bb.sum≤ 2 * c+2:=by omega
   have hfail':2 * p≤ Bb.sum+w:=by rw [hBbs];exact hfail_a
   have hw_lo':w≤ (u - 3)+2 * (p - m+1):=hw_lo;have hrR_eq:rR=max lo_r (p - Bb.sum / 2 - 1):=rfl;have hlo_eq:lo_r=if w≤ u - 3 then 0 else (w - (u - 3)+1) / 2:=rfl;have hr2_eq:r2=c+1 - Bb.sum / 2:=rfl;have hvR_eq:vR=w - 2 * rR:=rfl;clear * - hpq hu5 hw4 hC_sum hBC hm4 hmp hm_eq hk2_eq hB_sum3 hBL_2 hrw hru hrbb hBb_lo' hBb_hi' hfail' hw_lo' hrR_eq hlo_eq hr2_eq hvR_eq
   rw [hvR_eq,hrR_eq,hlo_eq,hr2_eq];clear hvR_eq hrR_eq hlo_eq hr2_eq;split_ifs <;> omega
 have hrR_ge:p - Bb.sum / 2 - 1≤ rR:=le_max_right _ _
 have hk2_p:k2+1≤ p:=by omega
 have hTR:_i ({w}:Multiset ℕ).sum {w} (vR::ₘMultiset.replicate rR 2):=by
   have h1:=_a9 (L:=vR::ₘMultiset.replicate rR 2) cons_ne_zero (fun y hy => by
     rcases mem_cons.mp hy with rfl | hy'
     · omega
     · rw [(mem_replicate.mp hy').2];omega)
   have hs_eq:(vR::ₘMultiset.replicate rR 2).sum=w:=by
     simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   simpa [hs_eq] using _J h1
 have hBL_ge:1+BL.card+(c+1 - Bb.sum / 2 - rR)≤ 1+BL.sum:=by
   have hvR_le:w - 2 * rR≤ u - 3:=hrR_bounds.2.2.1;have h2rR:2 * rR≤ w - 2:=hrR_bounds.2.1;rcases hBbs_ev with ⟨rbb,hrbb⟩;clear * - hBL_card hBL_2 hB_sum3 hC_sum hvR_le h2rR hrbb hu5;omega
 rw [hB_sp3]
 exact _aE (vR:=vR) (rR:=rR) hp3 (by omega) hd_eq hu_odd hu5
   (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hx)))))
   (fun x hx => by rw [mem_singleton.mp hx];exact hB_ev w hw_mem)
   (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx)))
   (by omega) (singleton_ne_zero w) (by omega)
   (by simp only [sum_singleton];omega)
   hC_sum (by simp only [card_singleton];omega)
   (by omega) hrR_bounds.2.2.1 hrR_bounds.1 (by simp only [sum_singleton];omega) hTR
   (by simp only [card_singleton];clear * - hrR_ge;omega)
   (by simp only [card_singleton];have:=hrR_bounds.2.2.2;clear * - hBbc hk2_p this;omega)
   hBL_ge

private lemma _bQ {d p q s u c w : ℕ} {Bno1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u) (hc2:2≤ c)
   (hB_ev : ∀ x ∈ Bno1,Even x∧2≤ x) (hw_mem:w ∈ Bno1) (hw4:4≤ w) (hw_max : ∀ x ∈ Bno1,x≤ w)
   (hB3:3≤ Bno1.card)
   (hB_sum:1+Bno1.sum=d) (hC_sum:u+2 * c=d) (hBC:Bno1.card+1+(c+1)=p+q)
   (hno_star_wp:p≤ c+1→ w≤ 2 * p - 1∨d < 2 * (p - 1)+q+1)
   (hno_star_vp:p≤ Bno1.card→ u≤ _a (Bno1.sort (· ≤ ·)) (p - 1)+1 ∨
     d < _a (Bno1.sort (· ≤ ·)) (p - 1)+q+1)
   (hmp:Bno1.card - 1 < p)
   (hsk_hi:_a (Bno1.sort (· ≤ ·)) (Bno1.card - 1)≤ 2 * c+2)
   (hsk_lt:_a (Bno1.sort (· ≤ ·)) (Bno1.card - 1)≤ 2 * p - 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set Bs:=Bno1.sort (· ≤ ·)
 set m:=Bno1.card;change m - 1 < p at hmp;change _a Bs (m - 1)≤ 2 * c+2 at hsk_hi;change _a Bs (m - 1)≤ 2 * p - 2 at hsk_lt
 have hsort:Bs.Pairwise (· ≤ ·):=pairwise_sort Bno1 (· ≤ ·)
 have hlen:Bs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Bs:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hBs_sum:1+Bs.sum=d:=by rw [← sum_coe,hcoe];exact hB_sum
 have hBs_ev : ∀ x ∈ Bs,Even x∧2≤ x:=fun x hx => hB_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBs_2 : ∀ x ∈ Bs,2≤ x:=fun x hx => (hBs_ev x hx).2
 have hw_last:Bs[m - 1]'(by omega)=w:=_am hw_mem hw_max
 have htry_suf : ∀ j,2≤ j→ j≤ p→ j≤ m→ 2 * p≤ _d Bs j→ _d Bs j≤ 2 * c+2 →
     ∃ x y z:Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘBno1∧fullCycleType z=u::ₘMultiset.replicate c 2 ∧
       x * y * z=1∧Transitive x y z:=fun j hj2 hjp hjm hlo hhi => by
   rcases _L Bno1 j (by omega) with ⟨Bb,Br,hBsp,hBbc,hBbs,_,_⟩
   change Bb.sum=_d Bs j at hBbs;rw [hBsp]
   exact _bp hp3 hpq hd_eq hu_odd (by omega)
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inl hx)))
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inr hx)))
     (by omega) (by omega) (by omega) (by omega)
     (by have:=congrArg Multiset.sum hBsp;rw [sum_add] at this;omega)
     hC_sum (by have:=congrArg Multiset.card hBsp;rw [card_add] at this;omega)
 have hdw_eq:1+_a Bs (m - 1)+w=d:=by
   have h1:=_e Bs (k:=m - 1) (by omega)
   rw [hlen,show m - (m - 1)=1 by omega] at h1
   have hmax1:_d Bs 1=w:=by
     rw [_d,hlen,← hw_last,List.drop_eq_getElem_cons (by omega:m - 1 < Bs.length)]
     have:Bs.drop m=[]:=List.drop_eq_nil_iff.mpr (by omega)
     rw [show m - 1+1=m by omega,this];simp
   omega
 by_cases hm3:m=3
 · have hmin_m1:_a Bs (m - 1)=_a Bs 2:=by rw [hm3]
   have hmax2_eq:_d Bs 2=Bs[1]'(by omega)+w:=by
     conv_lhs => rw [_d,hlen,show m - 2=1 by omega]
     rw [List.drop_eq_getElem_cons (by omega:1 < Bs.length),
       show 1+1=2 by omega,List.drop_eq_getElem_cons (by omega:2 < Bs.length)]
     have hnil:Bs.drop 3=[]:=List.drop_eq_nil_iff.mpr (by omega)
     rw [show 2+1=3 by omega,hnil,show Bs[2]'(by omega)=w by simpa [hm3] using hw_last];simp
   have hmin2_eq:_a Bs 2=Bs[0]'(by omega)+Bs[1]'(by omega):=by
     rw [_a,take_succ_eq_append_getElem (by omega:1 < Bs.length),
       take_succ_eq_append_getElem (by omega:0 < Bs.length),take_zero]
     simp
   have hb0_le_b1:Bs[0]'(by omega)≤ Bs[1]'(by omega) :=
     pairwise_iff_getElem.mp hsort 0 1 (by omega) (by omega) (by omega)
   have hmax2_ge:2 * p≤ _d Bs 2:=by
     by_contra hlt
     have hle:Bs[1]'(by omega)+w≤ 2 * p - 2:=by
       have h1:=(hBs_ev (Bs[1]'(by omega)) (getElem_mem (by omega))).1
       have h2:=(hB_ev w hw_mem).1;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
     omega
   by_cases hmax2_hi:_d Bs 2≤ 2 * c+2
   · exact htry_suf 2 le_rfl (by omega) (by omega) hmax2_ge hmax2_hi
   · have hmax2_big:2 * c+4≤ Bs[1]'(by omega)+w:=by
       have h1:=(hBs_ev (Bs[1]'(by omega)) (getElem_mem (by omega))).1
       have h2:=(hB_ev w hw_mem).1;rcases h1 with ⟨r1,hr1⟩;rcases h2 with ⟨r2,hr2⟩;omega
     have hp_le_c1:p≤ c+1:=by omega
     by_cases hp_eq3:p=3
     · exfalso
       have h0_2:2≤ Bs[0]'(by omega):=hBs_2 (Bs[0]'(by omega)) (getElem_mem _)
       have h1_2:2≤ Bs[1]'(by omega):=hBs_2 (Bs[1]'(by omega)) (getElem_mem _)
       have h0:Bs[0]'(by omega)=2:=by omega
       have h1:Bs[1]'(by omega)=2:=by omega
       rcases hno_star_vp (by omega) with hu_le | hd_lt
       · rw [hp_eq3] at hu_le;simp only [show 3 - 1=2 by rfl] at hu_le;change u≤ _a Bs 2+1 at hu_le;omega
       · rw [hp_eq3] at hd_lt;simp only [show 3 - 1=2 by rfl] at hd_lt;change d < _a Bs 2+q+1 at hd_lt;omega
     · have hw_le_2p:w≤ 2 * p - 1:=by
         rcases hno_star_wp hp_le_c1 with hw_le | hd_lt
         · exact hw_le
         · have h0_2:2≤ Bs[0]'(by omega):=hBs_2 (Bs[0]'(by omega)) (getElem_mem _);omega
       have hp_eq_q:p=q∧_a Bs 2=2 * p - 2:=by
         have h0_2:2≤ Bs[0]'(by omega):=hBs_2 (Bs[0]'(by omega)) (getElem_mem _)
         have hwev:=(hB_ev w hw_mem).1;rcases hwev with ⟨rw_,hrw⟩;omega
       rcases _W Bno1 2 (by omega) with ⟨Bb,Brem,hBsp,hBbc,hBbs,_,hBb_eq⟩
       change Bb.sum=_a Bs 2 at hBbs;change Bb=((Bs.take 2:List ℕ):Multiset ℕ) at hBb_eq
       have hBr_eq:Brem={w}:=by
         have hlen_d:(Bs.drop 2).length=1:=by simp [length_drop,hlen];omega
         have hdrop_eq:Bs.drop 2=[w]:=by
           rw [List.drop_eq_getElem_cons (by omega:2 < Bs.length),show Bs[2]'(by omega)=w by simpa [hm3] using hw_last]
           have:Bs.drop 3=[]:=List.drop_eq_nil_iff.mpr (by omega)
           rw [show 2+1=3 by omega,this]
         have h1:(Bs:Multiset ℕ)=Bb+{w}:=by
           rw [hBb_eq,← coe_singleton,coe_add,← hdrop_eq,take_append_drop]
         rw [hcoe] at h1;exact add_left_cancel (hBsp.symm.trans h1)
       set r2:=c+1 - Bb.sum / 2;set vR:=w - 2 * r2
       have hTR:_i ({w}:Multiset ℕ).sum {w} (vR::ₘMultiset.replicate r2 2):=by
         have h1:=_a9 (L:=vR::ₘMultiset.replicate r2 2) cons_ne_zero (fun y hy => by
           rcases mem_cons.mp hy with rfl | hy'
           · omega
           · rw [(mem_replicate.mp hy').2];omega)
         have hs_eq:(vR::ₘMultiset.replicate r2 2).sum=w:=by
           simp only [sum_cons,sum_replicate,smul_eq_mul];omega
         simpa [hs_eq] using _J h1
       have hB_sp3:Bno1=Bb+{w}+0:=by rw [add_zero,← hBr_eq];exact hBsp
       rw [hB_sp3]
       exact _aE (vR:=vR) (rR:=r2) hp3 (by omega) hd_eq hu_odd hu5
         (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inl hx)))
         (fun x hx => by rw [mem_singleton.mp hx];exact hB_ev w hw_mem)
         (by simp) (by omega) (singleton_ne_zero w) (by omega)
         (by simp;omega) hC_sum (by simp;omega)
         (by omega) (by omega) le_rfl (by simp;omega) hTR
         (by simp;omega) (by simp;omega) (by simp;omega)
 · have hm4:4≤ m:=by omega
   set k2:=m - 2
   have hsk2_eq:_a Bs k2+Bs[m - 2]'(by omega)=_a Bs (m - 1):=by
     rw [_a,_a,show m - 1=k2+1 by omega,take_succ_eq_append_getElem (by omega:k2 < Bs.length),
       sum_append,List.sum_singleton]
   have hsk2_ev:Even (_a Bs k2):=by
     have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
       induction L with
       | nil => intro _;exact ⟨0,rfl⟩
       | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
     exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
   have h2k2:2 * k2≤ _a Bs k2:=_A hBs_2 (k:=k2) (by omega)
   by_cases hfail_a:2 * p≤ _a Bs k2+w
   · have hnot_fail_a:2 * p≤ d - 1 - Bs[m - 2]'(by omega):=by omega
     by_cases hw_lo:w≤ (u - 3)+2 * (p - m+1)
     · exact _bt hp3 hpq hd_eq hu_odd hu5 hB_ev hw_mem hw4 hw_max
         hB_sum hC_sum hBC hm4 hmp hsk_hi hfail_a hw_lo
     · have hw_ge:u+1+2 * (p - m)≤ w:=by
         have hw_ev:Even w:=(hB_ev w hw_mem).1;rcases hw_ev with ⟨rw_,hrw⟩;rcases hu_odd with ⟨ru,hru⟩;omega
       have hmax2_le:_d Bs 2≤ 2 * c+2:=by
         by_contra hgt2
         have hgt2':2 * c+4≤ _d Bs 2:=by
           have hev:Even (_d Bs 2):=by
             have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
               induction L with
               | nil => intro _;exact ⟨0,rfl⟩
               | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
             exact this _ (fun x hx => (hBs_ev x (mem_of_mem_drop hx)).1)
           rcases hev with ⟨r,hr⟩;omega
         have hcomp2:=_e Bs (k:=m - 2) (by omega)
         rw [hlen,show m - (m - 2)=2 by omega] at hcomp2
         have h2m2:2 * (m - 2)≤ _a Bs (m - 2):=_A hBs_2 (k:=m - 2) (by omega)
         by_cases hpc1:p≤ c+1
         · rcases hno_star_wp hpc1 with hw_le | hd_lt
           · omega
           · omega
         · have hpc2:p=c+2:=by omega
           have hmp2:m=c+2:=by omega
           have h2b:2≤ Bs[m - 2]'(by omega):=hBs_2 _ (getElem_mem (by omega))
           dsimp only [k2] at hsk2_eq;omega
       let Sj:=(Finset.range m).filter (fun j => 2≤ j∧_d Bs j≤ 2 * c+2)
       have hSjne:Sj.Nonempty:=⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,hmax2_le⟩⟩
       set j:=Sj.max' hSjne;have hj_mem:=mem_filter.mp (Finset.max'_mem Sj hSjne);have hj2:2≤ j:=hj_mem.2.1
       have hjm:j≤ m - 1:=by have:=mem_range.mp hj_mem.1;omega
       have hj_hi:_d Bs j≤ 2 * c+2:=hj_mem.2.2
       have hj_lo:2 * p≤ _d Bs j:=by
         by_cases hjm_eq:j=m - 1
         · rw [hjm_eq]
           have hcomp1:=_e Bs (k:=1) (by omega)
           rw [hlen] at hcomp1
           have hmin1:_a Bs 1=Bs[0]'(by omega):=by
             rw [_a,take_succ_eq_append_getElem (by omega:0 < Bs.length),take_zero];simp
           have hb0_le:Bs[0]'(by omega)≤ Bs[m - 2]'(by omega) :=
             pairwise_iff_getElem.mp hsort 0 (m - 2) (by omega) (by omega) (by omega)
           omega
         · have hnot:j+1 ∉ Sj:=fun h => by have:=Finset.le_max' Sj (j+1) h;omega
           have hgt:2 * c+4≤ _d Bs (j+1):=by
             have h1 : ¬ (_d Bs (j+1)≤ 2 * c+2):=fun hle =>
               hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hle⟩)
             have hev:Even (_d Bs (j+1)):=by
               have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
                 induction L with
                 | nil => intro _;exact ⟨0,rfl⟩
                 | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
               exact this _ (fun x hx => (hBs_ev x (mem_of_mem_drop hx)).1)
             rcases hev with ⟨r,hr⟩;omega
           have hcomp_j1:=_e Bs (k:=m - (j+1)) (by omega)
           rw [hlen,show m - (m - (j+1))=j+1 by omega] at hcomp_j1
           have h2rem:2 * (m - (j+1))≤ _a Bs (m - (j+1)):=_A hBs_2 (k:=m - (j+1)) (by omega)
           have hmax_ge_w:w+2 * (j - 1)≤ _d Bs j:=by
             rw [_d,hlen]
             have hlast_in:w ∈ Bs.drop (m - j):=by
               rw [← hw_last]
               have:Bs[m - 1]'(by omega)=(Bs.drop (m - j))[j - 1]'(by simp [length_drop,hlen];omega):=by
                 simp [getElem_drop];congr 1;omega
               rw [this];exact getElem_mem _
             have hM:=_b (s:=((Bs.drop (m - j):List ℕ):Multiset ℕ).erase w) (m:=2)
               (fun x hx => hBs_2 x (mem_of_mem_drop (mem_of_mem_erase hx)))
             have hce:=card_erase_add_one (a:=w) (s:=((Bs.drop (m - j):List ℕ):Multiset ℕ)) hlast_in;have hse:=sum_erase (a:=w) (s:=((Bs.drop (m - j):List ℕ):Multiset ℕ)) hlast_in
             have hld:(Bs.drop (m - j)).length=j:=by simp [length_drop,hlen];omega
             simp only [coe_card,sum_coe] at hce hse;omega
           omega
       exact htry_suf j hj2 (by omega) (by omega) hj_lo hj_hi
   ·
     have hfail_le:_a Bs k2+w≤ 2 * p - 2:=by
       have hw_ev:Even w:=(hB_ev w hw_mem).1;rcases hsk2_ev with ⟨r1,hr1⟩;rcases hw_ev with ⟨r2,hr2⟩;omega
     have hcomp1:=_e Bs (k:=1) (by omega)
     rw [hlen] at hcomp1
     have hmin1:_a Bs 1=Bs[0]'(by omega):=by
       rw [_a,take_succ_eq_append_getElem (by omega:0 < Bs.length),take_zero];simp
     have hb0_eq2:Bs[0]'(by omega)=2:=by
       have h0_2:2≤ Bs[0]'(by omega):=hBs_2 (Bs[0]'(by omega)) (getElem_mem _)
       have hdrop_ge:2 * (k2 - 1)≤ ((Bs.take k2).drop 1).sum:=by
         have hM:=_b (s:=(((Bs.take k2).drop 1:List ℕ):Multiset ℕ)) (m:=2)
           (fun x hx => hBs_2 x (mem_of_mem_take (mem_of_mem_drop hx)))
         have hld:((Bs.take k2).drop 1).length=k2 - 1:=by simp [hlen];omega
         simp only [coe_card,sum_coe] at hM;omega
       have hs0:Bs[0]'(by omega)+((Bs.take k2).drop 1).sum=_a Bs k2:=by
         have h1:Bs.take k2=[Bs[0]'(by omega)] ++ (Bs.take k2).drop 1:=by
           have:=(take_append_drop 1 (Bs.take k2)).symm
           rw [List.take_take,Nat.min_eq_left (by omega),
             take_succ_eq_append_getElem (by omega:0 < Bs.length),take_zero,List.nil_append] at this
           exact this
         rw [_a];conv_rhs => rw [h1,sum_append,List.sum_singleton]
       omega
     exact htry_suf (m - 1) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma _bR {d p q s u c w k : ℕ} {Bno1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu5:5≤ u) (hc2:2≤ c)
   (hB_ev : ∀ x ∈ Bno1,Even x∧2≤ x) (hw_mem:w ∈ Bno1) (hw4:4≤ w) (hw_max : ∀ x ∈ Bno1,x≤ w)
   (hB3:3≤ Bno1.card)
   (hB_sum:1+Bno1.sum=d) (hC_sum:u+2 * c=d) (hBC:Bno1.card+1+(c+1)=p+q)
   (hk2:2≤ k) (hk_lt_p:k < p) (hk_le_m2:k≤ Bno1.card - 2)
   (hsk_hi:_a (Bno1.sort (· ≤ ·)) k≤ 2 * c+2)
   (hsk_lt:_a (Bno1.sort (· ≤ ·)) k≤ 2 * p - 2)
   (hk_next:2 * c+4≤ _a (Bno1.sort (· ≤ ·)) (k+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hs2;have _:=hc2;have _:=hsk_lt
 set Bs:=Bno1.sort (· ≤ ·)
 set m:=Bno1.card;change k≤ m - 2 at hk_le_m2;change _a Bs k≤ 2 * c+2 at hsk_hi;change _a Bs k≤ 2 * p - 2 at hsk_lt;change 2 * c+4≤ _a Bs (k+1) at hk_next
 have hsort:Bs.Pairwise (· ≤ ·):=pairwise_sort Bno1 (· ≤ ·)
 have hlen:Bs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Bs:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hBs_sum:1+Bs.sum=d:=by rw [← sum_coe,hcoe];exact hB_sum
 have hBs_ev : ∀ x ∈ Bs,Even x∧2≤ x:=fun x hx => hB_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBs_2 : ∀ x ∈ Bs,2≤ x:=fun x hx => (hBs_ev x hx).2
 have hw_last:Bs[m - 1]'(by omega)=w:=_am hw_mem hw_max
 have hsk_2k:2 * k≤ _a Bs k:=_A hBs_2 (k:=k) (by omega)
 have hsk_next:_a Bs (k+1)=_a Bs k+Bs[k]'(by omega):=by
   rw [_a,_a,take_succ_eq_append_getElem (by omega:k < Bs.length),
     sum_append,List.sum_singleton]
 have hsk_ev:Even (_a Bs k):=by
   have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
     induction L with
     | nil => intro _;exact ⟨0,rfl⟩
     | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
   exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
 set r2:=c+1 - _a Bs k / 2
 have hBsk_ge:2 * r2+2≤ Bs[k]'(by omega):=by rcases hsk_ev with ⟨r,hr⟩;omega
 have hw_ge_Bsk:Bs[k]'(by omega)≤ w:=by
   rw [← hw_last];exact pairwise_iff_getElem.mp hsort k (m - 1) (by omega) (by omega) (by omega)
 have hBsk_add_w:Bs[k]'(by omega)+w≤ d - 1 - _a Bs k:=by
   have h1:Bs[k]'(by omega)+Bs[m - 1]'(by omega)≤ (Bs.drop k).sum:=by
     have hlen_d:2≤ (Bs.drop k).length:=by simp [length_drop,hlen];omega
     have hfirst:(Bs.drop k)[0]'(by omega)=Bs[k]'(by omega):=by simp [getElem_drop]
     have hlast:(Bs.drop k)[(Bs.drop k).length - 1]'(by omega)=Bs[m - 1]'(by omega):=by
       simp [getElem_drop,length_drop,hlen];congr 1;omega
     have h2sum : ∀ (L:List ℕ) (hL2:2≤ L.length),L[0]'(by omega)+L[L.length - 1]'(by omega)≤ L.sum:=by
       intro L hL2
       cases L with
       | nil => simp at hL2
       | cons a t =>
         cases t with
         | nil => simp at hL2
         | cons b bs =>
           have hmem:(b :: bs)[bs.length]'(by simp) ∈ b :: bs:=getElem_mem _
           have hle:=List.le_sum_of_mem hmem;simpa using Nat.add_le_add_left hle a
     have h2:=h2sum (Bs.drop k) hlen_d;rw [hfirst,hlast] at h2;exact h2
   have hcomp:=_e Bs (k:=k) (by omega)
   have hdrop:(Bs.drop k).sum=_d Bs (Bs.length - k):=by simp only [_d];congr 2;omega
   rw [hw_last] at h1;omega
 have hw_le_u3:w≤ u - 3:=by rcases hsk_ev with ⟨r,hr⟩;omega
 by_cases hpc2:p≤ c+2
 · rcases _W Bno1 k (by omega) with ⟨Bb,Brem,hBsp,hBbc,hBbs,_,hBb_eq⟩
   change Bb.sum=_a Bs k at hBbs;change Bb=((Bs.take k:List ℕ):Multiset ℕ) at hBb_eq
   have hBbs_div:Bb.sum / 2=_a Bs k / 2:=by rw [hBbs]
   have hw_in_Br:w ∈ Brem:=by
     have hBr_eq:Brem=((Bs.drop k:List ℕ):Multiset ℕ):=by
       have h1:(Bs:Multiset ℕ)=Bb+((Bs.drop k:List ℕ):Multiset ℕ):=by
         rw [hBb_eq,coe_add,take_append_drop]
       rw [hcoe] at h1;exact add_left_cancel (hBsp.symm.trans h1)
     rw [hBr_eq,mem_coe,← hw_last]
     have:Bs[m - 1]'(by omega)=(Bs.drop k)[m - 1 - k]'(by simp [length_drop,hlen];omega):=by
       simp [getElem_drop];congr 1;omega
     rw [this];exact getElem_mem _
   set BL:=Brem.erase w
   have hB_sp3:Bno1=Bb+{w}+BL:=by rw [hBsp,add_assoc,singleton_add,cons_erase hw_in_Br]
   have hBL_card:BL.card=m - k - 1:=by
     have:=congrArg Multiset.card hB_sp3;simp only [card_add,card_singleton] at this;omega
   set rR:=p - Bb.sum / 2 - 1;set vR:=w - 2 * rR
   have hTR:_i ({w}:Multiset ℕ).sum {w} (vR::ₘMultiset.replicate rR 2):=by
     have h1:=_a9 (L:=vR::ₘMultiset.replicate rR 2) cons_ne_zero (fun y hy => by
       rcases mem_cons.mp hy with rfl | hy'
       · rcases hsk_ev with ⟨r,hr⟩;omega
       · rw [(mem_replicate.mp hy').2];omega)
     have hs_eq:(vR::ₘMultiset.replicate rR 2).sum=w:=by
       simp only [sum_cons,sum_replicate,smul_eq_mul];rcases hsk_ev with ⟨r,hr⟩;omega
     simpa [hs_eq] using _J h1
   rw [hB_sp3]
   exact _aE (vR:=vR) (rR:=rR) hp3 (by omega) hd_eq hu_odd hu5
     (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hx)))))
     (fun x hx => by rw [mem_singleton.mp hx];exact hB_ev w hw_mem)
     (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx)))
     (by omega) (singleton_ne_zero w) (by omega)
     (by have:=congrArg Multiset.sum hB_sp3;simp only [sum_add] at this;omega)
     hC_sum (by have:=congrArg Multiset.card hB_sp3;simp only [card_add] at this;omega)
     (by rcases hsk_ev with ⟨r,hr⟩;omega) (by omega) (by rcases hsk_ev with ⟨r,hr⟩;omega)
     (by simp;rcases hsk_ev with ⟨r,hr⟩;omega) hTR
     (by simp;rcases hsk_ev with ⟨r,hr⟩;omega) (by simp;rcases hsk_ev with ⟨r,hr⟩;omega)
     (by
       have hBL_2:BL.card * 2≤ BL.sum :=
         _b (s:=BL) (m:=2) (fun x hx => (hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx))).2)
       have hBL_s:BL.sum=d - 1 - Bb.sum - w:=by
         have:=congrArg Multiset.sum hB_sp3;simp only [sum_add,sum_singleton] at this;omega
       rcases hsk_ev with ⟨r,hr⟩;omega)
 · set a:=p - _a Bs k / 2
   have ha_pos:1≤ a:=by rcases hsk_ev with ⟨r,hr⟩;omega
   have ha_lt:a < m - k:=by rcases hsk_ev with ⟨r,hr⟩;omega
   set Bb:Multiset ℕ := ((Bs.take k:List ℕ):Multiset ℕ);set BR:Multiset ℕ := (((Bs.drop k).take a:List ℕ):Multiset ℕ);set BL:Multiset ℕ := (((Bs.drop k).drop a:List ℕ):Multiset ℕ)
   have hB_sp3:Bno1=Bb+BR+BL:=by
     rw [← hcoe,add_assoc,coe_add,take_append_drop,coe_add,take_append_drop]
   have hBb_c:Bb.card=k:=by simp [Bb,hlen];omega
   have hBb_s:Bb.sum=_a Bs k:=by simp [Bb,_a]
   have hBR_c:BR.card=a:=by simp [BR,length_drop,hlen];omega
   have hBL_c:BL.card=m - k - a:=by simp [BL,length_drop,hlen];omega
   have hBL_ge_w:w≤ BL.sum:=by
     have hw_in:w ∈ (Bs.drop k).drop a:=by
       rw [List.drop_drop,← hw_last]
       have:Bs[m - 1]'(by omega)=(Bs.drop (k+a))[m - 1 - (k+a)]'(by simp [length_drop,hlen];omega):=by
         simp [getElem_drop];congr 1;omega
       rw [this];exact getElem_mem _
     exact List.le_sum_of_mem hw_in
   have hBR_sum_le:BR.sum≤ u - 3:=by
     have h1:=congrArg Multiset.sum hB_sp3;simp only [sum_add] at h1;rcases hsk_ev with ⟨r,hr⟩;omega
   have hBR_2:2≤ BR.sum:=by
     have:=_b (s:=BR) (m:=2)
       (fun x hx => (hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hx))))).2)
     omega
   have hTR:_i BR.sum BR (BR.sum::ₘMultiset.replicate 0 2):=by
     simpa using _a9 (L:=BR) (card_pos.mp (by omega))
       (fun x hx => by have:=(hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hx))))).2;omega)
   rw [hB_sp3]
   exact _aE (vR:=BR.sum) (rR:=0) hp3 (by omega) hd_eq hu_odd hu5
     (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hx)))))
     (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hx)))))
     (fun x hx => hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx)))
     (by omega) (card_pos.mp (by omega)) (by omega)
     (by have:=congrArg Multiset.sum hB_sp3;simp only [sum_add] at this;omega)
     hC_sum (by have:=congrArg Multiset.card hB_sp3;simp only [card_add] at this;omega)
     hBR_2 hBR_sum_le (Nat.zero_le _) (by omega) hTR
     (by rcases hsk_ev with ⟨r,hr⟩;omega) (by rcases hsk_ev with ⟨r,hr⟩;omega)
     (by
       have hBL_2:BL.card * 2≤ BL.sum :=
         _b (s:=BL) (m:=2) (fun x hx => (hB_ev x (hB_sp3 ▸ mem_add.mpr (Or.inr hx))).2)
       rcases hsk_ev with ⟨r,hr⟩;omega)

private lemma _bA {d p q s u c w : ℕ} {Bno1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hu_odd:Odd u) (hu3:3≤ u) (hc2:2≤ c)
   (hB_ev : ∀ x ∈ Bno1,Even x∧2≤ x) (hw_mem:w ∈ Bno1) (hw4:4≤ w) (hw_max : ∀ x ∈ Bno1,x≤ w)
   (hB3:3≤ Bno1.card)
   (hB_sum:1+Bno1.sum=d) (hC_sum:u+2 * c=d) (hBC:Bno1.card+1+(c+1)=p+q)
   (hno_star_wp:p≤ c+1→ w≤ 2 * p - 1∨d < 2 * (p - 1)+q+1)
   (hno_star_vp:p≤ Bno1.card→ u≤ _a (Bno1.sort (· ≤ ·)) (p - 1)+1 ∨
     d < _a (Bno1.sort (· ≤ ·)) (p - 1)+q+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=u::ₘMultiset.replicate c 2 ∧
     x * y * z=1∧Transitive x y z:=by
 set Bs:=Bno1.sort (· ≤ ·)
 set m:=Bno1.card
 have hlen:Bs.length=m:=length_sort (· ≤ ·)
 have hcoe:(Bs:Multiset ℕ)=Bno1:=sort_eq Bno1 (· ≤ ·)
 have hBs_sum:1+Bs.sum=d:=by rw [← sum_coe,hcoe];exact hB_sum
 have hBs_ev : ∀ x ∈ Bs,Even x∧2≤ x:=fun x hx => hB_ev x ((mem_sort (· ≤ ·)).mp hx)
 have hBs_2 : ∀ x ∈ Bs,2≤ x:=fun x hx => (hBs_ev x hx).2
 have htry_suf : ∀ j,2≤ j→ j≤ p→ j≤ m→ 2 * p≤ _d Bs j→ _d Bs j≤ 2 * c+2 →
     ∃ x y z:Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘBno1∧fullCycleType z=u::ₘMultiset.replicate c 2 ∧
       x * y * z=1∧Transitive x y z:=fun j hj2 hjp hjm hlo hhi => by
   rcases _L Bno1 j (by omega) with ⟨Bb,Br,hBsp,hBbc,hBbs,_,_⟩
   change Bb.sum=_d Bs j at hBbs;rw [hBsp]
   exact _bp hp3 hpq hd_eq hu_odd hu3
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inl hx)))
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inr hx)))
     (by omega) (by omega) (by omega) (by omega)
     (by have:=congrArg Multiset.sum hBsp;rw [sum_add] at this;omega)
     hC_sum (by have:=congrArg Multiset.card hBsp;rw [card_add] at this;omega)
 have htry_pre : ∀ j,2≤ j→ j≤ p→ j≤ m→ 2 * p≤ _a Bs j→ _a Bs j≤ 2 * c+2 →
     ∃ x y z:Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘBno1∧fullCycleType z=u::ₘMultiset.replicate c 2 ∧
       x * y * z=1∧Transitive x y z:=fun j hj2 hjp hjm hlo hhi => by
   rcases _W Bno1 j (by omega) with ⟨Bb,Br,hBsp,hBbc,hBbs,_,_⟩
   change Bb.sum=_a Bs j at hBbs;rw [hBsp]
   exact _bp hp3 hpq hd_eq hu_odd hu3
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inl hx)))
     (fun x hx => hB_ev x (hBsp ▸ mem_add.mpr (Or.inr hx)))
     (by omega) (by omega) (by omega) (by omega)
     (by have:=congrArg Multiset.sum hBsp;rw [sum_add] at this;omega)
     hC_sum (by have:=congrArg Multiset.card hBsp;rw [card_add] at this;omega)
 by_cases hu_eq3:u=3
 · have hm_le_c:m≤ c:=by
     have h1:(Bno1.erase w).card * 2≤ (Bno1.erase w).sum :=
       _b (s:=Bno1.erase w) (m:=2) (fun x hx => (hB_ev x (mem_of_mem_erase hx)).2)
     have h2:=card_erase_add_one hw_mem;have h3:=sum_erase hw_mem;omega
   by_cases hmp:m≤ p
   · have hmax_all:_d Bs m=2 * c+2:=by simp [_d,hlen];omega
     exact htry_suf m (by omega) hmp le_rfl (by omega) (by omega)
   · have h2p:2 * p≤ _d Bs p:=_o hBs_2 (k:=p) (by omega)
     have hhi:_d Bs p≤ 2 * c+2:=by
       have h1:=_ar Bs (show p≤ m by omega)
       have h2:_d Bs m=2 * c+2:=by simp [_d,hlen];omega
       omega
     exact htry_suf p (by omega) le_rfl (by omega) h2p hhi
 have hu5:5≤ u:=by rcases hu_odd with ⟨ru,hru⟩;omega
 by_cases hk_lt2:2 * c+4≤ _a Bs 2
 · exact _bS hp3 hpq hs2 hd_eq hu5 hc2 hB_ev hw_mem hw4 hw_max hB3 hB_sum hC_sum hBC hno_star_vp hk_lt2
 have hex_k : ∃ k,2≤ k∧k≤ p∧k≤ m∧_a Bs k≤ 2 * c+2 ∧
     (k=p∨k=m∨(k < m∧2 * c+4≤ _a Bs (k+1))):=by
   have hP : ∃ k,2≤ k∧k≤ min p m∧_a Bs k≤ 2 * c+2 :=
     ⟨2,le_rfl,by omega,by
       have h2ev:Even (_a Bs 2):=by
         have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
           induction L with
           | nil => intro _;exact ⟨0,rfl⟩
           | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
         exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
       rcases h2ev with ⟨r,hr⟩;omega⟩
   let S:=(Finset.range (min p m+1)).filter (fun k => 2≤ k∧_a Bs k≤ 2 * c+2)
   have hSne:S.Nonempty:=by
     rcases hP with ⟨k,hk2,hkm,hks⟩
     exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hk2,hks⟩⟩
   set k:=S.max' hSne;have hk_mem:=mem_filter.mp (Finset.max'_mem S hSne)
   have hk_le:k≤ min p m:=by have:=mem_range.mp hk_mem.1;omega
   refine ⟨k,hk_mem.2.1,by omega,by omega,hk_mem.2.2,?_⟩
   by_cases hkp:k=p
   · exact Or.inl hkp
   by_cases hkm:k=m
   · exact Or.inr (Or.inl hkm)
   · right;right;refine ⟨by omega,?_⟩
     have hnot:k+1 ∉ S:=fun h => by have:=Finset.le_max' S (k+1) h;omega
     have hgt : ¬ (_a Bs (k+1)≤ 2 * c+2):=fun hle =>
       hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hle⟩)
     have hev:Even (_a Bs (k+1)):=by
       have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
         induction L with
         | nil => intro _;exact ⟨0,rfl⟩
         | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
       exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
     rcases hev with ⟨r,hr⟩;omega
 rcases hex_k with ⟨k,hk2,hkp,hkm,hsk_hi,hk_case⟩
 by_cases hsk_ge:2 * p≤ _a Bs k
 · exact htry_pre k hk2 hkp hkm hsk_ge hsk_hi
 have hsk_lt:_a Bs k≤ 2 * p - 2:=by
   have hev:Even (_a Bs k):=by
     have : ∀ L:List ℕ,(∀ x ∈ L,Even x)→ Even L.sum:=fun L => by
       induction L with
       | nil => intro _;exact ⟨0,rfl⟩
       | cons a t ih => intro h;rw [List.sum_cons];exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
     exact this _ (fun x hx => (hBs_ev x (mem_of_mem_take hx)).1)
   rcases hev with ⟨r,hr⟩;omega
 have hsk_2k:2 * k≤ _a Bs k:=_A hBs_2 (k:=k) (by omega)
 have hk_lt_p:k < p:=by omega
 rcases hk_case with rfl | hkm_eq | ⟨hk_lt_m,hk_next⟩
 · omega
 · subst hkm_eq
   have:_a Bs m=Bs.sum:=by rw [_a,← hlen,List.take_length]
   omega
 · by_cases hkm1:k=m - 1
   · subst hkm1
     exact _bQ hp3 hpq hs2 hd_eq hu_odd hu5 hc2 hB_ev hw_mem hw4 hw_max hB3 hB_sum hC_sum hBC
       hno_star_wp hno_star_vp hk_lt_p hsk_hi hsk_lt
   · exact _bR hp3 hpq hs2 hd_eq hu_odd hu5 hc2 hB_ev hw_mem hw4 hw_max hB3 hB_sum hC_sum hBC
       hk2 hk_lt_p (by omega) hsk_hi hsk_lt hk_next

private lemma _bg {d : ℕ} {a b c A B C:Multiset ℕ}
   (heq:({A,B,C}:Multiset (Multiset ℕ))={a,b,c})
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=A∧fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hswap_ab : ∀ {u v w:Multiset ℕ},
     (∃ x y z:Perm (Fin d),fullCycleType x=u∧fullCycleType y=v∧fullCycleType z=w ∧
       x * y * z=1∧Transitive x y z) →
     ∃ x y z:Perm (Fin d),fullCycleType x=v∧fullCycleType y=u∧fullCycleType z=w ∧
       x * y * z=1∧Transitive x y z:=fun h =>
   _a2 (_at (_a2 (_a2 h)))
 have hpair : ∀ {u v u' v':Multiset ℕ},({u,v}:Multiset (Multiset ℕ))={u',v'} →
     (u=u'∧v=v')∨(u=v'∧v=u'):=by
   intro u v u' v' hp
   have hu:u ∈ ({u',v'}:Multiset (Multiset ℕ)):=hp ▸ by simp
   simp only [insert_eq_cons,mem_cons,mem_singleton] at hu;rcases hu with rfl | rfl
   · left;refine ⟨rfl,?_⟩
     have h2:({v}:Multiset (Multiset ℕ))={v'}:=by
       have:=congrArg (fun M:Multiset (Multiset ℕ) => M.erase u) hp;simpa [insert_eq_cons] using this
     exact Multiset.singleton_inj.mp h2
   · right;refine ⟨rfl,?_⟩
     have h2:({v}:Multiset (Multiset ℕ))={u'}:=by
       have:=congrArg (fun M:Multiset (Multiset ℕ) => M.erase u) hp
       have hcomm:({u',u}:Multiset (Multiset ℕ))={u,u'}:=by
         simp only [insert_eq_cons,← singleton_add];abel
       rw [hcomm] at this;simpa [insert_eq_cons] using this
     exact Multiset.singleton_inj.mp h2
 have hA_mem:A ∈ ({a,b,c}:Multiset (Multiset ℕ)):=heq ▸ by simp
 simp only [insert_eq_cons,mem_cons,mem_singleton] at hA_mem;rcases hA_mem with rfl | rfl | rfl
 · have hBC:({B,C}:Multiset (Multiset ℕ))={b,c}:=by
     have:=congrArg (fun M:Multiset (Multiset ℕ) => M.erase A) heq;simpa [insert_eq_cons] using this
   rcases hpair hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact hr
   · exact _at hr
 · have hBC:({B,C}:Multiset (Multiset ℕ))={a,c}:=by
     have hcomm:({a,A,c}:Multiset (Multiset ℕ))={A,a,c}:=by
       simp only [insert_eq_cons,← singleton_add];abel
     rw [hcomm] at heq;have:=congrArg (fun M:Multiset (Multiset ℕ) => M.erase A) heq;simpa [insert_eq_cons] using this
   rcases hpair hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact hswap_ab hr
   · exact _a2 (_a2 hr)
 · have hBC:({B,C}:Multiset (Multiset ℕ))={a,b}:=by
     have hrot:({a,b,A}:Multiset (Multiset ℕ))={A,a,b}:=by
       simp only [insert_eq_cons,← singleton_add];abel
     rw [hrot] at heq;have:=congrArg (fun M:Multiset (Multiset ℕ) => M.erase A) heq;simpa [insert_eq_cons] using this
   rcases hpair hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact _a2 hr
   · exact _a2 (_at hr)

private lemma _aD (M:Multiset ℕ) :
   Odd M.sum↔Odd (M.filter Odd).card:=by
 induction M using induction_on with
 | empty => simp
 | cons a t ih =>
   rw [sum_cons];rcases Nat.even_or_odd a with ⟨ka,hka⟩ | ⟨ka,hka⟩
   · have ha : ¬ Odd a:=fun ⟨m,hm⟩ => by omega
     rw [Multiset.filter_cons_of_neg _ ha,← ih];constructor
     · rintro ⟨k,hk⟩;exact ⟨k - ka,by omega⟩
     · rintro ⟨k,hk⟩;exact ⟨k+ka,by omega⟩
   · have ha:Odd a:=⟨ka,hka⟩;rw [Multiset.filter_cons_of_pos _ ha,card_cons];rcases Nat.even_or_odd t.sum with ⟨kt,hkt⟩ | ⟨kt,hkt⟩
     · have hnt : ¬ Odd t.sum:=fun ⟨m,hm⟩ => by omega
       have hnc : ¬ Odd (t.filter Odd).card:=mt ih.mpr hnt;rcases Nat.even_or_odd (t.filter Odd).card with ⟨kc,hkc⟩ | ho
       · exact iff_of_true ⟨ka+kt,by omega⟩ ⟨kc,by omega⟩
       · exact (hnc ho).elim
     · have hoc:Odd (t.filter Odd).card:=ih.mp ⟨kt,hkt⟩;rcases hoc with ⟨kc,hkc⟩
       exact iff_of_false (fun ⟨m,hm⟩ => by omega) (fun ⟨m,hm⟩ => by omega)

private lemma _aa {M:Multiset ℕ} {k m_max : ℕ}
   (hk:k < M.card) (hm_mem:m_max ∈ M) (hm_max : ∀ x ∈ M,x≤ m_max) :
   ∃ M_leaves M_rem:Multiset ℕ,
     M_leaves+M_rem=M∧M_leaves.card=k ∧
     M_leaves.sum=_a (M.sort (· ≤ ·)) k∧m_max ∈ M_rem:=by
 set L:=M.sort (· ≤ ·)
 have hsort:L.Pairwise (· ≤ ·):=pairwise_sort M (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨(L.take k:List ℕ),(L.drop k:List ℕ),?_,?_,?_,?_⟩
 · rw [coe_add,take_append_drop,hcoe]
 · simp only [coe_card,length_take,hlen];omega
 · simp only [sum_coe,_a]
 · have hlast_eq:L[L.length - 1]'(by omega)=m_max:=by
     have hle:L[L.length - 1]'(by omega)≤ m_max :=
       hm_max _ ((mem_sort (· ≤ ·)).mp (getElem_mem _))
     rcases getElem_of_mem ((mem_sort (· ≤ ·)).mpr hm_mem) with ⟨i,hi,hi_eq⟩
     have hi':i < L.length:=hi
     have hge:m_max≤ L[L.length - 1]'(by omega):=by
       by_cases heq:i=L.length - 1
       · subst heq;exact le_of_eq hi_eq.symm
       · rw [← hi_eq];exact pairwise_iff_getElem.mp hsort i (L.length - 1) hi' (by omega) (by omega)
     omega
   have hget:(L.drop k)[L.length - 1 - k]'(by simp only [length_drop];omega)=m_max:=by
     rw [getElem_drop];refine Eq.trans ?_ hlast_eq
     congr 1;omega
   exact mem_coe.mpr (hget ▸ getElem_mem _)

private lemma _c0 {d p q s : ℕ} {Bno1 C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hB4:4≤ Bno1.card+1) (hC4:4≤ C.card) (hC_ge3 : ∃ y ∈ C,3≤ y)
   (hBC_pq:(Bno1.card+1)+C.card=p+q)
   (hBno1_ge2 : ∀ x ∈ Bno1,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBno1_sum:1+Bno1.sum=d) (hC_sum:C.sum=d)
   (hBno1_odd1:(Bno1.filter Odd).card=1) (hC_odd0:(C.filter Odd).card=0)
   (hH1 : ∀ (d p q s u w v : ℕ) (Beven Cp0:Multiset ℕ),
     3≤ p→ p≤ q→ 2≤ s→ p+q+s=d →
     Odd u→ Even w→ 4≤ w→ w < u→ Even v→ 4≤ v →
     (∀ x ∈ Beven,Even x∧2≤ x∧x≤ w) →
     (∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v) →
     w ∈ Beven→ 2≤ Beven.card→ 4≤ Cp0.card+1 →
     1+u+Beven.sum=d→ v+Cp0.sum=d →
     Beven.card+2+(Cp0.card+1)=p+q →
     (p - 1≤ Beven.card→ ∀ L:Multiset ℕ,L≤ Beven→ L.card=p - 1 →
       v≤ L.sum+1∨d < L.sum+q+1) →
     (p - 1≤ Cp0.card→ ∀ L:Multiset ℕ,L≤ v::ₘCp0→ L.card=p - 1 →
       u≤ L.sum+1∨d < L.sum+q+1) →
     ∃ x y z:Equiv.Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘu::ₘBeven∧fullCycleType z=v::ₘCp0 ∧
       x * y * z=1∧Transitive x y z) :
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hms_ev_sum : ∀ M:Multiset ℕ,(∀ x ∈ M,Even x)→ Even M.sum:=fun M => by
   induction M using induction_on with
   | empty => intro _;exact Even.zero
   | cons x t ih => intro h;rw [sum_cons];exact (h x (mem_cons_self _ _)).add (ih (fun z hz => h z (mem_cons_of_mem hz)))
 have hC_ev : ∀ y ∈ C,Even y∧2≤ y:=fun y hy => by
   have hne_odd : ¬ Odd y:=fun ho => by
     have hmem:y ∈ C.filter Odd:=Multiset.mem_filter.mpr ⟨hy,ho⟩;have:=card_pos.mpr (_u hmem);omega
   exact ⟨Nat.not_odd_iff_even.mp hne_odd,hC_ge2 y hy⟩
 rcases card_eq_one.mp hBno1_odd1 with ⟨u,hu_filt⟩;have hu_mem_f:u ∈ Bno1.filter Odd:=hu_filt ▸ Multiset.mem_singleton_self u;have hu_mem:u ∈ Bno1:=(Multiset.mem_filter.mp hu_mem_f).1;have hu_odd:Odd u:=(Multiset.mem_filter.mp hu_mem_f).2
 have hu3:3≤ u:=by have:=hBno1_ge2 u hu_mem;rcases hu_odd with ⟨k,hk⟩;omega
 set Beven:=Bno1.erase u;have hBno1_eq:Bno1=u::ₘBeven:=(cons_erase hu_mem).symm
 have hBe_ev : ∀ x ∈ Beven,Even x∧2≤ x:=fun x hx => by
   have hx_in:x ∈ Bno1:=hBno1_eq ▸ mem_cons_of_mem hx
   have hne_odd : ¬ Odd x:=fun ho => by
     have h1:Bno1.filter Odd=u::ₘBeven.filter Odd:=by rw [hBno1_eq,Multiset.filter_cons_of_pos _ hu_odd]
     have h2:(Beven.filter Odd).card=0:=by have:=congrArg Multiset.card h1;simp only [card_cons] at this;omega
     have h3:x ∈ Beven.filter Odd:=Multiset.mem_filter.mpr ⟨hx,ho⟩;have:=card_pos.mpr (_u h3);omega
   exact ⟨Nat.not_odd_iff_even.mp hne_odd,hBno1_ge2 x hx_in⟩
 have hBe_card:Beven.card+1=Bno1.card:=card_erase_add_one hu_mem
 have hBe_sum:1+u+Beven.sum=d:=by
   have:=congrArg Multiset.sum hBno1_eq;rw [sum_cons] at this;omega
 rcases _Y (card_pos.mp (by omega:0 < C.card)) with ⟨v,hv_mem,hv_max⟩
 have hv_ev:Even v:=(hC_ev v hv_mem).1
 have hv4:4≤ v:=by
   rcases hC_ge3 with ⟨y,hy,hy3⟩;have:=hv_max y hy;rcases hv_ev with ⟨rv,hrv⟩;omega
 rw [hBno1_eq]
 by_cases hBe_all2 : ∀ x ∈ Beven,x=2
 · set b2:=Beven.card;have hBe_rep:Beven=Multiset.replicate b2 2:=eq_replicate.mpr ⟨rfl,hBe_all2⟩
   have hB_s2:1+u+2 * b2=d:=by rw [hBe_rep,sum_replicate,smul_eq_mul] at hBe_sum;omega
   rw [hBe_rep]
   by_cases hsp_v:p≤ b2+1∧2 * (p - 1)+2≤ v∧2 * (p - 1)+q+1≤ d
   · set Cp0:=C.erase v;have hC_eq:C=v::ₘCp0:=(cons_erase hv_mem).symm;have hCp0_c:Cp0.card+1=C.card:=card_erase_add_one hv_mem
     have hCp0_s:v+Cp0.sum=d:=by have:=congrArg Multiset.sum hC_eq;rw [sum_cons,hC_sum] at this;omega
     have hBsp:Multiset.replicate (p - 1) 2+(u::ₘMultiset.replicate (b2 - (p - 1)) 2)=u::ₘMultiset.replicate b2 2:=by
       rw [add_cons,← replicate_add,show p - 1+(b2 - (p - 1))=b2 by omega]
     rw [hC_eq]
     exact _au hp3 (by omega) hd_eq hBsp (by simp only [card_replicate]) cons_ne_zero
       (by simp only [card_cons,card_replicate];omega)
       (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;rw [(mem_replicate.mp hx').2])
       (fun y hy => hC_ge2 y (mem_of_mem_erase hy))
       (by simp only [sum_cons,sum_replicate,smul_eq_mul];omega) hCp0_s
       (by simp only [sum_replicate,smul_eq_mul];omega)
       (by simp only [sum_replicate,smul_eq_mul];omega) ⟨u,mem_cons_self _ _,Or.inl hu3⟩
   · by_cases hsp_w:p≤ C.card∧_a (C.sort (· ≤ ·)) (p - 1)+2≤ u∧_a (C.sort (· ≤ ·)) (p - 1)+q+1≤ d
     · rcases _aa (k:=p - 1) (by omega) hv_mem hv_max with
         ⟨C_leaves,C_rem,hCsp,hCl_c,hCl_s,hv_rem⟩
       exact _av hp3 (by omega) hd_eq hCsp hCl_c (_u hv_rem)
         (by simp only [card_replicate];omega)
         (fun x hx => by rw [(mem_replicate.mp hx).2]) hC_ge2
         (by simp only [sum_replicate,smul_eq_mul];omega) hC_sum (by omega) (by omega) ⟨v,hv_rem,Or.inl (by omega)⟩
     · exact _bz hp3 hpq hs2 hd_eq hu_odd hu3 (by omega) hC_ev hv_mem hv4 hv_max hC4
         hB_s2 hC_sum (by omega)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_v ⟨hle,by omega,by omega⟩)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_w ⟨hle,by omega,by omega⟩)
 · rcases _Y (card_pos.mp (by omega:0 < Beven.card)) with ⟨w,hw_mem,hw_max⟩
   have hw_ev:Even w:=(hBe_ev w hw_mem).1
   have hw4:4≤ w:=by
     push Not at hBe_all2;rcases hBe_all2 with ⟨x,hx,hxne2⟩;have hxe:=hBe_ev x hx;have:=hw_max x hx;rcases hxe.1 with ⟨rx,hrx⟩;rcases hw_ev with ⟨rw_,hrw⟩;omega
   set Cp0:=C.erase v;have hC_eq:C=v::ₘCp0:=(cons_erase hv_mem).symm;have hCp0_c:Cp0.card+1=C.card:=card_erase_add_one hv_mem
   have hCp0_s:v+Cp0.sum=d:=by have:=congrArg Multiset.sum hC_eq;rw [sum_cons,hC_sum] at this;omega
   have hCp0_ev : ∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v:=fun y hy =>
     ⟨(hC_ev y (mem_of_mem_erase hy)).1,(hC_ev y (mem_of_mem_erase hy)).2,hv_max y (mem_of_mem_erase hy)⟩
   have hBe_ev' : ∀ x ∈ Beven,Even x∧2≤ x∧x≤ w:=fun x hx => ⟨(hBe_ev x hx).1,(hBe_ev x hx).2,hw_max x hx⟩;rw [hC_eq]
   by_cases hu_lt_w:u < w
   · set Bp1:=Beven.erase w;have hBe_eq:Beven=w::ₘBp1:=(cons_erase hw_mem).symm;have hBp1_c:Bp1.card+1=Beven.card:=card_erase_add_one hw_mem
     have hBp1_s:1+w+u+Bp1.sum=d:=by have:=congrArg Multiset.sum hBe_eq;rw [sum_cons] at this;omega
     rw [hBe_eq,cons_swap u w Bp1]
     by_cases hsp_wq:q≤ Cp0.card+1∧_a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+2≤ w ∧
         _a ((v::ₘCp0).sort (· ≤ ·)) (q - 1)+p+1≤ d
     · rcases _aa (M:=v::ₘCp0) (k:=q - 1) (by simp only [card_cons];omega)
         (mem_cons_self _ _) (fun y hy => hv_max y (hC_eq ▸ hy)) with
         ⟨C_leaves,C_rem,hCsp,hCl_c,hCl_s,hv_rem⟩
       rcases _av (d:=d) (f1:=q) (f2:=p) (s:=s) (w:=w) (Bp0:=u::ₘBp1) (by omega) hp3
         (by omega) hCsp hCl_c (_u hv_rem) (by simp only [card_cons];omega)
         (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;exact (hBe_ev x (mem_of_mem_erase hx')).2)
         (fun y hy => hC_ge2 y (hC_eq ▸ hy)) (by simp only [sum_cons];omega) (by simp only [sum_cons];omega)
         (by omega) (by omega) ⟨v,hv_rem,Or.inl (by omega)⟩ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
       exact ⟨x,y,z,by rwa [cons_swap] at hfx,hfy,hfz,hxyz,htr⟩
     · exact _bI hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hu3 hu_lt_w
         (fun x hx => hBe_ev' x (mem_of_mem_erase hx)) hCp0_ev hBp1_s hCp0_s
         (by omega) (by omega)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_wq ⟨hle,by omega,by omega⟩)
   · have hwu:w < u:=by rcases hw_ev with ⟨rw_,hrw⟩;rcases hu_odd with ⟨ru,hru⟩;omega
     by_cases hsp_v:p - 1≤ Beven.card ∧ ∃ L:Multiset ℕ,L≤ Beven∧L.card=p - 1∧L.sum+2≤ v∧L.sum+q+1≤ d
     · rcases hsp_v with ⟨_,L,hL_le,hL_c,hLv,hLd⟩
       have hBsp:L+(u::ₘ(Beven - L))=u::ₘBeven:=by
         rw [add_cons,add_comm L,Multiset.sub_add_cancel hL_le]
       exact _au hp3 (by omega) hd_eq hBsp hL_c cons_ne_zero (by simp only [card_cons];omega)
         (fun x hx => hBno1_ge2 x (hBno1_eq ▸ hx)) (fun y hy => hC_ge2 y (mem_of_mem_erase hy))
         (by simp only [sum_cons];omega) hCp0_s hLv hLd ⟨u,mem_cons_self _ _,Or.inl hu3⟩
     · by_cases hsp_w:p - 1≤ Cp0.card ∧ ∃ L:Multiset ℕ,L≤ v::ₘCp0∧L.card=p - 1∧L.sum+2≤ u∧L.sum+q+1≤ d
       · rcases hsp_w with ⟨hp_le,L,hL_le,hL_c,hLu,hLd⟩;set C_rem:=(v::ₘCp0) - L
         have hCsp:L+C_rem=v::ₘCp0:=by rw [add_comm];exact Multiset.sub_add_cancel hL_le
         have hCrem_c:C_rem.card=Cp0.card+1 - (p - 1):=by
           have:=congrArg Multiset.card hCsp;simp only [card_add,card_cons] at this;omega
         have hCrem_ne:C_rem≠ 0:=card_pos.mp (by omega)
         rcases exists_mem_of_ne_zero hCrem_ne with ⟨cx,hcx⟩;have hL_ev:Even L.sum:=hms_ev_sum L (fun y hy => (hC_ev y (hC_eq ▸ mem_of_le hL_le hy)).1)
         have hu_sub3:3≤ u - L.sum:=by rcases hu_odd with ⟨ru,hru⟩;rcases hL_ev with ⟨rl,hrl⟩;omega
         exact _av hp3 (by omega) hd_eq hCsp hL_c hCrem_ne (by simp only [card_cons];omega)
           (fun x hx => (hBe_ev x hx).2) (fun y hy => hC_ge2 y (hC_eq ▸ hy))
           hBe_sum (by simp only [sum_cons];omega) hLu hLd ⟨cx,hcx,Or.inr hu_sub3⟩
       · exact hH1 d p q s u w v Beven Cp0 hp3 hpq hs2 hd_eq hu_odd hw_ev hw4 hwu hv_ev hv4
           hBe_ev' hCp0_ev hw_mem (by omega) (by omega) hBe_sum hCp0_s (by omega)
           (fun hle L hL_le hL_c => by by_contra hnot;push Not at hnot;exact hsp_v ⟨hle,L,hL_le,hL_c,by omega,by omega⟩)
           (fun hle L hL_le hL_c => by by_contra hnot;push Not at hnot;exact hsp_w ⟨hle,L,hL_le,hL_c,by omega,by omega⟩)

private lemma _c1 {d p q s : ℕ} {Bno1 C:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hB4:4≤ Bno1.card+1) (hC4:4≤ C.card) (hBno1_ge3 : ∃ x ∈ Bno1,3≤ x)
   (hBC_pq:(Bno1.card+1)+C.card=p+q)
   (hBno1_ge2 : ∀ x ∈ Bno1,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBno1_sum:1+Bno1.sum=d) (hC_sum:C.sum=d)
   (hBno1_odd0:(Bno1.filter Odd).card=0) (hC_odd1:(C.filter Odd).card=1)
   (hH2_sub : ∀ (d p q s w v u : ℕ) (Bp0 Cp1:Multiset ℕ),
     3≤ p→ p≤ q→ 2≤ s→ p+q+s=d →
     Even w→ 4≤ w→ Even v→ 4≤ v→ Odd u→ v < u →
     (∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w) →
     (∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v) →
     3≤ Bp0.card+1→ 3≤ Cp1.card+1 →
     1+w+Bp0.sum=d→ u+v+Cp1.sum=d →
     (Bp0.card+2)+(Cp1.card+2)=p+q →
     ∃ x y z:Equiv.Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘw::ₘBp0∧fullCycleType z=u::ₘv::ₘCp1 ∧
       x * y * z=1∧Transitive x y z) :
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hBno1_ev : ∀ x ∈ Bno1,Even x∧2≤ x:=fun x hx => by
   have hne_odd : ¬ Odd x:=fun ho => by
     have hmem:x ∈ Bno1.filter Odd:=Multiset.mem_filter.mpr ⟨hx,ho⟩;have:=card_pos.mpr (_u hmem);omega
   exact ⟨Nat.not_odd_iff_even.mp hne_odd,hBno1_ge2 x hx⟩
 rcases card_eq_one.mp hC_odd1 with ⟨u,hu_filt⟩;have hu_mem_f:u ∈ C.filter Odd:=hu_filt ▸ Multiset.mem_singleton_self u;have hu_mem:u ∈ C:=(Multiset.mem_filter.mp hu_mem_f).1;have hu_odd:Odd u:=(Multiset.mem_filter.mp hu_mem_f).2
 have hu3:3≤ u:=by have:=hC_ge2 u hu_mem;rcases hu_odd with ⟨k,hk⟩;omega
 set Ceven:=C.erase u;have hC_eq:C=u::ₘCeven:=(cons_erase hu_mem).symm
 have hCe_ev : ∀ y ∈ Ceven,Even y∧2≤ y:=fun y hy => by
   have hy_in:y ∈ C:=hC_eq ▸ mem_cons_of_mem hy
   have hne_odd : ¬ Odd y:=fun ho => by
     have h1:C.filter Odd=u::ₘCeven.filter Odd:=by rw [hC_eq,Multiset.filter_cons_of_pos _ hu_odd]
     have h2:(Ceven.filter Odd).card=0:=by have:=congrArg Multiset.card h1;simp only [card_cons] at this;omega
     have h3:y ∈ Ceven.filter Odd:=Multiset.mem_filter.mpr ⟨hy,ho⟩;have:=card_pos.mpr (_u h3);omega
   exact ⟨Nat.not_odd_iff_even.mp hne_odd,hC_ge2 y hy_in⟩
 have hCe_card:Ceven.card+1=C.card:=card_erase_add_one hu_mem
 have hCe_sum:u+Ceven.sum=d:=by have:=congrArg Multiset.sum hC_eq;rw [sum_cons] at this;omega
 rcases _Y (card_pos.mp (by omega:0 < Bno1.card)) with ⟨w,hw_mem,hw_max⟩
 have hw_ev:Even w:=(hBno1_ev w hw_mem).1
 have hw4:4≤ w:=by
   rcases hBno1_ge3 with ⟨x,hx,hx3⟩;have:=hw_max x hx;rcases hw_ev with ⟨rw_,hrw⟩;omega
 rw [hC_eq]
 by_cases hCe_all2 : ∀ y ∈ Ceven,y=2
 · set c2:=Ceven.card;have hCe_rep:Ceven=Multiset.replicate c2 2:=eq_replicate.mpr ⟨rfl,hCe_all2⟩
   have hC_s2:u+2 * c2=d:=by rw [hCe_rep,sum_replicate,smul_eq_mul] at hCe_sum;omega
   rw [hCe_rep]
   by_cases hsp_w:p≤ c2+1∧2 * (p - 1)+2≤ w∧2 * (p - 1)+q+1≤ d
   · set Bp0:=Bno1.erase w;have hBno1_eq:Bno1=w::ₘBp0:=(cons_erase hw_mem).symm;have hBp0_c:Bp0.card+1=Bno1.card:=card_erase_add_one hw_mem
     have hBp0_s:1+w+Bp0.sum=d:=by have:=congrArg Multiset.sum hBno1_eq;rw [sum_cons] at this;omega
     have hCsp:Multiset.replicate (p - 1) 2+(u::ₘMultiset.replicate (c2 - (p - 1)) 2)=u::ₘMultiset.replicate c2 2:=by
       rw [add_cons,← replicate_add,show p - 1+(c2 - (p - 1))=c2 by omega]
     rw [hBno1_eq]
     exact _av hp3 (by omega) hd_eq hCsp (by simp only [card_replicate]) cons_ne_zero
       (by simp only [card_cons,card_replicate];omega)
       (fun x hx => hBno1_ge2 x (mem_of_mem_erase hx))
       (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;rw [(mem_replicate.mp hy').2])
       hBp0_s (by simp only [sum_cons,sum_replicate,smul_eq_mul];omega)
       (by simp only [sum_replicate,smul_eq_mul];omega)
       (by simp only [sum_replicate,smul_eq_mul];omega) ⟨u,mem_cons_self _ _,Or.inl hu3⟩
   · by_cases hsp_v:p≤ Bno1.card∧_a (Bno1.sort (· ≤ ·)) (p - 1)+2≤ u∧_a (Bno1.sort (· ≤ ·)) (p - 1)+q+1≤ d
     · rcases _aa (k:=p - 1) (by omega) hw_mem hw_max with
         ⟨B_leaves,B_rem,hBsp,hBl_c,hBl_s,hw_rem⟩
       exact _au hp3 (by omega) hd_eq hBsp hBl_c (_u hw_rem)
         (by simp only [card_replicate];omega) hBno1_ge2 (fun y hy => by rw [(mem_replicate.mp hy).2])
         hBno1_sum (by simp only [sum_replicate,smul_eq_mul];omega) (by omega) (by omega) ⟨w,hw_rem,Or.inl (by omega)⟩
     · exact _bA hp3 hpq hs2 hd_eq hu_odd hu3 (by omega) hBno1_ev hw_mem hw4 hw_max (by omega)
         hBno1_sum hC_s2 (by omega)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_w ⟨hle,by omega,by omega⟩)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_v ⟨hle,by omega,by omega⟩)
 · rcases _Y (card_pos.mp (by omega:0 < Ceven.card)) with ⟨v,hv_mem,hv_max⟩
   have hv_ev:Even v:=(hCe_ev v hv_mem).1
   have hv4:4≤ v:=by
     push Not at hCe_all2;rcases hCe_all2 with ⟨y,hy,hyne2⟩;have hye:=hCe_ev y hy;have:=hv_max y hy;rcases hye.1 with ⟨ry,hry⟩;rcases hv_ev with ⟨rv,hrv⟩;omega
   set Bp0:=Bno1.erase w;have hBno1_eq:Bno1=w::ₘBp0:=(cons_erase hw_mem).symm;have hBp0_c:Bp0.card+1=Bno1.card:=card_erase_add_one hw_mem
   have hBp0_s:1+w+Bp0.sum=d:=by have:=congrArg Multiset.sum hBno1_eq;rw [sum_cons] at this;omega
   have hBp0_ev : ∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w:=fun x hx =>
     ⟨(hBno1_ev x (mem_of_mem_erase hx)).1,(hBno1_ev x (mem_of_mem_erase hx)).2,hw_max x (mem_of_mem_erase hx)⟩
   set Cp1:=Ceven.erase v;have hCe_eq:Ceven=v::ₘCp1:=(cons_erase hv_mem).symm;have hCp1_c:Cp1.card+1=Ceven.card:=card_erase_add_one hv_mem
   have hCp1_s:u+v+Cp1.sum=d:=by have:=congrArg Multiset.sum hCe_eq;rw [sum_cons] at this;omega
   have hCp1_ev : ∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v:=fun y hy =>
     ⟨(hCe_ev y (mem_of_mem_erase hy)).1,(hCe_ev y (mem_of_mem_erase hy)).2,hv_max y (mem_of_mem_erase hy)⟩
   rw [hBno1_eq,hCe_eq]
   by_cases hu_lt_v:u < v
   · rw [cons_swap u v Cp1]
     by_cases hsp_vq:q≤ Bp0.card+1∧_a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+2≤ v ∧
         _a ((w::ₘBp0).sort (· ≤ ·)) (q - 1)+p+1≤ d
     · rcases _aa (M:=w::ₘBp0) (k:=q - 1) (by simp only [card_cons];omega)
         (mem_cons_self _ _) (fun x hx => hw_max x (hBno1_eq ▸ hx)) with
         ⟨B_leaves,B_rem,hBsp,hBl_c,hBl_s,hw_rem⟩
       rcases _au (d:=d) (f1:=q) (f2:=p) (s:=s) (v:=v) (Cp0:=u::ₘCp1) (by omega) hp3
         (by omega) hBsp hBl_c (_u hw_rem) (by simp only [card_cons];omega)
         (fun x hx => hBno1_ge2 x (hBno1_eq ▸ hx))
         (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;exact (hCe_ev y (mem_of_mem_erase hy')).2)
         (by simp only [sum_cons];omega) (by simp only [sum_cons];omega) (by omega) (by omega) ⟨w,hw_rem,Or.inl (by omega)⟩ with
         ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
       exact ⟨x,y,z,by rwa [cons_swap] at hfx,hfy,hfz,hxyz,htr⟩
     · exact _bJ hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hu3 hu_lt_v
         hBp0_ev hCp1_ev hBp0_s (by omega) (by omega) (by omega)
         (fun hle => by by_contra hnot;push Not at hnot;exact hsp_vq ⟨hle,by omega,by omega⟩)
   · have hvu:v < u:=by rcases hv_ev with ⟨rv,hrv⟩;rcases hu_odd with ⟨ru,hru⟩;omega
     exact hH2_sub d p q s w v u Bp0 Cp1 hp3 hpq hs2 hd_eq hw_ev hw4 hv_ev hv4 hu_odd hvu
       hBp0_ev hCp1_ev (by omega) (by omega) hBp0_s hCp1_s (by omega)

def H1 : Prop :=
 ∀ (d p q s u w v : ℕ) (Beven Cp0:Multiset ℕ),
   3≤ p→ p≤ q→ 2≤ s→ p+q+s=d →
   Odd u→ Even w→ 4≤ w→ w < u→ Even v→ 4≤ v →
   (∀ x ∈ Beven,Even x∧2≤ x∧x≤ w) →
   (∀ y ∈ Cp0,Even y∧2≤ y∧y≤ v) →
   w ∈ Beven→ 2≤ Beven.card→ 4≤ Cp0.card+1 →
   1+u+Beven.sum=d→ v+Cp0.sum=d →
   Beven.card+2+(Cp0.card+1)=p+q →
   (p - 1≤ Beven.card→ ∀ L:Multiset ℕ,L≤ Beven→ L.card=p - 1 →
     v≤ L.sum+1∨d < L.sum+q+1) →
   (p - 1≤ Cp0.card→ ∀ L:Multiset ℕ,L≤ v::ₘCp0→ L.card=p - 1 →
     u≤ L.sum+1∨d < L.sum+q+1) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘu::ₘBeven∧fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z

def H2 : Prop :=
 ∀ (d p q s w v u : ℕ) (Bp0 Cp1:Multiset ℕ),
   3≤ p→ p≤ q→ 2≤ s→ p+q+s=d →
   Even w→ 4≤ w→ Even v→ 4≤ v→ Odd u→ v < u →
   (∀ x ∈ Bp0,Even x∧2≤ x∧x≤ w) →
   (∀ y ∈ Cp1,Even y∧2≤ y∧y≤ v) →
   3≤ Bp0.card+1→ 3≤ Cp1.card+1 →
   1+w+Bp0.sum=d→ u+v+Cp1.sum=d →
   (Bp0.card+2)+(Cp1.card+2)=p+q →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0∧fullCycleType z=u::ₘv::ₘCp1 ∧
     x * y * z=1∧Transitive x y z

theorem main :
   H1→ H2→ OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2:=by
 intro hH1 hH2_sub d hd10 a b c ha hb hc ha4 hab hbc hcard_sum _ _ _ _ _ _ _ _ ha3 hb3 hc3 hH2 _ _ _ _;rcases hH2 with ⟨A,B,C,hABC_eq,hAr2,h2nA,h1B,h1nC,hBc1,hodd_le2⟩;apply _bg hABC_eq
 have hmem_abc : ∀ X ∈ ({A,B,C}:Multiset (Multiset ℕ)),X=a∨X=b∨X=c:=fun X hX => by
   rw [hABC_eq] at hX;simpa using hX
 have hBr : ∀ X ∈ ({A,B,C}:Multiset (Multiset ℕ)),Branch d X∧4≤ X.card∧(∃ x ∈ X,3≤ x):=fun X hX => by
   rcases hmem_abc X hX with rfl | rfl | rfl
   · exact ⟨ha,ha4,ha3⟩
   · exact ⟨hb,by omega,hb3⟩
   · exact ⟨hc,by omega,hc3⟩
 rcases hBr A (by simp) with ⟨hBA,hA4,_⟩
 rcases hBr B (by simp) with ⟨hBB,hB4,hB_ge3⟩
 rcases hBr C (by simp) with ⟨hBC_br,hC4,hC_ge3⟩
 have hABC_card:A.card+B.card+C.card=d+2:=by
   have h1:=congrArg (fun M:Multiset (Multiset ℕ) => (M.map Multiset.card).sum) hABC_eq;simp only [insert_eq_cons,map_cons,Multiset.map_singleton,sum_cons,sum_singleton] at h1;omega
 rcases _c4 hBA hAr2 with ⟨p,q,hp2,hpq,hA_eq⟩;set s:=A.count 1
 have hp3:3≤ p:=by
   have hpm:p ∈ A:=by rw [hA_eq];exact mem_cons_self _ _
   have hne2:p≠ 2:=fun h => h2nA (h ▸ hpm);omega
 have hs2:2≤ s:=by have:=congrArg Multiset.card hA_eq;simp at this;omega
 have hd_eq:p+q+s=d:=by
   have:=congrArg Multiset.sum hA_eq;rw [hBA.2.1] at this;simp at this;omega
 have hBC_pq:B.card+C.card=p+q:=by
   have:=congrArg Multiset.card hA_eq;simp at this;omega
 set Bno1:=B.erase 1;have hB_eq:B=1::ₘBno1:=(cons_erase h1B).symm
 have h1nBno1:1 ∉ Bno1:=by
   intro hmem;have h1:1≤ Bno1.count 1:=count_pos.mpr hmem
   have h2:B.count 1=Bno1.count 1+1:=by rw [hB_eq,Multiset.count_cons_self]
   omega
 have hBno1_ge2 : ∀ x ∈ Bno1,2≤ x:=fun x hx => by
   have hxB:x ∈ B:=hB_eq ▸ mem_cons_of_mem hx;have hpos:=hBB.1 x hxB;have hne1:x≠ 1:=fun h => h1nBno1 (h ▸ hx);omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   have hpos:=hBC_br.1 y hy;have hne1:y≠ 1:=fun h => h1nC (h ▸ hy);omega
 have hBno1_card:Bno1.card+1=B.card:=card_erase_add_one h1B
 have hBno1_sum:1+Bno1.sum=d:=by have:=congrArg Multiset.sum hB_eq;rw [hBB.2.1,sum_cons] at this;omega
 have hC_sum:C.sum=d:=hBC_br.2.1
 have hB_odd_eq:(B.filter Odd).card=(Bno1.filter Odd).card+1:=by
   rw [hB_eq,Multiset.filter_cons_of_pos _ (by decide:Odd 1),card_cons]
 have hodd_sum_le1:(Bno1.filter Odd).card+(C.filter Odd).card≤ 1:=by omega
 have hparB:Odd d↔Odd (B.filter Odd).card:=hBB.2.1 ▸ _aD B;have hparC:Odd d↔Odd (C.filter Odd).card:=hBC_br.2.1 ▸ _aD C
 have hBno1_ge3 : ∃ x ∈ Bno1,3≤ x:=by
   rcases hB_ge3 with ⟨x,hx,hx3⟩;rcases mem_cons.mp (hB_eq ▸ hx) with rfl | hx1
   · omega
   · exact ⟨x,hx1,hx3⟩
 rw [hA_eq,hB_eq];rcases Nat.even_or_odd d with hd_ev | hd_odd
 · have hd_nodd : ¬ Odd d:=Nat.not_odd_iff_even.mpr hd_ev
   have hC_odd0:(C.filter Odd).card=0:=by
     have : ¬ Odd (C.filter Odd).card:=mt hparC.mpr hd_nodd;rcases Nat.even_or_odd (C.filter Odd).card with ⟨k,hk⟩ | ho;omega;exact (this ho).elim
   have hBno1_odd1:(Bno1.filter Odd).card=1:=by
     have : ¬ Odd (B.filter Odd).card:=mt hparB.mpr hd_nodd;rcases Nat.even_or_odd (B.filter Odd).card with ⟨k,hk⟩ | ho;omega;exact (this ho).elim
   exact _c0 hp3 hpq hs2 hd_eq (by omega) hC4 hC_ge3 (by omega)
     hBno1_ge2 hC_ge2 hBno1_sum hC_sum hBno1_odd1 hC_odd0 hH1
 · have hC_odd1:(C.filter Odd).card=1:=by
     have:Odd (C.filter Odd).card:=hparC.mp hd_odd;rcases this with ⟨k,hk⟩;omega
   have hBno1_odd0:(Bno1.filter Odd).card=0:=by omega
   exact _c1 hp3 hpq hs2 hd_eq (by omega) hC4 hBno1_ge3 (by omega)
     hBno1_ge2 hC_ge2 hBno1_sum hC_sum hBno1_odd0 hC_odd1 hH2_sub

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
