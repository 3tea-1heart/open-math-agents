import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Proof of H1.R1.H2 (m >= 2, p >= 4, 1 not in B0 + C0)
-- Credit: @pokemonlover1234
--
-- Closes all m >= 2, p >= 4 triples where every scaled element in B0 + C0 is >= 2.
-- Extracts a canonical no-divisor pair (r1, r2) of B0 + C0 and applies 1D Helly
-- (helly_1d_2x2 + discrete_ivt_subset_sum) on (w, m*c_gl) and (v, m*b_gl), closing
-- all constant/near-constant, qlo_fail, and flipped-C0 rigid corners via coprime
-- multi-tree gluing and c2k_const_bump_pairs.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_erase_of_mem card_map card_pair card_pos card_replicate card_singleton card_zero coe_replicate cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on insert_eq_cons le_sum_of_mem map_add map_coe map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_map_of_mem mem_of_mem_erase mem_replicate mem_singleton_self ofList pair_comm pairwise_sort replicate_add replicate_one singleton_add singleton_ne_zero sort_eq sum_add sum_coe sum_cons sum_pair sum_replicate sum_singleton sum_zero)
open List (ext_getElem getElem_mem getElem_of_mem length_drop length_take_of_le map_append mem_of_mem_drop mem_of_mem_take ofFn sum_append sum_nil sum_ofFn take_append_drop take_zero)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_singleton mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aM {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _br {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _a6 {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _A {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _a1 {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _at {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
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

private lemma _Q (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _aC (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_Q,_Q,cons_swap]

private lemma _bV {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _M {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _B {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _ag {L:List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _ah {L:List ℕ} {a : ℕ} (h : ∀ x ∈ L,x≤ a) :
   L.sum≤ L.length * a:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _al (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
   (hlo:lo≤ hi) (hhi:P hi) :
   ∃ k,lo≤ k∧k≤ hi∧P k∧(lo < k→ ¬ P (k - 1)):=by
 induction hi with
 | zero => exact ⟨0,by omega,le_rfl,hhi,by omega⟩
 | succ m ih =>
   by_cases hlt:lo≤ m
   · by_cases hm:P m
     · rcases ih hlt hm with ⟨k,h1,h2,h3,h4⟩
       exact ⟨k,h1,by omega,h3,h4⟩
     · exact ⟨m+1,by omega,le_rfl,hhi,fun _ => by simpa using hm⟩
   · exact ⟨m+1,by omega,le_rfl,hhi,by omega⟩

private lemma _d (n k x : ℕ) (hk:k≤ n) :
   Multiset.replicate n x=Multiset.replicate k x+Multiset.replicate (n - k) x:=by
 rw [← replicate_add,Nat.add_sub_of_le hk]

private def _bc (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _e (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _f (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _E {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _ax {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_e L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_e]
 | cons a t ih =>
   cases k with
   | zero => simp [_e]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_e] using ih hk'
     rw [_e,List.take_succ_cons,List.sum_cons,← hih]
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

private lemma _b6 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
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
   have h1:=_ax (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_e,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_ax (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (take_append_drop (L.length - k) L);rw [sum_append] at htd;rw [_e] at hsum;rw [_f];omega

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

private lemma _bv {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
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

private lemma _ar {L:List ℕ} (S:Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=S.card∧s₁.sum=S.sum (fun i => L[i.val]):=by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val]);let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val]);refine ⟨s₁,s₂,?_,?_,?_⟩
 · have hval:S.val+(Finset.univ \ S).val=(Finset.univ:Finset (Fin L.length)).val:=by
     have hu:S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff=Finset.univ:=by
       rw [Finset.disjUnion_eq_union,Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap:s₁ + s₂ = ((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val]):=by
     dsimp only [s₁,s₂];rw [← map_add,hval]
   rw [hmap]
   have hfl:((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val])=(L:Multiset ℕ):=by
     have h1:(Finset.univ:Finset (Fin L.length)).val=(List.finRange L.length:Multiset (Fin L.length)):=by
       simp [Fin.univ_def]
     have hmap_eq:(List.finRange L.length).map (fun i => L[i.val])=L:=by
       apply ext_getElem
       · simp
       · intro i h1 h2;simp
     rw [h1,map_coe,hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma _a5 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bc G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_e L k≤ B) (hmax_ge:A≤ _f L k)
   (hstep:A≤ _e L k∨_f L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _ar (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aW hk],by rw [hsum,_ax hk];exact hlo,
     by rw [hsum,_ax hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _ar (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aV hk],by rw [hsum,_b6 hk];exact hmax_ge,
     by rw [hsum,_b6 hk];exact hhi⟩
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
           intro heq;rw [heq,_b6 hk] at hge;exact hge hmax_ge
         rcases _bv hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases _ar (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _aH {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _e L k≤ _f L k:=by
 have h1:_e L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_e]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_f L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_f]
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
   exact _E hsort (by omega) (by omega))

private lemma _bR {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
   (hab:a≤ b) (ha:P a) :
   ∃ k,a≤ k∧k≤ b∧P k∧(k < b→ ¬ P (k+1)):=by
 induction b with
 | zero =>
   have ha0:a=0:=by omega
   subst ha0;exact ⟨0,le_rfl,le_rfl,ha,by omega⟩
 | succ b ih =>
   by_cases hPb:P (b+1)
   · exact ⟨b+1,hab,le_rfl,hPb,by omega⟩
   · by_cases heq:a=b+1
     · subst heq;exact absurd ha hPb
     · rcases ih (by omega) with ⟨k,hak,hkb,hPk,hnext⟩
       refine ⟨k,hak,by omega,hPk,fun hlt => ?_⟩
       by_cases hkb':k=b
       · subst hkb';exact hPb
       · exact hnext (by omega)

private lemma _ae {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk:k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _e L (k+1)≤ _f L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha:a≤ w:=hle a (by simp)
   have hk':k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort:t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin:_e (a :: t) (k+1)=a+_e t k:=by simp [_e]
   have hmax:_f (a :: t) k=_f t k:=by
     rw [_f,_f,List.length_cons]
     have hpos:t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_aH ht_sort hk';omega

private lemma _bl {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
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
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (mem_of_mem_drop hx))
 rw [length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _bi {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _ao {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _e L (k+1)≤ _f L k+L[0]'(by omega):=by
 have htake:L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_e,htake,List.sum_cons,_f]
 suffices h:((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1:((L.tail).take k).length=k:=by
   rw [List.length_take,List.length_tail];omega
 have hlen2:(L.drop (L.length - k)).length=k:=by
   rw [length_drop];omega
 apply _bi (by omega)
 intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,List.getElem_drop]
 exact _E hsort (by omega) (by omega)

private lemma _o (L:List ℕ) (k : ℕ) (hk:k≤ L.length) :
   ((L.take k:List ℕ):Multiset ℕ)+((L.drop k:List ℕ):Multiset ℕ)=(L:Multiset ℕ) ∧
   ((L.take k:List ℕ):Multiset ℕ).card=k ∧
   ((L.take k:List ℕ):Multiset ℕ).sum=_e L k:=by
 refine ⟨by rw [Multiset.coe_add,take_append_drop],?_,?_⟩
 · simp [List.length_take,Nat.min_eq_left hk]
 · simp [_e]

private lemma _aI {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,x=c) :
   L.sum=L.length * c:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
   simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul];have ha:=h a (List.mem_cons.mpr (Or.inl rfl));have ht:=ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)));omega

private lemma _K {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _e L k=k * c:=by
 rw [_e,_aI (fun x hx => h x (mem_of_mem_take hx)),
   length_take_of_le hk]

private lemma _a9 {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _f L k=k * c:=by
 rw [_f,_aI (fun x hx => h x (mem_of_mem_drop hx)),
   length_drop,show L.length - (L.length - k)=k by omega]

private lemma _W (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_f (M.sort (· ≤ ·)) k ∧
     M2.sum=_e (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=Multiset.length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,Multiset.coe_add,take_append_drop,hcoe]
 · simp [length_drop];omega
 · simp [_f]
 · simp [_e,hlen]
 · simp [hlen]

private lemma _as {m:Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,x≤ k) :
   m.sum≤ m.card * k:=by
 induction m using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [sum_cons,card_cons,Nat.add_mul,one_mul];clear * - ha ht;omega

private noncomputable def _S {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_S p a).card

private lemma _r {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _S p a↔p.SameCycle a x:=by
 classical
 simp [_S]

private lemma _bU {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _S p a :=
 _r.mpr (SameCycle.refl p a)

private lemma _bw {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_S p a=_S p b:=by
 ext x
 simp only [_r];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b5 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_S p a) (_S p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_r.mp ha).trans (_r.mp hb).symm)

private lemma _b8 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_S p a={a}:=by
 ext x
 simp only [_r,mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _an {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_S p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_r,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bZ {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bU p a⟩

private lemma _ad {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _an hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_b8 h]

private lemma _aK {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_an h]

private lemma _j {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bw h]

private lemma _ai {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_S p⁻¹ a=_S p a:=by
   ext x
   simp only [_r]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _au {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _w {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _T {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _H {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _t {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _x {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact _H h1
   exact _H (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_w p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact (_H h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _H (by rw [hstep b n hr,hn])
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

private lemma _aJ {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_H rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _H hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _H (by rw [hpow n,hn])

private lemma _q {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_w p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_x p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_x p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _Z {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_w p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aJ p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aX {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_S (swap a b * p) a=_S p a ∪ _S p b:=by
   ext x
   simp only [_r,mem_union];exact _x p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b5 hab)]

private lemma _av {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_S (p * swap a b) a=_S p a ∪ _S p b:=by
   ext x
   simp only [_r,mem_union];exact _q p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b5 hab)]

private lemma _bm {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_S (swap a b * p) x=_S p x:=by
   ext y
   simp only [_r];exact _aJ p ha hb
 simp [oL,horb]

private lemma _aR {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_S (p * swap a b) x=_S p x:=by
   ext y
   simp only [_r];exact _Z p ha hb
 simp [oL,horb]

private def _v {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _a0 {m : ℕ} (p:Perm (Fin m)):_v p 0=0:=rfl

private lemma _F {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _v p i.succ=(p i).succ:=rfl

private lemma _bX {m : ℕ}:_v (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bE {m : ℕ} (p q:Perm (Fin m)):_v (p * q)=_v p * _v q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _c2 {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _v (p ^ k)=(_v p) ^ k:=by
 induction k with
 | zero => exact _bX
 | succ k ih => rw [pow_succ,pow_succ,_bE,ih]

private lemma _I {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_v p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _c2,_F] at hk;exact _H (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _H (by rw [← _c2,_F,hk])

private lemma _y {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_v p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_a0 p);exact Fin.succ_ne_zero i this.symm

private lemma _ba {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_v p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_v p)⁻¹ = _v p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_a0]
   · rw [Perm.inv_eq_iff_eq];simp [_F]
 have hpow : ∀ n : ℤ,(_v p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _F,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_F,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _ac {m : ℕ} (p:Perm (Fin m)):oL (_v p) 0=1 :=
 (_ad (_v p) 0).mpr (_a0 p)

private lemma _N {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_v p) i.succ=oL p i:=by
 have hbij:_S (_v p) i.succ=(_S p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_r,_y]
   · simp only [_r,mem_image,_I,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bW {m : ℕ} (p:Perm (Fin m)) :
   (_v p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_v p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_a0]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_F]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _C {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_v p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_v p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_F]
 have hqu:q u.succ=0:=by simp [q,t,_a0]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_F]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_w] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _aj {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _v p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _v p)⁻¹ = _v p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _t,hinv_eq,_C,_t]

private def _b {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _U {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_b]

private lemma _a7 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_b]

private lemma _bo {d₁ d₂ : ℕ} :
   _b (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _b3 {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _b (p₁ * q₁) (p₂ * q₂)=_b p₁ p₂ * _b q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _ap {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_b p₁ p₂)⁻¹ = _b p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _b3,mul_inv_cancel,mul_inv_cancel,_bo])).symm

private lemma _aZ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_U,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ap,_U,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bt {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a7,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ap,_a7,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aT {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aZ] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aZ p₁ p₂ k a⟩

private lemma _aU {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bt] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bt p₁ p₂ k a⟩

private lemma _l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aZ] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _G {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_S (_b p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_S p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_r,mem_image,_aT];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_r,mem_image];constructor
     · intro hsc;exact absurd hsc (_l p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _Y {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_S (_b p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_S p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_r,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_l p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_r,mem_image,_aU];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bb {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _n {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _by {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _s {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aF {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aa {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_n,hx],by rw [_n,hz],
   by rw [_n,hy],?_,?_⟩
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

private lemma _af {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_w p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_w p]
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
 have horb_q:_S q a=_S p a ∪ _S p b:=by
   ext x
   simp only [_r,mem_union];exact _x p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_x p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _an hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_b5 hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_x p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_x p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_x p hab (p x)).mp h with h1 | h2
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_ad p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aK hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_au q;have hple:=_au p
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

private lemma _O {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bb];exact _af p hab

private lemma _aQ {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_ad p u).mpr hpu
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
   have horb:_S p u=Finset.univ:=by
     ext x
     simp only [_r,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _a8 {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_v p)=fullCycleType p+{1}:=by
 have hle:=_au p;simp only [fullCycleType,_bW]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,replicate_one,add_assoc]

private lemma _z {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bZ p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_ad,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aM];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_ad p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aK hu_ne];exact ho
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
       rw [_aK hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _h {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _z];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _bI {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_z p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _D {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_z,_z,_z]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_b p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_G]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_Y]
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

private lemma _aY {d₁ d₂ : ℕ}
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
     simp only [Perm.mul_apply,_U]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a7 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_U]
   | inr b =>
     simp only [Perm.mul_apply,_a7]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_U y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a7]
 calc (_b x₁ x₂ * swap j₁ j₂) * (_b y₁ y₂ * swap i₁ i₂) * _b z₁ z₂
     = _b x₁ x₂ * (swap j₁ j₂ * _b y₁ y₂) * swap i₁ i₂ * _b z₁ z₂ := by group
   _=_b x₁ x₂ * (_b y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _b z₁ z₂ := by rw [hcomm]
   _=_b x₁ x₂ * _b y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _b z₁ z₂ := by group
   _=_b x₁ x₂ * _b y₁ y₂ * _b z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_b (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_b3,_b3]
   _=1:=by rw [hxyz₁,hxyz₂,_bo]

private lemma _aL {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_b x₁ x₂ * swap j₁ j₂) (_b y₁ y₂ * swap i₁ i₂) (_b z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aY hxyz₁ hxyz₂ u₁ u₂;rw [_s hxyz'];set y':=_b y₁ y₂ * swap i₁ i₂;set z':=_b z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_b y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_b y₁ y₂).SameCycle i₁ a
     · have hb1:(_b y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_q (_b y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_q (_b y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_b y₁ y₂).SameCycle i₂ a
       · have hb2:(_b y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_q (_b y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_q (_b y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_Z (_b y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_s hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aT y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_U z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_s hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aU y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a7 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _b y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a7]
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

private lemma _c3 {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_v x * ty;let y':=_v y;let z':=t * _v z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _v y=_v y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a0,_F]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a0,_F]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_F,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_v x * (ty * _v y) * (t * _v z):=by simp [x',y',z',mul_assoc]
     _=_v x * (_v y * t) * (t * _v z):=by rw [hty_conj]
     _=_v x * _v y * (t * t) * _v z:=by group
     _=_v x * _v y * _v z:=by simp [t]
     _=_v (x * y * z):=by rw [← _bE,← _bE]
     _=1:=by rw [hxyz,_bX]
 have htr':Transitive x' y' z':=by
   rw [_s hmul];have htr_yz:=(_s hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_a0]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_F,_a0,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_F,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_T g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_v x).SameCycle (y u).succ 0:=_y x (y u);have hnz : ¬ (_v z).SameCycle u.succ 0:=_y z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_O (_v x) hnx;rw [_a8,_N,_ac] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_a8 y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_af (_v z) hnz;rw [_a8,_N,_ac] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_x (_v z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_ac y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _j hz_sc0,_aX (_v z) hnz,_N,_ac]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_v z).SameCycle u.succ e.succ:=fun h =>
     hne ((_I z u e).mp h)
   have h2 : ¬ (_v z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _y z e h.symm
   refine ⟨by rw [_bm (_v z) h1 h2,_N],fun hsc => ?_⟩
   rcases (_x (_v z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_v z).SameCycle u.succ e.succ:=(_I z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_x (_v z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_aX (_v z) hnz,_N,_ac,
     _j hse]
 · intro e;exact ⟨_N y e,fun f => _I y e f⟩

private lemma _bY {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _v x * t;let y':=t * _v y;let z':=_v z * t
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
   calc x' * y' * z'=t * _v x * (t * t) * _v y * _v z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_v x * _v y * _v z) * t:=by simp [t,mul_assoc]
     _=t * _v (x * y * z) * t:=by rw [← _bE,← _bE]
     _=1:=by rw [hxyz,_bX,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_s hmul];have htr_yz:=(_s hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_a0]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_F,_a0,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_F,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_a0,_F]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_F]⟩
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
       rw [← h',_T g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_v y).SameCycle u.succ 0:=_y y u;have hnz : ¬ (_v z).SameCycle u.succ 0:=_y z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _v x * t⁻¹ by rw [← htinv],_bb,_a8]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_af (_v y) hny;rw [_a8,_N,_ac] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_O (_v z) hnz;rw [_a8,_N,_ac] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_v y).SameCycle u.succ e.succ:=fun h =>
     hne ((_I y u e).mp h)
   have h2 : ¬ (_v y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _y y e h.symm
   refine ⟨by rw [_bm (_v y) h1 h2,_N],fun hsc => ?_⟩
   rcases (_x (_v y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_v y).SameCycle u.succ e.succ:=(_I y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_x (_v y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_aX (_v y) hny,_N,_ac,
     _j hse]
 · intro e hne
   have h1 : ¬ (_v z).SameCycle u.succ e.succ:=fun h =>
     hne ((_I z u e).mp h)
   have h2 : ¬ (_v z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _y z e h.symm
   refine ⟨by rw [_aR (_v z) h1 h2,_N],fun hsc => ?_⟩
   rcases (_q (_v z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_v z).SameCycle u.succ e.succ:=(_I z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_q (_v z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_av (_v z) hnz,_N,_ac,
     _j hse]

private def _k (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _R {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_k d b c):_k d' b c:=by
 subst h;exact ht

private lemma _L {d : ℕ} {b c:Multiset ℕ}
   (ht:_k d b c):_k d c b:=by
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
   intro w;rw [_t,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_r];exact _t x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_n,hfx,add_comm]
 · rw [_n,hfz]
 · rw [_n,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bM:_k 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_b8 (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bN (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bY hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _v x * t;let y':=t * _v y;let z':=_v z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_v x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _v x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _v x * t⁻¹) ^ n=t * (_v x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _v x * t⁻¹) ^ n=t * (_v x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_S x' g').card=(_S (_v x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_r] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_r] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_r,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_N,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _v x * t)=_;rw [hfx',hfx]
     have hrep:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_F]
     rw [h1,h2,_ba];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_a0]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_a0]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_aj y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_aj y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_C z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_C z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _P {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_k d b ((y0 - m)::ₘc)) :
   _k (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _h hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _j hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _j hu_face,hgoL]
 rcases _c3 hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_v x * swap (y u).succ (0:Fin (d+1));let y1:=_v y;let z1:=swap u.succ (0:Fin (d+1)) * _v z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_C x (y u) g (y u)).mpr hu_face;rw [_j hsc_gu];have hns : ¬ (_v x).SameCycle (y u).succ 0:=_y x (y u);have ho:=_av (_v x) hns;rw [_N,_ac,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_C x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_a0]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a0] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ba y e w).mpr hw1,
       by simpa [y1,_F] using (_C x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a0] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aj z u e w).mpr hw1,
       by simpa [y1,_F] using (_C x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bN (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _R hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _aB {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_k d b c) :
   _k (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_T,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_w,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_T,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_w,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_w]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_w]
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
   rw [_s hXYZ'];have htr_yz:=(_s hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_r] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_r,hsc_congr];exact _r.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_S Yp (e,k)=_S y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_r,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_S Zp (e,k)=_S z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_r,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_r,hXp_sc0] at h;exact _r.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_r,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_r.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_r.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_ad Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _h h with ⟨u,hu⟩;exact (_bZ _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _h hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _bZ p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_z]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _z]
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
         rcases _h h with ⟨u,hu⟩;exact (_bZ _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _h h with ⟨u,hu⟩;exact (_bZ _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_z,count_add,mul_add,_z]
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
           mem_singleton,mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,mem_singleton,mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,mem_singleton]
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_au x;omega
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
     _at (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_a1 (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_a1 (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bV hyc_in hy2_er))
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

private lemma _V (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _k d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _k d b c:=by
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
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos:0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _bM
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
         have hatt:=_P (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_L (_R (d':=d) (by omega) hatt)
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
         have hatt:=_P (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_R (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _k d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _A hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
             have hatt:=_P (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_R (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _a6 hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _at (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _k d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_L hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_L (_R (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_a1 (by simp) (fun z hz => by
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
                 have hg2_pos:0 < g2:=_a1 (by simp) (fun z hz => by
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
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_L (_R (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _L (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _a6 hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _a6 hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _A hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _A hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
                 _at hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_R (d':=d) (by omega) hatt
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
                 _at hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_L (_R (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_a1 hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_br hg_pos hgb;have hdc:=_br hg_pos hgc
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
         · exact mem_add.mpr (Or.inl (mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5:g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos':0 < (b'+c').gcd:=_a1 (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1:(b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1:(b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle':b'.card+c'.card - 1≤ d':=by
     rw [card_map,card_map]
     have:g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_aB hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _R (Nat.div_mul_cancel hdg) hinf

private def _g (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _b0 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_g d b c w v):_g d' b c w v:=by
 subst h;exact ht

private lemma _bD {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_g d b c w v):_g d c b v w:=by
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
 · rw [_n,hfx,add_comm c.card b.card]
 · rw [_n,hfz]
 · rw [_n,hfy]
 · rw [_ai,hzu]
 · rw [_ai,hyu]

private lemma _bz {d₁ d₂ : ℕ}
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
         simp only [τ,swap_mul_self,mul_one,← _b3]
     _=1:=by rw [hxyz₁,hxyz₂,_bo]
 rw [_aF hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_b y₁ y₂).SameCycle e₁ e₂ := _l y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_q (_b y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_q (_b y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _U y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_q (_b y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a7 y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_U]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ap,_U,_T]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_U]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ap]
           rw [hinv,Perm.mul_apply,_U,_T,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aF hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a7]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ap,_a7,_T]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a7]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ap]
           rw [hinv,Perm.mul_apply,_a7,_T,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aF hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_T,hgbe]

private lemma _bF {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _g d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _g d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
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
         simp only [τ,swap_mul_self,mul_one,← _b3]
     _=1:=by rw [hxyz₁,hxyz₂,_bo]
 have htr':Transitive x' y' z' :=
   _bz hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_D,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_O (_b y₁ y₂) (_l y₁ y₂ u₁ u₂);rw [_G,_Y,hyu₁,hyu₂,_D,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_Q,
             cons_add,add_cons,_Q]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_af (_b z₁ z₂) (_l z₁ z₂ u₁ u₂);rw [_G,_Y,hzu₁,hzu₂,_D,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_Q,
             cons_add,add_cons,_Q]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _aG {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_k (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _g d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _h (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _j hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _j hxu₁,hgoL,hcard_sub]
 rcases _c3 hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_v x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_v x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_v x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_aC _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_v y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_Q]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _v z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _v z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _v z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_aC _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _b0 hdim
 refine ⟨_v x₀ * swap (y₀ u₁).succ 0,_v y₀,swap u₁.succ 0 * _v z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bH {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_k (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _g d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _bD (_aG hw2 hd1 (by omega) (_L hmt))

private lemma _X {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_au p;omega

private lemma _bT {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _v x * t;let y':=t * _v y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_F]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_v x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _v x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_v x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_r] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_r] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_N]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _I x (y a) (y b)

private lemma _bS {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_g d (w::ₘbr) (v::ₘcr) w v) :
   _g (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _bY hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _v x * t;let y':=t * _v y;let z':=_v z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_X x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
     rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
   rw [hrep]
 have hfy_eq:fullCycleType y'=(w+1)::ₘbr:=by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   have h2:fullCycleType y'+{w}=((w+1)::ₘbr)+{w}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz_eq:fullCycleType z'=(v+1)::ₘcr:=by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   have h2:fullCycleType z'+{v}=((v+1)::ₘcr)+{v}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 refine ⟨x',y',z',u.succ,hxyz',htr',?_,hfy_eq,hfz_eq,
   by rw [(hy_same u (SameCycle.refl _ _)).1,hyu],
   by rw [(hz_same u (SameCycle.refl _ _)).1,hzu]⟩
 rw [hcard'];exact hfx_eq

private lemma _bk (t : ℕ) :
   ∀ {d w v : ℕ} {br cr:Multiset ℕ},
   _g d (w::ₘbr) (v::ₘcr) w v →
   _g (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_bS (ih ht);simpa [Nat.add_assoc] using h1

private lemma _aq {d w v : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w) (hv1:1≤ v) (hne:w≠ v)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hgcd:((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v) :
   _g d (w::ₘbr) (v::ₘcr) w v:=by
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hmin:min w v=w:=Nat.min_eq_left (le_of_lt hlt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=v - w:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((v - w)::ₘ(br+cr)).gcd :=
     _a1 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:br.card+cr.card+1≤ d - (w - 1):=by
     have:1 * (br.card+cr.card)≤ ((v - w)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hw1 hbsum;omega
   have hmt:_k (d - w) br ((v - w)::ₘcr):=by
     apply _V (br.card+cr.card+1)
     · simp;omega
     · exact hbr_ne
     · exact cons_ne_zero
     · exact hbr_pos
     · intro y hy;rcases mem_cons.mp hy with rfl | hy';omega;exact hcr_pos y hy'
     · omega
     · simp only [sum_cons];omega
     · have hcomm:br+((v - w)::ₘcr)=(v - w)::ₘ(br+cr):=by
         simp only [← singleton_add];abel
       rw [hcomm];simp only [card_cons];exact hgcd
   have he1:_g (d - (w - 1)) (1::ₘbr) ((v - w+1)::ₘcr) 1 (v - w+1) :=
     _aG (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_bk (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _b0 h1 hsh
 · have hmin:min w v=v:=Nat.min_eq_right (le_of_lt hgt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=w - v:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((w - v)::ₘ(br+cr)).gcd :=
     _a1 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:cr.card+br.card+1≤ d - (v - 1):=by
     have:1 * (br.card+cr.card)≤ ((w - v)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hv1 hcsum;omega
   have hmt:_k (d - v) ((w - v)::ₘbr) cr:=by
     apply _V (br.card+cr.card+1)
     · simp;omega
     · exact cons_ne_zero
     · exact hcr_ne
     · intro x hx;rcases mem_cons.mp hx with rfl | hx';omega;exact hbr_pos x hx'
     · exact hcr_pos
     · simp only [sum_cons];omega
     · omega
     · have hcomm:((w - v)::ₘbr)+cr=(w - v)::ₘ(br+cr):=by
         simp only [← singleton_add];abel
       rw [hcomm];simp only [card_cons]
       rwa [show br.card+1+cr.card - 1=br.card+cr.card by omega]
   have he1:_g (d - (v - 1)) ((w - v+1)::ₘbr) (1::ₘcr) (w - v+1) 1 :=
     _bH (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_bk (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _b0 h1 hsh

private lemma _bh (t : ℕ) (ht:1≤ t):_k t {t} {t}:=by
 apply _V 2
 · simp
 · exact singleton_ne_zero _
 · exact singleton_ne_zero _
 · intro x hx;rw [Multiset.mem_singleton.mp hx];omega
 · intro y hy;rw [Multiset.mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _M ht (gcd_dvd (by simp))
   omega

private lemma _aA {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _k d br cr:=by
 apply _V (br.card+cr.card)
 · rfl
 · exact hbr_ne
 · exact hcr_ne
 · intro x hx;have:=hge2 x (mem_add.mpr (Or.inl hx));omega
 · intro y hy;have:=hge2 y (mem_add.mpr (Or.inr hy));omega
 · exact hbsum
 · exact hcsum
 · set g:=(br+cr).gcd
   by_cases hg1:g≤ 1
   · have hsum2:=_a (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add,hbsum,hcsum] at hsum2;have hsub:br.card+cr.card - 1≤ br.card+cr.card:=Nat.sub_le _ _
     have hle1:g * (br.card+cr.card - 1)≤ br.card+cr.card - 1:=by nlinarith only [hg1]
     omega
   · have hg2:2≤ g:=by omega
     have hnot:g ∉ br+cr:=hnodiv g hg2 (gcd_dvd hr1) (gcd_dvd hr2)
     have h2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
       rcases gcd_dvd hx with ⟨k,rfl⟩;have hx2:=hge2 _ hx
       have hk0:k≠ 0:=by intro hk;subst hk;omega
       have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hnot hx
       have hk2:2≤ k:=by omega
       nlinarith only [hk2,hg2]
     have hsum2g:=_a (s:=br+cr) (m:=2 * g) h2g;rw [card_add,sum_add,hbsum,hcsum] at hsum2g
     have hmul:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
     have hsub:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
       Nat.mul_le_mul_left g (Nat.sub_le _ _)
     omega

private lemma _bd {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_k dL brL (t::ₘcrL))
   (hR:_k dR (t::ₘbrR) crR) :
   _g (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_X x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_g (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _aG (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_ad y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_ad z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_ad x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _bI x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _h ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _j hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _j hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_b x₁ x₂ * swap j₁ j₂;let Y:=_b y₁ y₂ * swap i₁ i₂;let Z:=_b z₁ z₂;have hXYZ:X * Y * Z=1:=_aY hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aL hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_b x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_O (_b x₁ x₂) hnot_x;rw [_D,_G,_Y,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_X x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_X x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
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
   have h:=_O (_b y₁ y₂) hnot_y;rw [_D,_G,_Y,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_b z₁ z₂ from rfl,_D,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_b y₁ y₂ * swap i₁ i₂ from rfl,_av (_b y₁ y₂) hnot_y,
     _G,_Y,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_b z₁ z₂ from rfl,_G,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _aw {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_k d br cr) :
   _g (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_bd ht1 hd1 hmt (_bh t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_b0 hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _b9 {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_k d br cr) :
   _g (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _bD (_aw ht1 hd1 ht_mem (_L hmt))

private lemma _bf {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_k d₂ B_t (v_t::ₘC_t)) :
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
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _j hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _j hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_s hxyz₁'];rw [_s hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_s hxyz₂'];rw [_s hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_b x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_b z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_b y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_aY hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aL hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_s hxyz];rw [_s halg'] at htr'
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
   _l x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _l z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_O (_b x₁⁻¹ x₂⁻¹) hnot_x
   rw [_D,_G,_Y,_n,_n,
     _ai,_ai,hfx₁,hfx₂,hfT_eq,_j hsc_x_z1,hxyu₀,
     _j hsc_x_z2,hxyu₂] at h
   rw [← _n X'] at h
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
 have hy_eq:y=_b y₁ y₂ := by simp [y,Y',_ap]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_D,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_O (_b z₁⁻¹ z₂⁻¹) hnot_z
   rw [_D,_G,_Y,_n,_n,
     _ai,_ai,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _n Z'] at h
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
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_U,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ap,_U,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_b p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_U,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ap,_U,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_U]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_q (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_q (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _l z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_Z (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _l z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_Z (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _l z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_ai,_aR (_b z₁⁻¹ z₂⁻¹) hw1 hw2,
     _G,_ai]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_q (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_ai,← _j hsc,
     _av (_b z₁⁻¹ z₂⁻¹) hnot_z,_G,_Y,
     _ai,_ai,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _l x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ai,_aR (_b x₁⁻¹ x₂⁻¹) hw1 hw2,
       _G,_ai]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ai,← _j hjw,
       _av (_b x₁⁻¹ x₂⁻¹) hnot_x,_G,_Y,
       _ai,_ai,_j hsc_x_z1,hxyu₀,_j hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_q (_b x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _l x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_Z (_b x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_G]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _am {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_k d₂ (w_t::ₘB_t) C_t) :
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
   rw [_s hxyz₁'];rw [_s hxyz₁] at htr₁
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
   intro a b;rw [_t,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_ai,hz1_eq w]
   exact (_j (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _bf x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_n,hfx₁]) (by rw [_n,hfz₁])
   (by rw [_n,hfy₁]) (by rw [_ai,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_L ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_s hxyz];rw [_s hXYZ] at htrX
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
   rw [_ai];exact (_j (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_t]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_n,hfx,hcard_comm]
 · rw [_n,hfz]
 · rw [_n,hfy]
 · intro a b hab;rw [_t];exact hzsc a b ((_t _ _ _).mpr hab)
 · intro a b h1 h3;rw [_t];exact hzdisj a b (mt (_t _ _ _).mp h1) (mt (_t _ _ _).mp h3)
 · intro w hw;rw [_ai,hzo_out w (mt (_t _ _ _).mp hw),_ai]
 · intro w hw;rw [_ai,hzo_in w ((_t _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_ai,hyo w,_ai]
 · intro a b;rw [_t,hysc a b,_t]

private lemma _bG {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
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
 rcases _bY hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _v x * t;let y':=t * _v y;let z':=_v z * t;have hxpres:=_bT (x:=x) (y:=y) u
 have hfx_eq:fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+1) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx'
   rw [hfx',hfx,cons_add,cons_add,add_comm (Multiset.replicate s 1) {1},
     singleton_add,Multiset.replicate_succ]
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
           have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_F,swap_apply_of_ne_of_ne hne1 hne2]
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
         have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_F,swap_apply_of_ne_of_ne hne1 hne2]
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
           have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_F]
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
         have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_F]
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

private lemma _b7 (t : ℕ) :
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
   rcases _bG x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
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

private lemma _c1 (k : ℕ) (hk:2≤ k) :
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
   rw [_aF hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_T,hgeb]⟩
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
   · intro w hw;rw [_r] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_r];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
 have hoL_y : ∀ a:Fin k × Fin 2,oL y (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Yp (i,j)]
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Yp.SameCycle (i,j) b)={(i,0),(i,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hYp_sc,
       Finset.mem_insert,mem_singleton,Prod.mk.injEq]
     fin_cases j'
     · change i=i'↔(i'=i∧(0:Fin 2)=0∨i'=i∧(0:Fin 2)=1);simp [eq_comm]
     · change i=i'↔(i'=i∧(1:Fin 2)=0∨i'=i∧(1:Fin 2)=1);simp [eq_comm]
   rw [hset,Finset.card_pair (fun h => by have:=congrArg Prod.snd h;simp at this)]
 have hoL_z : ∀ a:Fin k × Fin 2,oL z (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Zp (i,j)];set i0:Fin k:=if j.val=0 then i else predK i
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Zp.SameCycle (i,j) b)={(i0,0),(stepK i0,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc,
       Finset.mem_insert,mem_singleton,Prod.mk.injEq]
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
   have hsum:=_X y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _h hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_X z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _h hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_X x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _bQ (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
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
     dsimp only;rw [hD0,hY0,hZ0,Nat.sub_self];rcases _c1 k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,hyd,hzd,hxsc⟩;refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,?_,hz1,hx1,hyd,hzd,hxsc⟩;intro i;have h1:=hy1 (predK i)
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
       · rw [huniv,map_cons];congr 1;exact Multiset.map_congr rfl (fun r hr => (hother r (mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)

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
     rcases _b7 tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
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
     rcases _b7 tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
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
       exact ⟨hoL_E,by rw [← _j hsc12,hoL_E],hsc12⟩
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
       exact ⟨hoL_E,by rw [← _j hsc12,hoL_E],hsc12⟩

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

private lemma _bK {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _k L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
 apply _V (L.card+1)
 · simp
 · exact hL_ne
 · exact singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [Multiset.mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _M (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_a (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _bL (Y Z:List ℕ) (hk:2≤ Y.length) (hlen:Z.length=Y.length)
   (hY2 : ∀ x ∈ Y,2≤ x) (hZ2 : ∀ y ∈ Z,2≤ y) (hsum:Y.sum=Z.sum)
   (r0 : ℤ) (hr0:0≤ r0)
   (hpref : ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,if j.val < i.val then (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ r0+Qcur∧r0+Qprev≤ (Y[i.val] : ℤ) - 2) :
   ∃ (x y z:Perm (Fin Y.sum)) (uE uO:Fin Y.length→ Fin Y.sum),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Y.length::ₘY.length::ₘMultiset.replicate (Y.sum - 2 * Y.length) 1 ∧
     fullCycleType y=(Y:Multiset ℕ) ∧
     fullCycleType z=(Z:Multiset ℕ) ∧
     (∀ i:Fin Y.length,oL y (uE i)=Y[i.val] ∧
       oL y (uO ⟨(i.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by omega)⟩)=Y[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin Y.length,oL z (uE i)=Z[i.val]'(by omega)∧oL z (uO i)=Z[i.val]'(by omega) ∧
       z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin Y.length,oL x (y (uO i))=Y.length∧oL x (y (uE i))=Y.length ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin Y.length,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin Y.length,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin Y.length,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 have _:=hr0;set k:=Y.length
 let Δ : Fin k→ ℤ := fun j => (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ)
 let Qprev:Fin k→ ℤ := fun i => ∑ j:Fin k,if j.val < i.val then Δ j else 0;let Qcur:Fin k→ ℤ := fun i => Qprev i + Δ i
 have hQ_sum0:(∑ j:Fin k,Δ j)=0:=by
   have hY_fn:(∑ j:Fin k,(Y[j.val] : ℤ))=(Y.sum : ℤ):=by
     have:Y=ofFn (fun j:Fin k => Y[j.val]):=by
       apply ext_getElem;simp [k];intro i hi _;simp
     have h1:(∑ j:Fin k,Y[j.val])=Y.sum:=by conv_rhs => rw [this,sum_ofFn]
     exact_mod_cast h1
   have hZ_fn:(∑ j:Fin k,(Z[j.val]'(by omega) : ℤ))=(Z.sum : ℤ):=by
     have:Z=ofFn (fun j:Fin k => Z[j.val]'(by omega)):=by
       apply ext_getElem;simp [k,hlen];intro i hi _;simp
     have h1:(∑ j:Fin k,Z[j.val]'(by omega))=Z.sum:=by conv_rhs => rw [this,sum_ofFn]
     exact_mod_cast h1
   dsimp [Δ];rw [Finset.sum_sub_distrib,hZ_fn,hY_fn,hsum,sub_self]
 have hQ_pred : ∀ i:Fin k,Qcur ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩=Qprev i:=by
   intro i
   by_cases hi0:i.val=0
   · have hidx:(⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=⟨k - 1,by omega⟩:=by
       apply Fin.ext;simp [hi0,Nat.mod_eq_of_lt (show k - 1 < k by omega)]
     rw [hidx]
     have hQp0:Qprev i=0:=by dsimp [Qprev];simp [hi0]
     rw [hQp0];dsimp [Qcur,Qprev]
     have h1:=(add_sum_erase (s:=Finset.univ) (f := Δ) (mem_univ ⟨k - 1,by omega⟩))
     have h2 : ∑ j ∈ Finset.univ.erase ⟨k - 1,by omega⟩,Δ j =
         ∑ j:Fin k,if j.val < k - 1 then Δ j else 0:=by
       rw [← Finset.sum_filter];refine sum_congr ?_ (fun _ _ => rfl)
       ext j;simp only [mem_erase,mem_univ,and_true,mem_filter,true_and]
       exact ⟨fun h => by have hjlt:j.val < k:=j.isLt;have:j.val≠ k - 1:=fun heq => h (Fin.ext heq);omega,
              fun h heq => by have:=congrArg Fin.val heq;dsimp only at this;omega⟩
     rw [← h2,add_comm,h1,hQ_sum0]
   · have hidx:(⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=⟨i.val - 1,by omega⟩:=by
       apply Fin.ext;dsimp only
       rw [show i.val+k - 1=(i.val - 1)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hidx];dsimp [Qcur,Qprev]
     have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun j:Fin k => if j.val < i.val then Δ j else 0)
       (mem_univ ⟨i.val - 1,by omega⟩)).symm
     have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun j:Fin k => if j.val < i.val - 1 then Δ j else 0)
       (mem_univ ⟨i.val - 1,by omega⟩)).symm
     have h3 : ∑ j ∈ Finset.univ.erase ⟨i.val - 1,by omega⟩,(if j.val < i.val then Δ j else 0) =
         ∑ j ∈ Finset.univ.erase ⟨i.val - 1,by omega⟩,(if j.val < i.val - 1 then Δ j else 0):=by
       apply sum_congr rfl;intro j hj;have hne:j.val≠ i.val - 1:=fun heq => (mem_erase.mp hj).1 (Fin.ext heq)
       by_cases hlt:j.val < i.val - 1
       · simp [hlt,show j.val < i.val by omega]
       · simp [hlt,show ¬ (j.val < i.val) by omega]
     rw [h1,h3,h2];simp [show i.val - 1 < i.val by omega];ring
 have hQprev_nn : ∀ i:Fin k,0≤ r0+Qprev i:=fun i => by
   rw [← hQ_pred i];exact (hpref ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩).1
 let eE:Fin k→ ℕ := fun i => ((Y[i.val] : ℤ) - 2 - (r0+Qprev i)).toNat+1;let eO:Fin k→ ℕ := fun i => (r0+Qcur i).toNat+1
 have heE : ∀ i,1≤ eE i:=fun _ => by dsimp [eE];omega
 have heO : ∀ i,1≤ eO i:=fun _ => by dsimp [eO];omega
 have hY_eq : ∀ i:Fin k,eE i+eO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩=Y[i.val]:=fun i => by
   dsimp only [eE,eO];rw [hQ_pred i];have h1:=(hpref i).2;have h2:=hQprev_nn i;have h3:2≤ Y[i.val]:=hY2 _ (getElem_mem i.isLt);dsimp only [Qprev,Δ,k] at h1 h2 ⊢;omega
 have hZ_eq : ∀ i:Fin k,eE i+eO i=Z[i.val]'(by omega):=fun i => by
   dsimp only [eE,eO];have h1:=(hpref i).1;have h2:=(hpref i).2;have h3:=hQprev_nn i;have h5:2≤ Y[i.val]:=hY2 _ (getElem_mem i.isLt)
   have h6:2≤ Z[i.val]'(by omega):=hZ2 _ (getElem_mem (by omega))
   dsimp only [Qcur,Qprev,Δ,k] at h1 h2 h3 ⊢;omega
 have hD:(∑ i:Fin k,(eE i+eO i))=Y.sum:=by
   rw [sum_congr rfl (fun i _ => hZ_eq i)]
   have:Z=ofFn (fun i:Fin k => Z[i.val]'(by omega)):=by
     apply ext_getElem;simp [k,hlen];intro i hi _;simp
   rw [hsum];conv_rhs => rw [this,sum_ofFn]
 have hY_ms:ofList (ofFn fun i:Fin k => eE i+eO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩) =
     (Y:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k];intro i hi _;simpa using hY_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hZ_ms:ofList (ofFn fun i:Fin k => eE i+eO i)=(Z:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k,hlen];intro i hi _;simpa using hZ_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hres:=_bQ k hk eE eO heE heO;dsimp only at hres;rw [hY_ms,hZ_ms] at hres;have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcast hD (fun D =>
   ∃ (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D - 2 * k) 1 ∧
     fullCycleType y=(Y:Multiset ℕ)∧fullCycleType z=(Z:Multiset ℕ) ∧
     (∀ i:Fin k,oL y (uE i)=Y[i.val] ∧
       oL y (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z (uE i)=Z[i.val]'(by omega)∧oL z (uO i)=Z[i.val]'(by omega) ∧
       z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))) (by
   rcases hres with ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,fun i => by simpa [hY_eq i] using h6 i,
     fun i => by simpa [hZ_eq i] using h7 i,h8,h9,h10,h11⟩)

private lemma _bq {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2:Multiset ℕ}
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
       fun w hw => (_j hw).symm.trans hy1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_j hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_k L1.sum (L1.sum::ₘ0) L1:=by simpa using _L (_bK hL10 hL1)
     rcases _am x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hy1 hx1 hst with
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
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_j hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_k L2.sum (L2.sum::ₘ0) L2:=by simpa using _L (_bK hL20 hL2)
   have hy1_u2:oL y1 (emb1 u2)=dy+L1.sum:=hyo_in1 u2 hysc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _am x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hy1_u2 hx1_u2 hst2 with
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

private lemma _bB {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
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
     dsimp only;rw [hD0,hS10,hS20,hy0];simp only [add_zero,zero_mul,Multiset.replicate_zero];exact ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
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
         exact Multiset.map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hy_erase with ⟨Ry,hRy0,hRy1⟩
     have hfy0':fullCycleType y0=Y_deg i0::ₘ(Ry+B_extra):=by rw [hfy0,hRy0,cons_add]
     have hx_not0 : ¬ x0.SameCycle (y0 (uO0 (predK i0))) (y0 (uE0 i0)):=fun h =>
       (hx0 i0).2.2 ((hxsc0 i0 (predK i0)).1.trans h)
     rcases _bq (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _j hsc,hoE],hsc⟩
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

private lemma _u (M:Multiset ℕ) (m : ℕ) :
   (M.map (m * ·)).sum=m * M.sum:=by
 induction M using induction_on with
 | empty => simp
 | cons a s ih => simp [ih,mul_add]

private lemma _aO {g a m : ℕ} (hg:g ∣ a) (hcop:Nat.Coprime a m) :
   Nat.Coprime g m :=
 hcop.coprime_dvd_left hg

private lemma _aN {a r m : ℕ} (hmod:a % m=r) (hcop:Nat.Coprime r m) :
   Nat.Coprime a m:=by
 have h1:a=m * (a / m)+r:=by
   have:=Nat.div_add_mod a m;omega
 rw [h1,add_comm,Nat.coprime_add_mul_left_left];exact hcop

private lemma _bu {w v r m : ℕ} (hm:2≤ m) (hr:r < m)
   (hcop:Nat.Coprime r m) (hw:w % m=r) (hv:m ∣ v) :
   w≠ v∧Nat.Coprime (Int.natAbs ((w : ℤ) - (v : ℤ))) m:=by
 have hr_pos:1≤ r:=by
   by_contra h0
   have hr0:r=0:=by omega
   rw [hr0,Nat.coprime_zero_left] at hcop;omega
 rcases hv with ⟨kv,rfl⟩
 have hqw:w=m * (w / m)+r:=by
   have:=Nat.div_add_mod w m;omega
 have hne:w≠ m * kv:=by
   intro heq
   have hmod0:w % m=0:=by rw [heq,Nat.mul_mod_right]
   omega
 refine ⟨hne,?_⟩
 by_cases hle:m * kv≤ w
 · have habs:Int.natAbs ((w : ℤ) - ((m * kv : ℕ) : ℤ))=w - m * kv:=by omega
   rw [habs]
   have hsub_mod:(w - m * kv) % m=r:=by
     have hk:kv≤ w / m:=by
       by_contra hgt
       have h1:m * (w / m+1)≤ m * kv:=Nat.mul_le_mul_left m (by omega)
       have h2:m * (w / m+1)=m * (w / m)+m:=by ring
       omega
     have heq:w - m * kv=m * (w / m - kv)+r:=by
       have h1:m * (w / m - kv)+m * kv=m * (w / m):=by
         rw [← mul_add,Nat.sub_add_cancel hk]
       omega
     rw [heq,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
   exact _aN hsub_mod hcop
 · have habs:Int.natAbs ((w : ℤ) - ((m * kv : ℕ) : ℤ))=m * kv - w:=by omega
   rw [habs]
   have hk:w / m+1≤ kv:=by
     by_contra hlt
     have:kv≤ w / m:=by omega
     have:m * kv≤ m * (w / m):=Nat.mul_le_mul_left m this;omega
   have heq:m * kv - w=m * (kv - (w / m+1))+(m - r):=by
     have h1:m * (kv - (w / m+1))+m * (w / m+1)=m * kv:=by
       rw [← mul_add,Nat.sub_add_cancel hk]
     have h2:m * (w / m+1)=m * (w / m)+m:=by ring
     omega
   have hsub_mod:(m * kv - w) % m=m - r:=by
     rw [heq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   have hcop_mr:Nat.Coprime (m - r) m:=by
     have h1:(m - r)+r=m:=by omega
     have h2:Nat.gcd (m - r) m=Nat.gcd r m:=by
       have hg1:Nat.gcd (m - r) m ∣ r:=by
         have hd1:Nat.gcd (m - r) m ∣ (m - r):=Nat.gcd_dvd_left _ _;have hd2:Nat.gcd (m - r) m ∣ m:=Nat.gcd_dvd_right _ _
         have hsub:m - (m - r)=r:=by omega
         have hd3:Nat.gcd (m - r) m ∣ m - (m - r):=Nat.dvd_sub hd2 hd1
         rwa [hsub] at hd3
       have hg2:Nat.gcd r m ∣ (m - r):=by
         exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
       exact Nat.dvd_antisymm
         (Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _))
         (Nat.dvd_gcd hg2 (Nat.gcd_dvd_right _ _))
     exact h2.trans hcop
   exact _aN hsub_mod hcop_mr

private lemma _bg {dT m r wT vT : ℕ} {BT0 CT0:Multiset ℕ}
   (hm:2≤ m) (hcop:Nat.Coprime r m)
   (hw1:1≤ wT) (hwm:wT % m=r)
   (hv1:1≤ vT)
   (hB0 : ∀ x ∈ BT0,1≤ x) (hC0 : ∀ y ∈ CT0,1≤ y)
   (hBsum:wT+m * BT0.sum=dT) (hCsum:vT+m * CT0.sum=dT) :
   _k dT (wT::ₘBT0.map (m * ·)) (vT::ₘCT0.map (m * ·)):=by
 let b:=wT::ₘBT0.map (m * ·)
 let c:=vT::ₘCT0.map (m * ·)
 have hb_sum:b.sum=dT:=by
   simp [b,_u,hBsum]
 have hc_sum:c.sum=dT:=by
   simp [c,_u,hCsum]
 have hb_pos : ∀ x ∈ b,0 < x:=by
   intro x hx;rcases mem_cons.mp hx with rfl | hx'
   · omega
   · rcases mem_map.mp hx' with ⟨u,hu,rfl⟩;have hu1:=hB0 u hu;nlinarith only [hm,hu1]
 have hc_pos : ∀ y ∈ c,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · omega
   · rcases mem_map.mp hy' with ⟨u,hu,rfl⟩;have hu1:=hC0 u hu;nlinarith only [hm,hu1]
 let g:=(b+c).gcd;have hg_wT:g ∣ wT:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hg_vT:g ∣ vT:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)));have hg_cop:Nat.Coprime g m:=_aO hg_wT (_aN hwm hcop)
 have hgw:g≤ wT:=_M (by clear * - hw1;omega) hg_wT
 have hgv:g≤ vT:=_M (by clear * - hv1;omega) hg_vT
 have hB_ge : ∀ x ∈ BT0.map (m * ·),2 * g≤ x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_M (by have:=hB0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hC_ge : ∀ y ∈ CT0.map (m * ·),2 * g≤ y:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hy)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_M (by have:=hC0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hB_sum_ge:BT0.card * (2 * g)≤ (BT0.map (m * ·)).sum:=by
   have:=_a hB_ge;simpa using this
 have hC_sum_ge:CT0.card * (2 * g)≤ (CT0.map (m * ·)).sum:=by
   have:=_a hC_ge;simpa using this
 have hgcd_le:g * (b.card+c.card - 1)≤ dT:=by
   have hbc_card:b.card+c.card - 1=BT0.card+CT0.card+1:=by
     simp [b,c];omega
   rw [hbc_card]
   have h2d:2 * dT=wT+(BT0.map (m * ·)).sum+vT+(CT0.map (m * ·)).sum:=by
     have h1:(BT0.map (m * ·)).sum=m * BT0.sum:=_u BT0 m
     have h2:(CT0.map (m * ·)).sum=m * CT0.sum:=_u CT0 m
     clear * - hBsum hCsum h1 h2;omega
   nlinarith only [h2d,hgw,hgv,hB_sum_ge,hC_sum_ge]
 exact _V (b.card+c.card) rfl cons_ne_zero
   cons_ne_zero hb_pos hc_pos hb_sum hc_sum hgcd_le

private lemma _aS {d2 m w2 v2 vT : ℕ} {BT2 CT2_rem:Multiset ℕ}
   (hm:2≤ m)
   (hw2:1≤ w2) (hv2:1≤ v2) (hne:w2≠ v2)
   (hcop:Nat.Coprime (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) m)
   (hBT2_ne:BT2≠ 0) (hvT:1≤ vT)
   (hB0 : ∀ x ∈ BT2,1≤ x) (hC0 : ∀ y ∈ CT2_rem,1≤ y)
   (hBsum:w2+m * BT2.sum=d2) (hCsum:v2+vT+m * CT2_rem.sum=d2) :
   _g d2 (w2::ₘBT2.map (m * ·)) (v2::ₘvT::ₘCT2_rem.map (m * ·)) w2 v2:=by
 let br:=BT2.map (m * ·)
 let cr:=vT::ₘCT2_rem.map (m * ·)
 have hbr_ne:br≠ 0:=by
   intro h0;apply hBT2_ne;have:=congrArg Multiset.card h0;simp [br] at this;exact this
 have hcr_ne:cr≠ 0:=cons_ne_zero
 have hbr_pos : ∀ x ∈ br,0 < x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩;have hu1:=hB0 u hu;nlinarith only [hm,hu1]
 have hcr_pos : ∀ y ∈ cr,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · clear * - hvT;omega
   · rcases mem_map.mp hy' with ⟨u,hu,rfl⟩;have hu1:=hC0 u hu;nlinarith only [hm,hu1]
 have hbsum':w2+br.sum=d2:=by simp [br,_u,hBsum]
 have hcsum':v2+cr.sum=d2:=by
   simp only [cr,sum_cons,_u];clear * - hCsum;omega
 let Δ := Int.natAbs ((w2 : ℤ) - (v2 : ℤ))
 have hΔ_pos:0 < Δ := by
   dsimp [Δ];clear * - hne;omega
 let g:=(Δ ::ₘ (br+cr)).gcd;have hg_Δ : g ∣ Δ := gcd_dvd (mem_cons_self _ _)
 have hg_vT:g ∣ vT :=
   gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
 have hg_cop:Nat.Coprime g m:=_aO hg_Δ hcop;have hgΔ_le:g≤ Δ := _M hΔ_pos hg_Δ
 have hgvT_le:g≤ vT:=_M (by clear * - hvT;omega) hg_vT
 have hB_ge : ∀ x ∈ br,2 * g≤ x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_M (by have:=hB0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hC_ge : ∀ y ∈ CT2_rem.map (m * ·),2 * g≤ y:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem hy))))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_M (by have:=hC0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hB_sum_ge:BT2.card * (2 * g)≤ br.sum:=by
   have:=_a hB_ge;simpa [br] using this
 have hC_sum_ge:CT2_rem.card * (2 * g)≤ (CT2_rem.map (m * ·)).sum:=by
   have:=_a hC_ge;simpa using this
 have hgcd_le:g * (br.card+cr.card)≤ d2 - min w2 v2:=by
   have hcard:br.card+cr.card=BT2.card+CT2_rem.card+1:=by
     simp [br,cr];omega
   rw [hcard]
   have h2:2 * (d2 - min w2 v2)=br.sum+(vT+(CT2_rem.map (m * ·)).sum) + Δ := by
     have h1:cr.sum=vT+(CT2_rem.map (m * ·)).sum:=by simp [cr]
     dsimp [Δ];clear * - hbsum' hcsum' h1;omega
   nlinarith only [h2,hgΔ_le,hgvT_le,hB_sum_ge,hC_sum_ge]
 exact _aq hw2 hv2 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum' hcsum' hgcd_le

private lemma _az {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (hcr_pos : ∀ y ∈ cr,0 < y) (hcsum:v1+cr.sum=d) :
   _g d {d} (v1::ₘcr) d v1:=by
 have hd_pos:0 < d:=by clear * - hv1 hcsum;omega
 have hb_pos : ∀ x ∈ ({d}:Multiset ℕ),0 < x:=by
   intro x hx;simp at hx;omega
 have hc_pos : ∀ y ∈ v1::ₘcr,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · omega
   · exact hcr_pos y hy'
 let g:=(({d}:Multiset ℕ)+(v1::ₘcr)).gcd
 have hc_ge : ∀ y ∈ v1::ₘcr,g≤ y:=fun y hy =>
   _M (hc_pos y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
 have hsum_ge:(v1::ₘcr).card * g≤ (v1::ₘcr).sum:=_a hc_ge
 have hgcd_le:g * (({d}:Multiset ℕ).card+(v1::ₘcr).card - 1)≤ d:=by
   have hcard:({d}:Multiset ℕ).card+(v1::ₘcr).card - 1=(v1::ₘcr).card:=by simp
   have hsum:(v1::ₘcr).sum=d:=by simp [hcsum]
   rw [hcard,mul_comm];omega
 have hmt:_k d {d} (v1::ₘcr) :=
   _V (({d}:Multiset ℕ).card+(v1::ₘcr).card) rfl
     (singleton_ne_zero d) cons_ne_zero
     hb_pos hc_pos (by simp) (by simp [hcsum]) hgcd_le
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩
 have hv1_mem:v1 ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _h hv1_mem with ⟨u,hzu⟩;have hyu:oL y u=d:=_aQ hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _a2 {d p q s m r b0 c0 c_gl w1 v1 : ℕ}
   {B0 C0 B01 B02 C01 C02:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (_hp3:3≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (_hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_split:B0=B01+B02)
   (hC_split:C0=c_gl::ₘ(C01+C02))
   (hf1:B01.card+C01.card+1=p)
   (hw1_pos:1≤ w1) (hw1_lt:w1 < r+m * b0)
   (hv1_pos:1≤ v1) (hv1_lt:v1 < m * c_gl)
   (hdiff_eq:(w1 : ℤ) - (v1 : ℤ)=(m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)))
   (hT1:_g (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
     (v1::ₘC01.map (m * ·)) w1 v1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let w:=r+m * b0;let v:=r+m * c0;let w2:=w - w1;let v2:=m * c_gl - v1;let d1:=w1+m * B01.sum;let d2:=w2+m * B02.sum
 have hw2_pos:1≤ w2:=by dsimp [w2,w];omega
 have hv2_pos:1≤ v2:=by dsimp [v2];omega
 have hB01_pos : ∀ x ∈ B01,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB_split];exact mem_add.mpr (Or.inl hx))
 have hB02_pos : ∀ x ∈ B02,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB_split];exact mem_add.mpr (Or.inr hx))
 have hC01_pos : ∀ y ∈ C01,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC02_pos : ∀ y ∈ C02,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hd1_c:v1+m * C01.sum=d1:=by
   dsimp [d1]
   have hz:((v1+m * C01.sum : ℕ) : ℤ)=((w1+m * B01.sum : ℕ) : ℤ):=by
     simp only [Nat.cast_add,Nat.cast_mul];linarith only [hdiff_eq]
   exact_mod_cast hz
 have hd12:d1+d2=d:=by
   have hBs:B0.sum=B01.sum+B02.sum:=by rw [hB_split,sum_add]
   dsimp [d1,d2,w2,w]
   have hmul:m * B01.sum+m * B02.sum=m * B0.sum:=by rw [← mul_add,hBs]
   clear * - hw1_lt hBsum hmul;omega
 have hd2_c:v2+v+m * C02.sum=d2:=by
   have hCs:C0.sum=c_gl+C01.sum+C02.sum:=by
     rw [hC_split,sum_cons,sum_add];ring
   have hmul:m * C0.sum=m * c_gl+m * C01.sum+m * C02.sum:=by
     rw [hCs];ring
   dsimp [v2,v];clear * - hd12 hd1_c hCsum hmul hv1_lt;omega
 have hT2:_g d2 (w2::ₘB02.map (m * ·))
     (v2::ₘv::ₘC02.map (m * ·)) w2 v2:=by
   by_cases hB02_0:B02=0
   ·
     have hd2_eq:d2=w2:=by dsimp [d2];rw [hB02_0];simp
     have hcr_pos : ∀ y ∈ v::ₘC02.map (m * ·),0 < y:=by
       intro y hy;rcases mem_cons.mp hy with rfl | hy'
       · dsimp [v];nlinarith only [hm,hc0_pos]
       · rcases mem_map.mp hy' with ⟨u,hu,rfl⟩;have hu1:=hC02_pos u hu;nlinarith only [hm,hu1]
     have hcsum':v2+(v::ₘC02.map (m * ·)).sum=d2:=by
       simp [_u];clear * - hd2_c;omega
     have hst:=_az hv2_pos hcr_pos hcsum';simpa [hB02_0,hd2_eq] using hst
   ·

     have hdiff2:(w2 : ℤ) - (v2 : ℤ) =
         (r : ℤ)+(m : ℤ) * ((b0 : ℤ) - (c_gl : ℤ) - ((C01.sum : ℤ) - (B01.sum : ℤ))):=by
       have hw2_z:(w2 : ℤ)=(r : ℤ)+(m : ℤ) * (b0 : ℤ) - (w1 : ℤ):=by
         dsimp [w2,w];omega
       have hv2_z:(v2 : ℤ)=(m : ℤ) * (c_gl : ℤ) - (v1 : ℤ):=by
         dsimp [v2];omega
       linarith

     let K : ℤ := (b0 : ℤ) - (c_gl : ℤ) - ((C01.sum : ℤ) - (B01.sum : ℤ));have hdiff2':(w2 : ℤ) - (v2 : ℤ)=(r : ℤ)+(m : ℤ) * K:=hdiff2
     have hne_cop:w2≠ v2∧Nat.Coprime (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) m:=by
       by_cases hK:0≤ K
       · let Kn : ℕ := K.toNat;have hK_eq:K=(Kn : ℤ):=(Int.toNat_of_nonneg hK).symm
         have habs_eq:Int.natAbs ((w2 : ℤ) - (v2 : ℤ))=r+m * Kn:=by
           have:(w2 : ℤ) - (v2 : ℤ)=((r+m * Kn : ℕ) : ℤ):=by
             rw [hdiff2',hK_eq];push_cast;ring
           rw [this];exact Int.natAbs_natCast _
         refine ⟨?_,?_⟩
         · intro heq;rw [heq,sub_self] at habs_eq
           have:r+m * Kn=0:=by simpa using habs_eq.symm
           have hr_pos:1≤ r:=by
             by_contra h0;have:r=0:=by omega
             rw [this,Nat.coprime_zero_left] at hcop;omega
           omega
         · rw [habs_eq];exact _aN
             (by rw [add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]) hcop
       · let Kn : ℕ := Int.natAbs K
         have hK_eq:K = -(Kn : ℤ):=by dsimp [Kn];omega
         have h1:=_bu hm hr hcop
           (w:=r) (v:=m * Kn) (Nat.mod_eq_of_lt hr) (dvd_mul_right m Kn)
         have hdiff_eq':(w2 : ℤ) - (v2 : ℤ)=(r : ℤ) - ((m * Kn : ℕ) : ℤ):=by
           rw [hdiff2',hK_eq];push_cast;ring
         refine ⟨?_,?_⟩
         · intro heq
           have:(r : ℤ) - ((m * Kn : ℕ) : ℤ)=0:=by rw [← hdiff_eq',heq,sub_self]
           exact h1.1 (by omega)
         · rw [hdiff_eq'];exact h1.2
     exact _aS hm hw2_pos hv2_pos hne_cop.1 hne_cop.2
       hB02_0 (by dsimp [v];nlinarith only [hm,hc0_pos]) hB02_pos hC02_pos rfl hd2_c
 rcases _bF hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _by hd12;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · have hB0_c:B0.card=B01.card+B02.card:=by rw [hB_split,card_add]
   have hC0_c:C0.card=C01.card+C02.card+1:=by
     rw [hC_split,card_cons,card_add]
   have hf1':(B01.map (m * ·)).card+(C01.map (m * ·)).card+1=p:=by
     simp [hf1]
   have hf2':(B02.map (m * ·)).card+(v::ₘC02.map (m * ·)).card+1=q:=by
     simp;clear * - hcard hB0_c hC0_c hf1;omega
   have hp_le_d1:p≤ d1:=by
     have h1:B01.card≤ B01.sum:=by
       have:=_a hB01_pos;simpa using this
     have h2:C01.card≤ C01.sum:=by
       have:=_a hC01_pos;simpa using this
     have h2d1:2 * d1=w1+v1+m * B01.sum+m * C01.sum:=by
       dsimp [d1] at hd1_c ⊢;clear * - hd1_c;omega
     nlinarith only [hm,h1,h2,h2d1,hw1_pos,hv1_pos,hf1]
   have hq_le_d2:q≤ d2:=by
     have h1:B02.card≤ B02.sum:=by
       have:=_a hB02_pos;simpa using this
     have h2:C02.card≤ C02.sum:=by
       have:=_a hC02_pos;simpa using this
     have hq_eq:q=B02.card+C02.card+2:=by
       clear * - hcard hB0_c hC0_c hf1;omega
     have h2d2:2 * d2=w2+v2+v+m * B02.sum+m * C02.sum:=by
       dsimp [d2] at hd2_c ⊢;clear * - hd2_c;omega
     have hv_ge2:2≤ v:=by dsimp [v];nlinarith only [hm,hc0_pos]
     nlinarith only [hm,h1,h2,hq_eq,h2d2,hw2_pos,hv2_pos,hv_ge2]
   have hs_eq:(d1 - p)+(d2 - q)=s:=by
     clear * - hd12 hpqs hp_le_d1 hq_le_d2;omega
   rw [hfx,hf1',hf2'];simp only [← singleton_add];have hrep:=replicate_add (d1 - p) (d2 - q) (1 : ℕ);rw [hs_eq] at hrep;rw [hrep];dsimp only [d1];abel
 · rw [hfy,hB_split,map_add]
   have hw_eq:w1+w2=r+m * b0:=by dsimp [w2,w];clear * - hw1_lt;omega
   rw [hw_eq]
 · rw [hfz,hC_split,map_cons,map_add]
   have hv_eq:v1+v2=m * c_gl:=by dsimp [v2];clear * - hv1_lt;omega
   rw [hv_eq];simp only [← singleton_add];abel

private lemma _p {d p q s m r b0 c0 c_gl : ℕ}
   {B0 C0 B01 B02 C01 C02:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp3:3≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_split:B0=B01+B02)
   (hC_split:C0=c_gl::ₘ(C01+C02))
   (hf1:B01.card+C01.card+1=p)
   (hB01_ne:B01≠ 0) (hC01_ne:C01≠ 0)
   (hne:B01.sum≠ C01.sum)
   (hlo:(C01.sum : ℤ) - (B01.sum : ℤ)≤ (b0 : ℤ) - 1)
   (hhi:(B01.sum : ℤ) - (C01.sum : ℤ)≤ (c_gl : ℤ) - 1)
   (hgcd:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd *
     (B01.card+C01.card)≤ max B01.sum C01.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;omega
 have hB01_pos : ∀ x ∈ B01,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB_split];exact mem_add.mpr (Or.inl hx))
 have hC01_pos : ∀ y ∈ C01,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hcgl_pos:1≤ c_gl:=hC0_pos c_gl (by rw [hC_split];exact mem_cons_self _ _)
 have hbr_ne:B01.map (m * ·)≠ 0:=by
   intro h0;apply hB01_ne;have:=congrArg Multiset.card h0;simp at this;exact this
 have hcr_ne:C01.map (m * ·)≠ 0:=by
   intro h0;apply hC01_ne;have:=congrArg Multiset.card h0;simp at this;exact this
 have hbr_pos : ∀ x ∈ B01.map (m * ·),0 < x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩;have hu1:=hB01_pos u hu;nlinarith only [hm,hu1]
 have hcr_pos : ∀ y ∈ C01.map (m * ·),0 < y:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩;have hu1:=hC01_pos u hu;nlinarith only [hm,hu1]

 have hgcd_scale : ∀ (Δ0 : ℕ),
     ((m * Δ0)::ₘ(B01.map (m * ·)+C01.map (m * ·))).gcd =
     m * (Δ0::ₘ(B01+C01)).gcd:=by
   intro Δ0
   have h1:(m * Δ0)::ₘ(B01.map (m * ·)+C01.map (m * ·)) =
       (Δ0::ₘ(B01+C01)).map (m * ·):=by simp [map_add]
   rw [h1];set S := Δ0::ₘ(B01+C01);apply Nat.dvd_antisymm
   · have hdvd_m : ∀ x ∈ S.map (m * ·),m ∣ x:=by
       intro x hx;rcases mem_map.mp hx with ⟨u,_,rfl⟩;exact dvd_mul_right m u
     have hm_dvd_g:m ∣ (S.map (m * ·)).gcd:=Multiset.dvd_gcd.mpr hdvd_m
     rcases hm_dvd_g with ⟨q0,hq0⟩;rw [hq0];apply Nat.mul_dvd_mul_left m;apply Multiset.dvd_gcd.mpr;intro u hu;have hmu:m * q0 ∣ m * u:=hq0 ▸ gcd_dvd (mem_map_of_mem _ hu)
     exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hmu
   · apply Multiset.dvd_gcd.mpr;intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩;exact Nat.mul_dvd_mul_left m (gcd_dvd hu)
 by_cases hlt:B01.sum < C01.sum
 ·
   let Δ0:=C01.sum - B01.sum;let w1:=1+m * Δ0;let v1:=1
   have hΔ0_pos:1≤ Δ0:=by dsimp [Δ0];omega
   have hw1_lt:w1 < r+m * b0:=by
     have h1 : Δ0+1≤ b0:=by dsimp [Δ0];clear * - hlo hb0_pos hlt;omega
     dsimp [w1];nlinarith only [hm,hr_pos,h1]
   have hv1_lt:v1 < m * c_gl:=by dsimp [v1];nlinarith only [hm,hcgl_pos]
   have hdiff_eq:(w1 : ℤ) - (v1 : ℤ)=(m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)):=by
     have hΔz:(Δ0 : ℤ)=(C01.sum : ℤ) - (B01.sum : ℤ):=by dsimp [Δ0];clear * - hlt;omega
     have hw1z:(w1 : ℤ)=1+(m : ℤ) * (Δ0 : ℤ):=by
       change ((1+m * Δ0 : ℕ) : ℤ)=_;simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
     have hv1z:(v1 : ℤ)=1:=rfl;rw [hw1z,hv1z,hΔz];ring
   have hT1:_g (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
       (v1::ₘC01.map (m * ·)) w1 v1:=by
     apply _aq (by dsimp [w1];omega) (by dsimp [v1];omega)
       (by dsimp [w1,v1];nlinarith only [hm,hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
       (by simp [_u])
     · simp only [_u];dsimp [w1,v1,Δ0]
       have:m * (C01.sum - B01.sum)+m * B01.sum=m * C01.sum:=by
         rw [← mul_add,Nat.sub_add_cancel (by omega)]
       omega
     · have habs1:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=m * Δ0:=by
         dsimp [w1,v1,Δ0];omega
       have habs2:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)) = Δ0:=by
         dsimp [Δ0];omega
       rw [habs1,hgcd_scale Δ0,← habs2];simp only [card_map]
       have hmin:min w1 v1=1:=by dsimp [w1,v1];omega
       rw [hmin]
       have hmax:max B01.sum C01.sum=C01.sum:=max_eq_right (by omega)
       rw [hmax] at hgcd
       have hd1_sub:w1+m * B01.sum - 1=m * C01.sum:=by
         dsimp [w1,Δ0]
         have:m * (C01.sum - B01.sum)+m * B01.sum=m * C01.sum:=by
           rw [← mul_add,Nat.sub_add_cancel (by omega)]
         omega
       rw [hd1_sub,mul_assoc];exact Nat.mul_le_mul_left m hgcd
   exact _a2 hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hB_split hC_split hf1 (by dsimp [w1];omega) hw1_lt
     (by dsimp [v1];omega) hv1_lt hdiff_eq hT1
 ·
   have hgt:C01.sum < B01.sum:=by omega
   let Δ0:=B01.sum - C01.sum;let w1:=1;let v1:=1+m * Δ0
   have hΔ0_pos:1≤ Δ0:=by dsimp [Δ0];omega
   have hw1_lt:w1 < r+m * b0:=by dsimp [w1];nlinarith only [hm,hr_pos,hb0_pos]
   have hv1_lt:v1 < m * c_gl:=by
     have h1 : Δ0+1≤ c_gl:=by dsimp [Δ0];clear * - hhi hcgl_pos hgt;omega
     dsimp [v1];nlinarith only [hm,h1]
   have hdiff_eq:(w1 : ℤ) - (v1 : ℤ)=(m : ℤ) * ((C01.sum : ℤ) - (B01.sum : ℤ)):=by
     have hΔz:(Δ0 : ℤ)=(B01.sum : ℤ) - (C01.sum : ℤ):=by dsimp [Δ0];clear * - hgt;omega
     have hw1z:(w1 : ℤ)=1:=rfl
     have hv1z:(v1 : ℤ)=1+(m : ℤ) * (Δ0 : ℤ):=by
       change ((1+m * Δ0 : ℕ) : ℤ)=_;simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
     rw [hw1z,hv1z,hΔz];ring
   have hT1:_g (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
       (v1::ₘC01.map (m * ·)) w1 v1:=by
     apply _aq (by dsimp [w1];omega) (by dsimp [v1];omega)
       (by dsimp [w1,v1];nlinarith only [hm,hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
       (by simp [_u])
     · simp only [_u];dsimp [w1,v1,Δ0]
       have:m * (B01.sum - C01.sum)+m * C01.sum=m * B01.sum:=by
         rw [← mul_add,Nat.sub_add_cancel (by omega)]
       omega
     · have habs1:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=m * Δ0:=by
         dsimp [w1,v1,Δ0];omega
       have habs2:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)) = Δ0:=by
         dsimp [Δ0];omega
       rw [habs1,hgcd_scale Δ0,← habs2];simp only [card_map]
       have hmin:min w1 v1=1:=by dsimp [w1,v1];omega
       rw [hmin]
       have hmax:max B01.sum C01.sum=B01.sum:=max_eq_left (by omega)
       rw [hmax] at hgcd
       have hd1_sub:w1+m * B01.sum - 1=m * B01.sum:=by dsimp [w1];omega
       rw [hd1_sub,mul_assoc];exact Nat.mul_le_mul_left m hgcd
   exact _a2 hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hB_split hC_split hf1 (by dsimp [w1];omega) hw1_lt
     (by dsimp [v1];omega) hv1_lt hdiff_eq hT1

private lemma _J {d p q s m r b0 c0 c_gl : ℕ}
   {B0 C0 C01 C02:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp3:3≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hC_split:C0=c_gl::ₘ(C01+C02))
   (hC01_card:C01.card=p - 1)
   (hC01_le:C01.sum≤ b0 - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;omega
 have hcgl_pos:1≤ c_gl:=hC0_pos c_gl (by rw [hC_split];exact mem_cons_self _ _)
 let w1:=1+m * C01.sum;let v1:=1
 have hC01_lt:C01.sum+1≤ b0:=by clear * - hC01_le hb0_pos;omega
 have hw1_lt:w1 < r+m * b0:=by dsimp [w1];nlinarith only [hm,hr_pos,hC01_lt]
 have hv1_lt:v1 < m * c_gl:=by dsimp [v1];nlinarith only [hm,hcgl_pos]
 have hT1:_g (w1+m * (0:Multiset ℕ).sum)
     (w1::ₘ(0:Multiset ℕ).map (m * ·)) (v1::ₘC01.map (m * ·)) w1 v1:=by
   have hcr_pos : ∀ y ∈ C01.map (m * ·),0 < y:=by
     intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
     have hu1:=hC0_pos u (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hu)))
     nlinarith only [hm,hu1]
   have hst:=_az (d:=w1) (v1:=1) (cr:=C01.map (m * ·))
     (by omega) hcr_pos (by simp [w1,_u])
   simpa [v1] using hst
 exact _a2 hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard (by simp:B0=0+B0) hC_split (by simp [hC01_card];omega)
   (by dsimp [w1];omega) hw1_lt (by dsimp [v1];omega) hv1_lt
   (by dsimp [w1,v1];simp) hT1

private lemma _bJ {d p q s m r b0 c0 c_gl : ℕ}
   {B0 C0 B01 B02 C02:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp3:3≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_split:B0=B01+B02)
   (hC_split:C0=c_gl::ₘC02)
   (hB01_card:B01.card=p - 1)
   (hB01_le:B01.sum≤ c_gl - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;omega
 let w1:=1;let v1:=1+m * B01.sum
 have hw1_lt:w1 < r+m * b0:=by dsimp [w1];nlinarith only [hm,hr_pos,hb0_pos]
 have hv1_lt:v1 < m * c_gl:=by
   have hcgl_pos:1≤ c_gl:=hC0_pos c_gl (by rw [hC_split];exact mem_cons_self _ _)
   have hB01_lt:B01.sum+1≤ c_gl:=by clear * - hB01_le hcgl_pos;omega
   dsimp [v1];nlinarith only [hm,hB01_lt]
 have hT1:_g (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
     (v1::ₘ(0:Multiset ℕ).map (m * ·)) w1 v1:=by
   have hbr_pos : ∀ x ∈ B01.map (m * ·),0 < x:=by
     intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
     have hu1:=hB0_pos u (by rw [hB_split];exact mem_add.mpr (Or.inl hu))
     nlinarith only [hm,hu1]
   have hst:=_bD (_az (d:=v1) (v1:=1) (cr:=B01.map (m * ·))
     (by omega) hbr_pos (by simp [v1,_u]))
   simpa [w1,v1] using hst
 exact _a2 hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard hB_split (by simpa using hC_split:C0=c_gl::ₘ(0+C02))
   (by simp [hB01_card];omega) (by dsimp [w1];omega) hw1_lt
   (by dsimp [v1];omega) hv1_lt (by dsimp [w1,v1];simp) hT1

private lemma _ak {d p q s m r b0 c0 c_gl x_star : ℕ}
   {B0 C0 B01 B02 C01 C02:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp3:3≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_split:B0=B01+B02)
   (hC_split:C0=c_gl::ₘ(C01+C02))
   (hf1:B01.card+C01.card+1=p)
   (hB01_ne:B01≠ 0)
   (heq:B01.sum=C01.sum)
   (hx_mem:x_star ∈ B01+C01)
   (hx_b0:x_star≤ b0 - 1) (hx_cgl:x_star≤ c_gl - 1)
   (hmt:_k (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·))) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;omega
 have hB01_pos : ∀ x ∈ B01,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB_split];exact mem_add.mpr (Or.inl hx))
 have hC01_pos : ∀ y ∈ C01,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hx_pos:1≤ x_star:=by
   rcases mem_add.mp hx_mem with h1 | h2
   · exact hB01_pos x_star h1
   · exact hC01_pos x_star h2
 have hcgl_pos:1≤ c_gl:=hC0_pos c_gl (by rw [hC_split];exact mem_cons_self _ _)
 have hd0_pos:1≤ m * B01.sum:=by
   rcases exists_mem_of_ne_zero hB01_ne with ⟨u,hu⟩;have h1:u≤ B01.sum:=le_sum_of_mem hu;have h2:=hB01_pos u hu;nlinarith only [hm,h1,h2]
 let t:=m * x_star
 have ht1:1≤ t:=by dsimp [t];nlinarith only [hm,hx_pos]
 have hx_lt_b0:x_star+1≤ b0:=by clear * - hx_b0 hb0_pos;omega
 have hx_lt_cgl:x_star+1≤ c_gl:=by clear * - hx_cgl hcgl_pos;omega
 have hw1_lt:t+1 < r+m * b0:=by dsimp [t];nlinarith only [hm,hr_pos,hx_lt_b0]
 have hv1_lt:t+1 < m * c_gl:=by dsimp [t];nlinarith only [hm,hx_lt_cgl]
 have hT1_raw:_g (m * B01.sum+t+1)
     ((t+1)::ₘB01.map (m * ·)) ((t+1)::ₘC01.map (m * ·)) (t+1) (t+1):=by
   rcases mem_add.mp hx_mem with h1 | h2
   · exact _b9 ht1 hd0_pos (mem_map_of_mem _ h1) hmt
   · exact _aw ht1 hd0_pos (mem_map_of_mem _ h2) hmt
 have hT1:_g ((t+1)+m * B01.sum)
     ((t+1)::ₘB01.map (m * ·)) ((t+1)::ₘC01.map (m * ·)) (t+1) (t+1) :=
   _b0 (by omega) hT1_raw
 exact _a2 hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard hB_split hC_split hf1 (by omega) hw1_lt (by omega) hv1_lt
   (by simp [heq]) hT1

private lemma _ab {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) :
   (L:Multiset ℕ).sort (· ≤ ·)=L :=
 List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (pairwise_sort _ _) hsort (Multiset.coe_eq_coe.mp (sort_eq (L:Multiset ℕ) (· ≤ ·)))

private lemma _m {B01 C01:Multiset ℕ} {r1 r2 : ℕ}
   (hge2 : ∀ x ∈ B01+C01,2≤ x)
   (hr1:r1 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01))
   (hr2:r2 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B01+C01) :
   ((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd *
     (B01.card+C01.card)≤ max B01.sum C01.sum:=by
 let S:=(Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01);set g:=S.gcd
 by_cases hg1:g≤ 1
 · have hsum:(B01+C01).card * 2≤ (B01+C01).sum:=_a hge2;simp only [card_add,sum_add] at hsum
   have hmax:B01.sum+C01.sum≤ 2 * max B01.sum C01.sum:=by
     rcases le_total B01.sum C01.sum with h | h
     · rw [max_eq_right h];clear * - h;omega
     · rw [max_eq_left h];clear * - h;omega
   nlinarith only [hg1,hsum,hmax]
 · have hg2:2≤ g:=by clear * - hg1;omega
   have hg_not_mem:g ∉ B01+C01 :=
     hnodiv g hg2 (gcd_dvd hr1) (gcd_dvd hr2)
   have hge_2g : ∀ x ∈ B01+C01,2 * g≤ x:=by
     intro x hx;have hdvd:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);rcases hdvd with ⟨k,rfl⟩
     have hk0:k≠ 0:=by intro hk;rw [hk,mul_zero] at hx;have:=hge2 0 hx;omega
     have hk1:k≠ 1:=by intro hk;rw [hk,mul_one] at hx;exact hg_not_mem hx
     have hk2:2≤ k:=by clear * - hk0 hk1;omega
     nlinarith only [hk2,hg2]
   have hsum:(B01+C01).card * (2 * g)≤ (B01+C01).sum:=_a hge_2g;simp only [card_add,sum_add] at hsum
   have hmax:B01.sum+C01.sum≤ 2 * max B01.sum C01.sum:=by
     rcases le_total B01.sum C01.sum with h | h
     · rw [max_eq_right h];clear * - h;omega
     · rw [max_eq_left h];clear * - h;omega
   nlinarith only [hsum,hmax]

private lemma _b4 (c : ℕ) (_hc:1≤ c) :
   ∀ (n : ℕ) (M:Multiset (ℕ × ℕ)) (cur : ℕ),
     M.card=n→ cur < c →
     (∀ p ∈ M,1≤ p.1) →
     (∀ p ∈ M,∀ q ∈ M,p.1≤ q.1+c) →
     (M.map Prod.fst).sum=n * c+cur →
     ∃ L:List (ℕ × ℕ),(L:Multiset (ℕ × ℕ))=M∧L.length=n ∧
       ∀ i:Fin L.length,
         let Sprev : ℤ := ∑ j:Fin L.length,
           if j.val < i.val then (c : ℤ) - ((L[j.val]).1 : ℤ) else 0
         let Scur : ℤ := Sprev+((c : ℤ) - ((L[i.val]).1 : ℤ))
         0≤ (cur : ℤ)+Scur∧(cur : ℤ)+Sprev≤ ((L[i.val]).1 : ℤ) - 1:=by
 intro n
 induction n with
 | zero =>
   intro M cur hcard _ _ _ _;have hM0:M=0:=Multiset.card_eq_zero.mp hcard
   refine ⟨[],by simp [hM0],rfl,fun i => Fin.elim0 i⟩
 | succ n ih =>
   intro M cur hcard hcur hpos hsp hsum
   have hM_ne:M≠ 0:=card_pos.mp (by clear * - hcard;omega)
   have hpick : ∃ p0 ∈ M,
       0≤ (cur : ℤ)+((c : ℤ) - (p0.1 : ℤ)) ∧
       cur+1≤ p0.1 ∧
       cur+c - p0.1 < c:=by
     by_cases hex : ∃ p ∈ M,c < p.1∧p.1≤ c+cur
     · rcases hex with ⟨p0,hp0,hgt,hle⟩
       refine ⟨p0,hp0,by clear * - hgt hle;omega,
         by clear * - hcur hgt;omega,by clear * - hcur hgt hle;omega⟩
     · have hmin_ex:=_a6 (s:=M.map Prod.fst)
         (by intro h0;apply hM_ne;have:=congrArg Multiset.card h0;simp at this;exact this)
       rcases hmin_ex with ⟨x0,hx0_mem,hx0_min⟩;rcases mem_map.mp hx0_mem with ⟨p0,hp0_mem,rfl⟩
       have hp0_le_c:p0.1≤ c:=by
         by_contra hgt
         have hall : ∀ x ∈ M.map Prod.fst,c+cur+1≤ x:=by
           intro x hx;rcases mem_map.mp hx with ⟨q,hq,rfl⟩;have hq_ge:p0.1≤ q.1:=hx0_min q.1 (mem_map_of_mem _ hq)
           have hq_gt:c < q.1:=by clear * - hgt hq_ge;omega
           by_contra hle;exact hex ⟨q,hq,hq_gt,by clear * - hle;omega⟩
         have hge:=_a hall;simp only [card_map,hcard] at hge;nlinarith only [hge,hsum,hcur]
       have hcur_lt_p0:cur < p0.1:=by
         by_contra hle
         have hp0_1:1≤ p0.1:=hpos p0 hp0_mem
         have hcur1:1≤ cur:=by clear * - hle hp0_1;omega
         have hex_gt : ∃ q ∈ M,c < q.1:=by
           by_contra hno
           have hall : ∀ x ∈ M.map Prod.fst,x≤ c:=by
             intro x hx;rcases mem_map.mp hx with ⟨q,hq,rfl⟩
             by_contra hgt;exact hno ⟨q,hq,by clear * - hgt;omega⟩
           have hle_sum:=_as hall;simp only [card_map,hcard] at hle_sum;clear * - hle_sum hsum hcur1;omega
         rcases hex_gt with ⟨q,hq_mem,hq_gt⟩
         have hq_big:c+cur < q.1:=by
           by_contra hq_le;exact hex ⟨q,hq_mem,hq_gt,by clear * - hq_le;omega⟩
         have hq_sp:=hsp q hq_mem p0 hp0_mem;clear * - hle hq_big hq_sp;omega
       refine ⟨p0,hp0_mem,by clear * - hp0_le_c;omega,
         by clear * - hcur_lt_p0;omega,by clear * - hcur_lt_p0 hp0_le_c;omega⟩
   rcases hpick with ⟨p0,hp0_mem,hstep0,hcur_lt_p0,hcur'_lt⟩;let M':=M.erase p0;let cur':=cur+c - p0.1;have hM'_eq:M=p0::ₘM':=(cons_erase hp0_mem).symm
   have hM'_card:M'.card=n:=by
     have:=congrArg Multiset.card hM'_eq;rw [hcard,card_cons] at this;clear * - this;omega
   have hM'_sum:(M'.map Prod.fst).sum=n * c+cur':=by
     have h1:(M.map Prod.fst).sum=p0.1+(M'.map Prod.fst).sum:=by
       rw [hM'_eq,map_cons,sum_cons]
     have h2:(n+1) * c=n * c+c:=by ring
     dsimp [cur'];clear * - h1 h2 hsum hstep0;omega
   have hM'_pos : ∀ p ∈ M',1≤ p.1:=fun p hp => hpos p (mem_of_mem_erase hp)
   have hM'_sp : ∀ p ∈ M',∀ q ∈ M',p.1≤ q.1+c:=fun p hp q hq =>
     hsp p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
   rcases ih M' cur' hM'_card hcur'_lt hM'_pos hM'_sp hM'_sum with ⟨L',hL'_ms,hL'_len,hL'_pref⟩
   refine ⟨p0 :: L',?_,by simp [hL'_len],?_⟩
   · rw [← Multiset.cons_coe,hL'_ms,← hM'_eq]
   · intro i
     by_cases hi0:i.val=0
     · have hprev:(∑ j:Fin (p0 :: L').length,
           if j.val < i.val then (c : ℤ) - (((p0 :: L')[j.val]).1 : ℤ) else 0)=0:=by
         apply Finset.sum_eq_zero;intro j _;rw [if_neg (by clear * - hi0;omega)]
       dsimp only;rw [hprev,add_zero,zero_add]
       have hget0:(p0 :: L')[i.val]=p0:=by simp [hi0]
       rw [hget0]
       exact ⟨hstep0,by clear * - hcur_lt_p0;omega⟩
     · let i':Fin L'.length:=⟨i.val - 1,by have:=i.isLt;simp at this;clear * - this hi0;omega⟩
       have hprev_eq:(∑ j:Fin (p0 :: L').length,
           if j.val < i.val then (c : ℤ) - (((p0 :: L')[j.val]).1 : ℤ) else 0) =
           ((c : ℤ) - (p0.1 : ℤ))+(∑ j:Fin L'.length,
             if j.val < i'.val then (c : ℤ) - ((L'[j.val]).1 : ℤ) else 0):=by
         change (∑ j:Fin (L'.length+1),
           if j.val < i.val then (c : ℤ) - (((p0 :: L')[j.val]).1 : ℤ) else 0)=_
         rw [Fin.sum_univ_succ]
         have h0:(0:Fin (L'.length+1)).val < i.val:=by simp only [Fin.val_zero];clear * - hi0;omega
         rw [if_pos h0]
         congr 1
         apply sum_congr rfl;intro j _
         have hiff:j.succ.val < i.val↔j.val < i'.val:=by
           simp [i'];clear * - hi0;omega
         by_cases hj:j.val < i'.val
         · rw [if_pos (hiff.mpr hj),if_pos hj];rfl
         · rw [if_neg (fun h => hj (hiff.mp h)),if_neg hj]
       have hcur'_z:(cur' : ℤ)=(cur : ℤ)+((c : ℤ) - (p0.1 : ℤ)):=by
         dsimp [cur'];clear * - hstep0;omega
       have hget:(p0 :: L')[i.val]=L'[i'.val]:=by
         have hi_eq:i.val=i'.val+1:=by dsimp [i'];clear * - hi0;omega
         simp only [hi_eq,List.getElem_cons_succ]
       dsimp only;rw [hprev_eq,hget];have hih:=hL'_pref i';dsimp only at hih;rw [hcur'_z] at hih
       constructor <;> linarith only [hih.1,hih.2]

private lemma _bs {d p q s m r b0 c0 c w_c : ℕ}
   {B0 C0 B01 B0_rem C0_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (_hc0_pos:1≤ c0) (hc_pos:1≤ c)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (Y_base:List ℕ) (hk2:2≤ Y_base.length)
   (hY_pos : ∀ x ∈ Y_base,1≤ x)
   (hY_sum:Y_base.sum=Y_base.length * c)
   (hpref : ∀ i:Fin Y_base.length,
     let Qprev : ℤ := ∑ j:Fin Y_base.length,
       if j.val < i.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((c : ℤ) - (Y_base[i.val] : ℤ))
     0≤ Qcur∧Qprev≤ (Y_base[i.val] : ℤ) - 1)
   (r1:Fin Y_base.length→ ℕ)
   (hr1_sum:(∑ i:Fin Y_base.length,r1 i)=p - Y_base.length)
   (hkp:Y_base.length≤ p)
   (hwc_eq:w_c=Y_base[0]'(by clear * - hk2;omega)+r1 ⟨0,by clear * - hk2;omega⟩ * c)
   (hwc_le:w_c≤ b0)
   (hB0_eq:B0=B01+B0_rem)
   (hB01_eq:w_c::ₘB01=ofList (ofFn fun i:Fin Y_base.length => Y_base[i.val]+r1 i * c))
   (hC0_eq:C0=Multiset.replicate p c+C0_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;clear * - hcop hm;omega
 let k:=Y_base.length
 let Ym:=Y_base.map (m * ·)
 let Zm:=List.replicate k (m * c)
 have hYm_len:Ym.length=k:=by simp [Ym,k]
 have hZm_len:Zm.length=Ym.length:=by simp [Zm,hYm_len]
 have hYm_sum:Ym.sum=m * (k * c):=by
   have hgen : ∀ L:List ℕ,(L.map (m * ·)).sum=m * L.sum:=by
     intro L;induction L with
     | nil => simp
     | cons a l ih => simp [ih,mul_add]
   rw [show Ym.sum=m * Y_base.sum from hgen Y_base,hY_sum]
 have hZm_sum:Zm.sum=m * (k * c):=by simp [Zm];ring
 have hYm_ge2 : ∀ x ∈ Ym,2≤ x:=by
   intro x hx;rcases List.mem_map.mp hx with ⟨u,hu,rfl⟩;have:=hY_pos u hu;nlinarith only [hm,this]
 have hZm_ge2 : ∀ y ∈ Zm,2≤ y:=by
   intro y hy;simp only [Zm,List.mem_replicate] at hy;nlinarith only [hm,hc_pos,hy.2]
 have hpref_m : ∀ i:Fin Ym.length,
     let Qprev : ℤ := ∑ j:Fin Ym.length,
       if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Zm[i.val]'(by omega) : ℤ) - (Ym[i.val] : ℤ))
     0≤ (0 : ℤ)+Qcur∧(0 : ℤ)+Qprev≤ (Ym[i.val] : ℤ) - 2:=by
   intro i
   let i0:Fin k:=⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
   have hp0:=hpref i0;dsimp only at hp0 ⊢
   have hq_eq:(∑ j:Fin Ym.length,
       if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0) =
       (m : ℤ) * (∑ j:Fin k,
         if j.val < i0.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0):=by
     rw [Finset.mul_sum]
     refine Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun j _ => ?_)
     simp only [finCongr_apply,Fin.val_cast,i0]
     by_cases hj:j.val < i.val
     · rw [if_pos hj,if_pos hj]
       have hZj:Zm[j.val]'(by omega)=m * c:=by simp [Zm]
       have hYj:Ym[j.val]=m * Y_base[j.val]'(by clear * - j hYm_len;omega):=by
         simp [Ym]
       rw [hZj,hYj];simp only [Nat.cast_mul];ring
     · rw [if_neg hj,if_neg hj,mul_zero]
   have hZi:Zm[i.val]'(by omega)=m * c:=by simp [Zm]
   have hYi:Ym[i.val]=m * Y_base[i0.val]:=by simp [Ym,i0]
   rw [hq_eq,hZi,hYi,zero_add,zero_add];simp only [Nat.cast_mul]
   have hmz:(2 : ℤ)≤ (m : ℤ):=by exact_mod_cast hm
   constructor
   · nlinarith only [hmz,hp0.1]
   · nlinarith only [hmz,hp0.2]
 rcases _bL Ym Zm (by rw [hYm_len];exact hk2) hZm_len hYm_ge2 hZm_ge2
   (by rw [hYm_sum,hZm_sum]) 0 (le_refl 0) hpref_m with
   ⟨x₁,y₁,z₁,uE₁,uO₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy₁,hz₁,hx₁,hyd₁,hzd₁,hxsc₁⟩

 let Y_deg:Fin Ym.length→ ℕ := fun i => Ym[i.val]
 let Z_deg:Fin Ym.length→ ℕ := fun i => Zm[i.val]'(by omega)
 let r1':Fin Ym.length→ ℕ := fun i => r1 ⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
 have hfy₁':fullCycleType y₁ = ofList (ofFn Y_deg)+0:=by
   rw [add_zero,hfy₁];congr 1;exact (List.ofFn_getElem (xs:=Ym)).symm
 have hfz₁':fullCycleType z₁ = ofList (ofFn Z_deg)+0:=by
   rw [add_zero,hfz₁];congr 1
   apply ext_getElem (by simp [hZm_len])
   intro j h1 h2;simp [Z_deg]
 have hmc1:1≤ m * c:=by nlinarith only [hm,hc_pos]
 rcases _bB (by rw [hYm_len];exact hk2) hmc1 x₁ y₁ z₁ uE₁ uO₁
   hxyz₁ htr₁ hfx₁ hfy₁' hfz₁' hy₁ hz₁ hx₁ hyd₁ hzd₁ hxsc₁ r1' (fun _ => 0) with
   ⟨x₂,y₂,z₂,uE₂,_,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy₂,_,hx₂,_,_,_⟩
 have hT1_eq:(∑ i:Fin Ym.length,r1' i)=p - k:=by
   rw [← hr1_sum]
   exact Finset.sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun j _ => by simp only [r1',finCongr_apply];rfl)
 have hT2_eq:(∑ _i:Fin Ym.length,(0 : ℕ))=0:=by simp
 let i0':Fin Ym.length:=⟨0,by clear * - hk2 hYm_len;omega⟩
 have hy2_0:oL y₂ (uE₂ i0')=m * w_c:=by
   have h1:=(hy₂ i0').1;dsimp only [Y_deg,r1',i0',Ym] at h1;rw [h1,hwc_eq];simp only [List.getElem_map];ring
 have hxy2_0:oL x₂ (y₂ (uE₂ i0'))=k:=by
   have h1:=(hx₂ i0').2.1
   have h2:Ym.length+(∑ _i:Fin Ym.length,(0 : ℕ))=k:=by simp [hYm_len]
   exact h1.trans h2
 have hfx₂':fullCycleType x₂ = p::ₘk ::ₘ
     Multiset.replicate (Ym.sum - 2 * k+(p - k) * (m * c - 1)) 1:=by
   have h1:Ym.length + ∑ i:Fin Ym.length,r1' i=p:=by
     rw [hT1_eq,hYm_len,Nat.add_sub_cancel' hkp]
   have h2:Ym.length + ∑ _i:Fin Ym.length,(0 : ℕ)=k:=by simp [hYm_len]
   have h3:Ym.sum - 2 * Ym.length+((∑ i:Fin Ym.length,r1' i) + ∑ _i:Fin Ym.length,(0 : ℕ)) * (m * c - 1) =
       Ym.sum - 2 * k+(p - k) * (m * c - 1):=by
     rw [hT1_eq,hT2_eq,add_zero,hYm_len]
   exact hfx₂.trans (by rw [h1,h2,h3])
 have hfy₂':fullCycleType y₂ = (m * w_c)::ₘB01.map (m * ·):=by
   rw [hfy₂,add_zero]
   have h1:ofFn (fun i:Fin Ym.length => Y_deg i+(r1' i+0) * (m * c)) =
       (ofFn fun i:Fin Y_base.length => Y_base[i.val]+r1 i * c).map (m * ·):=by
     apply ext_getElem (by simp [hYm_len,k])
     intro j h1 h2;simp only [List.getElem_ofFn,List.getElem_map,Y_deg,r1',Ym];ring
   rw [h1,← map_coe,← hB01_eq,map_cons]
 have hfz₂':fullCycleType z₂ = Multiset.replicate p (m * c):=by
   rw [hfz₂,add_zero,hT1_eq,hT2_eq,add_zero]
   have h1:ofList (ofFn Z_deg)=Multiset.replicate k (m * c):=by
     have:ofFn Z_deg=Zm:=by
       apply ext_getElem (by simp [hZm_len])
       intro j h1 h2;simp [Z_deg]
     rw [this];dsimp [Zm];exact coe_replicate k (m * c)
   rw [h1,← replicate_add,Nat.add_sub_cancel' hkp]

 let wT:=r+m * (b0 - w_c);let vT:=r+m * c0;let d2:=wT+m * B0_rem.sum
 have hwT_pos:1≤ wT:=by dsimp [wT];clear * - hr_pos;omega
 have hwT_mod:wT % m=r:=by
   dsimp [wT];rw [add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
 have hvT_pos:1≤ vT:=by dsimp [vT];clear * - hr_pos;omega
 have hBrem_pos : ∀ x ∈ B0_rem,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB0_eq];exact mem_add.mpr (Or.inr hx))
 have hCrem_pos : ∀ y ∈ C0_rem,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC0_eq];exact mem_add.mpr (Or.inr hy))
 have hB01_sum_eq:w_c+B01.sum=p * c:=by
   have h1:=congrArg Multiset.sum hB01_eq;simp only [sum_cons,sum_coe] at h1;rw [h1,sum_ofFn,Finset.sum_add_distrib,← Finset.sum_mul,hr1_sum]
   have h2:(∑ i:Fin k,Y_base[i.val])=Y_base.sum:=by
     rw [← sum_ofFn,List.ofFn_getElem]
   rw [h2,hY_sum,← add_mul,Nat.add_sub_cancel' hkp]
 have hd2_c:vT+m * C0_rem.sum=d2:=by
   have hBs:B0.sum=B01.sum+B0_rem.sum:=by rw [hB0_eq,sum_add]
   have hCs:C0.sum=p * c+C0_rem.sum:=by rw [hC0_eq,sum_add,sum_replicate,smul_eq_mul]
   have hmul_b:m * (b0 - w_c)+m * w_c=m * b0:=by
     rw [← mul_add,Nat.sub_add_cancel hwc_le]
   have hmul1:m * w_c+m * B01.sum=m * (p * c):=by rw [← mul_add,hB01_sum_eq]
   have hmul2:m * B0.sum=m * B01.sum+m * B0_rem.sum:=by rw [hBs,mul_add]
   have hmul3:m * C0.sum=m * (p * c)+m * C0_rem.sum:=by rw [hCs,mul_add]
   dsimp [d2,wT,vT];clear * - hBsum hCsum hmul_b hmul1 hmul2 hmul3;omega
 have hT:_k d2 (wT::ₘB0_rem.map (m * ·)) (vT::ₘC0_rem.map (m * ·)) :=
   _bg hm hcop hwT_pos hwT_mod hvT_pos hBrem_pos hCrem_pos rfl hd2_c
 rcases _am x₂ y₂ z₂ (uE₂ i0') hxyz₂ htr₂ hfx₂' hfy₂' hfz₂'
   hy2_0 hxy2_0 hT with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 have hd_eq:(Ym.sum+((∑ i:Fin Ym.length,r1' i)+(∑ _i:Fin Ym.length,0)) * (m * c))+d2=d:=by
   rw [hYm_sum,hT1_eq,hT2_eq,add_zero]
   have h1:m * (k * c)+(p - k) * (m * c)=m * (p * c):=by
     have:m * (k * c)+(p - k) * (m * c)=(k+(p - k)) * (m * c):=by ring
     rw [this,Nat.add_sub_cancel' hkp];ring
   rw [h1,← hd2_c]
   have hCs:C0.sum=p * c+C0_rem.sum:=by rw [hC0_eq,sum_add,sum_replicate,smul_eq_mul]
   have hmul3:m * C0.sum=m * (p * c)+m * C0_rem.sum:=by rw [hCs,mul_add]
   dsimp [vT];clear * - hCsum hmul3;omega
 apply _by hd_eq;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · have hk2':2≤ k:=hk2
   have hB01_c:B01.card=k - 1:=by
     have:=congrArg Multiset.card hB01_eq;simp at this;clear * - this hk2';omega
   have hB0_c:B0.card=(k - 1)+B0_rem.card:=by rw [hB0_eq,card_add,hB01_c]
   have hC0_c:C0.card=p+C0_rem.card:=by rw [hC0_eq,card_add,card_replicate]
   have hq_eq:k+((B0_rem.map (m * ·)).card+(vT::ₘC0_rem.map (m * ·)).card)=q:=by
     simp only [card_cons,card_map];clear * - hcard hB0_c hC0_c hk2';omega
   have hs_eq:(Ym.sum - 2 * k+(p - k) * (m * c - 1)) +
       (d2 - ((B0_rem.map (m * ·)).card+(vT::ₘC0_rem.map (m * ·)).card))=s:=by
     have hxsum:=_X x
     rw [hfx,hq_eq,sum_cons,sum_cons,sum_replicate,smul_eq_mul,
       mul_one,hd_eq] at hxsum
     clear * - hxsum hpqs;omega
   rw [hfx,hq_eq,hs_eq]
 · rw [hfy,hB0_eq,map_add]
   have hw_merge:m * w_c+wT=r+m * b0:=by
     dsimp [wT]
     have:m * w_c+m * (b0 - w_c)=m * b0:=by rw [← mul_add,Nat.add_sub_cancel' hwc_le]
     clear * - this;omega
   rw [hw_merge]
 · rw [hfz,hC0_eq,map_add,Multiset.map_replicate];simp only [vT,← singleton_add];abel

private lemma _bC {p c q0 w_c : ℕ} {B01_L:List ℕ}
   (hc2:2≤ c) (hq0_ge1:1≤ q0) (hq0_le_p1:q0≤ p - 1) (hp4:4≤ p)
   (hB01_len:B01_L.length=q0)
   (hB01_ge : ∀ x ∈ B01_L,c≤ x)
   (hwc_pos:1≤ w_c) (hsum_pc:w_c+B01_L.sum=p * c) :
   ∃ (Y_base:List ℕ) (r1:Fin Y_base.length→ ℕ) (hY_len:Y_base.length=q0+1),
     (∀ x ∈ Y_base,1≤ x) ∧
     Y_base.sum=Y_base.length * c ∧
     (∀ i:Fin Y_base.length,
       let Qprev : ℤ := ∑ j:Fin Y_base.length,
         if j.val < i.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0
       let Qcur : ℤ := Qprev+((c : ℤ) - (Y_base[i.val] : ℤ))
       0≤ Qcur∧Qprev≤ (Y_base[i.val] : ℤ) - 1) ∧
     (∑ i:Fin Y_base.length,r1 i)=p - Y_base.length ∧
     w_c=Y_base[0]'(by clear * - hY_len hq0_ge1;omega)+r1 ⟨0,by clear * - hY_len hq0_ge1;omega⟩ * c ∧
     w_c::ₘ(B01_L:Multiset ℕ) =
       ofList (ofFn fun i:Fin Y_base.length => Y_base[i.val]+r1 i * c):=by
 let k:=q0+1;let rem : ℕ → ℕ := fun x => (x - 1) % c+1;let dstar : ℕ → ℕ := fun x => (x - 1) / c
 have hdecomp : ∀ x,1≤ x→ rem x+dstar x * c=x∧1≤ rem x∧rem x≤ c:=by
   intro x hx1;have hdiv:=Nat.div_add_mod (x - 1) c
   have hlt:(x - 1) % c < c:=Nat.mod_lt (x - 1) (by clear * - hc2;omega)
   dsimp [rem,dstar]
   refine ⟨?_,by clear * -;omega,by clear * - hlt;omega⟩
   rw [mul_comm ((x - 1) / c) c];clear * - hdiv hx1;omega
 have hdstar_pos_of_rem_lt : ∀ x,c≤ x→ rem x < c→ 1≤ dstar x:=by
   intro x hxc hlt
   have hd:=(hdecomp x (by clear * - hxc hc2;omega)).1
   by_contra h0;have:dstar x=0:=by clear * - h0;omega
   rw [this,zero_mul,add_zero] at hd;clear * - hd hxc hlt;omega
 let S_pair:List (ℕ × ℕ):=(B01_L.map (fun x => (rem x,dstar x))).mergeSort (fun a b => a.1≤ b.1);have hS_perm:S_pair.Perm (B01_L.map (fun x => (rem x,dstar x))):=List.mergeSort_perm _ _
 have hS_len:S_pair.length=q0:=by rw [hS_perm.length_eq,List.length_map,hB01_len]
 have hS_sort:S_pair.Pairwise (fun a b => a.1≤ b.1):=by
   have htr : ∀ a b e : ℕ × ℕ,decide (a.1≤ b.1)=true→ decide (b.1≤ e.1)=true→ decide (a.1≤ e.1)=true:=by
     intro a b e h1 h2;simp only [decide_eq_true_eq] at h1 h2 ⊢;exact le_trans h1 h2
   have htot : ∀ a b : ℕ × ℕ,(decide (a.1≤ b.1) || decide (b.1≤ a.1))=true:=by
     intro a b;simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total a.1 b.1
   have hp:=List.pairwise_mergeSort (le:=fun a b : ℕ × ℕ => decide (a.1≤ b.1))
     htr htot (B01_L.map (fun x => (rem x,dstar x)))
   exact hp.imp (by intro a b h;simpa using h)
 have hS_mem : ∀ p1 ∈ S_pair,1≤ p1.1∧p1.1≤ c∧(p1.1 < c→ 1≤ p1.2):=by
   intro p1 hp1;rcases List.mem_map.mp (hS_perm.subset hp1) with ⟨x,hx,rfl⟩;have hxc:=hB01_ge x hx
   have hd:=hdecomp x (by clear * - hxc hc2;omega)
   exact ⟨hd.2.1,hd.2.2,hdstar_pos_of_rem_lt x hxc⟩
 have hS_sum_rec:(S_pair.map (fun a => a.1+a.2 * c)).sum=B01_L.sum:=by
   rw [hS_perm.map _ |>.sum_eq,List.map_map]
   have hgen : ∀ L:List ℕ,(∀ x ∈ L,1≤ x) →
       L.map ((fun a : ℕ × ℕ => a.1+a.2 * c) ∘ fun x => (rem x,dstar x))=L:=by
     intro L;induction L with
     | nil => intro _;rfl
     | cons a tl ih =>
       intro hL;simp only [List.map_cons,Function.comp_apply,(hdecomp a (hL a (by simp))).1,
         ih (fun x hx => hL x (by simp [hx]))]
   rw [hgen B01_L (fun x hx => by have:=hB01_ge x hx;clear * - this hc2;omega)]
 let rem0:=rem w_c;let d0:=dstar w_c;have hd0_eq:=hdecomp w_c hwc_pos;let D_tot:=d0+(S_pair.map Prod.snd).sum;let R_sum:=rem0+(S_pair.map Prod.fst).sum
 have hRD_eq:R_sum+D_tot * c=p * c:=by
   have h1:(S_pair.map (fun a => a.1+a.2 * c)).sum =
       (S_pair.map Prod.fst).sum+(S_pair.map Prod.snd).sum * c:=by
     induction S_pair with
     | nil => simp
     | cons a tl ih => simp [ih,add_mul];ring
   dsimp [R_sum,D_tot,rem0,d0];nlinarith only [hd0_eq.1,hS_sum_rec,h1,hsum_pc]
 have hR_le:R_sum≤ k * c:=by
   have h1:(S_pair.map Prod.fst).sum≤ q0 * c:=by
     have:=_ah (L:=S_pair.map Prod.fst) (a:=c)
       (fun x hx => by rcases List.mem_map.mp hx with ⟨a,ha,rfl⟩;exact (hS_mem a ha).2.1)
     simpa [hS_len] using this
   dsimp [R_sum,k];nlinarith only [hd0_eq.2.2,h1]
 have hkp:k≤ p:=by dsimp [k];clear * - hq0_le_p1 hp4;omega
 have hD_ge:p - k≤ D_tot:=by
   have:(p - k) * c+k * c=p * c:=by rw [← add_mul,Nat.sub_add_cancel hkp]
   nlinarith only [hRD_eq,hR_le,this,hc2]
 let u:=D_tot - (p - k)
 have hu_eq:R_sum+u * c=k * c:=by
   have h1:(p - k) * c+u * c=D_tot * c:=by rw [← add_mul,Nat.add_sub_cancel' hD_ge]
   have h2:(p - k) * c+k * c=p * c:=by rw [← add_mul,Nat.sub_add_cancel hkp]
   clear * - hRD_eq h1 h2;omega
 have hu_le_lt:u≤ (S_pair.filter (fun a => decide (a.1 < c))).length:=by
   by_contra hgt
   set cnt:=(S_pair.filter (fun a => decide (a.1 < c))).length
   have hcnt_lt:cnt+1≤ u:=by clear * - hgt;omega
   have hc_sub:(c - 1)+1=c:=by clear * - hc2;omega
   have hS_low:q0 * c≤ (S_pair.map Prod.fst).sum+cnt * (c - 1):=by
     have hpart : ∀ L:List (ℕ × ℕ),(∀ a ∈ L,1≤ a.1∧a.1≤ c) →
         L.length * c≤ (L.map Prod.fst).sum+(L.filter (fun a => decide (a.1 < c))).length * (c - 1):=by
       intro L;induction L with
       | nil => intro _;simp
       | cons a tl ih =>
         intro hL;have ha:=hL a (by simp)
         have hih:=ih (fun x hx => hL x (by simp [hx]))
         by_cases hlt:a.1 < c
         · simp only [List.filter_cons,hlt,decide_true,↓reduceIte,List.length_cons,List.map_cons,List.sum_cons];rw [add_mul,one_mul,add_mul,one_mul];clear * - hih ha hc_sub;omega
         · have ha_eq:a.1=c:=by clear * - ha hlt;omega
           simp only [List.filter_cons,hlt,decide_false,Bool.false_eq_true,↓reduceIte,List.length_cons,List.map_cons,List.sum_cons];rw [add_mul,one_mul];clear * - hih ha_eq;omega
     have:=hpart S_pair (fun a ha => ⟨(hS_mem a ha).1,(hS_mem a ha).2.1⟩);simpa [hS_len] using this
   have htot_low:k * c≤ R_sum+(cnt+1) * (c - 1):=by
     dsimp [R_sum,k];nlinarith only [hS_low,hd0_eq.2.1,hc_sub]
   have hu_pos:1≤ u:=by clear * - hcnt_lt;omega
   nlinarith only [hu_eq,htot_low,hcnt_lt,hu_pos,hc_sub]
 have hu_le_q0:u≤ q0:=by
   have:=List.length_filter_le (fun a : ℕ × ℕ => decide (a.1 < c)) S_pair;rw [hS_len] at this;exact le_trans hu_le_lt this
 have htake_lt : ∀ a ∈ S_pair.take u,a.1 < c:=by
   intro a ha
   by_contra hge
   have ha_eq:a.1=c:=by
     have:=(hS_mem a (mem_of_mem_take ha)).2.1;clear * - this hge;omega
   rcases getElem_of_mem ha with ⟨idx,hidx,rfl⟩
   have hidx_u:idx < u:=by
     have hlen_tk:(S_pair.take u).length=u:=length_take_of_le (by rw [hS_len];exact hu_le_q0)
     clear * - hidx hlen_tk;omega
   have hflt_sub:(S_pair.filter (fun x => decide (x.1 < c))).length≤ idx:=by
     have hsplit:=(take_append_drop idx S_pair).symm
     have h1:(S_pair.drop idx).filter (fun x => decide (x.1 < c))=[]:=by
       apply List.filter_eq_nil_iff.mpr;intro x hx;rcases getElem_of_mem hx with ⟨j,hj,rfl⟩
       have hj_lt:idx+j < S_pair.length:=by
         simp only [length_drop] at hj;clear * - hj hidx_u hu_le_q0 hS_len;omega
       have hidx_lt:idx < S_pair.length:=by clear * - hidx_u hu_le_q0 hS_len;omega
       have hle_j:(S_pair[idx]'hidx_lt).1≤ (S_pair[idx+j]'hj_lt).1:=by
         by_cases hj0:j=0
         · simp [hj0]
         · exact List.pairwise_iff_getElem.mp hS_sort idx (idx+j) hidx_lt hj_lt (by clear * - hj0;omega)
       have hget_drop:(S_pair.drop idx)[j]'hj=S_pair[idx+j]'hj_lt:=List.getElem_drop;have hget_take:(S_pair.take u)[idx]'hidx=S_pair[idx]'hidx_lt:=List.getElem_take;rw [hget_drop];rw [hget_take] at ha_eq;simp;clear * - hle_j ha_eq;omega
     have h2:S_pair.filter (fun x => decide (x.1 < c)) =
         (S_pair.take idx).filter (fun x => decide (x.1 < c)):=by
       conv_lhs => rw [hsplit]
       rw [List.filter_append,h1,List.append_nil]
     rw [h2]
     exact le_trans (List.length_filter_le _ _)
       (by rw [length_take_of_le (by clear * - hidx_u hu_le_q0 hS_len;omega)])
   clear * - hflt_sub hidx_u hu_le_lt;omega
 let L_bumped:List (ℕ × ℕ) :=
   (S_pair.take u).map (fun a => (a.1+c,a.2 - 1)) ++ S_pair.drop u
 let M_rem:Multiset (ℕ × ℕ):=(L_bumped:Multiset (ℕ × ℕ))
 have hMrem_card:M_rem.card=q0:=by
   simp only [M_rem,Multiset.coe_card,L_bumped,List.length_append,List.length_map,
     List.length_take,length_drop,hS_len]
   clear * - hu_le_q0;omega
 have hMrem_pos : ∀ a ∈ M_rem,1≤ a.1:=by
   intro a ha;simp only [M_rem,mem_coe,L_bumped,List.mem_append,List.mem_map] at ha;rcases ha with ⟨b,hb,rfl⟩ | ha'
   · have:=(hS_mem b (mem_of_mem_take hb)).1;clear * - this hc2;omega
   · exact (hS_mem a (mem_of_mem_drop ha')).1
 have hMrem_sp : ∀ a ∈ M_rem,∀ b ∈ M_rem,a.1≤ b.1+c:=by
   intro a ha b hb;simp only [M_rem,mem_coe,L_bumped,List.mem_append,List.mem_map] at ha hb;rcases ha with ⟨a0,ha0,rfl⟩ | ha'
   · rcases hb with ⟨b0,hb0,rfl⟩ | hb'
     · have ha_le:=(hS_mem a0 (mem_of_mem_take ha0)).2.1;have hb_pos:=(hS_mem b0 (mem_of_mem_take hb0)).1;clear * - ha_le hb_pos;omega
     · rcases getElem_of_mem ha0 with ⟨ia,hia,rfl⟩;rcases getElem_of_mem hb' with ⟨ib,hib,rfl⟩
       have hia_u:ia < u:=by
         have:=length_take_of_le (l:=S_pair) (i:=u) (by rw [hS_len];exact hu_le_q0)
         clear * - hia this;omega
       have hia_lt:ia < S_pair.length:=by clear * - hia_u hu_le_q0 hS_len;omega
       have hib_lt:u+ib < S_pair.length:=by
         simp only [length_drop] at hib;clear * - hib hu_le_q0 hS_len;omega
       have hle_ab:(S_pair[ia]'hia_lt).1≤ (S_pair[u+ib]'hib_lt).1 :=
         List.pairwise_iff_getElem.mp hS_sort ia (u+ib) hia_lt hib_lt (by clear * - hia_u;omega)
       have h1:(S_pair.take u)[ia]'hia=S_pair[ia]'hia_lt:=List.getElem_take;have h2:(S_pair.drop u)[ib]'hib=S_pair[u+ib]'hib_lt:=List.getElem_drop;rw [h1,h2];clear * - hle_ab;omega
   · have ha_le:=(hS_mem a (mem_of_mem_drop ha')).2.1;rcases hb with ⟨b0,hb0,rfl⟩ | hb'
     · have hb_pos:=(hS_mem b0 (mem_of_mem_take hb0)).1;clear * - ha_le hb_pos;omega
     · have hb_pos:=(hS_mem b (mem_of_mem_drop hb')).1;clear * - ha_le hb_pos;omega
 let cur1:=c - rem0
 have hcur1_lt:cur1 < c:=by dsimp [cur1];clear * - hd0_eq;omega
 have hMrem_sum:(M_rem.map Prod.fst).sum=q0 * c+cur1:=by
   have h1:((S_pair.take u).map (fun a : ℕ × ℕ => a.1+c)).sum =
       ((S_pair.take u).map Prod.fst).sum+u * c:=by
     have hlen_tk:(S_pair.take u).length=u:=length_take_of_le (by rw [hS_len];exact hu_le_q0)
     have hgen : ∀ L:List (ℕ × ℕ),(L.map (fun a => a.1+c)).sum=(L.map Prod.fst).sum+L.length * c:=by
       intro L;induction L with
       | nil => simp
       | cons a tl ih => simp [ih];ring
     rw [hgen,hlen_tk]
   have h2:((S_pair.take u).map Prod.fst).sum+((S_pair.drop u).map Prod.fst).sum =
       (S_pair.map Prod.fst).sum:=by
     rw [← sum_append,← map_append,take_append_drop]
   have h3:(M_rem.map Prod.fst).sum=(S_pair.map Prod.fst).sum+u * c:=by
     simp only [M_rem,L_bumped,map_coe,sum_coe,map_append,sum_append,List.map_map];have:(Prod.fst ∘ fun a : ℕ × ℕ => (a.1+c,a.2 - 1))=(fun a : ℕ × ℕ => a.1+c):=rfl;rw [this,h1];clear * - h2;omega
   rw [h3];dsimp [cur1,k] at hu_eq ⊢
   have:(q0+1) * c=q0 * c+c:=by ring
   dsimp [R_sum] at hu_eq;clear * - hu_eq this hd0_eq;omega
 rcases _b4 c (by clear * - hc2;omega) q0 M_rem cur1
     hMrem_card hcur1_lt hMrem_pos hMrem_sp hMrem_sum with
   ⟨L_ord,hLord_ms,hLord_len,hLord_pref⟩
 let full_L:List (ℕ × ℕ):=(rem0,d0) :: L_ord;let Y_base:List ℕ := full_L.map Prod.fst
 have hY_len:Y_base.length=q0+1:=by simp [Y_base,full_L,hLord_len]
 let r1:Fin Y_base.length→ ℕ := fun i => (full_L[i.val]'(by have:=i.isLt;simpa [Y_base] using this)).2
 refine ⟨Y_base,r1,hY_len,?_,?_,?_,?_,?_,?_⟩
 · intro x hx;rcases List.mem_map.mp hx with ⟨a,ha,rfl⟩;rcases List.mem_cons.mp ha with rfl | ha'
   · exact hd0_eq.2.1
   · exact hMrem_pos a (hLord_ms ▸ mem_coe.mpr ha')
 · rw [hY_len];simp only [Y_base,full_L,List.map_cons,List.sum_cons]
   have h1:(L_ord.map Prod.fst).sum=(M_rem.map Prod.fst).sum:=by
     rw [← sum_coe,← map_coe,hLord_ms]
   rw [h1,hMrem_sum];dsimp [cur1]
   have:(q0+1) * c=q0 * c+c:=by ring
   clear * - this hd0_eq;omega
 · intro i
   by_cases hi0:i.val=0
   · have hprev:(∑ j:Fin Y_base.length,
         if j.val < i.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0)=0:=by
       apply Finset.sum_eq_zero;intro j _;rw [if_neg (by clear * - hi0;omega)]
     dsimp only;rw [hprev,zero_add]
     have hget0:Y_base[i.val]=rem0:=by simp [Y_base,full_L,hi0]
     rw [hget0];clear * - hd0_eq;omega
   · let i':Fin L_ord.length:=⟨i.val - 1,by
       have:=i.isLt;simp [Y_base,full_L] at this;clear * - this hi0;omega⟩
     have hlen_e:Y_base.length=L_ord.length+1:=by simp [Y_base,full_L]
     have hprev_eq:(∑ j:Fin Y_base.length,
         if j.val < i.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0) =
         ((c : ℤ) - (rem0 : ℤ))+(∑ j:Fin L_ord.length,
           if j.val < i'.val then (c : ℤ) - ((L_ord[j.val]).1 : ℤ) else 0):=by
       have hstep:(∑ j:Fin Y_base.length,
           if j.val < i.val then (c : ℤ) - (Y_base[j.val] : ℤ) else 0) =
           ∑ j:Fin (L_ord.length+1),
             if j.val < i.val then (c : ℤ) - (Y_base[j.val]'(by have:=j.isLt;clear * - this hlen_e;omega) : ℤ) else 0 :=
         Finset.sum_equiv (finCongr hlen_e) (fun _ => by simp) (fun j _ => by
           simp only [finCongr_apply,Fin.val_cast])
       rw [hstep,Fin.sum_univ_succ]
       have h0:(0:Fin (L_ord.length+1)).val < i.val:=by simp only [Fin.val_zero];clear * - hi0;omega
       rw [if_pos h0]
       have hget0:Y_base[0]'(by clear * - hlen_e;omega)=rem0:=by simp [Y_base,full_L]
       simp only [Fin.val_zero,hget0]
       congr 1
       apply sum_congr rfl;intro j _
       have hiff:j.succ.val < i.val↔j.val < i'.val:=by simp [i'];clear * - hi0;omega
       by_cases hj:j.val < i'.val
       · rw [if_pos (hiff.mpr hj),if_pos hj]
         have hgetj:Y_base[j.val+1]'(by clear * - j hlen_e;omega)=(L_ord[j.val]).1:=by
           simp [Y_base,full_L]
         simp only [Fin.val_succ];rw [hgetj]
       · rw [if_neg (fun h => hj (hiff.mp h)),if_neg hj]
     have hget_i:Y_base[i.val]=(L_ord[i'.val]).1:=by
       have hi_eq:i.val=i'.val+1:=by dsimp [i'];clear * - hi0;omega
       simp only [Y_base,full_L,hi_eq,List.map_cons,List.getElem_cons_succ,List.getElem_map]
     have hcur1_z:(cur1 : ℤ)=(c : ℤ) - (rem0 : ℤ):=by dsimp [cur1];clear * - hd0_eq;omega
     dsimp only;rw [hprev_eq,hget_i];have hih:=hLord_pref i';dsimp only at hih;rw [hcur1_z] at hih
     exact ⟨by linarith only [hih.1],by linarith only [hih.2]⟩
 · have h1:(∑ i:Fin Y_base.length,r1 i)=(full_L.map Prod.snd).sum:=by
     have hlen_m:Y_base.length=(full_L.map Prod.snd).length:=by simp [Y_base]
     rw [← List.ofFn_getElem (xs:=full_L.map Prod.snd),sum_ofFn]
     refine Finset.sum_equiv (finCongr hlen_m) (fun _ => by simp) (fun j _ => ?_)
     simp only [r1,List.getElem_map,finCongr_apply,Fin.val_cast]
   rw [h1,hY_len];simp only [full_L,List.map_cons,List.sum_cons]
   have h2:(L_ord.map Prod.snd).sum=(M_rem.map Prod.snd).sum:=by
     rw [← sum_coe,← map_coe,hLord_ms]
   rw [h2]
   have h3:(M_rem.map Prod.snd).sum=(S_pair.map Prod.snd).sum - u:=by
     simp only [M_rem,L_bumped,map_coe,sum_coe,map_append,sum_append,List.map_map]
     have hsub1:((S_pair.take u).map (Prod.snd ∘ fun a : ℕ × ℕ => (a.1+c,a.2 - 1))).sum+u =
         ((S_pair.take u).map Prod.snd).sum:=by
       have hlen_tk:(S_pair.take u).length=u:=length_take_of_le (by rw [hS_len];exact hu_le_q0)
       have hgen : ∀ L:List (ℕ × ℕ),(∀ a ∈ L,1≤ a.2) →
           (L.map (fun a => a.2 - 1)).sum+L.length=(L.map Prod.snd).sum:=by
         intro L;induction L with
         | nil => intro _;simp
         | cons a tl ih =>
           intro hL;have ha:=hL a (by simp)
           have hih:=ih (fun x hx => hL x (by simp [hx]))
           simp only [List.map_cons,List.sum_cons,List.length_cons];clear * - ha hih;omega
       have hpos_tk : ∀ a ∈ S_pair.take u,1≤ a.2:=fun a ha =>
         (hS_mem a (mem_of_mem_take ha)).2.2 (htake_lt a ha)
       have:=hgen (S_pair.take u) hpos_tk;rw [hlen_tk] at this;exact this
     have hsplit:((S_pair.take u).map Prod.snd).sum+((S_pair.drop u).map Prod.snd).sum =
         (S_pair.map Prod.snd).sum:=by
       rw [← sum_append,← map_append,take_append_drop]
     clear * - hsub1 hsplit;omega
   have hu_le_S:u≤ (S_pair.map Prod.snd).sum:=by
     have hlen_tk:(S_pair.take u).length=u:=length_take_of_le (by rw [hS_len];exact hu_le_q0)
     have h1:u≤ ((S_pair.take u).map Prod.snd).sum:=by
       have:=_ag (L:=(S_pair.take u).map Prod.snd) (a:=1)
         (fun x hx => by rcases List.mem_map.mp hx with ⟨a,ha,rfl⟩;exact (hS_mem a (mem_of_mem_take ha)).2.2 (htake_lt a ha))
       rw [List.length_map,hlen_tk,mul_one] at this;exact this
     have h2:((S_pair.take u).map Prod.snd).sum+((S_pair.drop u).map Prod.snd).sum =
         (S_pair.map Prod.snd).sum:=by
       rw [← sum_append,← map_append,take_append_drop]
     clear * - h1 h2;omega
   rw [h3];dsimp [u,D_tot,k] at hD_ge ⊢;clear * - hD_ge hu_le_S;omega
 · simp only [Y_base,full_L,r1,List.map_cons,List.getElem_cons_zero];exact hd0_eq.1.symm
 · have h1:ofFn (fun i:Fin Y_base.length => Y_base[i.val]+r1 i * c) =
       full_L.map (fun a => a.1+a.2 * c):=by
     apply ext_getElem (by simp [Y_base,full_L])
     intro j h1 h2;simp only [List.getElem_ofFn,List.getElem_map,Y_base,r1]
   rw [h1];simp only [full_L,List.map_cons,← Multiset.cons_coe]
   congr 1
   · exact hd0_eq.1.symm
   · rw [← map_coe,hLord_ms];simp only [M_rem,L_bumped,map_coe,map_append,List.map_map]
     have htk_eq:(S_pair.take u).map ((fun a : ℕ × ℕ => a.1+a.2 * c) ∘ fun a => (a.1+c,a.2 - 1)) =
         (S_pair.take u).map (fun a => a.1+a.2 * c):=by
       apply List.map_congr_left;intro a ha;have ha2:1≤ a.2:=(hS_mem a (mem_of_mem_take ha)).2.2 (htake_lt a ha);simp only [Function.comp_apply]
       have:(a.2 - 1) * c+c=a.2 * c:=by
         have hsub:(a.2 - 1)+1=a.2:=by clear * - ha2;omega
         rw [← Nat.add_one_mul,hsub]
       clear * - this;omega
     rw [htk_eq,← map_append,take_append_drop]
     have hS_ms:(S_pair:Multiset (ℕ × ℕ))=(B01_L.map (fun x => (rem x,dstar x)):Multiset (ℕ × ℕ)) :=
       Multiset.coe_eq_coe.mpr hS_perm
     rw [← map_coe,hS_ms,map_coe,List.map_map]
     have hback : ∀ L:List ℕ,(∀ x ∈ L,1≤ x) →
         L.map ((fun a : ℕ × ℕ => a.1+a.2 * c) ∘ fun x => (rem x,dstar x))=L:=by
       intro L;induction L with
       | nil => intro _;rfl
       | cons a tl ih =>
         intro hL;simp only [List.map_cons,Function.comp_apply,(hdecomp a (hL a (by simp))).1,
           ih (fun x hx => hL x (by simp [hx]))]
     rw [hback B01_L (fun x hx => by have:=hB01_ge x hx;clear * - this hc2;omega)]

private lemma _b1 {d p q s m r b0 c N : ℕ} {B0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hc2:2≤ c) (hB0_ge : ∀ x ∈ B0,c≤ x) (hB0_le : ∀ x ∈ B0,x≤ b0)
   (hB0_card3:3≤ B0.card) (hN3:3≤ N)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c)+m * (Multiset.replicate N c).sum=d)
   (hcard:B0.card+(Multiset.replicate N c).card+2=p+q)
   (hgcd0:(B0+Multiset.replicate N c).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c)::ₘ(Multiset.replicate N c).map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let C0:=Multiset.replicate N c
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge x hx;clear * - this hc2;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by
   simp only [C0,mem_replicate] at hy;clear * - hy hc2;omega
 have hex_gt : ∃ x ∈ B0,c < x:=by
   by_contra hno
   have hall : ∀ x ∈ B0+C0,c ∣ x:=by
     intro x hx;rcases mem_add.mp hx with hB | hC
     · have h1:=hB0_ge x hB
       have h2:x≤ c:=by by_contra hgt;exact hno ⟨x,hB,by clear * - hgt;omega⟩
       have:x=c:=by clear * - h1 h2;omega
       rw [this]
     · simp only [C0,mem_replicate] at hC;rw [hC.2]
   have hdvd:c ∣ (B0+C0).gcd:=Multiset.dvd_gcd.mpr hall;rw [hgcd0] at hdvd;have:=Nat.le_of_dvd Nat.one_pos hdvd;clear * - this hc2;omega
 rcases hex_gt with ⟨x_big,hx_big_mem,hx_big_gt⟩
 have hb0_gt_c:c < b0:=by have:=hB0_le x_big hx_big_mem;clear * - this hx_big_gt;omega
 have hb0_pos:1≤ b0:=by clear * - hb0_gt_c hc2;omega
 have hbal:b0+B0.sum=(N+1) * c:=by
   have hCs:C0.sum=N * c:=by simp [C0]
   have h1:m * b0+m * B0.sum=m * c+m * (N * c):=by
     rw [hCs] at hCsum;clear * - hBsum hCsum;omega
   have h2:m * (b0+B0.sum)=m * ((N+1) * c):=by
     have:m * ((N+1) * c)=m * c+m * (N * c):=by ring
     rw [mul_add,this];exact h1
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h2
 have hp_le_N:p≤ N:=by
   have hB_ge:B0.card * c+1≤ B0.sum:=by
     have h1:=cons_erase hx_big_mem
     have h2:=_a (s:=B0.erase x_big) (m:=c)
       (fun x hx => hB0_ge x (mem_of_mem_erase hx))
     have h3:(B0.erase x_big).card+1=B0.card:=by
       have:=congrArg Multiset.card h1;simp at this;exact this
     have h4:x_big+(B0.erase x_big).sum=B0.sum:=by
       have:=congrArg Multiset.sum h1;simp at this;exact this
     nlinarith only [h2,h3,h4,hx_big_gt]
   have hA_lt_N:B0.card+1≤ N:=by
     nlinarith only [hbal,hB_ge,hb0_gt_c,hc2]
   have hcard':B0.card+N+2=p+q:=by simpa [C0] using hcard
   clear * - hA_lt_N hcard' hpq;omega
 by_cases hstar:(p - 1) * c≤ b0 - 1
 · have hC_sp:C0=c::ₘ(Multiset.replicate (p - 1) c+Multiset.replicate (N - p) c):=by
     dsimp [C0]
     rw [_d N 1 c (by clear * - hN3;omega),
       _d (N - 1) (p - 1) c (by clear * - hp_le_N hp4;omega),
       (show N - 1 - (p - 1)=N - p from (by clear * - hp_le_N hp4;omega))]
     simp only [replicate_one,singleton_add]
   exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos (by clear * - hc2;omega) hBsum hCsum hcard hC_sp
     (by simp) (by simp [hstar])
 · have hb0_le_pc:b0≤ (p - 1) * c:=by clear * - hstar hb0_pos;omega
   let L_B:List ℕ := B0.sort (· ≤ ·)
   have hLB_ms:(L_B:Multiset ℕ)=B0:=sort_eq B0 (· ≤ ·)
   have hLB_len:L_B.length=B0.card:=by
     have:=congrArg Multiset.card hLB_ms;simpa using this
   have hLB_sum:L_B.sum=B0.sum:=by
     have:=congrArg Multiset.sum hLB_ms;simpa using this
   have hLB_mem : ∀ x ∈ L_B,c≤ x∧x≤ b0:=fun x hx => by
     have hx':x ∈ B0:=hLB_ms ▸ mem_coe.mpr hx;exact ⟨hB0_ge x hx',hB0_le x hx'⟩
   have h0_ok:(L_B.take 0).sum < p * c:=by
     simp only [take_zero,sum_nil];nlinarith only [hp4,hc2]
   rcases _bR (P:=fun q0 => (L_B.take q0).sum < p * c)
       (a:=0) (b:=min (p - 1) L_B.length) (Nat.zero_le _) h0_ok with
     ⟨q0,_,hq0_le,hq0_lt,hq0_max⟩
   have hq0_ge1:1≤ q0:=by
     by_contra h0
     have hq0_0:q0=0:=by clear * - h0;omega
     have h1_le:1≤ min (p - 1) L_B.length:=by clear * - hp4 hLB_len hB0_card3;omega
     have hnot:=hq0_max (by rw [hq0_0];clear * - h1_le;omega)
     rw [hq0_0,zero_add] at hnot
     have htk1:(L_B.take 1).sum≤ b0:=by
       cases hL:L_B with
       | nil => rw [hL] at hLB_len;simp at hLB_len;clear * - hLB_len hB0_card3;omega
       | cons a tl =>
         simp only [List.take_succ_cons,take_zero,List.sum_cons,sum_nil,add_zero]
         exact (hLB_mem a (by rw [hL];simp)).2
     have hpc:b0 < p * c:=by
       have:(p - 1) * c+c=p * c:=by
         have hsub:(p - 1)+1=p:=by clear * - hp4;omega
         rw [← Nat.add_one_mul,hsub]
       nlinarith only [hb0_le_pc,this,hc2]
     clear * - hnot htk1 hpc;omega
   let B01_L:=L_B.take q0;let B0_rem_L:=L_B.drop q0
   have hB0_sp:B0=(B01_L:Multiset ℕ)+(B0_rem_L:Multiset ℕ):=by
     rw [← hLB_ms,Multiset.coe_add,take_append_drop]
   have hB01_len:B01_L.length=q0:=length_take_of_le (by clear * - hq0_le;omega)
   let w_c:=p * c - B01_L.sum
   have hwc_pos:1≤ w_c:=by dsimp [w_c,B01_L];clear * - hq0_lt;omega
   have hwc_le:w_c≤ b0:=by
     by_cases hq_max:q0=min (p - 1) L_B.length
     · by_cases hcase:p - 1≤ L_B.length
       · have hq_p1:q0=p - 1:=by clear * - hq_max hcase;omega
         have hge:B01_L.length * c≤ B01_L.sum :=
           _ag (fun x hx => (hLB_mem x (mem_of_mem_take hx)).1)
         rw [hB01_len,hq_p1] at hge
         have hpc:(p - 1) * c+c=p * c:=by
           have hsub:(p - 1)+1=p:=by clear * - hp4;omega
           rw [← Nat.add_one_mul,hsub]
         dsimp [w_c];clear * - hge hpc hb0_gt_c;omega
       · have hq_len:q0=L_B.length:=by clear * - hq_max hcase;omega
         have hsum_all:B01_L.sum=B0.sum:=by
           dsimp [B01_L];rw [hq_len,List.take_length,hLB_sum]
         have hpc_le:p * c≤ N * c:=Nat.mul_le_mul_right c hp_le_N
         have hNc:N * c+c=(N+1) * c:=by ring
         dsimp [w_c];rw [hsum_all];clear * - hpc_le hNc hbal hc2;omega
     · have hnot:=hq0_max (by clear * - hq0_le hq_max;omega)
       have hq0_lt_len:q0 < L_B.length:=by clear * - hq0_le hq_max;omega
       have htk:(L_B.take (q0+1)).sum=B01_L.sum+L_B[q0]'hq0_lt_len:=by
         dsimp [B01_L];rw [List.take_succ_eq_append_getElem hq0_lt_len,sum_append,List.sum_singleton]
       have hnext_le:L_B[q0]'hq0_lt_len≤ b0:=(hLB_mem _ (getElem_mem hq0_lt_len)).2;dsimp [w_c];clear * - hnot htk hnext_le;omega
   rcases _bC hc2 hq0_ge1 (by clear * - hq0_le;omega) hp4 hB01_len
       (fun x hx => (hLB_mem x (mem_of_mem_take hx)).1) hwc_pos
       (by dsimp [w_c,B01_L];clear * - hq0_lt;omega) with
     ⟨Y_base,r1,hY_len,hY_pos,hY_sum,hpref_full,hr1_sum,hwc_eq,hB01_eq⟩
   exact _bs hm hr hcop hpqs hB0_pos hC0_pos (by clear * - hc2;omega)
     (by clear * - hc2;omega) hBsum hCsum hcard Y_base (by clear * - hY_len hq0_ge1;omega)
     hY_pos hY_sum hpref_full r1 hr1_sum (by clear * - hY_len hq0_le hp4;omega)
     hwc_eq hwc_le hB0_sp hB01_eq (_d N p c hp_le_N)

private lemma _aD {d p q s m r b0 c0 a b A Bn : ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hb2:2≤ b) (hba:b < a) (hab0:a≤ b0) (hbc0:b≤ c0)
   (hA3:3≤ A) (hBn3:3≤ Bn)
   (hBsum:(r+m * b0)+m * (Multiset.replicate A a).sum=d)
   (hCsum:(r+m * c0)+m * (Multiset.replicate Bn b).sum=d)
   (hcard:(Multiset.replicate A a).card+(Multiset.replicate Bn b).card+2=p+q)
   (hgcd0:(Multiset.replicate A a+Multiset.replicate Bn b).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘ(Multiset.replicate A a).map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘ(Multiset.replicate Bn b).map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 by_cases hc0b:c0=b
 · subst hc0b
   exact _b1 hm hr hcop hp4 hpq hpqs hb2
     (fun x hx => by simp only [mem_replicate] at hx;rw [hx.2];clear * - hba;omega)
     (fun x hx => by simp only [mem_replicate] at hx;rw [hx.2];exact hab0)
     (by simpa using hA3) hBn3 hBsum hCsum hcard hgcd0
 · have hb_lt_c0:b < c0:=by clear * - hbc0 hc0b;omega
   let B0:=Multiset.replicate A a;let C0:=Multiset.replicate Bn b
   have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by simp only [B0,mem_replicate] at hx;clear * - hx hba hb2;omega
   have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by simp only [C0,mem_replicate] at hy;clear * - hy hb2;omega
   have hbal:b0+A * a=c0+Bn * b:=by
     have h1:m * (b0+A * a)=m * (c0+Bn * b):=by
       simp only [sum_replicate,smul_eq_mul] at hBsum hCsum;rw [mul_add,mul_add];clear * - hBsum hCsum;omega
     exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
   have hcard':A+Bn+2=p+q:=by simpa using hcard
   have hcop_ab:Nat.Coprime a b:=by
     have hdvd:Nat.gcd a b ∣ (B0+C0).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
       rcases mem_add.mp hx with h1 | h2
       · simp only [B0,mem_replicate] at h1;rw [h1.2];exact Nat.gcd_dvd_left a b
       · simp only [C0,mem_replicate] at h2;rw [h2.2];exact Nat.gcd_dvd_right a b)
     rw [hgcd0] at hdvd;exact Nat.eq_one_of_dvd_one hdvd

   by_cases hstar:p - 1≤ Bn - 1∧(p - 1) * b≤ b0 - 1
   · have hst1:=hstar.1
     have hC_sp:C0=b::ₘ(Multiset.replicate (p - 1) b+Multiset.replicate (Bn - p) b):=by
       dsimp [C0]
       rw [_d Bn 1 b (by clear * - hBn3;omega),
         _d (Bn - 1) (p - 1) b hst1,
         (show Bn - 1 - (p - 1)=Bn - p from (by clear * - hst1 hp4 hBn3;omega))]
       simp only [replicate_one,singleton_add]
     exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
       (by clear * - hab0 hba hb2;omega) (by clear * - hbc0 hb2;omega) hBsum hCsum hcard hC_sp
       (by simp) (by simp [hstar.2])
   ·
     apply _aa;let f:=p - 1;let lo:=max 1 (f - (A - 1));let hi:=min Bn (f - 1)
     have hf3:3≤ f:=by dsimp [f];clear * - hp4;omega
     have h2f:2 * f≤ A+Bn:=by dsimp [f];clear * - hcard' hpq hp4;omega
     have hlohi:lo≤ hi:=by dsimp [lo,hi];clear * - hf3 h2f hA3 hBn3;omega
     let D : ℕ → ℤ := fun kb => (kb : ℤ) * (b : ℤ) - ((f - kb : ℕ) : ℤ) * (a : ℤ)
     have hP_hi : -((c0 : ℤ) - 1)≤ D hi:=by
       by_contra hlt
       by_cases hhi_B:hi=Bn
       · have h1:(f - Bn : ℕ)≤ A - 1:=by
           have:Bn≤ f - 1:=by dsimp [hi] at hhi_B;clear * - hhi_B;omega
           clear * - h2f this hA3;omega
         have h2:(Bn : ℤ) * (b : ℤ)+(c0 : ℤ)≤ ((f - Bn : ℕ) : ℤ) * (a : ℤ):=by
           dsimp [D] at hlt;rw [hhi_B] at hlt;clear * - hlt;omega
         have h3:(f - Bn) * a≤ (A - 1) * a:=Nat.mul_le_mul_right a h1
         have h4:(A - 1) * a+a=A * a:=by
           have hsub:(A - 1)+1=A:=by clear * - hA3;omega
           rw [← Nat.add_one_mul,hsub]
         nlinarith only [h2,h3,h4,hbal,hab0,hba,hb2]
       · have hhi_f:hi=f - 1:=by dsimp [hi] at hhi_B ⊢;clear * - hhi_B;omega
         have hfp_lt:f - 1 < Bn:=by dsimp [hi] at hhi_B;clear * - hhi_B;omega
         have h1:((f - 1 : ℕ) : ℤ) * (b : ℤ)+(c0 : ℤ)≤ (a : ℤ):=by
           dsimp [D] at hlt;rw [hhi_f,(show f - (f - 1)=1 from (by clear * - hf3;omega))] at hlt
           push_cast at hlt;linarith only [hlt]
         have h2:(f - 1) * b+c0≤ a:=by exact_mod_cast h1
         have hfb_le:f * b≤ b0 - 1:=by
           have:(f - 1) * b+b=f * b:=by
             have hsub:(f - 1)+1=f:=by clear * - hf3;omega
             rw [← Nat.add_one_mul,hsub]
           clear * - h2 this hb_lt_c0 hab0;omega
         have hf_le_Bn1:f≤ Bn - 1:=by
           by_contra hgt
           have hf_Bn:f=Bn:=by clear * - hfp_lt hgt;omega
           have h3:Bn * b+c0≤ a+b:=by
             have:(f - 1) * b+b=Bn * b:=by
               rw [hf_Bn];have hsub:(Bn - 1)+1=Bn:=by clear * - hBn3;omega
               rw [← Nat.add_one_mul,hsub]
             clear * - h2 this;omega
           nlinarith only [h3,hbal,hab0,hA3,hba,hb2]
         exact hstar ⟨hf_le_Bn1,hfb_le⟩
     have hQ_lo:D lo≤ (a : ℤ) - 1:=by
       by_contra hgt
       by_cases hlo1:lo=1
       · dsimp [D] at hgt;rw [hlo1] at hgt;simp only [Nat.cast_one,one_mul] at hgt
         have:2≤ f - 1:=by clear * - hf3;omega
         have hmul:2 * a≤ (f - 1) * a:=Nat.mul_le_mul_right a this
         have hmulz:(2 : ℤ) * (a : ℤ)≤ ((f - 1 : ℕ) : ℤ) * (a : ℤ):=by exact_mod_cast hmul
         have hba_z:(b : ℤ) < (a : ℤ):=by exact_mod_cast hba
         nlinarith only [hgt,hmulz,hba_z]
       · have hlo_eq:lo=f - (A - 1):=by dsimp [lo] at hlo1 ⊢;clear * - hlo1;omega
         have hlo_ge2:2≤ lo:=by dsimp [lo] at hlo1 ⊢;clear * - hlo1;omega
         have hA_lt_f:A≤ f:=by clear * - hlo_eq hlo_ge2 hA3;omega
         have hf_sub:f - lo=A - 1:=by clear * - hlo_eq hA_lt_f hA3;omega
         have h1:(A : ℤ) * (a : ℤ)≤ (lo : ℤ) * (b : ℤ):=by
           dsimp [D] at hgt;rw [hf_sub] at hgt
           have:((A - 1 : ℕ) : ℤ)+1=(A : ℤ):=by clear * - hA3;omega
           nlinarith only [hgt,this]
         have hAa_le:A * a≤ lo * b:=by exact_mod_cast h1
         have hf_le_Bn1:f≤ Bn - 1:=by clear * - h2f hA_lt_f hlo_eq hlo_ge2 hA3;omega
         have hBn_f:f - A≤ Bn - f:=by clear * - h2f hA_lt_f hf_le_Bn1;omega
         have hfb_le:f * b≤ b0 - 1:=by
           have hlo_b:lo * b=(f - A) * b+b:=by
             have:lo=(f - A)+1:=by clear * - hlo_eq hA_lt_f hA3;omega
             rw [this,add_mul,one_mul]
           have hBn_b:(Bn - f) * b+f * b=Bn * b:=by
             rw [← add_mul,Nat.sub_add_cancel (by clear * - hf_le_Bn1;omega)]
           have hmono:(f - A) * b≤ (Bn - f) * b:=Nat.mul_le_mul_right b hBn_f
           have hfb1:f * b+1≤ b0:=by linarith only [hbal,hAa_le,hlo_b,hBn_b,hmono,hb_lt_c0]
           clear * - hfb1;omega
         exact hstar ⟨hf_le_Bn1,hfb_le⟩
     rcases _al (fun kb => -((c0 : ℤ) - 1)≤ D kb) hlohi hP_hi with
       ⟨kb,hkb_lo,hkb_hi,hkb_P,hkb_min⟩
     have hkb_Q:D kb≤ (a : ℤ) - 1:=by
       by_cases hkeq:kb=lo
       · rwa [hkeq]
       · have hnot:=hkb_min (by clear * - hkb_lo hkeq;omega)
         have hstep:D kb - D (kb - 1)=(b : ℤ)+(a : ℤ):=by
           dsimp [D]
           have h1:((kb - 1 : ℕ) : ℤ)=(kb : ℤ) - 1:=by clear * - hkb_lo hkeq;omega
           have h2:((f - (kb - 1) : ℕ) : ℤ)=((f - kb : ℕ) : ℤ)+1:=by
             have:kb≤ f:=by dsimp [hi] at hkb_hi;clear * - hkb_hi;omega
             clear * - this hkb_lo hkeq;omega
           rw [h1,h2];ring
         push Not at hnot
         have hbc_z:(b : ℤ) < (c0 : ℤ):=by exact_mod_cast hb_lt_c0
         linarith only [hnot,hstep,hbc_z]
     let ka:=f - kb
     have hkb1:1≤ kb:=by dsimp [lo] at hkb_lo;clear * - hkb_lo;omega
     have hka1:1≤ ka:=by dsimp [ka,hi] at hkb_hi ⊢;clear * - hkb_hi hf3;omega
     have hkb_Bn:kb≤ Bn:=by dsimp [hi] at hkb_hi;clear * - hkb_hi;omega
     have hka_A1:ka≤ A - 1:=by dsimp [ka,lo] at hkb_lo ⊢;clear * - hkb_lo hA3;omega
     let B01:=Multiset.replicate kb b;let B02:=Multiset.replicate (Bn - kb) b;let C01:=Multiset.replicate ka a;let C02:=Multiset.replicate (A - 1 - ka) a;have hB_sp:C0=B01+B02:=_d Bn kb b hkb_Bn
     have hC_sp:B0=a::ₘ(C01+C02):=by
       dsimp [B0]
       rw [_d A 1 a (by clear * - hA3;omega),
         _d (A - 1) ka a hka_A1]
       simp only [replicate_one,singleton_add];rfl
     have hf1:B01.card+C01.card+1=p:=by
       simp only [B01,C01,card_replicate];dsimp [ka,f];dsimp [hi] at hkb_hi;clear * - hkb_hi hp4;omega
     have hB01_sum:B01.sum=kb * b:=by simp [B01]
     have hC01_sum:C01.sum=ka * a:=by simp [C01]
     have hgcd1:(B01+C01).gcd=1:=by
       apply Nat.eq_one_of_dvd_one;rw [← hcop_ab.gcd_eq_one]
       exact Nat.dvd_gcd
         (gcd_dvd (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hka1;omega,rfl⟩))))
         (gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hkb1;omega,rfl⟩))))
     by_cases hne:B01.sum≠ C01.sum
     · apply _p hm hr hcop (by clear * - hp4;omega) hpqs hC0_pos hB0_pos
         (by clear * - hbc0 hb2;omega) (by clear * - hab0 hba hb2;omega) hCsum hBsum
         (by dsimp [B0,C0];clear * - hcard;omega) hB_sp hC_sp hf1
         (card_pos.mp (by simp [B01];exact hkb1))
         (card_pos.mp (by simp [C01];exact hka1)) hne
         (by rw [hB01_sum,hC01_sum];dsimp [D,ka] at hkb_P;push_cast at hkb_P ⊢;linarith only [hkb_P])
         (by rw [hB01_sum,hC01_sum];dsimp [D,ka] at hkb_Q;push_cast at hkb_Q ⊢;linarith only [hkb_Q])
       · have hg1:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd=1:=by
           apply Nat.eq_one_of_dvd_one;rw [← hgcd1];exact Multiset.dvd_gcd.mpr (fun x hx => gcd_dvd (mem_cons_of_mem hx))
         rw [hg1,one_mul,hB01_sum,hC01_sum];simp only [B01,C01,card_replicate]
         have h2:2 * (kb+ka)≤ kb * b+ka * a:=by nlinarith only [hb2,hba]
         have hmax:kb * b+ka * a≤ 2 * max (kb * b) (ka * a):=by
           rcases le_total (kb * b) (ka * a) with h | h
           · rw [max_eq_right h];clear * - h;omega
           · rw [max_eq_left h];clear * - h;omega
         clear * - h2 hmax;omega
     · push Not at hne
       have hmt0:_k B01.sum B01 C01:=by
         apply _V (B01.card+C01.card) rfl
           (card_pos.mp (by simp [B01];exact hkb1))
           (card_pos.mp (by simp [C01];exact hka1))
           (fun x hx => by simp only [B01,mem_replicate] at hx;clear * - hx hb2;omega)
           (fun y hy => by simp only [C01,mem_replicate] at hy;clear * - hy hba hb2;omega)
           rfl hne.symm
         rw [hgcd1,one_mul,hB01_sum];simp only [B01,C01,card_replicate]
         have h2:2 * (kb+ka)≤ kb * b+ka * a:=by nlinarith only [hb2,hba]
         rw [hB01_sum,hC01_sum] at hne;clear * - h2 hne;omega
       have hmt:_k (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·)):=by
         have hd1:1≤ B01.sum:=by rw [hB01_sum];nlinarith only [hkb1,hb2]
         exact _R (mul_comm _ _) (_aB hd1 (by clear * - hm;omega) hmt0)
       exact _ak (x_star:=b) hm hr hcop (by clear * - hp4;omega) hpqs
         hC0_pos hB0_pos (by clear * - hbc0 hb2;omega) (by clear * - hab0 hba hb2;omega)
         hCsum hBsum (by clear * - hcard;omega) hB_sp hC_sp hf1
         (card_pos.mp (by simp [B01];exact hkb1)) hne
         (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hkb1;omega,rfl⟩)))
         (by clear * - hb_lt_c0;omega) (by clear * - hba;omega) hmt

private lemma _a3 {d p q s m r b0 c0 c_gl r1 r2 : ℕ}
   {B0 C0 resB resC B1 B2 C1 C2:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_eq:B0=resB+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ(resC+(Lc:Multiset ℕ)))
   (hLb_sp:(Lb:Multiset ℕ)=B1+B2)
   (hLc_sp:(Lc:Multiset ℕ)=C1+C2)
   (hf1:(resB+B1).card+(resC+C1).card+1=p)
   (hB1_ne:resB+B1≠ 0) (hC1_ne:resC+C1≠ 0)
   (hr1_mem:r1 ∈ resB+resC) (hr2_mem:r2 ∈ resB+resC)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hlo:((resC+C1).sum : ℤ) - ((resB+B1).sum : ℤ)≤ (b0 : ℤ) - 1)
   (hhi:((resB+B1).sum : ℤ) - ((resC+C1).sum : ℤ)≤ (c_gl : ℤ) - 1)
   (heq_ok:(resB+B1).sum=(resC+C1).sum→ r1 < b0∧r1 < c_gl) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 let B01:=resB+B1;let C01:=resC+C1
 have hB_sp:B0=B01+B2:=by rw [hB_eq,hLb_sp];dsimp [B01];abel
 have hC_sp:C0=c_gl::ₘ(C01+C2):=by rw [hC_eq,hLc_sp];dsimp [C01];congr 1;abel
 have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=by
   intro x hx;rcases mem_add.mp hx with h1 | h2
   · exact mem_add.mpr (Or.inl (by rw [hB_sp];exact mem_add.mpr (Or.inl h1)))
   · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
 have hge2 : ∀ x ∈ B01+C01,2≤ x:=fun x hx => by
   rcases mem_add.mp (hsub x hx) with h1 | h2
   · exact hB0_ge2 x h1
   · exact hC0_ge2 x h2
 have hres_sub : ∀ x ∈ resB+resC,x ∈ B01+C01:=by
   intro x hx;dsimp [B01,C01];rcases mem_add.mp hx with h1 | h2
   · exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl h1)))
   · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h2)))
 have hnodiv' : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B01+C01 :=
   fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')
 by_cases hne:B01.sum≠ C01.sum
 · exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp hf1 hB1_ne hC1_ne hne hlo hhi
     (_m hge2
       (mem_cons_of_mem (hres_sub r1 hr1_mem))
       (mem_cons_of_mem (hres_sub r2 hr2_mem)) hnodiv')
 · push Not at hne;have hlt:=heq_ok hne
   have hmt0:_k B01.sum B01 C01 :=
     _aA hB1_ne hC1_ne (hres_sub r1 hr1_mem) (hres_sub r2 hr2_mem)
       hge2 rfl hne.symm hnodiv'
   have hd1:1≤ B01.sum:=by
     rcases exists_mem_of_ne_zero hB1_ne with ⟨u,hu⟩;have h1:u≤ B01.sum:=le_sum_of_mem hu;have h2:=hge2 u (mem_add.mpr (Or.inl hu));clear * - h1 h2;omega
   have hmt:_k (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·)) :=
     _R (mul_comm _ _) (_aB hd1 (by clear * - hm;omega) hmt0)
   exact _ak (x_star:=r1) hm hr hcop (by clear * - hp4;omega) hpqs
     hB0_pos hC0_pos hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp hf1 hB1_ne hne
     (hres_sub r1 hr1_mem) (by clear * - hlt;omega) (by clear * - hlt;omega) hmt

private lemma _bx {d p q s m r b0 c0 c_gl r1 r2 kf : ℕ}
   {B0 C0 resB resC:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLc_sort:Lc.Pairwise (· ≤ ·))
   (hLb_le : ∀ x ∈ Lb,x≤ b0) (hLc_le : ∀ y ∈ Lc,y≤ c_gl)
   (hB_eq:B0=resB+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ(resC+(Lc:Multiset ℕ)))
   (hres_card:resB.card+resC.card=2)
   (hr1_mem:r1 ∈ resB+resC) (hr2_mem:r2 ∈ resB+resC) (hr12_ne:r1≠ r2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hr1_b0:r1 < b0) (hr1_cgl:r1 < c_gl)
   (hkf1:1≤ kf) (hkf_Lb:kf≤ Lb.length) (hkf_le_f:kf≤ p - 3)
   (hf_kf_Lc:(p - 3) - kf+1≤ Lc.length)
   (hjump_hi:(c_gl : ℤ)≤ ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_e Lb kf : ℤ) - (_f Lc ((p - 3) - kf) : ℤ))
   (hjump_lo:((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_f Lb (kf - 1) : ℤ) - (_e Lc ((p - 3) - (kf - 1)) : ℤ)≤ -(b0 : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hf_sub:f - (kf - 1)=(f - kf)+1:=by dsimp [f];clear * - hkf_le_f hkf1;omega
 have hLb_gc:_e Lb kf≤ _f Lb (kf - 1)+Lb[0]'(by clear * - hkf1 hkf_Lb;omega):=by
   have:=_ao hLb_sort (k:=kf - 1) (by clear * - hkf1 hkf_Lb;omega)
   rw [Nat.sub_add_cancel hkf1] at this;exact this
 have hLc_gc:_e Lc (f - kf+1)≤ _f Lc (f - kf)+Lc[0]'(by clear * - hf_kf_Lc;omega) :=
   _ao hLc_sort (k:=f - kf) (by clear * - hf_kf_Lc;omega)
 have hLb0_le:Lb[0]'(by clear * - hkf1 hkf_Lb;omega)≤ b0:=hLb_le _ (getElem_mem _)
 have hLc0_le:Lc[0]'(by clear * - hf_kf_Lc;omega)≤ c_gl:=hLc_le _ (getElem_mem _)
 change ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_f Lb (kf - 1) : ℤ) - (_e Lc (f - (kf - 1)) : ℤ)≤ -(b0 : ℤ) at hjump_lo
 change (c_gl : ℤ)≤ ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_e Lb kf : ℤ) - (_f Lc (f - kf) : ℤ) at hjump_hi
 rw [hf_sub] at hjump_lo
 have hLb0_eq:Lb[0]'(by clear * - hkf1 hkf_Lb;omega)=b0:=by
   clear * - hjump_hi hjump_lo hLb_gc hLc_gc hLb0_le hLc0_le;omega
 have hLc0_eq:Lc[0]'(by clear * - hf_kf_Lc;omega)=c_gl:=by
   clear * - hjump_hi hjump_lo hLb_gc hLc_gc hLb0_le hLc0_le;omega
 have heq_cgl:((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_e Lb kf : ℤ) - (_f Lc (f - kf) : ℤ)=(c_gl : ℤ):=by
   clear * - hjump_hi hjump_lo hLb_gc hLc_gc hLb0_le hLc0_le;omega
 have hLb_all : ∀ x ∈ Lb,x=b0:=by
   intro x hx;rcases getElem_of_mem hx with ⟨i,hi,rfl⟩
   have hge:Lb[0]'(by clear * - hkf1 hkf_Lb;omega)≤ Lb[i]'hi :=
     _E hLb_sort (Nat.zero_le i) hi
   have hle:=hLb_le _ (getElem_mem hi);clear * - hge hle hLb0_eq;omega
 have hLc_all : ∀ y ∈ Lc,y=c_gl:=by
   intro y hy;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩
   have hge:Lc[0]'(by clear * - hf_kf_Lc;omega)≤ Lc[i]'hi :=
     _E hLc_sort (Nat.zero_le i) hi
   have hle:=hLc_le _ (getElem_mem hi);clear * - hge hle hLc0_eq;omega
 have hminB_eq:_e Lb kf=kf * b0:=_K hLb_all hkf_Lb
 have hmaxC_eq:_f Lc (f - kf)=(f - kf) * c_gl :=
   _a9 hLc_all (by clear * - hf_kf_Lc;omega)
 have hLb_sp:=_o Lb kf hkf_Lb;have hLc_sp:=_o Lc (f - kf+1) hf_kf_Lc
 have hC1_sum:((Lc.take (f - kf+1):List ℕ):Multiset ℕ).sum=(f - kf) * c_gl+c_gl:=by
   rw [hLc_sp.2.2,_K hLc_all hf_kf_Lc];ring
 have hB1_sum:((Lb.take kf:List ℕ):Multiset ℕ).sum=kf * b0:=by
   rw [hLb_sp.2.2,hminB_eq]
 have hr1_ge2:2≤ r1:=by
   rcases mem_add.mp hr1_mem with h1 | h2
   · exact hB0_ge2 r1 (by rw [hB_eq];exact mem_add.mpr (Or.inl h1))
   · exact hC0_ge2 r1 (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2)))
 rcases mem_add.mp hr1_mem with hr1B | hr1C
 ·
   let B01:=resB.erase r1+((Lb.take kf:List ℕ):Multiset ℕ);let B02:=r1::ₘ((Lb.drop kf:List ℕ):Multiset ℕ);let C01:=resC+((Lc.take (f - kf+1):List ℕ):Multiset ℕ);let C02:=((Lc.drop (f - kf+1):List ℕ):Multiset ℕ)
   have hB_sp:B0=B01+B02:=by
     calc B0=(r1::ₘresB.erase r1)+(((Lb.take kf:List ℕ):Multiset ℕ)+((Lb.drop kf:List ℕ):Multiset ℕ)):=by
           conv_lhs => rw [hB_eq,← cons_erase hr1B,← hLb_sp.1]
       _=(resB.erase r1+((Lb.take kf:List ℕ):Multiset ℕ))+(r1::ₘ((Lb.drop kf:List ℕ):Multiset ℕ)):=by
           rw [cons_add,add_cons,add_assoc]
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by
     calc C0=c_gl::ₘ(resC+(((Lc.take (f - kf+1):List ℕ):Multiset ℕ)+((Lc.drop (f - kf+1):List ℕ):Multiset ℕ))):=by
           rw [hC_eq,← hLc_sp.1]
       _=c_gl::ₘ((resC+((Lc.take (f - kf+1):List ℕ):Multiset ℕ))+((Lc.drop (f - kf+1):List ℕ):Multiset ℕ)):=by
           rw [add_assoc]
   have hresB_c:(resB.erase r1).card+1=resB.card:=by
     have:=congrArg Multiset.card (cons_erase hr1B);simp at this;exact this
   have hresB_s:r1+(resB.erase r1).sum=resB.sum:=by
     have:=congrArg Multiset.sum (cons_erase hr1B);simp at this;exact this
   have hf1:B01.card+C01.card+1=p:=by
     simp only [B01,C01,card_add,hLb_sp.2.1,hLc_sp.2.1];dsimp [f];clear * - hresB_c hres_card hkf_le_f hp4;omega
   have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ) = -(r1 : ℤ):=by
     simp only [B01,C01,sum_add,hB1_sum,hC1_sum];rw [hminB_eq,hmaxC_eq] at heq_cgl;clear * - heq_cgl hresB_s;omega
   have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
     rcases mem_add.mp hx with h1 | h2
     · exact mem_add.mpr (Or.inl (by rw [hB_sp];exact mem_add.mpr (Or.inl h1)))
     · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
   have hr2_in:r2 ∈ B01+C01:=by
     rcases mem_add.mp hr2_mem with h1 | h2
     · exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl ((mem_erase_of_ne hr12_ne.symm).mpr h1))))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h2)))
   have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=r1:=by rw [hdiff];simp
   exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp hf1
     (card_pos.mp (by simp only [B01,card_add,hLb_sp.2.1];clear * - hkf1;omega))
     (card_pos.mp (by simp only [C01,card_add,hLc_sp.2.1];clear * -;omega))
     (by clear * - hdiff hr1_ge2;omega)
     (by clear * - hdiff hr1_b0;omega) (by clear * - hdiff hr1_ge2;omega)
     (_m
       (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
       (by rw [hΔ_eq];exact mem_cons_self _ _)
       (mem_cons_of_mem hr2_in)
       (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))
 ·
   let B01:=resB+((Lb.take kf:List ℕ):Multiset ℕ);let B02:=((Lb.drop kf:List ℕ):Multiset ℕ);let C01:=resC.erase r1+((Lc.take (f - kf+1):List ℕ):Multiset ℕ);let C02:=r1::ₘ((Lc.drop (f - kf+1):List ℕ):Multiset ℕ)
   have hB_sp:B0=B01+B02:=by
     calc B0=resB+(((Lb.take kf:List ℕ):Multiset ℕ)+((Lb.drop kf:List ℕ):Multiset ℕ)):=by
           rw [hB_eq,← hLb_sp.1]
       _=(resB+((Lb.take kf:List ℕ):Multiset ℕ))+((Lb.drop kf:List ℕ):Multiset ℕ):=by
           rw [add_assoc]
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by
     calc C0=c_gl::ₘ((r1::ₘresC.erase r1)+(((Lc.take (f - kf+1):List ℕ):Multiset ℕ)+((Lc.drop (f - kf+1):List ℕ):Multiset ℕ))):=by
           conv_lhs => rw [hC_eq,← cons_erase hr1C,← hLc_sp.1]
       _=c_gl::ₘ((resC.erase r1+((Lc.take (f - kf+1):List ℕ):Multiset ℕ))+(r1::ₘ((Lc.drop (f - kf+1):List ℕ):Multiset ℕ))):=by
           rw [cons_add,add_cons,add_assoc]
   have hresC_c:(resC.erase r1).card+1=resC.card:=by
     have:=congrArg Multiset.card (cons_erase hr1C);simp at this;exact this
   have hresC_s:r1+(resC.erase r1).sum=resC.sum:=by
     have:=congrArg Multiset.sum (cons_erase hr1C);simp at this;exact this
   have hf1:B01.card+C01.card+1=p:=by
     simp only [B01,C01,card_add,hLb_sp.2.1,hLc_sp.2.1];dsimp [f];clear * - hresC_c hres_card hkf_le_f hp4;omega
   have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ)=(r1 : ℤ):=by
     simp only [B01,C01,sum_add,hB1_sum,hC1_sum];rw [hminB_eq,hmaxC_eq] at heq_cgl;clear * - heq_cgl hresC_s;omega
   have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
     rcases mem_add.mp hx with h1 | h2
     · exact mem_add.mpr (Or.inl (by rw [hB_sp];exact mem_add.mpr (Or.inl h1)))
     · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
   have hr2_in:r2 ∈ B01+C01:=by
     rcases mem_add.mp hr2_mem with h1 | h2
     · exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl h1)))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl ((mem_erase_of_ne hr12_ne.symm).mpr h2))))
   have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=r1:=by rw [hdiff];simp
   exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp hf1
     (card_pos.mp (by simp only [B01,card_add,hLb_sp.2.1];clear * - hkf1;omega))
     (card_pos.mp (by simp only [C01,card_add,hLc_sp.2.1];clear * -;omega))
     (by clear * - hdiff hr1_ge2;omega)
     (by clear * - hdiff hr1_ge2 hb0_pos;omega) (by clear * - hdiff hr1_cgl;omega)
     (_m
       (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
       (by rw [hΔ_eq];exact mem_cons_self _ _)
       (mem_cons_of_mem hr2_in)
       (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _a4 {d p q s m r b0 c0 c_gl r1 r2 : ℕ}
   {B0 C0 resB resC:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLc_sort:Lc.Pairwise (· ≤ ·))
   (hLb_le : ∀ x ∈ Lb,x≤ b0) (hLc_le : ∀ y ∈ Lc,y≤ c_gl)
   (hB_eq:B0=resB+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ(resC+(Lc:Multiset ℕ)))
   (hres_card:resB.card+resC.card=2)
   (hr1_mem:r1 ∈ resB+resC) (hr2_mem:r2 ∈ resB+resC) (hr12_ne:r1≠ r2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hr1_b0:r1 < b0) (hr1_cgl:r1 < c_gl)
   (hlohi:max (1 - resB.card) ((p - 3) - Lc.length)≤ min Lb.length ((p - 3) - (1 - resC.card)))
   (hP_hi : -((b0 : ℤ) - 1)≤ ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_f Lb (min Lb.length ((p - 3) - (1 - resC.card))) : ℤ) -
     (_e Lc ((p - 3) - min Lb.length ((p - 3) - (1 - resC.card))) : ℤ))
   (hQ_lo:((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_e Lb (max (1 - resB.card) ((p - 3) - Lc.length)) : ℤ) -
     (_f Lc ((p - 3) - max (1 - resB.card) ((p - 3) - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3;let lo:=max (1 - resB.card) (f - Lc.length);let hi:=min Lb.length (f - (1 - resC.card));let R : ℤ := (resB.sum : ℤ) - (resC.sum : ℤ)
 rcases _al
     (fun k => -((b0 : ℤ) - 1)≤ R+(_f Lb k : ℤ) - (_e Lc (f - k) : ℤ))
     hlohi hP_hi with ⟨kf,hkf_lo,hkf_hi,hkf_P,hkf_min⟩
 have hkf_Lb:kf≤ Lb.length:=le_trans hkf_hi (min_le_left _ _)
 have hf_kf_Lc:f - kf≤ Lc.length:=by dsimp [f];clear * - hkf_lo;omega
 have hkf_le_f:kf≤ f:=by dsimp [f];clear * - hkf_hi;omega
 have hB1_pos:1≤ resB.card+kf:=by clear * - hkf_lo;omega
 have hC1_pos:1≤ resC.card+(f - kf):=by dsimp [f];clear * - hkf_hi hp4;omega
 have hf1_eq : ∀ {B1 C1:Multiset ℕ},B1.card=kf→ C1.card=f - kf →
     (resB+B1).card+(resC+C1).card+1=p:=by
   intro B1 C1 h1 h2;simp only [card_add,h1,h2];clear * - hres_card hkf_le_f hp4;dsimp [f] at hkf_le_f;omega
 let minD : ℤ := R+(_e Lb kf : ℤ) - (_f Lc (f - kf) : ℤ);let maxD : ℤ := R+(_f Lb kf : ℤ) - (_e Lc (f - kf) : ℤ)
 have hmin_le_max:minD≤ maxD:=by
   have h1:=_aH hLb_sort hkf_Lb;have h2:=_aH hLc_sort hf_kf_Lc;dsimp [minD,maxD];clear * - h1 h2;omega

 have hdo_min : -((b0 : ℤ) - 1)≤ minD→ minD≤ (c_gl : ℤ) - 1 →
     ∃ x y z:Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
       fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
       x * y * z=1∧Transitive x y z:=by
   intro h1 h2;have hB:=_o Lb kf hkf_Lb
   have hC_ms:((Lc:Multiset ℕ).sort (· ≤ ·))=Lc:=_ab hLc_sort
   rcases _W (Lc:Multiset ℕ) (f - kf) (by simpa using hf_kf_Lc) with
     ⟨C1,C2,hCsp,hC1c,hC1s,_,_⟩
   rw [hC_ms] at hC1s
   exact _a3 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
     hBsum hCsum hcard hB_eq hC_eq hB.1.symm hCsp (hf1_eq hB.2.1 hC1c)
     (card_pos.mp (by simp [hB.2.1];clear * - hB1_pos;omega))
     (card_pos.mp (by simp [hC1c];clear * - hC1_pos;omega))
     hr1_mem hr2_mem hnodiv
     (by simp only [sum_add,hB.2.2,hC1s];dsimp [minD,R] at h1;clear * - h1;omega)
     (by simp only [sum_add,hB.2.2,hC1s];dsimp [minD,R] at h2;clear * - h2;omega)
     (fun _ => ⟨hr1_b0,hr1_cgl⟩)
 have hdo_max : -((b0 : ℤ) - 1)≤ maxD→ maxD≤ (c_gl : ℤ) - 1 →
     ∃ x y z:Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
       fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
       x * y * z=1∧Transitive x y z:=by
   intro h1 h2
   have hB_ms:((Lb:Multiset ℕ).sort (· ≤ ·))=Lb:=_ab hLb_sort
   rcases _W (Lb:Multiset ℕ) kf (by simpa using hkf_Lb) with
     ⟨B1,B2,hBsp,hB1c,hB1s,_,_⟩
   rw [hB_ms] at hB1s;have hC:=_o Lc (f - kf) hf_kf_Lc
   exact _a3 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
     hBsum hCsum hcard hB_eq hC_eq hBsp hC.1.symm (hf1_eq hB1c hC.2.1)
     (card_pos.mp (by simp [hB1c];clear * - hB1_pos;omega))
     (card_pos.mp (by simp [hC.2.1];clear * - hC1_pos;omega))
     hr1_mem hr2_mem hnodiv
     (by simp only [sum_add,hB1s,hC.2.2];dsimp [maxD,R] at h1;clear * - h1;omega)
     (by simp only [sum_add,hB1s,hC.2.2];dsimp [maxD,R] at h2;clear * - h2;omega)
     (fun _ => ⟨hr1_b0,hr1_cgl⟩)
 by_cases hjump:(c_gl : ℤ)≤ minD
 · have hkf_gt:lo < kf:=by
     by_contra hle
     have hkeq:kf=lo:=by dsimp [lo,f];clear * - hkf_lo hle;omega
     dsimp [minD,R,f] at hjump;rw [hkeq] at hjump;dsimp [lo,f] at hjump;clear * - hjump hQ_lo;omega
   have hkf_not:=hkf_min hkf_gt
   have hkf1:1≤ kf:=by clear * - hkf_gt;omega
   have hf_kf1_Lc:f - kf+1≤ Lc.length:=by
     dsimp [lo,f] at hkf_gt hkf_le_f ⊢;clear * - hkf_gt hkf_le_f;omega
   exact _bx hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
     hBsum hCsum hcard hLb_sort hLc_sort hLb_le hLc_le hB_eq hC_eq hres_card
     hr1_mem hr2_mem hr12_ne hnodiv hr1_b0 hr1_cgl hkf1 hkf_Lb hkf_le_f hf_kf1_Lc
     hjump (by dsimp [f,R] at hkf_not;clear * - hkf_not;omega)
 · by_cases hmin_in : -((b0 : ℤ) - 1)≤ minD
   · exact hdo_min hmin_in (by clear * - hjump;omega)
   · by_cases hmax_in:maxD≤ (c_gl : ℤ) - 1
     · exact hdo_max hkf_P hmax_in
     ·
       let mid1 : ℤ := R+(_f Lb kf : ℤ) - (_f Lc (f - kf) : ℤ)
       have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx =>
         hB0_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inr (mem_coe.mpr hx)))
       have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy =>
         hC0_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr hy))))
       have hr1_ge2:2≤ r1:=by
         rcases mem_add.mp hr1_mem with h1 | h2
         · exact hB0_ge2 r1 (by rw [hB_eq];exact mem_add.mpr (Or.inl h1))
         · exact hC0_ge2 r1 (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2)))
       by_cases hmid : -((b0 : ℤ) - 1)≤ mid1
       ·
         have hC_ms:((Lc:Multiset ℕ).sort (· ≤ ·))=Lc:=_ab hLc_sort
         rcases _W (Lc:Multiset ℕ) (f - kf) (by simpa using hf_kf_Lc) with
           ⟨C1,C2,hCsp,hC1c,hC1s,_,_⟩
         rw [hC_ms] at hC1s;let T:=resC.sum+_f Lc (f - kf)
         have hT_ge:resB.sum+b0≤ T:=by
           dsimp [T,minD,R] at hmin_in ⊢;clear * - hmin_in;omega
         let A:=T - resB.sum - (b0 - 1);let B:=T - resB.sum - 1
         have hAB:A≤ B:=by dsimp [A,B];clear * - hT_ge hr1_b0 hr1_ge2;omega
         have hgap_Lb:_bc (b0 - 2) Lb:=by
           intro i hi
           have h1:2≤ Lb[i]'(by clear * - hi;omega):=hLb_ge2 _ (getElem_mem _)
           have h2:Lb[i+1]'hi≤ b0:=hLb_le _ (getElem_mem _);clear * - h1 h2 hr1_b0 hr1_ge2;omega
         have hmin_le_B:_e Lb kf≤ B:=by
           dsimp [B,T,minD,R] at hmin_in ⊢;clear * - hmin_in hT_ge hr1_b0 hr1_ge2;omega
         have hA_le_max:A≤ _f Lb kf:=by
           dsimp [A,T,mid1,R] at hmid ⊢;clear * - hmid hT_ge hr1_b0 hr1_ge2;omega
         have hstep:A≤ _e Lb kf∨_f Lb kf≤ B∨b0 - 2≤ B - A+1:=by
           right;right;dsimp [A,B];clear * - hT_ge hb0_pos hr1_b0 hr1_ge2;omega
         rcases _a5 hLb_sort hgap_Lb hkf_Lb hAB hmin_le_B hA_le_max hstep with
           ⟨B1,B2,hBsp,hB1c,hB1_lo,hB1_hi⟩
         exact _a3 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
           hBsum hCsum hcard hB_eq hC_eq hBsp hCsp (hf1_eq hB1c hC1c)
           (card_pos.mp (by simp [hB1c];clear * - hB1_pos;omega))
           (card_pos.mp (by simp [hC1c];clear * - hC1_pos;omega))
           hr1_mem hr2_mem hnodiv
           (by simp only [sum_add,hC1s];dsimp [A,T] at hB1_lo;clear * - hB1_lo hT_ge hb0_pos;omega)
           (by simp only [sum_add,hC1s];dsimp [B,T] at hB1_hi;clear * - hB1_hi hT_ge hr1_cgl;omega)
           (fun _ => ⟨hr1_b0,hr1_cgl⟩)
       ·
         have hB_ms:((Lb:Multiset ℕ).sort (· ≤ ·))=Lb:=_ab hLb_sort
         rcases _W (Lb:Multiset ℕ) kf (by simpa using hkf_Lb) with
           ⟨B1,B2,hBsp,hB1c,hB1s,_,_⟩
         rw [hB_ms] at hB1s;let U:=resB.sum+_f Lb kf
         have hU_ge:resC.sum+c_gl≤ U:=by
           dsimp [U,maxD,R] at hmax_in ⊢;clear * - hmax_in;omega
         let A:=U - resC.sum - (c_gl - 1);let B:=U - resC.sum - 1
         have hAB:A≤ B:=by dsimp [A,B];clear * - hU_ge hr1_cgl hr1_ge2;omega
         have hgap_Lc:_bc (c_gl - 2) Lc:=by
           intro i hi
           have h1:2≤ Lc[i]'(by clear * - hi;omega):=hLc_ge2 _ (getElem_mem _)
           have h2:Lc[i+1]'hi≤ c_gl:=hLc_le _ (getElem_mem _);clear * - h1 h2 hr1_cgl hr1_ge2;omega
         have hmin_le_B:_e Lc (f - kf)≤ B:=by
           dsimp [B,U,maxD,R] at hmax_in ⊢;clear * - hmax_in hU_ge hr1_cgl hr1_ge2;omega
         have hA_le_max:A≤ _f Lc (f - kf):=by
           dsimp [A,U,mid1,R] at hmid ⊢;clear * - hmid hU_ge hr1_cgl hr1_ge2 hb0_pos;omega
         have hstep:A≤ _e Lc (f - kf)∨_f Lc (f - kf)≤ B∨c_gl - 2≤ B - A+1:=by
           right;right;dsimp [A,B];clear * - hU_ge hr1_cgl hr1_ge2;omega
         rcases _a5 hLc_sort hgap_Lc hf_kf_Lc hAB hmin_le_B hA_le_max hstep with
           ⟨C1,C2,hCsp,hC1c,hC1_lo,hC1_hi⟩
         exact _a3 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
           hBsum hCsum hcard hB_eq hC_eq hBsp hCsp (hf1_eq hB1c hC1c)
           (card_pos.mp (by simp [hB1c];clear * - hB1_pos;omega))
           (card_pos.mp (by simp [hC1c];clear * - hC1_pos;omega))
           hr1_mem hr2_mem hnodiv
           (by simp only [sum_add,hB1s];dsimp [B,U] at hC1_hi;clear * - hC1_hi hU_ge hb0_pos;omega)
           (by simp only [sum_add,hB1s];dsimp [A,U] at hC1_lo;clear * - hC1_lo hU_ge hr1_cgl;omega)
           (fun _ => ⟨hr1_b0,hr1_cgl⟩)

private lemma _bn {d p q s m r b0 c0 r1 r2 : ℕ}
   {B0 C0 resB resC:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_eq:B0=resB+(Lb:Multiset ℕ))
   (hC_eq:C0=r1::ₘ(resC+(Lc:Multiset ℕ)))
   (hres_card:resB.card=1∧resC.card=1)
   (hres_r:(resB={r2}∧resC={r1})∨(resB={r1}∧resC={r2}))
   (hLb_all : ∀ x ∈ Lb,x=r1) (hLc_all : ∀ y ∈ Lc,y=r1)
   (hr12:r1 < r2) (hr2_b0:r2≤ b0) (hndvd : ¬ (r1 ∣ r2))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hlohi:(p - 3) - Lc.length≤ min Lb.length (p - 3))
   (hP_hi : -((b0 : ℤ) - 1)≤ ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     ((min Lb.length (p - 3) * r1 : ℕ) : ℤ) - ((((p - 3) - min Lb.length (p - 3)) * r1 : ℕ) : ℤ))
   (hQ_lo:((resB.sum : ℤ) - (resC.sum : ℤ)) +
     ((((p - 3) - Lc.length) * r1 : ℕ) : ℤ) - ((((p - 3) - ((p - 3) - Lc.length)) * r1 : ℕ) : ℤ)≤ (r1 : ℤ) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3;let lo:=f - Lc.length;let hi:=min Lb.length f;let R : ℤ := (resB.sum : ℤ) - (resC.sum : ℤ);let D : ℕ → ℤ := fun k => R+((k * r1 : ℕ) : ℤ) - (((f - k) * r1 : ℕ) : ℤ)
 rcases _al (fun k => -((b0 : ℤ) - 1)≤ D k) hlohi hP_hi with
   ⟨kf,hkf_lo,hkf_hi,hkf_P,hkf_min⟩
 have hkf_Lb:kf≤ Lb.length:=le_trans hkf_hi (min_le_left _ _);have hkf_f:kf≤ f:=le_trans hkf_hi (min_le_right _ _)
 have hf_kf_Lc:f - kf≤ Lc.length:=by dsimp [f];clear * - hkf_lo;omega
 have hkf_Q:D kf≤ (r1 : ℤ) - 1:=by
   by_cases hkeq:kf=lo
   · rwa [hkeq]
   · have hnot:=hkf_min (by clear * - hkf_lo hkeq;omega)
     have hstep:D kf - D (kf - 1)=2 * (r1 : ℤ):=by
       dsimp [D]
       have h1:(kf - 1) * r1+r1=kf * r1:=by
         have hsub:(kf - 1)+1=kf:=by clear * - hkf_lo hkeq;omega
         rw [← Nat.add_one_mul,hsub]
       have h2:(f - kf) * r1+r1=(f - (kf - 1)) * r1:=by
         have hsub:(f - kf)+1=f - (kf - 1):=by clear * - hkf_f hkf_lo hkeq;omega
         rw [← Nat.add_one_mul,hsub]
       clear * - h1 h2;omega
     clear * - hnot hstep hr12 hr2_b0;omega
 have hB_sp:=_o Lb kf hkf_Lb;have hC_sp:=_o Lc (f - kf) hf_kf_Lc
 have hB1_sum:((Lb.take kf:List ℕ):Multiset ℕ).sum=kf * r1:=by
   rw [hB_sp.2.2,_K hLb_all hkf_Lb]
 have hC1_sum:((Lc.take (f - kf):List ℕ):Multiset ℕ).sum=(f - kf) * r1:=by
   rw [hC_sp.2.2,_K hLc_all hf_kf_Lc]
 have hne0:(resB+((Lb.take kf:List ℕ):Multiset ℕ)).sum ≠
     (resC+((Lc.take (f - kf):List ℕ):Multiset ℕ)).sum:=by
   intro heq;simp only [sum_add,hB1_sum,hC1_sum] at heq;apply hndvd;rcases hres_r with ⟨hB1,hC1⟩ | ⟨hB1,hC1⟩
   · rw [hB1,hC1] at heq;simp only [sum_singleton] at heq
     have h1:r2+kf * r1=(1+(f - kf)) * r1:=by nlinarith only [heq]
     have hle:kf≤ 1+(f - kf):=by nlinarith only [h1,hr12]
     refine ⟨1+(f - kf) - kf,?_⟩
     have:r1 * (1+(f - kf) - kf)+kf * r1=(1+(f - kf)) * r1:=by
       rw [mul_comm r1,← add_mul,Nat.sub_add_cancel hle]
     clear * - h1 this;omega
   · rw [hB1,hC1] at heq;simp only [sum_singleton] at heq
     have h1:(1+kf) * r1=r2+(f - kf) * r1:=by nlinarith only [heq]
     have hle:f - kf≤ 1+kf:=by nlinarith only [h1,hr12]
     refine ⟨1+kf - (f - kf),?_⟩
     have:r1 * (1+kf - (f - kf))+(f - kf) * r1=(1+kf) * r1:=by
       rw [mul_comm r1,← add_mul,Nat.sub_add_cancel hle]
     clear * - h1 this;omega
 have hr1_mem:r1 ∈ resB+resC:=by
   rcases hres_r with ⟨_,hC1⟩ | ⟨hB1,_⟩
   · exact mem_add.mpr (Or.inr (by rw [hC1];exact mem_singleton_self _))
   · exact mem_add.mpr (Or.inl (by rw [hB1];exact mem_singleton_self _))
 have hr2_mem:r2 ∈ resB+resC:=by
   rcases hres_r with ⟨hB1,_⟩ | ⟨_,hC1⟩
   · exact mem_add.mpr (Or.inl (by rw [hB1];exact mem_singleton_self _))
   · exact mem_add.mpr (Or.inr (by rw [hC1];exact mem_singleton_self _))
 exact _a3 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos
   hBsum hCsum hcard hB_eq hC_eq hB_sp.1.symm hC_sp.1.symm
   (by simp only [card_add,hB_sp.2.1,hC_sp.2.1];clear * - hres_card hkf_f hp4;dsimp [f] at hkf_f;omega)
   (card_pos.mp (by simp only [card_add];clear * - hres_card;omega))
   (card_pos.mp (by simp only [card_add];clear * - hres_card;omega))
   hr1_mem hr2_mem hnodiv
   (by simp only [sum_add,hB1_sum,hC1_sum];dsimp [D,R] at hkf_P;clear * - hkf_P;omega)
   (by simp only [sum_add,hB1_sum,hC1_sum];dsimp [D,R] at hkf_Q;clear * - hkf_Q;omega)
   (fun heq => absurd heq hne0)

private lemma _be {d p q s m r b0 c0 c_gl rb rc : ℕ}
   {B0 C0:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hLc_sort:Lc.Pairwise (· ≤ ·)) (hLc_le : ∀ y ∈ Lc,y≤ c_gl)
   (hB_eq:B0={rb}+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ({rc}+(Lc:Multiset ℕ)))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rb→ g ∣ rc→ g ∉ B0+C0)
   (hrc_lt_cgl:rc < c_gl)
   (hfl_Lc:p - 3+1≤ Lc.length)
   (hq_fail:(c_gl : ℤ)≤ (rb : ℤ) - (rc : ℤ) - (_f Lc (p - 3) : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hrb_le:rb≤ b0:=hB0_le rb (by rw [hB_eq];exact mem_add.mpr (Or.inl (mem_singleton_self _)))
 have hLc_sp:=_o Lc (f+1) hfl_Lc
 have hgc:_e Lc (f+1)≤ _f Lc f+c_gl :=
   _ae hLc_sort (by clear * - hfl_Lc;omega) hLc_le
 by_cases hst:rc+_e Lc (f+1)≤ b0 - 1
 ·
   let C01:=rc::ₘ((Lc.take (f+1):List ℕ):Multiset ℕ);let C02:=((Lc.drop (f+1):List ℕ):Multiset ℕ)
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by
     rw [hC_eq,← hLc_sp.1];rfl
   exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hC_sp
     (by simp only [C01,card_cons,hLc_sp.2.1];dsimp [f];clear * - hp4;omega)
     (by simp only [C01,sum_cons,hLc_sp.2.2];exact hst)
 ·
   have heq_rb:rb=rc+_e Lc (f+1):=by
     dsimp [f] at hst hgc ⊢;clear * - hst hq_fail hgc hrb_le hb0_pos;omega
   let B01:Multiset ℕ := {rb};let B02:Multiset ℕ := (Lb:Multiset ℕ);let C01:Multiset ℕ := ((Lc.take (f+1):List ℕ):Multiset ℕ);let C02:Multiset ℕ := rc::ₘ((Lc.drop (f+1):List ℕ):Multiset ℕ)
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by
     calc C0=c_gl::ₘ({rc}+(((Lc.take (f+1):List ℕ):Multiset ℕ)+((Lc.drop (f+1):List ℕ):Multiset ℕ))):=by
           rw [hC_eq,← hLc_sp.1]
       _=c_gl::ₘ(((Lc.take (f+1):List ℕ):Multiset ℕ)+(rc::ₘ((Lc.drop (f+1):List ℕ):Multiset ℕ))):=by
           rw [singleton_add,add_cons]
   have hrc2:2≤ rc:=hC0_ge2 rc (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_singleton_self _))))
   have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ)=(rc : ℤ):=by
     simp only [B01,sum_singleton,C01,hLc_sp.2.2];clear * - heq_rb;omega
   have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
     rcases mem_add.mp hx with h1 | h2
     · exact mem_add.mpr (Or.inl (by rw [hB_eq];exact mem_add.mpr (Or.inl h1)))
     · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
   have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=rc:=by rw [hdiff];simp
   exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hB_eq hC_sp
     (by simp only [C01,card_singleton,hLc_sp.2.1];dsimp [f];clear * - hp4;omega)
     (singleton_ne_zero rb)
     (card_pos.mp (by simp only [C01,hLc_sp.2.1];clear * -;omega))
     (by dsimp [B01,C01] at hdiff ⊢;clear * - hdiff hrc2;omega)
     (by dsimp [B01,C01] at hdiff ⊢;clear * - hdiff hrc2 hb0_pos;omega)
     (by dsimp [B01,C01] at hdiff ⊢;clear * - hdiff hrc_lt_cgl;omega)
     (_m
       (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
       (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_singleton_self rb))))
       (by rw [hΔ_eq];exact mem_cons_self _ _)
       (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _bO {d p q s m r b0 c0 c_gl r1 r2 : ℕ}
   {B0 C0:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hLc_sort:Lc.Pairwise (· ≤ ·)) (hLc_le : ∀ y ∈ Lc,y≤ c_gl)
   (hB_eq:B0=(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ({r1,r2}+(Lc:Multiset ℕ)))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hr1_lt_cgl:r1 < c_gl)
   (hLb1:1≤ Lb.length) (hf_Lc:p - 3≤ Lc.length)
   (hq_fail:(c_gl : ℤ)≤ (_e Lb 1 : ℤ) - ((r1+r2 : ℕ) : ℤ) - (_f Lc ((p - 3) - 1) : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3
 have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hLb_sp:=_o Lb 1 hLb1;have hLc_sp:=_o Lc f hf_Lc
 have hminB_le:_e Lb 1≤ b0:=by
   have h1:=_ah (L:=Lb.take 1) (a:=b0)
     (fun x hx => hB0_le x (by rw [hB_eq];exact mem_coe.mpr (mem_of_mem_take hx)))
   have h2:(Lb.take 1).length=1:=length_take_of_le hLb1;dsimp [_e];rw [h2,one_mul] at h1;exact h1
 have hgc:_e Lc f≤ _f Lc (f - 1)+c_gl:=by
   have:=_ae hLc_sort (k:=f - 1) (by clear * - hf_Lc hf1;omega) hLc_le
   rwa [Nat.sub_add_cancel hf1] at this
 by_cases hst:r1+r2+_e Lc f≤ b0 - 1
 · let C01:Multiset ℕ := {r1,r2}+((Lc.take f:List ℕ):Multiset ℕ);let C02:Multiset ℕ := ((Lc.drop f:List ℕ):Multiset ℕ)
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by rw [hC_eq,← hLc_sp.1];dsimp [C01,C02];congr 1
   exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hC_sp
     (by simp only [C01,card_add,card_pair,hLc_sp.2.1];dsimp [f];clear * - hp4;omega)
     (by simp only [C01,sum_add,sum_pair,hLc_sp.2.2];exact hst)
 · have heq_minB:_e Lb 1=r1+r2+_e Lc f:=by
     dsimp [f] at hst hgc ⊢;clear * - hst hq_fail hgc hminB_le hb0_pos;omega
   let B01:Multiset ℕ := ((Lb.take 1:List ℕ):Multiset ℕ);let B02:Multiset ℕ := ((Lb.drop 1:List ℕ):Multiset ℕ);let C01:Multiset ℕ := r2::ₘ((Lc.take f:List ℕ):Multiset ℕ);let C02:Multiset ℕ := r1::ₘ((Lc.drop f:List ℕ):Multiset ℕ)
   have hB_sp:B0=B01+B02:=by rw [hB_eq,← hLb_sp.1]
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by
     calc C0=c_gl::ₘ((r1::ₘ{r2})+(((Lc.take f:List ℕ):Multiset ℕ)+((Lc.drop f:List ℕ):Multiset ℕ))):=by
           rw [hC_eq,← hLc_sp.1];rfl
       _=c_gl::ₘ((r2::ₘ((Lc.take f:List ℕ):Multiset ℕ))+(r1::ₘ((Lc.drop f:List ℕ):Multiset ℕ))):=by
           congr 1;rw [cons_add,singleton_add,cons_add,add_cons,cons_swap]
   have hr1_2:2≤ r1:=hC0_ge2 r1 (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp))))
   have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ)=(r1 : ℤ):=by
     simp only [B01,C01,sum_cons,hLb_sp.2.2,hLc_sp.2.2];clear * - heq_minB;omega
   have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
     rcases mem_add.mp hx with h1 | h2
     · exact mem_add.mpr (Or.inl (by rw [hB_sp];exact mem_add.mpr (Or.inl h1)))
     · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
   have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=r1:=by rw [hdiff];simp
   exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
     (by simp only [B01,C01,card_cons,hLb_sp.2.1,hLc_sp.2.1];dsimp [f];clear * - hp4;omega)
     (card_pos.mp (by simp only [B01,hLb_sp.2.1];decide))
     (cons_ne_zero)
     (by clear * - hdiff hr1_2;omega)
     (by clear * - hdiff hr1_2 hb0_pos;omega)
     (by clear * - hdiff hr1_lt_cgl;omega)
     (_m
       (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
       (by rw [hΔ_eq];exact mem_cons_self _ _)
       (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
       (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _bP {d p q s m r b0 c0 c_gl r1 r2 : ℕ}
   {B0 C0:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hB_eq:B0={r1,r2}+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ(Lc:Multiset ℕ))
   (hLc_le : ∀ y ∈ Lc,y≤ c_gl)
   (hr1_min : ∀ x ∈ B0+C0,r1≤ x)
   (hr1_not_C:r1 ∉ C0)
   (hr2_min : ∀ x ∈ B0+C0,¬ (r1 ∣ x)→ r2≤ x) (hndvd : ¬ (r1 ∣ r2))
   (hf_Lc:p - 3≤ Lc.length)
   (hq_fail:(c_gl : ℤ)≤ ((r1+r2 : ℕ) : ℤ) - (_f Lc (p - 3) : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3
 have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hcgl_mem:c_gl ∈ C0:=by rw [hC_eq];exact mem_cons_self _ _
 have hr1_lt_C : ∀ y ∈ C0,r1 < y:=fun y hy => by
   have h1:=hr1_min y (mem_add.mpr (Or.inr hy));have h2:y≠ r1:=fun heq => hr1_not_C (heq ▸ hy);clear * - h1 h2;omega
 have hmaxC_ge:f * (r1+1)≤ _f Lc f:=by
   have h1:=_ag (L:=Lc.drop (Lc.length - f)) (a:=r1+1)
     (fun y hy => by
       have hyC:y ∈ C0:=by rw [hC_eq];exact mem_cons_of_mem (mem_coe.mpr (mem_of_mem_drop hy))
       have:=hr1_lt_C y hyC;clear * - this;omega)
   have h2:(Lc.drop (Lc.length - f)).length=f:=by simp;clear * - hf_Lc;omega
   dsimp [_f];rw [h2] at h1;exact h1
 have hcgl_lt_r2:c_gl < r2:=by
   have h1:r1+1≤ _f Lc f:=by nlinarith only [hmaxC_ge,hf1]
   dsimp [f] at h1;clear * - hq_fail h1;omega
 have hr2_le_b0:r2≤ b0:=hB0_le r2 (by rw [hB_eq];exact mem_add.mpr (Or.inl (by simp)))
 have hc0_pos:1≤ c0:=by have h1:=hC0_ge2 c_gl hcgl_mem;have h2:=hC0_le c_gl hcgl_mem;clear * - h1 h2;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hnodiv2 : ∀ g : ℕ,2≤ g→ g ∣ r2→ g ∣ c_gl→ g ∉ B0+C0:=by
   intro g hg hgr2 hgcgl hgmem
   by_cases h1:r1 ∣ g
   · exact hndvd (dvd_trans h1 hgr2)
   · have hle1:=hr2_min g hgmem h1
     have hle2:=_M (by have:=hC0_ge2 c_gl hcgl_mem;clear * - this;omega) hgcgl
     clear * - hle1 hle2 hcgl_lt_r2;omega

 have hLc_ne:(Lc:Multiset ℕ)≠ 0:=card_pos.mp (by simp;clear * - hf_Lc hf1;omega)
 rcases _A hLc_ne with ⟨c_gl2,hcgl2_mem,hcgl2_max⟩
 let Lb2:=(r1::ₘ(Lb:Multiset ℕ)).sort (· ≤ ·)
 let Lc2:=((Lc:Multiset ℕ).erase c_gl2).sort (· ≤ ·)
 have hLb2_ms:(Lb2:Multiset ℕ)=r1::ₘ(Lb:Multiset ℕ):=sort_eq _ (· ≤ ·)
 have hLc2_ms:(Lc2:Multiset ℕ)=(Lc:Multiset ℕ).erase c_gl2:=sort_eq _ (· ≤ ·)
 have hB_eq2:B0={r2}+(Lb2:Multiset ℕ):=by
   rw [hB_eq,hLb2_ms];simp only [insert_eq_cons,← singleton_add];abel
 have hC_eq2:C0=c_gl2::ₘ({c_gl}+(Lc2:Multiset ℕ)):=by
   rw [hC_eq,hLc2_ms,singleton_add];have:=cons_erase hcgl2_mem
   conv_lhs => rw [← this]
   simp only [← singleton_add];abel
 have hLb2_len:Lb2.length=B0.card - 1:=by
   have:=congrArg Multiset.card hB_eq2;simp at this;clear * - this hB0_card3;omega
 have hLc2_len:Lc2.length=C0.card - 2:=by
   have:=congrArg Multiset.card hC_eq2;simp at this;clear * - this hC0_card3;omega
 have hLb2_le : ∀ x ∈ Lb2,x≤ b0:=fun x hx =>
   hB0_le x (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr hx)))
 have hLc2_le : ∀ y ∈ Lc2,y≤ c_gl2:=fun y hy =>
   hcgl2_max y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr hy))
 have hcgl2_le_cgl:c_gl2≤ c_gl:=hLc_le c_gl2 (mem_coe.mp hcgl2_mem)
 have hr1_lt_cgl2:r1 < c_gl2:=hr1_lt_C c_gl2 (by rw [hC_eq];exact mem_cons_of_mem hcgl2_mem)
 have h2f:2 * f+4≤ B0.card+C0.card:=by dsimp [f];clear * - hcard hpq hp4;omega
 have hlohi2:f - Lc2.length≤ min Lb2.length f:=by
   rw [hLb2_len,hLc2_len];clear * - h2f hB0_card3 hC0_card3;omega
 have hP_hi2 : -((b0 : ℤ) - 1)≤ (r2 : ℤ) - (c_gl : ℤ) +
     (_f Lb2 (min Lb2.length f) : ℤ) - (_e Lc2 (f - min Lb2.length f) : ℤ):=by
   by_cases hhi_f:f≤ Lb2.length
   · rw [min_eq_right hhi_f,Nat.sub_self];simp only [_e,take_zero,sum_nil,Nat.cast_zero,sub_zero]
     have:2≤ _f Lb2 f:=by
       have hge2 : ∀ x ∈ Lb2,2≤ x:=fun x hx =>
         hB0_ge2 x (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr hx)))
       have:=_bl hge2 hhi_f;clear * - this hf1;omega
     clear * - hcgl_lt_r2 this hb0_pos;omega
   · have hhi_L:min Lb2.length f=Lb2.length:=min_eq_left (by clear * - hhi_f;omega)
     rw [hhi_L]
     have hmaxB:_f Lb2 Lb2.length=B0.sum - r2:=by
       have h1:_f Lb2 Lb2.length=Lb2.sum:=by simp [_f]
       have h2:=congrArg Multiset.sum hB_eq2;simp at h2;clear * - h1 h2;omega
     have hminC:_e Lc2 (f - Lb2.length)≤ C0.sum - c_gl - c_gl2:=by
       have h2:(Lc2.take (f - Lb2.length)).sum+(Lc2.drop (f - Lb2.length)).sum=Lc2.sum:=by
         rw [← sum_append,take_append_drop]
       have h3:=congrArg Multiset.sum hC_eq2;simp at h3;dsimp [_e];clear * - h2 h3;omega
     have hbal:b0+B0.sum=c0+C0.sum:=by
       have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by rw [mul_add,mul_add];clear * - hBsum hCsum;omega
       exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
     have hr2_le_B:r2≤ B0.sum:=le_sum_of_mem (by rw [hB_eq2];exact mem_add.mpr (Or.inl (mem_singleton_self _)))
     have hcgl_cgl2:c_gl+c_gl2≤ C0.sum:=by
       have:=congrArg Multiset.sum hC_eq2;simp at this;clear * - this;omega
     rw [hmaxB];clear * - hminC hbal hr2_le_B hcgl_cgl2 hc0_pos hcgl2_le_cgl hr1_lt_cgl2;omega

 let lo2:=f - Lc2.length
 by_cases hQ_lo2:(r2 : ℤ) - (c_gl : ℤ)+(_e Lb2 lo2 : ℤ) - (_f Lc2 (f - lo2) : ℤ)≤ (c_gl2 : ℤ) - 1
 ·
   let R2 : ℤ := (r2 : ℤ) - (c_gl : ℤ)
   rcases _al (fun k => -((b0 : ℤ) - 1)≤ R2+(_f Lb2 k : ℤ) - (_e Lc2 (f - k) : ℤ))
       hlohi2 hP_hi2 with ⟨kf,hkf_lo,hkf_hi,hkf_P,hkf_min⟩
   have hkf_Lb:kf≤ Lb2.length:=le_trans hkf_hi (min_le_left _ _);have hkf_f:kf≤ f:=le_trans hkf_hi (min_le_right _ _)
   have hf_kf_Lc:f - kf≤ Lc2.length:=by dsimp [f];clear * - hkf_lo;omega
   have hLb2_sort:Lb2.Pairwise (· ≤ ·):=pairwise_sort _ _
   have hLc2_sort:Lc2.Pairwise (· ≤ ·):=pairwise_sort _ _
   have hLb2_ge2 : ∀ x ∈ Lb2,2≤ x:=fun x hx =>
     hB0_ge2 x (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr hx)))
   have hLc2_ge2 : ∀ y ∈ Lc2,2≤ y:=fun y hy =>
     hC0_ge2 y (by rw [hC_eq2];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr hy))))
   have hr1_ge2:2≤ r1:=hB0_ge2 r1 (by rw [hB_eq];exact mem_add.mpr (Or.inl (by simp)))
   have hLb2_0 : ∀ hpos:0 < Lb2.length,Lb2[0]'hpos=r1:=fun hpos => by
     have hr1_in:r1 ∈ Lb2:=by rw [← mem_coe,hLb2_ms];exact mem_cons_self _ _
     rcases getElem_of_mem hr1_in with ⟨i,hi,hi_eq⟩;have h1:Lb2[0]'hpos≤ Lb2[i]'hi:=_E hLb2_sort (Nat.zero_le i) hi
     have h2:=hr1_min (Lb2[0]'hpos) (mem_add.mpr (Or.inl (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr (getElem_mem hpos))))))
     rw [hi_eq] at h1;clear * - h1 h2;omega
   let minD : ℤ := R2+(_e Lb2 kf : ℤ) - (_f Lc2 (f - kf) : ℤ);let maxD : ℤ := R2+(_f Lb2 kf : ℤ) - (_e Lc2 (f - kf) : ℤ)
   have hno_jump:minD≤ (c_gl2 : ℤ) - 1:=by
     by_contra hgt
     have hkf_gt:lo2 < kf:=by
       by_contra hle;have hkeq:kf=lo2:=by clear * - hkf_lo hle;omega
       dsimp [minD,R2] at hgt;rw [hkeq] at hgt;clear * - hgt hQ_lo2;omega
     have hnot:=hkf_min hkf_gt
     have hkf1:1≤ kf:=by clear * - hkf_gt;omega
     have hLb_gc:=_ao hLb2_sort (k:=kf - 1) (by clear * - hkf1 hkf_Lb;omega)
     rw [Nat.sub_add_cancel hkf1] at hLb_gc
     have hLc_gc:=_ao hLc2_sort (k:=f - kf) (by dsimp [lo2] at hkf_gt;clear * - hkf_gt hkf_f;omega)
     have h0eq:=hLb2_0 (by clear * - hkf1 hkf_Lb;omega)
     have hLc0:Lc2[0]'(by dsimp [lo2] at hkf_gt;clear * - hkf_gt hkf_f;omega)≤ c_gl2:=hLc2_le _ (getElem_mem _)
     have hfsub:f - (kf - 1)=(f - kf)+1:=by clear * - hkf1 hkf_f;omega
     rw [hfsub] at hnot;rw [h0eq] at hLb_gc
     have hr1_lt_b0:r1 < b0:=by clear * - hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0;omega
     dsimp [minD,R2] at hgt hnot;clear * - hgt hnot hLb_gc hLc_gc hLc0 hr1_lt_b0;omega

   have happly : ∀ (B1 B2 C1 C2:Multiset ℕ),(Lb2:Multiset ℕ)=B1+B2 →
       (Lc2:Multiset ℕ)=C1+C2→ B1.card=kf→ C1.card=f - kf →
       -((b0 : ℤ) - 1)≤ (r2 : ℤ)+(B1.sum : ℤ) - ((c_gl : ℤ)+(C1.sum : ℤ)) →
       (r2 : ℤ)+(B1.sum : ℤ) - ((c_gl : ℤ)+(C1.sum : ℤ))≤ (c_gl2 : ℤ) - 1 →
       (r2+B1.sum=c_gl+C1.sum→ r1 ∈ B1) →
       ∃ x y z:Perm (Fin d),
         fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
         fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
         fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
         x * y * z=1∧Transitive x y z:=by
     intro B1 B2 C1 C2 hBsp hCsp hB1c hC1c hlo1 hhi1 heq1;let B01:=r2::ₘB1;let C01:=c_gl::ₘC1
     have hB_s:B0=B01+B2:=by rw [hB_eq2,hBsp];dsimp [B01];simp only [← singleton_add];abel
     have hC_s:C0=c_gl2::ₘ(C01+C2):=by rw [hC_eq2,hCsp];dsimp [C01];congr 1;simp only [← singleton_add];abel
     have hf1':B01.card+C01.card+1=p:=by
       simp only [B01,C01,card_cons,hB1c,hC1c];dsimp [f] at hkf_f;clear * - hkf_f hp4;omega
     have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
       rcases mem_add.mp hx with h1 | h2
       · exact mem_add.mpr (Or.inl (by rw [hB_s];exact mem_add.mpr (Or.inl h1)))
       · exact mem_add.mpr (Or.inr (by rw [hC_s];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
     have hge2 : ∀ x ∈ B01+C01,2≤ x:=fun x hx => by
       rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2
     by_cases hne:B01.sum≠ C01.sum
     · exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
         hb0_pos hc0_pos hBsum hCsum hcard hB_s hC_s hf1' cons_ne_zero cons_ne_zero hne
         (by simp only [B01,C01,sum_cons];clear * - hlo1;omega)
         (by simp only [B01,C01,sum_cons];clear * - hhi1;omega)
         (_m hge2
           (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))))
           (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
           (fun g hg h1 h2 hm' => hnodiv2 g hg h1 h2 (hsub g hm')))
     · push Not at hne
       have hr1_in_B1:r1 ∈ B1:=heq1 (by simpa [B01,C01] using hne)
       have hmt0:_k B01.sum B01 C01 :=
         _aA cons_ne_zero cons_ne_zero
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
           (mem_add.mpr (Or.inr (mem_cons_self _ _)))
           hge2 rfl hne.symm (fun g hg h1 h2 hm' => hnodiv2 g hg h1 h2 (hsub g hm'))
       have hd1:1≤ B01.sum:=by
         have h1:=hge2 r2 (mem_add.mpr (Or.inl (mem_cons_self _ _)));have h2:=le_sum_of_mem (mem_cons_self r2 B1);dsimp [B01];clear * - h1 h2;omega
       have hmt:_k (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·)) :=
         _R (mul_comm _ _) (_aB hd1 (by clear * - hm;omega) hmt0)
       exact _ak (x_star:=r1) hm hr hcop (by clear * - hp4;omega) hpqs
         hB0_pos hC0_pos hb0_pos hc0_pos hBsum hCsum hcard hB_s hC_s hf1' cons_ne_zero hne
         (mem_add.mpr (Or.inl (mem_cons_of_mem hr1_in_B1)))
         (by clear * - hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0;omega)
         (by clear * - hr1_lt_cgl2;omega) hmt
   by_cases hmin_in : -((b0 : ℤ) - 1)≤ minD
   · by_cases hmin0:minD=0∧kf=0
     ·
       by_cases hmax_pos:1≤ maxD∧maxD≤ (c_gl2 : ℤ) - 1
       · have hB:=_o Lb2 kf hkf_Lb;have hC:=_o Lc2 (f - kf) hf_kf_Lc
         have hmax_eq:(r2 : ℤ)+(((Lb2.take kf:List ℕ):Multiset ℕ).sum : ℤ) -
             ((c_gl : ℤ)+(((Lc2.take (f - kf):List ℕ):Multiset ℕ).sum : ℤ))=maxD:=by
           rw [hB.2.2,hC.2.2];dsimp [maxD,R2];rw [hmin0.2];simp only [_e,_f,take_zero,sum_nil,Nat.cast_zero,add_zero,Nat.sub_zero,List.drop_length];ring
         exact happly _ _ _ _ hB.1.symm hC.1.symm hB.2.1 hC.2.1
           (by rw [hmax_eq];clear * - hmax_pos hb0_pos;omega)
           (by rw [hmax_eq];exact hmax_pos.2)
           (fun heq => by have h0:maxD=0:=(by rw [← hmax_eq];clear * - heq;omega);clear * - h0 hmax_pos;omega)
       ·
         by_cases hmax_ge:(c_gl2 : ℤ)≤ maxD
         · have hB:=_o Lb2 kf hkf_Lb
           have hU_ge:c_gl+c_gl2≤ r2:=by
             dsimp [maxD,R2] at hmax_ge;rw [hmin0.2] at hmax_ge;simp [_f] at hmax_ge;clear * - hmax_ge;omega
           let A:=r2 - c_gl - (c_gl2 - 1);let B:=r2 - c_gl - 1
           have hgap_Lc2:_bc (c_gl2 - 2) Lc2:=fun i hi => by
             have h1:2≤ Lc2[i]'(by clear * - hi;omega):=hLc2_ge2 _ (getElem_mem _)
             have h2:Lc2[i+1]'hi≤ c_gl2:=hLc2_le _ (getElem_mem _);clear * - h1 h2 hr1_lt_cgl2 hr1_ge2;omega
           have hAB:A≤ B:=by dsimp [A,B];clear * - hU_ge hr1_lt_cgl2 hr1_ge2;omega
           have hmin_B:_e Lc2 f≤ B:=by
             dsimp [B,maxD,R2] at hmax_ge ⊢;rw [hmin0.2] at hmax_ge;simp [_f] at hmax_ge;clear * - hmax_ge hU_ge hr1_lt_cgl2 hr1_ge2;omega
           have hA_max:A≤ _f Lc2 f:=by
             dsimp [A,minD,R2] at hmin0 ⊢;rw [hmin0.2] at hmin0;simp [_e] at hmin0;clear * - hmin0 hU_ge hr1_lt_cgl2 hr1_ge2;omega
           rcases _a5 (A:=A) (B:=B) hLc2_sort hgap_Lc2 (by rw [hmin0.2] at hf_kf_Lc;simpa using hf_kf_Lc)
               hAB hmin_B hA_max (Or.inr (Or.inr (by dsimp [A,B];clear * - hU_ge hr1_lt_cgl2 hr1_ge2;omega))) with
             ⟨C1,C2,hCsp,hC1c,hC1_lo,hC1_hi⟩
           have hBsum0:((Lb2.take kf:List ℕ):Multiset ℕ).sum=0:=by rw [hmin0.2];simp
           exact happly _ _ _ _ hB.1.symm hCsp hB.2.1 (by rw [hmin0.2];simpa using hC1c)
             (by rw [hBsum0];dsimp [B] at hC1_hi;clear * - hC1_hi hU_ge hb0_pos hr1_lt_cgl2 hr1_ge2;omega)
             (by rw [hBsum0];dsimp [A] at hC1_lo;clear * - hC1_lo hU_ge hr1_lt_cgl2 hr1_ge2;omega)
             (fun heq => by rw [hBsum0] at heq;dsimp [B] at hC1_hi;clear * - heq hC1_hi hU_ge hr1_lt_cgl2 hr1_ge2;omega)
         ·
           have hr1_dvd_C : ∀ y ∈ C0,r1 ∣ y:=fun y hy => by
             by_contra hnd
             have h1:=hr2_min y (mem_add.mpr (Or.inr hy)) hnd
             have h2:y≤ c_gl:=by
               rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy'
               · exact le_refl _
               · exact hLc_le y (mem_coe.mp hy')
             clear * - h1 h2 hcgl_lt_r2;omega
           have hr1_dvd_max:r1 ∣ _f Lc2 f:=by
             have hgen : ∀ L:List ℕ,(∀ y ∈ L,r1 ∣ y)→ r1 ∣ L.sum:=by
               intro L;induction L with
               | nil => intro _;simp
               | cons a tl ih => intro hL;simp only [List.sum_cons];exact dvd_add (hL a (by simp)) (ih (fun x hx => hL x (by simp [hx])))
             exact hgen _ (fun y hy => hr1_dvd_C y (by
               rw [hC_eq2];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr (mem_of_mem_drop hy))))))
           have hr2_eq:r2=c_gl+_f Lc2 f:=by
             dsimp [minD,R2] at hmin0;rw [hmin0.2] at hmin0;simp [_e] at hmin0;clear * - hmin0;omega
           exact absurd (hr2_eq ▸ dvd_add (hr1_dvd_C c_gl hcgl_mem) hr1_dvd_max) hndvd
     ·
       have hB:=_o Lb2 kf hkf_Lb
       have hC_ms:((Lc2:Multiset ℕ).sort (· ≤ ·))=Lc2 :=
         _ab hLc2_sort
       rcases _W (Lc2:Multiset ℕ) (f - kf) (by simpa using hf_kf_Lc) with
         ⟨C1,C2,hCsp,hC1c,hC1s,_,_⟩
       rw [hC_ms] at hC1s
       exact happly _ _ _ _ hB.1.symm hCsp hB.2.1 hC1c
         (by rw [hB.2.2,hC1s];dsimp [minD,R2] at hmin_in;clear * - hmin_in;omega)
         (by rw [hB.2.2,hC1s];dsimp [minD,R2] at hno_jump;clear * - hno_jump;omega)
         (fun heq => by
           have hkf1:1≤ kf:=by
             by_contra h0;have hkf0:kf=0:=by clear * - h0;omega
             apply hmin0;refine ⟨?_,hkf0⟩;rw [hB.2.2,hC1s] at heq;dsimp [minD,R2];clear * - heq;omega
           have h0lt:0 < (Lb2.take kf).length:=by rw [length_take_of_le hkf_Lb];exact hkf1
           have hget:(Lb2.take kf)[0]'h0lt=r1:=by
             rw [List.getElem_take];exact hLb2_0 (by clear * - hkf1 hkf_Lb;omega)
           exact mem_coe.mpr (hget ▸ getElem_mem h0lt))
   ·
     let mid1 : ℤ := R2+(_f Lb2 kf : ℤ) - (_f Lc2 (f - kf) : ℤ)
     by_cases hmid : -((b0 : ℤ) - 1)≤ mid1
     ·
       have hC_ms:((Lc2:Multiset ℕ).sort (· ≤ ·))=Lc2 :=
         _ab hLc2_sort
       rcases _W (Lc2:Multiset ℕ) (f - kf) (by simpa using hf_kf_Lc) with
         ⟨C1,C2,hCsp,hC1c,hC1s,_,_⟩
       rw [hC_ms] at hC1s;let T:=c_gl+_f Lc2 (f - kf)
       have hT_ge:r2+b0≤ T:=by dsimp [T,minD,R2] at hmin_in ⊢;clear * - hmin_in;omega
       let A:=T - r2 - (b0 - 1);let B:=T - r2 - 1
       have hgap_Lb2:_bc (b0 - 2) Lb2:=fun i hi => by
         have h1:2≤ Lb2[i]'(by clear * - hi;omega):=hLb2_ge2 _ (getElem_mem _)
         have h2:Lb2[i+1]'hi≤ b0:=hLb2_le _ (getElem_mem _);clear * - h1 h2 hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0 hr1_ge2;omega
       rcases _a5 (A:=A) (B:=B) hLb2_sort hgap_Lb2 hkf_Lb
           (by dsimp [A,B];clear * - hT_ge hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0 hr1_ge2;omega)
           (by dsimp [B,T,minD,R2] at hmin_in ⊢;clear * - hmin_in hT_ge hb0_pos;omega)
           (by dsimp [A,T,mid1,R2] at hmid hT_ge ⊢;clear * - hmid hT_ge hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0 hr1_ge2;omega)
           (Or.inr (Or.inr (by dsimp [A,B];clear * - hT_ge hr1_lt_cgl2 hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0 hr1_ge2;omega))) with
         ⟨B1,B2,hBsp,hB1c,hB1_lo,hB1_hi⟩
       exact happly B1 B2 C1 C2 hBsp hCsp hB1c hC1c
         (by rw [hC1s];dsimp [A,T] at hB1_lo hT_ge ⊢;clear * - hB1_lo hT_ge hb0_pos;omega)
         (by rw [hC1s];dsimp [B,T] at hB1_hi hT_ge ⊢;clear * - hB1_hi hT_ge hb0_pos hr1_lt_cgl2;omega)
         (fun heq => by rw [hC1s] at heq;dsimp [B,T] at hB1_hi hT_ge ⊢;clear * - heq hB1_hi hT_ge hb0_pos;omega)
     ·
       have hB_ms:((Lb2:Multiset ℕ).sort (· ≤ ·))=Lb2 :=
         _ab hLb2_sort
       rcases _W (Lb2:Multiset ℕ) kf (by simpa using hkf_Lb) with
         ⟨B1,B2,hBsp,hB1c,hB1s,_,_⟩
       rw [hB_ms] at hB1s
       by_cases hmax_lt_cgl2:maxD≤ (c_gl2 : ℤ) - 1
       · by_cases hmax_ne0:maxD≠ 0
         · have hC:=_o Lc2 (f - kf) hf_kf_Lc
           exact happly B1 B2 _ _ hBsp hC.1.symm hB1c hC.2.1
             (by rw [hB1s,hC.2.2];dsimp [maxD,R2] at hkf_P;clear * - hkf_P;omega)
             (by rw [hB1s,hC.2.2];dsimp [maxD,R2] at hmax_lt_cgl2;clear * - hmax_lt_cgl2;omega)
             (fun heq => by rw [hB1s,hC.2.2] at heq;exfalso;apply hmax_ne0;dsimp [maxD,R2];clear * - heq;omega)
         ·
           push Not at hmax_ne0;let U:=r2+_f Lb2 kf
           have hU_eq:U=c_gl+_e Lc2 (f - kf):=by
             dsimp [U,maxD,R2] at hmax_ne0 ⊢;clear * - hmax_ne0;omega
           let A:=_e Lc2 (f - kf)+1;let B:=_e Lc2 (f - kf)+(b0 - 1)
           have hgap_Lc2:_bc (c_gl2 - 2) Lc2:=fun i hi => by
             have h1:2≤ Lc2[i]'(by clear * - hi;omega):=hLc2_ge2 _ (getElem_mem _)
             have h2:Lc2[i+1]'hi≤ c_gl2:=hLc2_le _ (getElem_mem _);clear * - h1 h2 hr1_lt_cgl2 hr1_ge2;omega
           have hcgl2_le_b0:c_gl2≤ b0:=by clear * - hcgl2_le_cgl hcgl_lt_r2 hr2_le_b0;omega
           rcases _a5 (A:=A) (B:=B) hLc2_sort hgap_Lc2 hf_kf_Lc
               (by dsimp [A,B];clear * - hcgl2_le_b0 hr1_lt_cgl2 hr1_ge2;omega)
               (by dsimp [B];clear * - hb0_pos;omega)
               (by dsimp [A,mid1,R2] at hmid ⊢;clear * - hmid hU_eq hb0_pos;omega)
               (Or.inr (Or.inr (by dsimp [A,B];clear * - hcgl2_le_b0 hr1_lt_cgl2 hr1_ge2;omega))) with
             ⟨C1,C2,hCsp,hC1c,hC1_lo,hC1_hi⟩
           exact happly B1 B2 C1 C2 hBsp hCsp hB1c hC1c
             (by rw [hB1s];dsimp [B] at hC1_hi;clear * - hC1_hi hU_eq hb0_pos;omega)
             (by rw [hB1s];dsimp [A] at hC1_lo;clear * - hC1_lo hU_eq hr1_lt_cgl2;omega)
             (fun heq => by rw [hB1s] at heq;dsimp [A] at hC1_lo;clear * - heq hC1_lo hU_eq;omega)
       ·
         let U:=r2+_f Lb2 kf
         have hU_ge:c_gl+c_gl2≤ U:=by
           dsimp [U,maxD,R2] at hmax_lt_cgl2 ⊢;clear * - hmax_lt_cgl2;omega
         let A:=U - c_gl - (c_gl2 - 1);let B:=U - c_gl - 1
         have hgap_Lc2:_bc (c_gl2 - 2) Lc2:=fun i hi => by
           have h1:2≤ Lc2[i]'(by clear * - hi;omega):=hLc2_ge2 _ (getElem_mem _)
           have h2:Lc2[i+1]'hi≤ c_gl2:=hLc2_le _ (getElem_mem _);clear * - h1 h2 hr1_lt_cgl2 hr1_ge2;omega
         rcases _a5 (A:=A) (B:=B) hLc2_sort hgap_Lc2 hf_kf_Lc
             (by dsimp [A,B];clear * - hU_ge hr1_lt_cgl2 hr1_ge2;omega)
             (by dsimp [B,U,maxD,R2] at hmax_lt_cgl2 ⊢;clear * - hmax_lt_cgl2 hU_ge hr1_lt_cgl2 hr1_ge2;omega)
             (by dsimp [A,U,mid1,R2] at hmid hU_ge ⊢;clear * - hmid hU_ge hr1_lt_cgl2 hr1_ge2 hb0_pos;omega)
             (Or.inr (Or.inr (by dsimp [A,B];clear * - hU_ge hr1_lt_cgl2 hr1_ge2;omega))) with
           ⟨C1,C2,hCsp,hC1c,hC1_lo,hC1_hi⟩
         exact happly B1 B2 C1 C2 hBsp hCsp hB1c hC1c
           (by rw [hB1s];dsimp [B,U] at hC1_hi hU_ge ⊢;clear * - hC1_hi hU_ge hb0_pos hr1_lt_cgl2;omega)
           (by rw [hB1s];dsimp [A,U] at hC1_lo hU_ge ⊢;clear * - hC1_lo hU_ge hr1_lt_cgl2;omega)
           (fun heq => by rw [hB1s] at heq;dsimp [B,U] at hC1_hi hU_ge ⊢;clear * - heq hC1_hi hU_ge hr1_lt_cgl2;omega)
 ·
   have hlo2_0:lo2=0:=by
     by_contra hne
     have hlo2_pos:1≤ lo2:=by clear * - hne;omega
     have hf_sub:f - lo2=Lc2.length:=by dsimp [lo2] at hlo2_pos ⊢;clear * - hlo2_pos;omega
     have hmaxC:_f Lc2 (f - lo2)=C0.sum - c_gl - c_gl2:=by
       rw [hf_sub];have h1:_f Lc2 Lc2.length=Lc2.sum:=by simp [_f]
       have h2:=congrArg Multiset.sum hC_eq2;simp at h2;clear * - h1 h2;omega
     have hlo2_lt_Lb2:lo2 < Lb2.length:=by
       dsimp [lo2];rw [hLb2_len,hLc2_len];clear * - h2f hB0_card3 hC0_card3 hp4;dsimp [f] at h2f;omega
     have hminB:_e Lb2 lo2+2≤ B0.sum - r2:=by
       have h2:(Lb2.take lo2).sum+(Lb2.drop lo2).sum=Lb2.sum:=by
         rw [← sum_append,take_append_drop]
       have h3:=congrArg Multiset.sum hB_eq2;simp at h3
       have hdrop_ge:2≤ (Lb2.drop lo2).sum:=by
         have hpos:0 < (Lb2.drop lo2).length:=by simp;exact hlo2_lt_Lb2
         have hge2:2≤ (Lb2.drop lo2)[0]'hpos :=
           hB0_ge2 _ (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr (mem_of_mem_drop (getElem_mem hpos)))))
         have hle:=List.le_sum_of_mem (getElem_mem hpos);clear * - hge2 hle;omega
       dsimp [_e];clear * - h2 h3 hdrop_ge;omega
     have hbal:b0+B0.sum=c0+C0.sum:=by
       have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by rw [mul_add,mul_add];clear * - hBsum hCsum;omega
       exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
     have hr2_le_B:r2≤ B0.sum:=le_sum_of_mem (by rw [hB_eq2];exact mem_add.mpr (Or.inl (mem_singleton_self _)))
     have hc_le_C:c_gl+c_gl2≤ C0.sum:=by have:=congrArg Multiset.sum hC_eq2;simp at this;clear * - this;omega
     rw [hmaxC] at hQ_lo2;clear * - hQ_lo2 hminB hbal hcb hr2_le_B hc_le_C;omega

   have hfl_Lc2:f+1≤ Lc2.length:=by

     by_contra hlt
     have hf_eq:f=Lc2.length:=by dsimp [lo2] at hlo2_0;clear * - hlo2_0 hlt;omega
     have hmaxC:_f Lc2 (f - lo2)=C0.sum - c_gl - c_gl2:=by
       rw [hlo2_0,Nat.sub_zero,hf_eq];simp [_f];have h2:=congrArg Multiset.sum hC_eq2;simp at h2;clear * - h2;omega
     have hr2_lt_B:r2+2≤ B0.sum:=by
       have h1:=congrArg Multiset.sum hB_eq2;simp at h1
       have h2:2≤ Lb2.sum:=by
         have hpos:0 < Lb2.length:=by rw [hLb2_len];clear * - hB0_card3;omega
         have hge2:2≤ Lb2[0]'hpos :=
           hB0_ge2 _ (by rw [hB_eq2];exact mem_add.mpr (Or.inr (mem_coe.mpr (getElem_mem hpos))))
         exact le_trans hge2 (List.le_sum_of_mem (getElem_mem hpos))
       clear * - h1 h2;omega
     have hbal:b0+B0.sum=c0+C0.sum:=by
       have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by rw [mul_add,mul_add];clear * - hBsum hCsum;omega
       exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
     have hc_le_C:c_gl+c_gl2≤ C0.sum:=by have:=congrArg Multiset.sum hC_eq2;simp at this;clear * - this;omega
     rw [hmaxC,hlo2_0] at hQ_lo2;simp [_e] at hQ_lo2;clear * - hQ_lo2 hr2_lt_B hbal hcb hc_le_C;omega

   have hLc2_sort:Lc2.Pairwise (· ≤ ·):=pairwise_sort _ _
   have hgc:_e Lc2 (f+1)≤ _f Lc2 f+c_gl2 :=
     _ae hLc2_sort (by clear * - hfl_Lc2;omega) hLc2_le
   rw [hlo2_0,Nat.sub_zero] at hQ_lo2;simp [_e] at hQ_lo2
   by_cases hlt_cgl:c_gl2 < c_gl
   ·
     have hLc2_sp:=_o Lc2 (f+1) hfl_Lc2;let C01:=c_gl2::ₘ((Lc2.take (f+1):List ℕ):Multiset ℕ);let C02:=((Lc2.drop (f+1):List ℕ):Multiset ℕ)
     have hC_sp:C0=c_gl::ₘ(C01+C02):=by
       calc C0=c_gl2::ₘ({c_gl}+(((Lc2.take (f+1):List ℕ):Multiset ℕ)+((Lc2.drop (f+1):List ℕ):Multiset ℕ))):=by
             rw [hC_eq2,← hLc2_sp.1]
         _=c_gl::ₘ((c_gl2::ₘ((Lc2.take (f+1):List ℕ):Multiset ℕ))+((Lc2.drop (f+1):List ℕ):Multiset ℕ)):=by
             rw [singleton_add,cons_add,cons_swap]
     exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
       hb0_pos hc0_pos hBsum hCsum hcard hC_sp
       (by simp only [C01,card_cons,hLc2_sp.2.1];dsimp [f];clear * - hp4;omega)
       (by simp only [C01,sum_cons,hLc2_sp.2.2];clear * - hQ_lo2 hgc hlt_cgl hr2_le_b0;omega)
   ·

     have hcgl_eq:c_gl2=c_gl:=by clear * - hcgl2_le_cgl hlt_cgl;omega
     by_cases hst:c_gl+_e Lc2 (f+1)≤ b0 - 1
     · have hLc2_sp:=_o Lc2 (f+1) hfl_Lc2;let C01:=c_gl2::ₘ((Lc2.take (f+1):List ℕ):Multiset ℕ);let C02:=((Lc2.drop (f+1):List ℕ):Multiset ℕ)
       have hC_sp:C0=c_gl::ₘ(C01+C02):=by
         calc C0=c_gl2::ₘ({c_gl}+(((Lc2.take (f+1):List ℕ):Multiset ℕ)+((Lc2.drop (f+1):List ℕ):Multiset ℕ))):=by
               rw [hC_eq2,← hLc2_sp.1]
           _=c_gl::ₘ((c_gl2::ₘ((Lc2.take (f+1):List ℕ):Multiset ℕ))+((Lc2.drop (f+1):List ℕ):Multiset ℕ)):=by
               rw [singleton_add,cons_add,cons_swap]
       exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
         hb0_pos hc0_pos hBsum hCsum hcard hC_sp
         (by simp only [C01,card_cons,hLc2_sp.2.1];dsimp [f];clear * - hp4;omega)
         (by simp only [C01,sum_cons,hLc2_sp.2.2,hcgl_eq];exact hst)
     · have hr2_eq:r2=c_gl+_e Lc2 (f+1):=by
         clear * - hst hQ_lo2 hgc hcgl_eq hr2_le_b0;omega
       have hr1_dvd_C : ∀ y ∈ C0,r1 ∣ y:=fun y hy => by
         by_contra hnd
         have h1:=hr2_min y (mem_add.mpr (Or.inr hy)) hnd
         have h2:y≤ c_gl:=by
           rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy'
           · exact le_refl _
           · exact hLc_le y (mem_coe.mp hy')
         clear * - h1 h2 hcgl_lt_r2;omega
       have hr1_dvd_min:r1 ∣ _e Lc2 (f+1):=by
         have hgen : ∀ L:List ℕ,(∀ y ∈ L,r1 ∣ y)→ r1 ∣ L.sum:=by
           intro L;induction L with
           | nil => intro _;simp
           | cons a tl ih => intro hL;simp only [List.sum_cons];exact dvd_add (hL a (by simp)) (ih (fun x hx => hL x (by simp [hx])))
         exact hgen _ (fun y hy => hr1_dvd_C y (by
           rw [hC_eq2];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr (mem_of_mem_take hy))))))
       exact absurd (hr2_eq ▸ dvd_add (hr1_dvd_C c_gl hcgl_mem) hr1_dvd_min) hndvd

private lemma _bA {d p q s m r b0 c0 r1 r2 : ℕ}
   {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (_hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hr1_min : ∀ x ∈ B0+C0,r1≤ x)
   (hr12:r1 < r2) (hr2_B:r2 ∈ B0)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hr1_lt_c0:r1 < c0)
   (hC_all:C0=Multiset.replicate C0.card r1)
   (hnot_B_const : ¬ ∀ x ∈ B0,x=r2)
   (hex_gt : ∃ x ∈ B0.erase r2,r1 < x) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3;let N:=C0.card
 have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hc0_pos:1≤ c0:=by clear * - hr1_lt_c0;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hbal:b0+B0.sum=c0+N * r1:=by
   have hCs:C0.sum=N * r1:=by conv_lhs => rw [hC_all];simp [N]
   have h1:m * (b0+B0.sum)=m * (c0+N * r1):=by
     rw [hCs] at hCsum;rw [mul_add,mul_add];clear * - hBsum hCsum;omega
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 have hp_le_N:p≤ N:=by
   have hB_ge:B0.card * r1+1≤ B0.sum:=by
     have h1:=cons_erase hr2_B
     have h2:=_a (s:=B0.erase r2) (m:=r1)
       (fun x hx => hr1_min x (mem_add.mpr (Or.inl (mem_of_mem_erase hx))))
     have h3:(B0.erase r2).card+1=B0.card:=by have:=congrArg Multiset.card h1;simp at this;exact this
     have h4:r2+(B0.erase r2).sum=B0.sum:=by have:=congrArg Multiset.sum h1;simp at this;exact this
     nlinarith only [h2,h3,h4,hr12]
   have hAN:B0.card+1≤ N:=by
     have hr1_pos:1≤ r1:=by
       have:=hC0_ge2 r1 (by rw [hC_all];exact mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩)
       clear * - this;omega
     nlinarith only [hbal,hB_ge,hcb,hr1_pos]
   clear * - hAN hcard hpq;dsimp [N] at hAN ⊢;omega
 by_cases hst:(p - 1) * r1≤ b0 - 1
 · have hC_sp:C0=r1::ₘ(Multiset.replicate (p - 1) r1+Multiset.replicate (N - p) r1):=by
     rw [hC_all,_d N 1 r1 (by clear * - hC0_card3;omega),
       _d (N - 1) (p - 1) r1 (by clear * - hp_le_N hp4;omega),
       (show N - 1 - (p - 1)=N - p from (by clear * - hp_le_N hp4;omega))]
     simp only [replicate_one,singleton_add]
   exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hC_sp (by simp) (by simp [hst])
 · have hb0_le_pr1:b0≤ (p - 1) * r1:=by clear * - hst hb0_pos;omega
   have hBer_ne:B0.erase r2≠ 0:=card_pos.mp (by rw [card_erase_of_mem hr2_B,Nat.pred_eq_sub_one];clear * - hB0_card3;omega)
   rcases _A hBer_ne with ⟨c_gl2,hcgl2_mem,hcgl2_max⟩
   have hr1_lt_cgl2:r1 < c_gl2:=by
     rcases hex_gt with ⟨x,hx,hlt⟩;have:=hcgl2_max x hx;clear * - this hlt;omega
   let Lb2:List ℕ := List.replicate (N - 1) r1
   let Lc2:List ℕ := ((B0.erase r2).erase c_gl2).sort (· ≤ ·)
   have hLb2_ms:(Lb2:Multiset ℕ)=Multiset.replicate (N - 1) r1:=coe_replicate _ _
   have hLc2_ms:(Lc2:Multiset ℕ)=(B0.erase r2).erase c_gl2:=sort_eq _ (· ≤ ·)
   have hC_eq2:C0={r1}+(Lb2:Multiset ℕ):=by
     rw [hLb2_ms,singleton_add,hC_all,_d N 1 r1 (by clear * - hC0_card3;omega)]
     simp only [replicate_one,singleton_add]
   have hB_eq2:B0=c_gl2::ₘ({r2}+(Lc2:Multiset ℕ)):=by
     rw [hLc2_ms,singleton_add];have h1:=cons_erase hcgl2_mem;have h2:=cons_erase hr2_B
     conv_lhs => rw [← h2,← h1]
     simp only [← singleton_add];abel
   have hLb2_len:Lb2.length=N - 1:=by simp [Lb2]
   have hLc2_len:Lc2.length=B0.card - 2:=by
     have:=congrArg Multiset.card hB_eq2;simp at this;clear * - this hB0_card3;omega
   have hf_le_N1:f≤ Lb2.length:=by rw [hLb2_len];dsimp [f];clear * - hp_le_N hp4;omega
   have hhi2:min Lb2.length f=f:=min_eq_right hf_le_N1;have hlo2_hi2:f - Lc2.length≤ f:=Nat.sub_le _ _
   have hP_hi2 : -((c0 : ℤ) - 1)≤ (r1 : ℤ) - (r2 : ℤ)+(_f Lb2 f : ℤ) - (_e Lc2 (f - f) : ℤ):=by
     rw [Nat.sub_self];simp only [_e,take_zero,sum_nil,Nat.cast_zero,sub_zero]
     have hmaxB:_f Lb2 f=f * r1:=_a9 (fun x hx => by simp [Lb2] at hx;exact hx.2) hf_le_N1
     rw [hmaxB];have hr2_le:r2≤ b0:=hB0_le r2 hr2_B
     have hpr1:(p - 1) * r1=f * r1+2 * r1:=by
       dsimp [f];have:p - 1=(p - 3)+2:=by clear * - hp4;omega
       rw [this,add_mul]
     clear * - hr2_le hb0_le_pr1 hpr1 hr1_lt_c0;omega
   let lo2:=f - Lc2.length
   by_cases hQ_lo2:(r1 : ℤ) - (r2 : ℤ)+(_e Lb2 lo2 : ℤ) - (_f Lc2 (f - lo2) : ℤ)≤ (c_gl2 : ℤ) - 1
   · apply _aa
     exact _a4 hm hr hcop hp4 hpqs hC0_ge2 hB0_ge2 hc0_pos hb0_pos hCsum hBsum
       (by clear * - hcard;omega)
       (by simp [Lb2,List.pairwise_replicate]) (pairwise_sort _ _)
       (fun x hx => by simp [Lb2] at hx;rw [hx.2];clear * - hr1_lt_c0;omega)
       (fun y hy => hcgl2_max y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr hy)))
       hC_eq2 hB_eq2 (by simp) (by simp) (by simp) (ne_of_lt hr12)
       (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (by rwa [add_comm] at hm'))
       hr1_lt_c0 hr1_lt_cgl2 (by simp only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)];change f - Lc2.length≤ min Lb2.length f;rw [hhi2];exact hlo2_hi2)
       (by simp only [card_singleton,sum_singleton,Nat.sub_self,Nat.sub_zero];change -((c0 : ℤ) - 1)≤ (r1 : ℤ) - (r2 : ℤ)+(_f Lb2 (min Lb2.length f) : ℤ) - (_e Lc2 (f - min Lb2.length f) : ℤ);rw [hhi2];exact hP_hi2)
       (by simp only [card_singleton,sum_singleton,Nat.sub_self,max_eq_right (Nat.zero_le _)];exact hQ_lo2)
   ·
     have hlo2_pos:1≤ lo2:=by
       by_contra h0;have hlo0:lo2=0:=by clear * - h0;omega
       rw [hlo0] at hQ_lo2;simp [_e] at hQ_lo2;clear * - hQ_lo2 hr12 hr1_lt_cgl2;omega
     have hlo2_eq:lo2=p - 1 - B0.card:=by
       dsimp [lo2,f] at hlo2_pos ⊢;rw [hLc2_len] at hlo2_pos ⊢;clear * - hlo2_pos hB0_card3 hp4;omega
     have hBsum_le:B0.sum≤ (lo2+1) * r1:=by
       have hfl:f - lo2=Lc2.length:=by dsimp [lo2] at hlo2_pos ⊢;clear * - hlo2_pos;omega
       have hminB:_e Lb2 lo2=lo2 * r1 :=
         _K (fun x hx => by simp [Lb2] at hx;exact hx.2) (le_trans hlo2_hi2 hf_le_N1)
       have hmaxC:_f Lc2 (f - lo2)=B0.sum - r2 - c_gl2:=by
         rw [hfl];have h1:_f Lc2 Lc2.length=Lc2.sum:=by simp [_f]
         have h2:=congrArg Multiset.sum hB_eq2;simp at h2;clear * - h1 h2;omega
       have hr2c:r2+c_gl2≤ B0.sum:=by have:=congrArg Multiset.sum hB_eq2;simp at this;clear * - this;omega
       rw [hminB,hmaxC] at hQ_lo2
       have:(lo2+1) * r1=lo2 * r1+r1:=by ring
       clear * - hQ_lo2 hr2c this;omega
     have hlo2_le_N2:lo2+1≤ N - 1:=by clear * - hlo2_eq hp_le_N hB0_card3 hp4;omega

     by_cases hB_eq_hi:B0.sum=(lo2+1) * r1
     ·
       have hex_sm : ∃ x ∈ B0,x < b0∧(x=r2∨r2 ∈ B0.erase x):=by
         by_cases hr2_lt:r2 < b0
         · exact ⟨r2,hr2_B,hr2_lt,Or.inl rfl⟩
         · have hr2_eq:r2=b0:=by have:=hB0_le r2 hr2_B;clear * - this hr2_lt;omega
           have hex : ∃ x ∈ B0,x≠ r2:=by by_contra hno;push Not at hno;exact hnot_B_const hno
           rcases hex with ⟨x,hx,hne⟩
           exact ⟨x,hx,by have:=hB0_le x hx;clear * - this hne hr2_eq;omega,
             Or.inr ((mem_erase_of_ne hne.symm).mpr hr2_B)⟩
       rcases hex_sm with ⟨x_sm,hx_mem,hx_lt,hx_r2⟩;let B01:=B0.erase x_sm;let C01:=Multiset.replicate (lo2+1) r1;let C02:=Multiset.replicate (N - 1 - (lo2+1)) r1
       have hB_sp:B0=B01+{x_sm}:=by rw [add_comm,singleton_add,cons_erase hx_mem]
       have hC_sp:C0=r1::ₘ(C01+C02):=by
         rw [hC_all,_d N 1 r1 (by clear * - hC0_card3;omega),
           _d (N - 1) (lo2+1) r1 hlo2_le_N2]
         simp only [replicate_one,singleton_add];rfl
       have hB01_sum:x_sm+B01.sum=B0.sum:=by
         have:=congrArg Multiset.sum (cons_erase hx_mem);simp at this;exact this
       have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ) = -(x_sm : ℤ):=by
         simp only [C01,sum_replicate,smul_eq_mul];clear * - hB01_sum hB_eq_hi;omega
       have hx2:=hB0_ge2 x_sm hx_mem
       have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
         rcases mem_add.mp hx with h1 | h2
         · exact mem_add.mpr (Or.inl (mem_of_mem_erase h1))
         · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
       have hr1_in:r1 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01) :=
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * -;omega,rfl⟩)))
       have hr2_in:r2 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01):=by
         rcases hx_r2 with rfl | hmem
         · have hΔ : Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=x_sm:=by rw [hdiff];simp
           rw [hΔ];exact mem_cons_self _ _
         · exact mem_cons_of_mem (mem_add.mpr (Or.inl hmem))
       exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
         hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
         (by simp only [B01,C01,card_erase_of_mem hx_mem,Nat.pred_eq_sub_one,card_replicate]
             clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
         (card_pos.mp (by rw [card_erase_of_mem hx_mem,Nat.pred_eq_sub_one];clear * - hB0_card3;omega))
         (card_pos.mp (by simp [C01]))
         (by clear * - hdiff hx2;omega) (by clear * - hdiff hx_lt;omega) (by clear * - hdiff hx2;omega)
         (_m
           (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
           hr1_in hr2_in (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))
     · by_cases hB_eq_lo:B0.sum=lo2 * r1
       ·
         have hN_lo:p - 1≤ N - lo2:=by
           clear * - hcard hpq hlo2_eq hB0_card3 hlo2_pos hp4;dsimp [N] at *;omega
         have hmul:(p - 1) * r1≤ (N - lo2) * r1:=Nat.mul_le_mul_right r1 hN_lo
         have hmul2:(N - lo2) * r1+lo2 * r1=N * r1:=by
           rw [← add_mul,Nat.sub_add_cancel (by clear * - hlo2_le_N2;omega)]
         clear * - hbal hB_eq_lo hmul hmul2 hc0_pos hb0_le_pr1;omega
       ·
         let C01:=Multiset.replicate lo2 r1;let C02:=Multiset.replicate (N - 1 - lo2) r1
         have hC_sp:C0=r1::ₘ(C01+C02):=by
           rw [hC_all,_d N 1 r1 (by clear * - hC0_card3;omega),
             _d (N - 1) lo2 r1 (by clear * - hlo2_le_N2;omega)]
           simp only [replicate_one,singleton_add];rfl
         have hsub : ∀ x ∈ B0+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl h1)
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         have hdiff_lo : -((b0 : ℤ) - 1)≤ (B0.sum : ℤ) - ((lo2 * r1 : ℕ) : ℤ):=by
           have h1:lo2 * r1≤ N * r1:=Nat.mul_le_mul_right r1 (by clear * - hlo2_le_N2;omega)
           clear * - hbal h1 hc0_pos;omega
         have hdiff_hi:(B0.sum : ℤ) - ((lo2 * r1 : ℕ) : ℤ)≤ (r1 : ℤ) - 1:=by
           have:(lo2+1) * r1=lo2 * r1+r1:=by ring
           clear * - hBsum_le hB_eq_hi this;omega
         exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard (by simp:B0=B0+0) hC_sp
           (by simp only [C01,card_replicate];clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
           (card_pos.mp (by clear * - hB0_card3;omega))
           (card_pos.mp (by simp [C01];exact hlo2_pos))
           (by simp only [C01,sum_replicate,smul_eq_mul];exact hB_eq_lo)
           (by simp only [C01,sum_replicate,smul_eq_mul];clear * - hdiff_lo;omega)
           (by simp only [C01,sum_replicate,smul_eq_mul];exact hdiff_hi)
           (_m
             (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hlo2_pos;omega,rfl⟩))))
             (mem_cons_of_mem (mem_add.mpr (Or.inl hr2_B)))
             (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _aP {B01 C01:Multiset ℕ} {r1 r2 : ℕ}
   (hge2 : ∀ x ∈ B01+C01,2≤ x)
   (hgr1:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ r1)
   (hgr2:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ r2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B01+C01) :
   ((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd *
     (B01.card+C01.card)≤ max B01.sum C01.sum:=by
 set g:=((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd
 have hmax:B01.sum+C01.sum≤ 2 * max B01.sum C01.sum:=by
   rcases le_total B01.sum C01.sum with h | h
   · rw [max_eq_right h];clear * - h;omega
   · rw [max_eq_left h];clear * - h;omega
 by_cases hg1:g≤ 1
 · have hsum:=_a hge2;simp only [card_add,sum_add] at hsum;nlinarith only [hg1,hsum,hmax]
 · have hg2:2≤ g:=by clear * - hg1;omega
   have hg_not:g ∉ B01+C01:=hnodiv g hg2 hgr1 hgr2
   have hge_2g : ∀ x ∈ B01+C01,2 * g≤ x:=fun x hx => by
     rcases gcd_dvd (mem_cons_of_mem hx) with ⟨k,hk⟩
     have hk0:k≠ 0:=by intro h0;rw [h0,mul_zero] at hk;rw [hk] at hx;have h0':=hge2 0 hx;clear * - h0';omega
     have hk1:k≠ 1:=by intro h1;rw [h1,mul_one] at hk;rw [hk] at hx;exact hg_not hx
     have hk2:2≤ k:=by clear * - hk0 hk1;omega
     change 2 * g≤ x;rw [hk];change 2 * g≤ g * k;nlinarith only [hk2,hg2]
   have hsum:=_a hge_2g;simp only [card_add,sum_add] at hsum;nlinarith only [hsum,hmax]

private lemma _bp {d p q s m r b0 c0 r1 r2 : ℕ}
   {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hr1_min : ∀ x ∈ B0+C0,r1≤ x)
   (hr12:r1 < r2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hC_r2:C0=r2::ₘMultiset.replicate (C0.card - 1) r1)
   (hex_gt : ∃ x ∈ B0,r1 < x)
   (hbal:b0+B0.sum=c0+r2+(C0.card - 1) * r1)
   (hst : ¬ (p - 1≤ C0.card - 1∧r2+(p - 2) * r1≤ b0 - 1))
   (hr1_B:r1 ∈ B0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3;let N:=C0.card
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hr2_c0:r2≤ c0:=hC0_le r2 (by rw [hC_r2];exact mem_cons_self _ _)
 have hr1_lt_c0:r1 < c0:=by clear * - hr12 hr2_c0;omega
 have hc0_pos:1≤ c0:=by clear * - hr1_lt_c0;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hBer_ne:B0.erase r1≠ 0:=card_pos.mp (by rw [card_erase_of_mem hr1_B,Nat.pred_eq_sub_one];clear * - hB0_card3;omega)
 rcases _A hBer_ne with ⟨c_gl2,hcgl2_mem,hcgl2_max⟩
 have hr1_lt_cgl2:r1 < c_gl2:=by
   rcases hex_gt with ⟨x,hx,hlt⟩;have hx':x ∈ B0.erase r1:=(mem_erase_of_ne (ne_of_gt hlt)).mpr hx;have:=hcgl2_max x hx';clear * - this hlt;omega
 let Lb2:List ℕ := List.replicate (N - 1) r1
 let Lc2:List ℕ := ((B0.erase r1).erase c_gl2).sort (· ≤ ·)
 have hLb2_ms:(Lb2:Multiset ℕ)=Multiset.replicate (N - 1) r1:=coe_replicate _ _
 have hLc2_ms:(Lc2:Multiset ℕ)=(B0.erase r1).erase c_gl2:=sort_eq _ (· ≤ ·)
 have hC_eq2:C0={r2}+(Lb2:Multiset ℕ):=by rw [hLb2_ms,singleton_add,hC_r2]
 have hB_eq2:B0=c_gl2::ₘ({r1}+(Lc2:Multiset ℕ)):=by
   rw [hLc2_ms,singleton_add];have h1:=cons_erase hcgl2_mem;have h2:=cons_erase hr1_B
   conv_lhs => rw [← h2,← h1]
   simp only [← singleton_add];abel
 have hLb2_len:Lb2.length=N - 1:=by simp [Lb2]
 have hLc2_len:Lc2.length=B0.card - 2:=by
   have:=congrArg Multiset.card hB_eq2;simp at this;clear * - this hB0_card3;omega
 have h2f:2 * f+4≤ B0.card+N:=by dsimp [f,N];clear * - hcard hpq hp4;omega
 have hlo2_hi2:f - Lc2.length≤ min Lb2.length f:=by
   rw [hLb2_len,hLc2_len];clear * - h2f hB0_card3 hC0_card3;omega
 have hP_hi2 : -((c0 : ℤ) - 1)≤ (r2 : ℤ) - (r1 : ℤ) +
     (_f Lb2 (min Lb2.length f) : ℤ) - (_e Lc2 (f - min Lb2.length f) : ℤ):=by
   by_cases hhi_f:f≤ Lb2.length
   · rw [min_eq_right hhi_f,Nat.sub_self];simp only [_e,take_zero,sum_nil,Nat.cast_zero,sub_zero];clear * - hr12 hc0_pos;omega
   · rw [min_eq_left (by clear * - hhi_f;omega)]
     have hmaxB:_f Lb2 Lb2.length=(N - 1) * r1:=by simp [_f,Lb2]
     have hminC:_e Lc2 (f - Lb2.length)≤ B0.sum - r1 - c_gl2:=by
       have h2:(Lc2.take (f - Lb2.length)).sum+(Lc2.drop (f - Lb2.length)).sum=Lc2.sum:=by
         rw [← sum_append,take_append_drop]
       have h3:=congrArg Multiset.sum hB_eq2;simp at h3;dsimp [_e];clear * - h2 h3;omega
     have hrc:r1+c_gl2≤ B0.sum:=by have:=congrArg Multiset.sum hB_eq2;simp at this;clear * - this;omega
     rw [hmaxB];dsimp [N];clear * - hminC hrc hbal hcb hr1_lt_cgl2 hc0_pos;omega
 let lo2:=f - Lc2.length
 by_cases hQ_lo2:(r2 : ℤ) - (r1 : ℤ)+(_e Lb2 lo2 : ℤ) - (_f Lc2 (f - lo2) : ℤ)≤ (c_gl2 : ℤ) - 1
 · apply _aa
   exact _a4 hm hr hcop hp4 hpqs hC0_ge2 hB0_ge2 hc0_pos hb0_pos hCsum hBsum
     (by clear * - hcard;omega)
     (by simp [Lb2,List.pairwise_replicate]) (pairwise_sort _ _)
     (fun x hx => by simp [Lb2] at hx;rw [hx.2];clear * - hr1_lt_c0;omega)
     (fun y hy => hcgl2_max y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr hy)))
     hC_eq2 hB_eq2 (by simp) (by simp) (by simp) (ne_of_lt hr12)
     (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (by rwa [add_comm] at hm'))
     hr1_lt_c0 hr1_lt_cgl2
     (by simp only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)];exact hlo2_hi2)
     (by simp only [card_singleton,sum_singleton,Nat.sub_self,Nat.sub_zero];exact hP_hi2)
     (by simp only [card_singleton,sum_singleton,Nat.sub_self,max_eq_right (Nat.zero_le _)];exact hQ_lo2)
 · by_cases hlo0:lo2=0
   · by_cases hfl:f+1≤ Lc2.length
     · apply _aa
       exact _be hm hr hcop hp4 hpqs hC0_ge2 hB0_ge2 hC0_le hc0_pos hb0_pos
         hCsum hBsum (by clear * - hcard;omega) (pairwise_sort _ _)
         (fun y hy => hcgl2_max y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr hy)))
         hC_eq2 hB_eq2 (fun g hg h1 h2 hm' => hnodiv g hg h2 h1 (by rwa [add_comm] at hm'))
         hr1_lt_cgl2 hfl (by rw [hlo0] at hQ_lo2;simpa [_e] using hQ_lo2)
     · have hf_eq:f=Lc2.length:=by dsimp [lo2] at hlo0;clear * - hlo0 hfl;omega
       have hBcard_eq:B0.card=p - 1:=by rw [hLc2_len] at hf_eq;dsimp [f] at hf_eq;clear * - hf_eq hB0_card3 hp4;omega
       have hmaxC:_f Lc2 (f - lo2)=B0.sum - r1 - c_gl2:=by
         rw [hlo0,Nat.sub_zero,hf_eq];simp [_f];have h2:=congrArg Multiset.sum hB_eq2;simp at h2;clear * - h2;omega
       have hrc:r1+c_gl2≤ B0.sum:=by have:=congrArg Multiset.sum hB_eq2;simp at this;clear * - this;omega
       rw [hmaxC,hlo0] at hQ_lo2;simp [_e] at hQ_lo2
       have hB_le_r2:B0.sum≤ r2:=by clear * - hQ_lo2 hrc;omega
       by_cases hB_lt:B0.sum≤ r2 - 1
       · exact _bJ hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard (by simp:B0=B0+0) hC_r2 hBcard_eq hB_lt
       · have hB_eq_r2:B0.sum=r2:=by clear * - hB_le_r2 hB_lt hr12;omega
         let B01:=B0.erase r1;let C01:Multiset ℕ := {r1};let C02:=Multiset.replicate (N - 2) r1
         have hB_sp:B0=B01+{r1}:=by rw [add_comm,singleton_add,cons_erase hr1_B]
         have hC_sp:C0=r2::ₘ(C01+C02):=by
           rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
             (show N - 1 - 1=N - 2 from (by clear * - hC0_card3;omega))]
           simp only [C01,C02,replicate_one]
         have hB01_sum:r1+B01.sum=r2:=by
           have:=congrArg Multiset.sum (cons_erase hr1_B);simp at this;dsimp [B01];clear * - this hB_eq_r2;omega
         have hr2_ge:3 * r1+1≤ r2:=by
           have h2:(B0.erase r1).card=B0.card - 1:=by rw [card_erase_of_mem hr1_B,Nat.pred_eq_sub_one]
           have h3:=_a (s:=(B0.erase r1).erase c_gl2) (m:=r1)
             (fun x hx => hr1_min x (mem_add.mpr (Or.inl (mem_of_mem_erase (mem_of_mem_erase hx)))))
           have h4:c_gl2+((B0.erase r1).erase c_gl2).sum=(B0.erase r1).sum:=by
             have:=congrArg Multiset.sum (cons_erase hcgl2_mem);simp at this;exact this
           have h5:((B0.erase r1).erase c_gl2).card+1=(B0.erase r1).card:=by
             have:=congrArg Multiset.card (cons_erase hcgl2_mem);simp at this;exact this
           have hcard_ge:1≤ ((B0.erase r1).erase c_gl2).card:=by clear * - h2 h5 hB0_card3;omega
           dsimp [B01] at hB01_sum;nlinarith only [hB01_sum,h3,h4,hcard_ge,hr1_lt_cgl2]
         have hr1_2:2≤ r1:=hB0_ge2 r1 hr1_B
         have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl (mem_of_mem_erase h1))
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         have hge2 : ∀ x ∈ B01+C01,2≤ x:=fun x hx => by
           rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2
         apply _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
           (by simp only [B01,C01,card_erase_of_mem hr1_B,Nat.pred_eq_sub_one,card_singleton];clear * - hBcard_eq hp4;omega)
           (card_pos.mp (by rw [card_erase_of_mem hr1_B,Nat.pred_eq_sub_one];clear * - hB0_card3;omega))
           (singleton_ne_zero r1)
           (by simp only [C01,sum_singleton];clear * - hB01_sum hr2_ge hr1_2;omega)
           (by simp only [C01,sum_singleton];clear * - hB01_sum hr2_ge hr1_2 hb0_pos;omega)
           (by simp only [C01,sum_singleton];clear * - hB01_sum hr1_2;omega)
         · have hgr1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_singleton_self r1))):r1 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01));have hgΔ := gcd_dvd (mem_cons_self (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))) (B01+C01))
           have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=r2 - 2 * r1:=by
             simp only [C01,sum_singleton];clear * - hB01_sum hr2_ge;omega
           have hgΔ':((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ r2 - 2 * r1:=hΔ_eq ▸ hgΔ
           have hgr2:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ r2:=by
             have hsum_r2:(r2 - 2 * r1)+2 * r1=r2:=by clear * - hr2_ge;omega
             rw [← hsum_r2];exact dvd_add hgΔ' (dvd_mul_of_dvd_right hgr1 2)
           exact _aP hge2 hgr1 hgr2 (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm'))
   · have hlo2_pos:1≤ lo2:=by clear * - hlo0;omega
     have hlo2_eq:lo2=p - 1 - B0.card:=by
       dsimp [lo2,f] at hlo2_pos ⊢;rw [hLc2_len] at hlo2_pos ⊢;clear * - hlo2_pos hB0_card3 hp4;omega
     have hlo2_le_N2:lo2≤ N - 2:=by clear * - hlo2_eq hcard hpq hp4 hC0_card3;dsimp [N] at *;omega
     have hBsum_le:B0.sum≤ r2+lo2 * r1:=by
       have hfl:f - lo2=Lc2.length:=by dsimp [lo2] at hlo2_pos ⊢;clear * - hlo2_pos;omega
       have hminB:_e Lb2 lo2=lo2 * r1 :=
         _K (fun x hx => by simp [Lb2] at hx;exact hx.2) (le_trans hlo2_hi2 (min_le_left _ _))
       have hmaxC:_f Lc2 (f - lo2)=B0.sum - r1 - c_gl2:=by
         rw [hfl];have h1:_f Lc2 Lc2.length=Lc2.sum:=by simp [_f]
         have h2:=congrArg Multiset.sum hB_eq2;simp at h2;clear * - h1 h2;omega
       have hrc:r1+c_gl2≤ B0.sum:=by have:=congrArg Multiset.sum hB_eq2;simp at this;clear * - this;omega
       rw [hminB,hmaxC] at hQ_lo2;clear * - hQ_lo2 hrc;omega
     by_cases hB_hi:B0.sum=r2+lo2 * r1
     · let B01:=B0.erase r1;let C01:=r2::ₘMultiset.replicate lo2 r1;let C02:=Multiset.replicate (N - 2 - lo2) r1
       have hB_sp:B0=B01+{r1}:=by rw [add_comm,singleton_add,cons_erase hr1_B]
       have hC_sp:C0=r1::ₘ(C01+C02):=by
         rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
           _d (N - 1 - 1) lo2 r1 hlo2_le_N2,
           (show N - 1 - 1 - lo2=N - 2 - lo2 from (by clear * - hC0_card3;omega))]
         dsimp [C01,C02];simp only [← singleton_add];abel
       have hB01_sum:r1+B01.sum=B0.sum:=by
         have:=congrArg Multiset.sum (cons_erase hr1_B);simp at this;exact this
       have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ) = -(r1 : ℤ):=by
         simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hB01_sum hB_hi;omega
       have hr1_2:2≤ r1:=hB0_ge2 r1 hr1_B
       have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
         rcases mem_add.mp hx with h1 | h2
         · exact mem_add.mpr (Or.inl (mem_of_mem_erase h1))
         · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
       have hΔ : Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=r1:=by rw [hdiff];simp
       exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
         hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
         (by simp only [B01,C01,card_erase_of_mem hr1_B,Nat.pred_eq_sub_one,card_cons,card_replicate]
             clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
         (card_pos.mp (by rw [card_erase_of_mem hr1_B,Nat.pred_eq_sub_one];clear * - hB0_card3;omega))
         cons_ne_zero
         (by clear * - hdiff hr1_2;omega)
         (by clear * - hdiff hr1_lt_c0 hcb;omega)
         (by clear * - hdiff hr1_2;omega)
         (_m
           (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
           (by rw [hΔ];exact mem_cons_self _ _)
           (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
           (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))
     · by_cases hB_lo:B0.sum=r2+(lo2 - 1) * r1
       · have hp_le_N:p≤ N:=by clear * - hlo2_eq hlo2_pos hcard hpq hp4;dsimp [N] at *;omega
         have hN_lo:p - 1≤ N - lo2:=by clear * - hlo2_eq hlo2_pos hcard hpq hp4;dsimp [N] at *;omega
         have hmul:(p - 1) * r1≤ (N - lo2) * r1:=Nat.mul_le_mul_right r1 hN_lo
         have hmul2:(N - lo2) * r1+(lo2 - 1) * r1=(N - 1) * r1:=by
           rw [← add_mul];congr 1;clear * - hlo2_pos hlo2_le_N2 hC0_card3;omega
         have hpr1:(p - 2) * r1+r1=(p - 1) * r1:=by
           have:(p - 2)+1=p - 1:=by clear * - hp4;omega
           rw [← Nat.add_one_mul,this]
         have hr1_2:2≤ r1:=hB0_ge2 r1 hr1_B
         exact absurd ⟨by clear * - hp_le_N hp4;omega,by dsimp [N] at hmul hmul2;clear * - hbal hB_lo hmul hmul2 hpr1 hr2_c0 hr1_2;omega⟩ hst
       · let C01:=r2::ₘMultiset.replicate (lo2 - 1) r1;let C02:=Multiset.replicate (N - 2 - (lo2 - 1)) r1
         have hC_sp:C0=r1::ₘ(C01+C02):=by
           rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
             _d (N - 1 - 1) (lo2 - 1) r1 (by clear * - hlo2_le_N2;omega),
             (show N - 1 - 1 - (lo2 - 1)=N - 2 - (lo2 - 1) from (by clear * - hC0_card3;omega))]
           dsimp [C01,C02];simp only [← singleton_add];abel
         have hsub : ∀ x ∈ B0+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl h1)
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         have hlo1_r1:(lo2 - 1) * r1+r1=lo2 * r1:=by
           have:(lo2 - 1)+1=lo2:=by clear * - hlo2_pos;omega
           rw [← Nat.add_one_mul,this]
         have hdiff_lo : -((b0 : ℤ) - 1)≤ (B0.sum : ℤ) - ((r2+(lo2 - 1) * r1 : ℕ) : ℤ):=by
           have h1:(lo2 - 1) * r1≤ (N - 1) * r1:=Nat.mul_le_mul_right r1 (by clear * - hlo2_le_N2;omega)
           dsimp [N] at h1;clear * - hbal h1 hc0_pos;omega
         exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard (by simp:B0=B0+0) hC_sp
           (by simp only [C01,card_cons,card_replicate]
               clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
           (card_pos.mp (by clear * - hB0_card3;omega)) cons_ne_zero
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];exact hB_lo)
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hdiff_lo;omega)
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hBsum_le hB_hi hlo1_r1;omega)
           (_m
             (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
             (mem_cons_of_mem (mem_add.mpr (Or.inl hr1_B)))
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
             (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _bj {d p q s m r b0 c0 r1 r2 : ℕ}
   {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hr1_min : ∀ x ∈ B0+C0,r1≤ x)
   (hr2_min : ∀ x ∈ B0+C0,¬ (r1 ∣ x)→ r2≤ x)
   (hr12:r1 < r2) (hndvd : ¬ (r1 ∣ r2))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hC_r2:C0=r2::ₘMultiset.replicate (C0.card - 1) r1)
   (hbal:b0+B0.sum=c0+r2+(C0.card - 1) * r1)
   (hst : ¬ (p - 1≤ C0.card - 1∧r2+(p - 2) * r1≤ b0 - 1))
   (hr1_B:r1 ∉ B0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let f:=p - 3;let N:=C0.card
 have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hr2_c0:r2≤ c0:=hC0_le r2 (by rw [hC_r2];exact mem_cons_self _ _)
 have hr1_lt_c0:r1 < c0:=by clear * - hr12 hr2_c0;omega
 have hc0_pos:1≤ c0:=by clear * - hr1_lt_c0;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hr1_lt_B : ∀ x ∈ B0,r1 < x:=fun x hx => by
   have h1:=hr1_min x (mem_add.mpr (Or.inl hx));have h2:x≠ r1:=fun heq => hr1_B (heq ▸ hx);clear * - h1 h2;omega
 have hB0_ne:B0≠ 0:=card_pos.mp (by clear * - hB0_card3;omega)
 rcases _A hB0_ne with ⟨c_gl2,hcgl2_mem,hcgl2_max⟩;have hr1_lt_cgl2:r1 < c_gl2:=hr1_lt_B c_gl2 hcgl2_mem;let Lb2:List ℕ := List.replicate (N - 2) r1
 let Lc2:List ℕ := (B0.erase c_gl2).sort (· ≤ ·)
 have hLb2_ms:(Lb2:Multiset ℕ)=Multiset.replicate (N - 2) r1:=coe_replicate _ _
 have hLc2_ms:(Lc2:Multiset ℕ)=B0.erase c_gl2:=sort_eq _ (· ≤ ·)
 have hC_eq2:C0={r1,r2}+(Lb2:Multiset ℕ):=by
   rw [hLb2_ms,hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
     (show N - 1 - 1=N - 2 from (by clear * - hC0_card3;omega))]
   simp only [replicate_one,insert_eq_cons,← singleton_add];abel
 have hB_eq2:B0=c_gl2::ₘ(0+(Lc2:Multiset ℕ)):=by
   rw [zero_add,hLc2_ms,cons_erase hcgl2_mem]
 have hLb2_len:Lb2.length=N - 2:=by simp [Lb2]
 have hLc2_len:Lc2.length=B0.card - 1:=by
   have:=congrArg Multiset.card hB_eq2;simp at this;clear * - this hB0_card3;omega
 have h2f:2 * f+4≤ B0.card+N:=by dsimp [f,N];clear * - hcard hpq hp4;omega
 have hlo2_hi2:f - Lc2.length≤ min Lb2.length (f - 1):=by
   rw [hLb2_len,hLc2_len];clear * - h2f hB0_card3 hC0_card3 hf1;omega
 have hP_hi2 : -((c0 : ℤ) - 1)≤ ((r1+r2 : ℕ) : ℤ) +
     (_f Lb2 (min Lb2.length (f - 1)) : ℤ) - (_e Lc2 (f - min Lb2.length (f - 1)) : ℤ):=by
   by_cases hhi_f:f - 1≤ Lb2.length
   · rw [min_eq_right hhi_f,(show f - (f - 1)=1 from (by clear * - hf1;omega))]
     have hmaxB:_f Lb2 (f - 1)=(f - 1) * r1 :=
       _a9 (fun x hx => by simp [Lb2] at hx;exact hx.2) hhi_f
     have hminC_le:_e Lc2 1≤ b0:=by
       have h1:=_ah (L:=Lc2.take 1) (a:=b0)
         (fun y hy => hB0_le y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr (mem_of_mem_take hy))))
       have h2:(Lc2.take 1).length=1:=length_take_of_le (by rw [hLc2_len];clear * - hB0_card3;omega)
       dsimp [_e];rw [h2,one_mul] at h1;exact h1
     rw [hmaxB]
     by_contra hlt
     have h1:r2+(p - 2) * r1≤ b0 - 1:=by
       have hp2:(p - 2) * r1=r1+(f - 1) * r1+r1:=by
         dsimp [f];have:p - 2=(p - 3 - 1)+2:=by clear * - hp4;omega
         rw [this];ring
       clear * - hlt hminC_le hp2 hr1_lt_c0;omega
     have hp_le_N:p - 1≤ C0.card - 1:=by
       by_contra hgt
       have hN_le:C0.card - 1≤ f+1:=by dsimp [f];clear * - hgt hp4;omega
       have hmin_ge:c0+r2+f * r1≤ _e Lc2 1:=by
         have hf_eq:r1+(f - 1) * r1=f * r1:=by
           have:1+(f - 1)=f:=by clear * - hf1;omega
           have h1:(1+(f - 1)) * r1=f * r1:=by rw [this]
           rw [add_mul,one_mul] at h1;exact h1
         clear * - hlt hf_eq;omega
       have hLc2_pos:0 < Lc2.length:=by rw [hLc2_len];clear * - hB0_card3;omega
       have hmin_eq:_e Lc2 1=Lc2[0]'hLc2_pos:=by
         dsimp [_e]
         have htk : ∀ (L:List ℕ) (h:0 < L.length),(L.take 1).sum=L[0]'h:=fun L h => by
           cases L with
           | nil => simp at h
           | cons a tl => simp
         exact htk Lc2 hLc2_pos
       have hB_ge_min : ∀ x ∈ B0,_e Lc2 1≤ x:=fun x hx => by
         rw [hmin_eq]
         by_cases hxc:x=c_gl2
         · rw [hxc];exact hcgl2_max _ (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr (getElem_mem hLc2_pos)))
         · have hx':x ∈ Lc2:=mem_coe.mp (hLc2_ms.symm ▸ (mem_erase_of_ne hxc).mpr hx);rcases getElem_of_mem hx' with ⟨i,hi,rfl⟩;exact _E (pairwise_sort _ _) (Nat.zero_le i) hi
       have hB_sum_ge:=_a hB_ge_min;have hNmul:(C0.card - 1) * r1≤ (f+1) * r1:=Nat.mul_le_mul_right r1 hN_le
       have hf1_mul:(f+1) * r1=f * r1+r1:=by ring
       nlinarith only [hbal,hB_sum_ge,hB0_card3,hmin_ge,hNmul,hf1_mul,hr1_lt_c0]
     exact hst ⟨hp_le_N,h1⟩
   · rw [min_eq_left (by clear * - hhi_f;omega)]
     have hmaxB:_f Lb2 Lb2.length=(N - 2) * r1:=by simp [_f,Lb2]
     have hminC:_e Lc2 (f - Lb2.length)≤ B0.sum - c_gl2:=by
       have h2:(Lc2.take (f - Lb2.length)).sum+(Lc2.drop (f - Lb2.length)).sum=Lc2.sum:=by
         rw [← sum_append,take_append_drop]
       have h3:=congrArg Multiset.sum hB_eq2;simp at h3;dsimp [_e];clear * - h2 h3;omega
     have hc_le:c_gl2≤ B0.sum:=le_sum_of_mem hcgl2_mem
     have hr1_N:r1+(N - 2) * r1=(N - 1) * r1:=by
       have hadd:1+(N - 2)=N - 1:=by clear * - hC0_card3;omega
       have h1:(1+(N - 2)) * r1=(N - 1) * r1:=by rw [hadd]
       rw [add_mul,one_mul] at h1;exact h1
     rw [hmaxB];dsimp [N] at hr1_N ⊢;clear * - hminC hc_le hbal hcb hr1_N hr1_lt_cgl2 hc0_pos;omega
 let lo2:=f - Lc2.length
 by_cases hQ_lo2:((r1+r2 : ℕ) : ℤ)+(_e Lb2 lo2 : ℤ) - (_f Lc2 (f - lo2) : ℤ)≤ (c_gl2 : ℤ) - 1
 · apply _aa
   exact _a4 hm hr hcop hp4 hpqs hC0_ge2 hB0_ge2 hc0_pos hb0_pos hCsum hBsum
     (by clear * - hcard;omega)
     (by simp [Lb2,List.pairwise_replicate]) (pairwise_sort _ _)
     (fun x hx => by simp [Lb2] at hx;rw [hx.2];clear * - hr1_lt_c0;omega)
     (fun y hy => hcgl2_max y (mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr hy)))
     hC_eq2 hB_eq2 (by simp) (by simp) (by simp) (ne_of_lt hr12)
     (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (by rwa [add_comm] at hm'))
     hr1_lt_c0 hr1_lt_cgl2
     (by simp only [card_pair,card_zero,show 1 - 2=0 from rfl,Nat.sub_zero,max_eq_right (Nat.zero_le _)];exact hlo2_hi2)
     (by simp only [card_zero,sum_pair,sum_zero,Nat.cast_zero,sub_zero,Nat.sub_zero];exact hP_hi2)
     (by simp only [card_pair,sum_pair,sum_zero,Nat.cast_zero,sub_zero,show 1 - 2=0 from rfl,max_eq_right (Nat.zero_le _)];exact hQ_lo2)
 · by_cases hlo0:lo2=0
   · have hf_Lc2:f≤ Lc2.length:=by dsimp [lo2] at hlo0;clear * - hlo0;omega
     have hmaxC_ge:f * (r1+1)≤ _f Lc2 f:=by
       have h1:=_ag (L:=Lc2.drop (Lc2.length - f)) (a:=r1+1)
         (fun y hy => by
           have hyB:y ∈ B0:=mem_of_mem_erase (hLc2_ms ▸ mem_coe.mpr (mem_of_mem_drop hy))
           have:=hr1_lt_B y hyB;clear * - this;omega)
       have h2:(Lc2.drop (Lc2.length - f)).length=f:=by simp;clear * - hf_Lc2;omega
       dsimp [_f];rw [h2] at h1;exact h1
     rw [hlo0,Nat.sub_zero] at hQ_lo2;simp [_e] at hQ_lo2
     have hcgl2_lt_r2:c_gl2 < r2:=by
       have:r1+1≤ _f Lc2 f:=by nlinarith only [hmaxC_ge,hf1]
       clear * - hQ_lo2 this;omega
     have hr1_dvd_B : ∀ x ∈ B0,r1 ∣ x∧2 * r1≤ x:=fun x hx => by
       have hdvd:r1 ∣ x:=by
         by_contra hnd
         have h1:=hr2_min x (mem_add.mpr (Or.inl hx)) hnd;have h2:=hcgl2_max x hx;clear * - h1 h2 hcgl2_lt_r2;omega
       rcases hdvd with ⟨k,rfl⟩;have hlt:=hr1_lt_B (r1 * k) hx
       have hk2:2≤ k:=by nlinarith only [hlt]
       exact ⟨dvd_mul_right r1 k,by nlinarith only [hk2]⟩
     have hLc2_sp:=_o Lc2 f hf_Lc2;let B01:=c_gl2::ₘ((Lc2.take f:List ℕ):Multiset ℕ);let B02:=((Lc2.drop f:List ℕ):Multiset ℕ);let C01:Multiset ℕ := {r1};let C02:=Multiset.replicate (N - 2) r1
     have hB_sp:B0=B01+B02:=by
       calc B0=c_gl2::ₘ(((Lc2.take f:List ℕ):Multiset ℕ)+((Lc2.drop f:List ℕ):Multiset ℕ)):=by
             rw [hB_eq2,zero_add,← hLc2_sp.1]
         _=(c_gl2::ₘ((Lc2.take f:List ℕ):Multiset ℕ))+((Lc2.drop f:List ℕ):Multiset ℕ) :=
             (cons_add _ _ _).symm
     have hC_sp:C0=r2::ₘ(C01+C02):=by
       rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
         (show N - 1 - 1=N - 2 from (by clear * - hC0_card3;omega))]
       simp only [C01,C02,replicate_one]
     have hB01_le:B01.sum≤ r1+r2:=by
       have h1:=_aH (L:=Lc2) (pairwise_sort _ _) hf_Lc2;simp only [B01,sum_cons,hLc2_sp.2.2];clear * - h1 hQ_lo2;omega
     have hB01_dvd:r1 ∣ B01.sum:=by
       have hgen : ∀ M:Multiset ℕ,(∀ x ∈ M,r1 ∣ x)→ r1 ∣ M.sum:=by
         intro M;induction M using induction_on with
         | empty => intro _;simp
         | cons a s ih => intro hM;simp only [sum_cons];exact dvd_add (hM a (by simp)) (ih (fun x hx => hM x (by simp [hx])))
       exact hgen B01 (fun x hx => (hr1_dvd_B x (by rw [hB_sp];exact mem_add.mpr (Or.inl hx))).1)
     have hB01_lt:B01.sum < r1+r2:=by
       by_contra hge
       have heq:B01.sum=r1+r2:=by clear * - hB01_le hge;omega
       have hdvd_r2:r1 ∣ r2:=by
         rw [heq] at hB01_dvd;exact (Nat.dvd_add_right (dvd_refl r1)).mp hB01_dvd
       exact hndvd hdvd_r2
     have hB01_ge:2 * r1 * B01.card≤ B01.sum:=by
       have:=_a (s:=B01) (m:=2 * r1)
         (fun x hx => (hr1_dvd_B x (by rw [hB_sp];exact mem_add.mpr (Or.inl hx))).2)
       rw [mul_comm] at this;exact this
     have hB01_c:B01.card=f+1:=by simp only [B01,card_cons,hLc2_sp.2.1]
     have hr1_2:2≤ r1:=hC0_ge2 r1 (by rw [hC_r2];exact mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩))
     apply _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
       hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
       (by simp only [C01,card_singleton,hB01_c];dsimp [f];clear * - hp4;omega)
       cons_ne_zero (singleton_ne_zero r1)
       (by simp only [C01,sum_singleton];rw [hB01_c] at hB01_ge;nlinarith only [hB01_ge,hf1,hr1_2])
       (by simp only [C01,sum_singleton]
           have hge_nat:r1≤ B01.sum:=by rw [hB01_c] at hB01_ge;nlinarith only [hB01_ge,hf1,hr1_2]
           clear * - hge_nat hb0_pos;omega)
       (by simp only [C01,sum_singleton];clear * - hB01_lt;omega)
     · set g:=((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd;have hgr1:g ∣ r1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_singleton_self r1))))
       have hgle:g≤ r1:=_M (by clear * - hr1_2;omega) hgr1
       have hmax:B01.sum≤ max B01.sum C01.sum:=le_max_left _ _;simp only [C01,card_singleton];rw [hB01_c] at hB01_ge ⊢;nlinarith only [hB01_ge,hgle,hf1,hmax]
   · have hlo2_pos:1≤ lo2:=by clear * - hlo0;omega
     have hlo2_eq:lo2=p - 2 - B0.card:=by
       dsimp [lo2,f] at hlo2_pos ⊢;rw [hLc2_len] at hlo2_pos ⊢;clear * - hlo2_pos hB0_card3 hp4;omega
     have hlo2_le_N3:lo2+1≤ N - 2:=by clear * - hlo2_eq hcard hpq hp4 hC0_card3;dsimp [N] at *;omega
     have hBsum_le:B0.sum≤ r2+(lo2+1) * r1:=by
       have hfl:f - lo2=Lc2.length:=by dsimp [lo2] at hlo2_pos ⊢;clear * - hlo2_pos;omega
       have hminB:_e Lb2 lo2=lo2 * r1 :=
         _K (fun x hx => by simp [Lb2] at hx;exact hx.2) (le_trans hlo2_hi2 (min_le_left _ _))
       have hmaxC:_f Lc2 (f - lo2)=B0.sum - c_gl2:=by
         rw [hfl];have h1:_f Lc2 Lc2.length=Lc2.sum:=by simp [_f]
         have h2:=congrArg Multiset.sum hB_eq2;simp at h2;clear * - h1 h2;omega
       have hc_le:c_gl2≤ B0.sum:=le_sum_of_mem hcgl2_mem;rw [hminB,hmaxC] at hQ_lo2
       have:(lo2+1) * r1=lo2 * r1+r1:=by ring
       clear * - hQ_lo2 hc_le this;omega
     by_cases hB_hi:B0.sum=r2+(lo2+1) * r1
     · by_cases hex_lt : ∃ x ∈ B0,x < b0
       · rcases hex_lt with ⟨x_sm,hx_mem,hx_lt⟩;let B01:=B0.erase x_sm;let C01:=r2::ₘMultiset.replicate (lo2+1) r1;let C02:=Multiset.replicate (N - 2 - (lo2+1)) r1
         have hB_sp:B0=B01+{x_sm}:=by rw [add_comm,singleton_add,cons_erase hx_mem]
         have hC_sp:C0=r1::ₘ(C01+C02):=by
           rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
             _d (N - 1 - 1) (lo2+1) r1 hlo2_le_N3,
             (show N - 1 - 1 - (lo2+1)=N - 2 - (lo2+1) from (by clear * - hC0_card3;omega))]
           dsimp [C01,C02];simp only [← singleton_add];abel
         have hB01_sum:x_sm+B01.sum=B0.sum:=by
           have:=congrArg Multiset.sum (cons_erase hx_mem);simp at this;exact this
         have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ) = -(x_sm : ℤ):=by
           simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hB01_sum hB_hi;omega
         have hx2:=hB0_ge2 x_sm hx_mem
         have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl (mem_of_mem_erase h1))
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
           (by simp only [B01,C01,card_erase_of_mem hx_mem,Nat.pred_eq_sub_one,card_cons,card_replicate]
               clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
           (card_pos.mp (by rw [card_erase_of_mem hx_mem,Nat.pred_eq_sub_one];clear * - hB0_card3;omega))
           cons_ne_zero
           (by clear * - hdiff hx2;omega) (by clear * - hdiff hx_lt;omega) (by clear * - hdiff hx2;omega)
           (_m
             (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * -;omega,rfl⟩)))))
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
             (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))
       · have hB_all : ∀ x ∈ B0,x=b0:=fun x hx => by
           have h1:=hB0_le x hx;have h2 : ¬ x < b0:=fun hlt => hex_lt ⟨x,hx,hlt⟩;clear * - h1 h2;omega
         have hb0_mem:b0 ∈ B0:=(hB_all c_gl2 hcgl2_mem) ▸ hcgl2_mem;let B01:=B0.erase b0;let C01:=Multiset.replicate (lo2+2) r1;let C02:=Multiset.replicate (N - 1 - (lo2+2)) r1
         have hB_sp:B0=B01+{b0}:=by rw [add_comm,singleton_add,cons_erase hb0_mem]
         have hC_sp:C0=r2::ₘ(C01+C02):=by
           rw [hC_r2,_d (N - 1) (lo2+2) r1 (by clear * - hlo2_le_N3 hC0_card3;omega)]
         have hB01_sum:b0+B01.sum=B0.sum:=by
           have:=congrArg Multiset.sum (cons_erase hb0_mem);simp at this;exact this
         have hdiff:(B01.sum : ℤ) - (C01.sum : ℤ)=(r2 : ℤ) - (b0 : ℤ) - (r1 : ℤ):=by
           simp only [C01,sum_replicate,smul_eq_mul]
           have:(lo2+2) * r1=(lo2+1) * r1+r1:=by ring
           clear * - hB01_sum hB_hi this;omega
         have hr1_2:2≤ r1:=hC0_ge2 r1 (by rw [hC_r2];exact mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩))
         have hsub : ∀ x ∈ B01+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl (mem_of_mem_erase h1))
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         have hge2 : ∀ x ∈ B01+C01,2≤ x:=fun x hx => by
           rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2
         have hB01_ne:B01≠ 0:=card_pos.mp (by rw [card_erase_of_mem hb0_mem,Nat.pred_eq_sub_one];clear * - hB0_card3;omega)
         apply _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard hB_sp hC_sp
           (by simp only [B01,C01,card_erase_of_mem hb0_mem,Nat.pred_eq_sub_one,card_replicate]
               clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
           hB01_ne
           (card_pos.mp (by simp [C01]))
           (by clear * - hdiff hr2_c0 hcb hr1_2;omega)
           (by clear * - hdiff hr12;omega)
           (by clear * - hdiff hr2_c0 hcb hr1_2;omega)
         · have hgr1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * -;omega,rfl⟩))):r1 ∈ (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01))
           have hgb0:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ b0:=by
             rcases exists_mem_of_ne_zero hB01_ne with ⟨x0,hx0⟩;have hx0_eq:x0=b0:=hB_all x0 (mem_of_mem_erase hx0);rw [← hx0_eq];exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hx0)))
           have hgΔ := gcd_dvd (mem_cons_self (Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))) (B01+C01))
           have hΔ_eq:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=b0+r1 - r2:=by
             rw [hdiff];clear * - hr2_c0 hcb hr1_2;omega
           have hgΔ':((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ b0+r1 - r2:=hΔ_eq ▸ hgΔ
           have hgr2:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd ∣ r2:=by
             have hle:r2≤ b0+r1:=by clear * - hr2_c0 hcb hr1_2;omega
             have hd1:=Nat.dvd_sub (dvd_add hgb0 hgr1) hgΔ'
             have hsub_r2:(b0+r1) - (b0+r1 - r2)=r2:=by clear * - hle;omega
             rwa [hsub_r2] at hd1
           exact _aP hge2 hgr1 hgr2 (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm'))
     · by_cases hB_lo:B0.sum=r2+lo2 * r1
       · have hp_le_N:p≤ N:=by clear * - hlo2_eq hlo2_pos hcard hpq hp4;dsimp [N] at *;omega
         have hN_lo:p - 1≤ N - 1 - lo2:=by clear * - hlo2_eq hlo2_pos hcard hpq hp4;dsimp [N] at *;omega
         have hmul:(p - 1) * r1≤ (N - 1 - lo2) * r1:=Nat.mul_le_mul_right r1 hN_lo
         have hmul2:(N - 1 - lo2) * r1+lo2 * r1=(N - 1) * r1:=by
           rw [← add_mul];congr 1;clear * - hlo2_le_N3 hC0_card3;omega
         have hpr1:(p - 2) * r1+r1=(p - 1) * r1:=by
           have:(p - 2)+1=p - 1:=by clear * - hp4;omega
           rw [← Nat.add_one_mul,this]
         have hr1_2:2≤ r1:=hC0_ge2 r1 (by rw [hC_r2];exact mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩))
         exact absurd ⟨by clear * - hp_le_N hp4;omega,by dsimp [N] at hmul hmul2;clear * - hbal hB_lo hmul hmul2 hpr1 hr2_c0 hr1_2;omega⟩ hst
       · let C01:=r2::ₘMultiset.replicate lo2 r1;let C02:=Multiset.replicate (N - 2 - lo2) r1
         have hC_sp:C0=r1::ₘ(C01+C02):=by
           rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
             _d (N - 1 - 1) lo2 r1 (by clear * - hlo2_le_N3;omega),
             (show N - 1 - 1 - lo2=N - 2 - lo2 from (by clear * - hC0_card3;omega))]
           dsimp [C01,C02];simp only [← singleton_add];abel
         have hsub : ∀ x ∈ B0+C01,x ∈ B0+C0:=fun x hx => by
           rcases mem_add.mp hx with h1 | h2
           · exact mem_add.mpr (Or.inl h1)
           · exact mem_add.mpr (Or.inr (by rw [hC_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl h2))))
         have hdiff_lo : -((b0 : ℤ) - 1)≤ (B0.sum : ℤ) - ((r2+lo2 * r1 : ℕ) : ℤ):=by
           have h1:lo2 * r1≤ (N - 1) * r1:=Nat.mul_le_mul_right r1 (by clear * - hlo2_le_N3 hC0_card3;omega)
           dsimp [N] at h1;clear * - hbal h1 hc0_pos;omega
         have hlo1_r1:(lo2+1) * r1=lo2 * r1+r1:=by ring
         exact _p hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
           hb0_pos hc0_pos hBsum hCsum hcard (by simp:B0=B0+0) hC_sp
           (by simp only [C01,card_cons,card_replicate]
               clear * - hlo2_eq hB0_card3 hlo2_pos hp4;omega)
           (card_pos.mp (by clear * - hB0_card3;omega)) cons_ne_zero
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];exact hB_lo)
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hdiff_lo;omega)
           (by simp only [C01,sum_cons,sum_replicate,smul_eq_mul];clear * - hBsum_le hB_hi hlo1_r1;omega)
           (_m
             (fun x hx => by rcases mem_add.mp (hsub x hx) with h1 | h2;exact hB0_ge2 x h1;exact hC0_ge2 x h2)
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hlo2_pos;omega,rfl⟩)))))
             (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
             (fun g hg h1 h2 hm' => hnodiv g hg h1 h2 (hsub g hm')))

private lemma _b2 {d p q s m r b0 c0 r1 r2 : ℕ}
   {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hr1_min : ∀ x ∈ B0+C0,r1≤ x)
   (hr2_min : ∀ x ∈ B0+C0,¬ (r1 ∣ x)→ r2≤ x)
   (hr12:r1 < r2) (hndvd : ¬ (r1 ∣ r2))
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0)
   (hC_r2:C0=r2::ₘMultiset.replicate (C0.card - 1) r1)
   (hex_gt : ∃ x ∈ B0,r1 < x) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let N:=C0.card
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hr2_c0:r2≤ c0:=hC0_le r2 (by rw [hC_r2];exact mem_cons_self _ _)
 have hc0_pos:1≤ c0:=by clear * - hr12 hr2_c0;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hbal:b0+B0.sum=c0+r2+(N - 1) * r1:=by
   have hCs:C0.sum=r2+(N - 1) * r1:=by conv_lhs => rw [hC_r2];simp [N]
   have h1:m * (b0+B0.sum)=m * (c0+r2+(N - 1) * r1):=by
     rw [hCs] at hCsum;rw [mul_add] at hCsum;rw [mul_add,mul_add,mul_add];clear * - hBsum hCsum;omega
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 by_cases hst:p - 1≤ N - 1∧r2+(p - 2) * r1≤ b0 - 1
 · have hst1:=hst.1
   have hC_sp:C0=r1::ₘ((r2::ₘMultiset.replicate (p - 2) r1)+Multiset.replicate (N - p) r1):=by
     rw [hC_r2,_d (N - 1) 1 r1 (by clear * - hC0_card3;omega),
       _d (N - 1 - 1) (p - 2) r1 (by clear * - hst1 hp4 hC0_card3;omega),
       (show N - 1 - 1 - (p - 2)=N - p from (by clear * - hst1 hp4 hC0_card3;omega))]
     simp only [replicate_one,← singleton_add];abel
   exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
     hb0_pos hc0_pos hBsum hCsum hcard hC_sp
     (by simp;clear * - hp4;omega) (by simp [hst.2])
 · by_cases hr1_B:r1 ∈ B0
   · exact _bp hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hC0_le hcb
       hB0_card3 hC0_card3 hBsum hCsum hcard hr1_min hr12 hnodiv hC_r2 hex_gt hbal hst hr1_B
   · exact _bj hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
       hB0_card3 hC0_card3 hBsum hCsum hcard hr1_min hr2_min hr12 hndvd hnodiv hC_r2 hbal hst hr1_B

private lemma _aE {d p q m r b0 c0 c_gl : ℕ}
   {B0 C0 resB resC:Multiset ℕ} {Lb Lc:List ℕ}
   (hm:2≤ m) (hp4:4≤ p) (_hpq:p≤ q)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hcb:c0≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (_hcard:B0.card+C0.card+2=p+q)
   (hB_eq:B0=resB+(Lb:Multiset ℕ))
   (hC_eq:C0=c_gl::ₘ(resC+(Lc:Multiset ℕ)))
   (hres_card:resB.card+resC.card=2)
   (hcross_02:resB=0→ ∀ x ∈ Lb,∃ r1 ∈ resC,r1 < x) :
   -((b0 : ℤ) - 1)≤ ((resB.sum : ℤ) - (resC.sum : ℤ)) +
     (_f Lb (min Lb.length ((p - 3) - (1 - resC.card))) : ℤ) -
     (_e Lc ((p - 3) - min Lb.length ((p - 3) - (1 - resC.card))) : ℤ):=by
 let f:=p - 3
 have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
 have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega
 have hcgl_2:2≤ c_gl:=hC0_ge2 c_gl (by rw [hC_eq];exact mem_cons_self _ _)
 have hc0_2:2≤ c0:=le_trans hcgl_2 (hC0_le c_gl (by rw [hC_eq];exact mem_cons_self _ _))
 have hb0_2:2≤ b0:=le_trans hc0_2 hcb;let hi:=min Lb.length (f - (1 - resC.card))
 by_cases hhi_L:Lb.length≤ f - (1 - resC.card)
 · have hhi_eq:hi=Lb.length:=min_eq_left hhi_L;change -((b0 : ℤ) - 1)≤ ((resB.sum : ℤ) - (resC.sum : ℤ))+(_f Lb hi : ℤ) - (_e Lc (f - hi) : ℤ);rw [hhi_eq]
   have hmaxB:_f Lb Lb.length=Lb.sum:=by simp [_f]
   have hB_s:resB.sum+Lb.sum=B0.sum:=by have:=congrArg Multiset.sum hB_eq;simp at this;exact this.symm
   have hC_s:c_gl+resC.sum+Lc.sum=C0.sum:=by have:=congrArg Multiset.sum hC_eq;simp at this;clear * - this;omega
   have hminC_le:_e Lc (f - Lb.length)≤ Lc.sum:=by
     have h2:(Lc.take (f - Lb.length)).sum+(Lc.drop (f - Lb.length)).sum=Lc.sum:=by
       rw [← sum_append,take_append_drop]
     dsimp [_e];clear * - h2;omega
   have hbal:b0+B0.sum=c0+C0.sum:=by
     have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by rw [mul_add,mul_add];clear * - hBsum hCsum;omega
     exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
   rw [hmaxB];clear * - hB_s hC_s hminC_le hbal hcgl_2 hc0_2;omega
 · have hhi_eq:hi=f - (1 - resC.card):=min_eq_right (by clear * - hhi_L;omega)
   change -((b0 : ℤ) - 1)≤ ((resB.sum : ℤ) - (resC.sum : ℤ))+(_f Lb hi : ℤ) - (_e Lc (f - hi) : ℤ);rw [hhi_eq]
   have hhi_Lb:f - (1 - resC.card)≤ Lb.length:=by clear * - hhi_L;omega
   have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx =>
     hB0_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inr (mem_coe.mpr hx)))
   rcases (by clear * - hres_card;omega:resC.card=0∨resC.card=1∨resC.card=2) with hc0 | hc1 | hc2
   ·
     have hresC0:resC=0:=Multiset.card_eq_zero.mp hc0
     have hresB_ge4:4≤ resB.sum:=by
       have:=_a (s:=resB) (m:=2)
         (fun x hx => hB0_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inl hx)))
       clear * - this hres_card hc0;omega
     have hf_sub:f - (f - (1 - 0))=1:=by clear * - hf1;omega
     have hminC_le:_e Lc 1≤ b0:=by
       have h1:=_ah (L:=Lc.take 1) (a:=b0)
         (fun y hy => le_trans (hC0_le y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr (mem_of_mem_take hy)))))) hcb)
       have h2:(Lc.take 1).length≤ 1:=List.length_take_le 1 Lc;dsimp [_e];nlinarith only [h1,h2,hb0_2]
     rw [hc0,hf_sub,hresC0];simp only [sum_zero,Nat.cast_zero,sub_zero];clear * - hresB_ge4 hminC_le;omega
   ·
     simp only [hc1,Nat.sub_self,Nat.sub_zero,_e,take_zero,sum_nil,Nat.cast_zero,sub_zero]
     have hresB_ge2:2≤ resB.sum:=by
       have:=_a (s:=resB) (m:=2)
         (fun x hx => hB0_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inl hx)))
       clear * - this hres_card hc1;omega
     have hresC_le:resC.sum≤ b0:=by
       have:=_as (m:=resC) (k:=b0)
         (fun y hy => le_trans (hC0_le y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))) hcb)
       rw [hc1,one_mul] at this;exact this
     have hmaxB_ge2:2≤ _f Lb f:=by
       have h2f_le:=_bl (k:=f) hLb_ge2 (by rw [hc1] at hhi_Lb;clear * - hhi_Lb;omega)
       clear * - h2f_le hf1;omega
     clear * - hresB_ge2 hresC_le hmaxB_ge2;omega
   ·
     have hresB0:resB=0:=Multiset.card_eq_zero.mp (by clear * - hres_card hc2;omega)
     rw [hc2,show 1 - 2=0 from rfl,Nat.sub_zero,Nat.sub_self];simp only [_e,take_zero,sum_nil,Nat.cast_zero,sub_zero,hresB0,sum_zero,Nat.cast_zero,zero_sub]
     have hf_Lb:f≤ Lb.length:=by rw [hc2] at hhi_Lb;simpa using hhi_Lb
     have hdrop_ne:0 < (Lb.drop (Lb.length - f)).length:=by simp;clear * - hf1 hf_Lb;omega
     let x0:=(Lb.drop (Lb.length - f))[0]'hdrop_ne;have hx0_mem:x0 ∈ Lb:=mem_of_mem_drop (getElem_mem hdrop_ne);have hx0_le_max:x0≤ _f Lb f:=List.le_sum_of_mem (getElem_mem hdrop_ne);rcases hcross_02 hresB0 x0 hx0_mem with ⟨r1,hr1_C,hr1_lt⟩
     have hresC_le:resC.sum≤ r1+b0:=by
       have h1:=cons_erase hr1_C
       have h2:(resC.erase r1).card=1:=by rw [card_erase_of_mem hr1_C,hc2];rfl
       have h3:=_as (m:=resC.erase r1) (k:=b0)
         (fun y hy => le_trans (hC0_le y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_of_mem_erase hy))))) hcb)
       rw [h2,one_mul] at h3;have h4:=congrArg Multiset.sum h1;simp at h4;clear * - h3 h4;omega
     clear * - hx0_le_max hr1_lt hresC_le;omega

private lemma _c0 {d p q s m r b0 c0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_ge2 : ∀ x ∈ B0,2≤ x) (hC0_ge2 : ∀ y ∈ C0,2≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hcb:c0≤ b0) (hB0_card3:3≤ B0.card) (hC0_card3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hgcd0:(B0+C0).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hp3:3≤ p:=by clear * - hp4;omega
 ·
   have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => by have:=hB0_ge2 x hx;clear * - this;omega
   have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => by have:=hC0_ge2 y hy;clear * - this;omega

   have hBC_ne:B0+C0≠ 0:=card_pos.mp (by simp;clear * - hB0_card3;omega)
   rcases _a6 hBC_ne with ⟨r1,hr1_BC,hr1_min⟩
   have hr1_ge2:2≤ r1:=by
     rcases mem_add.mp hr1_BC with h1 | h2;exact hB0_ge2 r1 h1;exact hC0_ge2 r1 h2
   have hnd_ne:(B0+C0).filter (fun x => ¬ (r1 ∣ x))≠ 0:=by
     by_contra h0
     have hdvd:r1 ∣ (B0+C0).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
       by_contra hnd
       have hmem:x ∈ (B0+C0).filter (fun x => ¬ (r1 ∣ x)):=Multiset.mem_filter.mpr ⟨hx,hnd⟩
       rw [h0] at hmem;exact Multiset.notMem_zero x hmem)
     rw [hgcd0] at hdvd;have:=Nat.le_of_dvd Nat.one_pos hdvd;clear * - this hr1_ge2;omega
   rcases _a6 hnd_ne with ⟨r2,hr2_flt,hr2_min'⟩;have hr2_BC:r2 ∈ B0+C0:=(Multiset.mem_filter.mp hr2_flt).1;have hndvd : ¬ (r1 ∣ r2):=(Multiset.mem_filter.mp hr2_flt).2
   have hr2_min : ∀ x ∈ B0+C0,¬ (r1 ∣ x)→ r2≤ x:=fun x hx hnd =>
     hr2_min' x (Multiset.mem_filter.mpr ⟨hx,hnd⟩)
   have hr12:r1 < r2:=by
     have h1:=hr1_min r2 hr2_BC;have h2:r1≠ r2:=fun heq => hndvd (heq ▸ dvd_refl r1);clear * - h1 h2;omega
   have hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B0+C0:=by
     intro g _ h1 h2 hmem;have hge:=hr1_min g hmem
     have hle:=_M (by clear * - hr1_ge2;omega) h1
     have heq:g=r1:=by clear * - hge hle;omega
     exact hndvd (heq ▸ h2)
   have hr2_le_b0:r2≤ b0:=by
     rcases mem_add.mp hr2_BC with hB | hC
     · exact hB0_le r2 hB
     · exact le_trans (hC0_le r2 hC) hcb
   have hr1_lt_b0:r1 < b0:=by clear * - hr12 hr2_le_b0;omega
   have hc0_pos:1≤ c0:=by
     have hC0_ne:C0≠ 0:=card_pos.mp (by clear * - hC0_card3;omega)
     rcases exists_mem_of_ne_zero hC0_ne with ⟨y,hy⟩;have h1:=hC0_ge2 y hy;have h2:=hC0_le y hy;clear * - h1 h2;omega
   have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega

   by_cases hcc:(∃ a,∀ x ∈ B0,x=a)∧(∃ b,∀ y ∈ C0,y=b)
   · rcases hcc with ⟨⟨a,hBa⟩,⟨b,hCb⟩⟩;set A:=B0.card with hA_def;set Bn:=C0.card with hBn_def;have hB_rep:B0=Multiset.replicate A a:=_B hBa;have hC_rep:C0=Multiset.replicate Bn b:=_B hCb
     have ha_mem:a ∈ B0:=by rw [hB_rep];exact mem_replicate.mpr ⟨by clear * - hB0_card3;omega,rfl⟩
     have hb_mem:b ∈ C0:=by rw [hC_rep];exact mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩
     have ha2:2≤ a:=hB0_ge2 a ha_mem;have hb2:2≤ b:=hC0_ge2 b hb_mem
     have hab_ne:a≠ b:=by
       intro heq
       have hdvd:a ∣ (B0+C0).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
         rcases mem_add.mp hx with h1 | h2
         · rw [hBa x h1]
         · rw [hCb x h2,heq])
       rw [hgcd0] at hdvd;have:=Nat.le_of_dvd Nat.one_pos hdvd;clear * - this ha2;omega
     have hB0_le_a:a≤ b0:=hB0_le a ha_mem;have hC0_le_b:b≤ c0:=hC0_le b hb_mem;rw [hB_rep] at hBsum hgcd0 ⊢;rw [hC_rep] at hCsum hgcd0 ⊢
     have hcard_rep:(Multiset.replicate A a).card+(Multiset.replicate Bn b).card+2=p+q:=by
       rw [card_replicate,card_replicate];exact hcard
     by_cases hba:b < a
     · exact _aD hm hr hcop hp4 hpq hpqs hb2 hba hB0_le_a hC0_le_b
         hB0_card3 hC0_card3 hBsum hCsum hcard_rep hgcd0
     · apply _aa
       exact _aD hm hr hcop hp4 hpq hpqs ha2 (by clear * - hba hab_ne;omega)
         hC0_le_b hB0_le_a hC0_card3 hB0_card3 hCsum hBsum
         (by clear * - hcard_rep;omega) (by rwa [add_comm] at hgcd0)

   · by_cases hC_const_c0:(∀ y ∈ C0,y=c0)∧(∀ x ∈ B0,c0≤ x)
     · set N:=C0.card with hN_def;have hC_rep:C0=Multiset.replicate N c0:=_B hC_const_c0.1
       have hc0_2:2≤ c0:=hC0_ge2 c0 (by rw [hC_rep];exact mem_replicate.mpr ⟨by clear * - hC0_card3;omega,rfl⟩)
       rw [hC_rep] at hCsum hgcd0 ⊢
       exact _b1 hm hr hcop hp4 hpq hpqs hc0_2 hC_const_c0.2 hB0_le hB0_card3 hC0_card3
         hBsum hCsum (by rw [card_replicate];exact hcard) hgcd0
     ·
       let f:=p - 3
       have hf1:1≤ f:=by dsimp [f];clear * - hp4;omega
       have h2f:2 * f+4≤ B0.card+C0.card:=by dsimp [f];clear * - hcard hpq hp4;omega
       have hbal:b0+B0.sum=c0+C0.sum:=by
         have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by rw [mul_add,mul_add];clear * - hBsum hCsum;omega
         exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1

       have hQ_lo_of_eq : ∀ {c_gl : ℕ} {resB resC:Multiset ℕ} {Lb Lc:List ℕ},
           B0=resB+(Lb:Multiset ℕ)→ C0=c_gl::ₘ(resC+(Lc:Multiset ℕ)) →
           resB.card+resC.card=2 →
           Lc.length≤ f →
           ((resB.sum : ℤ) - (resC.sum : ℤ)) +
             (_e Lb (f - Lc.length) : ℤ) - (_f Lc (f - (f - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1:=by
         intro c_gl resB resC Lb Lc hBe hCe hrc hLc_le_f
         have hlo_lt_Lb:f - Lc.length < Lb.length:=by
           have hBc:=congrArg Multiset.card hBe;simp at hBc;have hCc:=congrArg Multiset.card hCe;simp at hCc;clear * - hBc hCc hrc h2f hB0_card3 hC0_card3 hLc_le_f;omega
         have hminB:resB.sum+_e Lb (f - Lc.length)+2≤ B0.sum:=by
           have h2:(Lb.take (f - Lc.length)).sum+(Lb.drop (f - Lc.length)).sum=Lb.sum:=by
             rw [← sum_append,take_append_drop]
           have h3:=congrArg Multiset.sum hBe;simp at h3
           have hpos:0 < (Lb.drop (f - Lc.length)).length:=by simp;exact hlo_lt_Lb
           have hdrop:2≤ (Lb.drop (f - Lc.length)).sum:=by
             have hge:=hB0_ge2 _ (by rw [hBe];exact mem_add.mpr (Or.inr (mem_coe.mpr (mem_of_mem_drop (getElem_mem hpos)))))
             exact le_trans hge (List.le_sum_of_mem (getElem_mem hpos))
           dsimp [_e];clear * - h2 h3 hdrop;omega
         have hmaxC:resC.sum+_f Lc (f - (f - Lc.length))+c_gl=C0.sum:=by
           have hfsub:f - (f - Lc.length)=Lc.length:=by clear * - hLc_le_f;omega
           rw [hfsub];simp only [_f,Nat.sub_self,List.drop_zero];have h1:=congrArg Multiset.sum hCe;simp at h1;clear * - h1;omega
         clear * - hminB hmaxC hbal hcb;omega

       by_cases h1C2B:r1 ∈ C0∧r2 ∈ B0
       · rcases h1C2B with ⟨hr1_C,hr2_B⟩
         have hCer_ne:C0.erase r1≠ 0:=card_pos.mp (by rw [card_erase_of_mem hr1_C,Nat.pred_eq_sub_one];clear * - hC0_card3;omega)
         rcases _A hCer_ne with ⟨c_gl,hcgl_mem,hcgl_max⟩
         let Lb:=(B0.erase r2).sort (· ≤ ·)
         let Lc:=((C0.erase r1).erase c_gl).sort (· ≤ ·)
         have hLb_ms:(Lb:Multiset ℕ)=B0.erase r2:=sort_eq _ (· ≤ ·)
         have hLc_ms:(Lc:Multiset ℕ)=(C0.erase r1).erase c_gl:=sort_eq _ (· ≤ ·)
         have hB_eq:B0={r2}+(Lb:Multiset ℕ):=by rw [hLb_ms,singleton_add,cons_erase hr2_B]
         have hC_eq:C0=c_gl::ₘ({r1}+(Lc:Multiset ℕ)):=by
           rw [hLc_ms,singleton_add];have h1:=cons_erase hcgl_mem;have h2:=cons_erase hr1_C
           conv_lhs => rw [← h2,← h1]
           simp only [← singleton_add];abel
         have hLb_len:Lb.length=B0.card - 1:=by have:=congrArg Multiset.card hB_eq;simp at this;clear * - this hB0_card3;omega
         have hLc_len:Lc.length=C0.card - 2:=by have:=congrArg Multiset.card hC_eq;simp at this;clear * - this hC0_card3;omega
         have hlohi:max (1 - ({r2}:Multiset ℕ).card) (f - Lc.length)≤ min Lb.length (f - (1 - ({r1}:Multiset ℕ).card)):=by
           simp only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)];rw [hLb_len,hLc_len];clear * - h2f hB0_card3 hC0_card3;omega
         have hP_hi : -((b0 : ℤ) - 1)≤ (({r2}:Multiset ℕ).sum : ℤ) - (({r1}:Multiset ℕ).sum : ℤ) +
             (_f Lb (min Lb.length (f - (1 - ({r1}:Multiset ℕ).card))) : ℤ) -
             (_e Lc (f - min Lb.length (f - (1 - ({r1}:Multiset ℕ).card))) : ℤ) :=
           _aE hm hp4 hpq hB0_ge2 hC0_ge2 hC0_le hcb hBsum hCsum hcard hB_eq hC_eq (by simp)
             (fun h0 => absurd h0 (singleton_ne_zero r2))
         by_cases hr1_lt_cgl:r1 < c_gl
         · by_cases hQ_lo:(r2 : ℤ) - (r1 : ℤ)+(_e Lb (f - Lc.length) : ℤ) -
               (_f Lc (f - (f - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1
           · exact _a4 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
               (pairwise_sort _ _) (pairwise_sort _ _)
               (fun x hx => hB0_le x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx)))
               (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
               hB_eq hC_eq (by simp) (by simp) (by simp) (ne_of_lt hr12) hnodiv hr1_lt_b0 hr1_lt_cgl
               hlohi hP_hi (by simp only [card_singleton,sum_singleton,Nat.sub_self,max_eq_right (Nat.zero_le _)];exact hQ_lo)
           · have hfl:f+1≤ Lc.length:=by
               by_contra hlt
               have hLc_le_f:Lc.length≤ f:=by clear * - hlt;omega
               have hok:=hQ_lo_of_eq hB_eq hC_eq (by simp) hLc_le_f
               simp only [sum_singleton] at hok;exact hQ_lo hok
             exact _be hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hB0_le hb0_pos hc0_pos
               hBsum hCsum hcard (pairwise_sort _ _)
               (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
               hB_eq hC_eq (fun g hg h1 h2 => hnodiv g hg h2 h1) hr1_lt_cgl hfl
               (by have h0:f - Lc.length=0:=by clear * - hfl;omega
                   rw [h0,Nat.sub_zero] at hQ_lo;simp [_e] at hQ_lo;clear * - hQ_lo;omega)
         ·
           have hcgl_eq:c_gl=r1:=by
             have:=hr1_min c_gl (mem_add.mpr (Or.inr (mem_of_mem_erase hcgl_mem)));clear * - this hr1_lt_cgl;omega
           have hC_all_r1 : ∀ y ∈ C0,y=r1:=fun y hy => by
             rw [← cons_erase hr1_C] at hy;rcases mem_cons.mp hy with rfl | hy'
             · rfl
             · have h1:=hr1_min y (mem_add.mpr (Or.inr (mem_of_mem_erase hy')));have h2:=hcgl_max y hy';clear * - h1 h2 hcgl_eq;omega
           have hC_rep:C0=Multiset.replicate C0.card r1:=_B hC_all_r1
           have hr1_lt_c0:r1 < c0:=by
             have hle:=hC0_le r1 hr1_C
             by_contra hge
             have heq:r1=c0:=by clear * - hle hge;omega
             exact hC_const_c0 ⟨fun y hy => by rw [hC_all_r1 y hy,heq],
               fun x hx => by rw [← heq];exact hr1_min x (mem_add.mpr (Or.inl hx))⟩
           by_cases hBer_all : ∀ x ∈ B0.erase r2,x=r1
           ·
             have hLb_all : ∀ x ∈ Lb,x=r1:=fun x hx => hBer_all x (hLb_ms ▸ mem_coe.mpr hx);have hLc_all : ∀ y ∈ Lc,y=r1:=fun y hy => hC_all_r1 y (mem_of_mem_erase (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
             have hlohi':f - Lc.length≤ min Lb.length f:=by
               simpa only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)] using hlohi
             by_cases hQ_lo:(r2 : ℤ) - (r1 : ℤ)+((((f - Lc.length) * r1 : ℕ) : ℤ)) -
                 ((((f - (f - Lc.length)) * r1 : ℕ) : ℤ))≤ (r1 : ℤ) - 1
             · exact _bn hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
                 hB_eq (hcgl_eq ▸ hC_eq) (by simp) (Or.inl ⟨rfl,rfl⟩) hLb_all hLc_all hr12 hr2_le_b0 hndvd hnodiv
                 (by exact hlohi')
                 (by rw [← _a9 hLb_all (min_le_left _ _),← _K hLc_all (by clear * - hlohi';omega)]
                     simpa only [card_singleton,sum_singleton,Nat.sub_self,Nat.sub_zero] using hP_hi)
                 (by exact hQ_lo)
             ·
               have hfl:f+1≤ Lc.length:=by
                 by_contra hlt
                 have hLc_le_f:Lc.length≤ f:=by clear * - hlt;omega
                 have hok:=hQ_lo_of_eq hB_eq hC_eq (by simp) hLc_le_f
                 rw [_K hLb_all (le_trans hlohi' (min_le_left _ _)),
                     _a9 hLc_all (by clear * - hLc_le_f;omega)] at hok
                 simp only [sum_singleton,hcgl_eq] at hok;exact hQ_lo hok
               have h0:f - Lc.length=0:=by clear * - hfl;omega
               rw [h0,Nat.sub_zero,zero_mul] at hQ_lo;have hne_mul:r2≠ (f+2) * r1:=fun heq => hndvd (heq ▸ dvd_mul_left r1 (f+2))
               have hst:(p - 1) * r1≤ b0 - 1:=by
                 have h1:(f+2) * r1=f * r1+2 * r1:=by ring
                 have h2:p - 1=f+2:=by dsimp [f];clear * - hp4;omega
                 rw [h2];clear * - hQ_lo h1 hne_mul hr2_le_b0;omega
               have hp_le_N:p≤ C0.card:=by rw [hLc_len] at hfl;dsimp [f] at hfl;clear * - hfl hp4;omega
               have hC_sp:C0=r1::ₘ(Multiset.replicate (p - 1) r1+Multiset.replicate (C0.card - p) r1):=by
                 conv_lhs => rw [hC_rep,_d C0.card 1 r1 (by clear * - hC0_card3;omega),
                   _d (C0.card - 1) (p - 1) r1 (by clear * - hp_le_N hp4;omega),
                   (show C0.card - 1 - (p - 1)=C0.card - p from (by clear * - hp_le_N hp4;omega))]
                 simp only [replicate_one,singleton_add]
               exact _J hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos
                 hb0_pos hc0_pos hBsum hCsum hcard hC_sp (by simp) (by simp [hst])
           ·
             have hex_gt : ∃ x ∈ B0.erase r2,r1 < x:=by
               by_contra hno;push Not at hno
               exact hBer_all (fun x hx => by
                 have h1:=hr1_min x (mem_add.mpr (Or.inl (mem_of_mem_erase hx)))
                 have h2:=hno x hx;clear * - h1 h2;omega)
             have hnot_B_const : ¬ ∀ x ∈ B0,x=r2:=fun hall => hcc ⟨⟨r2,hall⟩,⟨r1,hC_all_r1⟩⟩
             exact _bA hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
               hB0_card3 hC0_card3 hBsum hCsum hcard hr1_min hr12 hr2_B hnodiv hr1_lt_c0 hC_rep
               hnot_B_const hex_gt
       ·
         by_cases h1B2C:r1 ∈ B0∧r2 ∈ C0
         · rcases h1B2C with ⟨hr1_B,hr2_C⟩
           have hCer_ne:C0.erase r2≠ 0:=card_pos.mp (by rw [card_erase_of_mem hr2_C,Nat.pred_eq_sub_one];clear * - hC0_card3;omega)
           rcases _A hCer_ne with ⟨c_gl,hcgl_mem,hcgl_max⟩
           let Lb:=(B0.erase r1).sort (· ≤ ·)
           let Lc:=((C0.erase r2).erase c_gl).sort (· ≤ ·)
           have hLb_ms:(Lb:Multiset ℕ)=B0.erase r1:=sort_eq _ (· ≤ ·)
           have hLc_ms:(Lc:Multiset ℕ)=(C0.erase r2).erase c_gl:=sort_eq _ (· ≤ ·)
           have hB_eq:B0={r1}+(Lb:Multiset ℕ):=by rw [hLb_ms,singleton_add,cons_erase hr1_B]
           have hC_eq:C0=c_gl::ₘ({r2}+(Lc:Multiset ℕ)):=by
             rw [hLc_ms,singleton_add];have h1:=cons_erase hcgl_mem;have h2:=cons_erase hr2_C
             conv_lhs => rw [← h2,← h1]
             simp only [← singleton_add];abel
           have hLb_len:Lb.length=B0.card - 1:=by have:=congrArg Multiset.card hB_eq;simp at this;clear * - this hB0_card3;omega
           have hLc_len:Lc.length=C0.card - 2:=by have:=congrArg Multiset.card hC_eq;simp at this;clear * - this hC0_card3;omega
           have hlohi:max (1 - ({r1}:Multiset ℕ).card) (f - Lc.length)≤ min Lb.length (f - (1 - ({r2}:Multiset ℕ).card)):=by
             simp only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)];rw [hLb_len,hLc_len];clear * - h2f hB0_card3 hC0_card3;omega
           have hP_hi : -((b0 : ℤ) - 1)≤ (({r1}:Multiset ℕ).sum : ℤ) - (({r2}:Multiset ℕ).sum : ℤ) +
               (_f Lb (min Lb.length (f - (1 - ({r2}:Multiset ℕ).card))) : ℤ) -
               (_e Lc (f - min Lb.length (f - (1 - ({r2}:Multiset ℕ).card))) : ℤ) :=
             _aE hm hp4 hpq hB0_ge2 hC0_ge2 hC0_le hcb hBsum hCsum hcard hB_eq hC_eq (by simp)
               (fun h0 => absurd h0 (singleton_ne_zero r1))
           have hQ_lo:(r1 : ℤ) - (r2 : ℤ)+(_e Lb (f - Lc.length) : ℤ) -
               (_f Lc (f - (f - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1:=by
             by_cases hfl:Lc.length≤ f
             · have:=hQ_lo_of_eq hB_eq hC_eq (by simp) hfl
               simpa using this
             · have h0:f - Lc.length=0:=by clear * - hfl;omega
               rw [h0];simp only [_e,take_zero,sum_nil,Nat.cast_zero,add_zero];clear * - hr12 hr1_ge2 hcgl_mem hC0_ge2;have:=hC0_ge2 c_gl (mem_of_mem_erase hcgl_mem);omega
           by_cases hr1_lt_cgl:r1 < c_gl
           · exact _a4 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
               (pairwise_sort _ _) (pairwise_sort _ _)
               (fun x hx => hB0_le x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx)))
               (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
               hB_eq hC_eq (by simp) (by simp) (by simp) (ne_of_lt hr12) hnodiv hr1_lt_b0 hr1_lt_cgl
               hlohi hP_hi (by simp only [card_singleton,sum_singleton,Nat.sub_self,max_eq_right (Nat.zero_le _)];exact hQ_lo)
           ·
             have hcgl_eq:c_gl=r1:=by
               have:=hr1_min c_gl (mem_add.mpr (Or.inr (mem_of_mem_erase hcgl_mem)));clear * - this hr1_lt_cgl;omega
             have hCer_all : ∀ y ∈ C0.erase r2,y=r1:=fun y hy => by
               have h1:=hr1_min y (mem_add.mpr (Or.inr (mem_of_mem_erase hy)));have h2:=hcgl_max y hy;clear * - h1 h2 hcgl_eq;omega
             have hC_r2:C0=r2::ₘMultiset.replicate (C0.card - 1) r1:=by
               have h1:=_B hCer_all;rw [card_erase_of_mem hr2_C,Nat.pred_eq_sub_one] at h1
               conv_lhs => rw [← cons_erase hr2_C,h1]
             by_cases hB_all : ∀ x ∈ B0,x=r1
             · have hLb_all : ∀ x ∈ Lb,x=r1:=fun x hx => hB_all x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx));have hLc_all : ∀ y ∈ Lc,y=r1:=fun y hy => hCer_all y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy))
               have hlohi':f - Lc.length≤ min Lb.length f:=by
                 simpa only [card_singleton,Nat.sub_self,Nat.sub_zero,max_eq_right (Nat.zero_le _)] using hlohi
               exact _bn hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
                 hB_eq (hcgl_eq ▸ hC_eq) (by simp) (Or.inr ⟨rfl,rfl⟩) hLb_all hLc_all hr12 hr2_le_b0 hndvd hnodiv
                 hlohi'
                 (by rw [← _a9 hLb_all (min_le_left _ _),← _K hLc_all (by clear * - hlohi';omega)]
                     simpa only [card_singleton,sum_singleton,Nat.sub_self,Nat.sub_zero] using hP_hi)
                 (by rw [← _K hLb_all (le_trans hlohi' (min_le_left _ _)),
                         ← _a9 hLc_all (by clear * -;omega)]
                     rwa [hcgl_eq] at hQ_lo)
             · have hex_gt : ∃ x ∈ B0,r1 < x:=by
                 by_contra hno;push Not at hno
                 exact hB_all (fun x hx => by have h1:=hr1_min x (mem_add.mpr (Or.inl hx));have h2:=hno x hx;clear * - h1 h2;omega)
               exact _b2 hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
                 hB0_card3 hC0_card3 hBsum hCsum hcard hr1_min hr2_min hr12 hndvd hnodiv hC_r2 hex_gt
         ·
           by_cases h1B:r1 ∈ B0
           · have hr2_not_C:r2 ∉ C0:=fun hC => h1B2C ⟨h1B,hC⟩
             have hr2_B:r2 ∈ B0:=by rcases mem_add.mp hr2_BC with hB | hC;exact hB;exact absurd hC hr2_not_C
             have hr1_not_C:r1 ∉ C0:=fun hC => h1C2B ⟨hC,hr2_B⟩
             have hC0_ne:C0≠ 0:=card_pos.mp (by clear * - hC0_card3;omega)
             rcases _A hC0_ne with ⟨c_gl,hcgl_mem,hcgl_max⟩
             have hr1_lt_cgl:r1 < c_gl:=by
               have h1:=hr1_min c_gl (mem_add.mpr (Or.inr hcgl_mem));have h2:c_gl≠ r1:=fun heq => hr1_not_C (heq ▸ hcgl_mem);clear * - h1 h2;omega
             have hr2_er:r2 ∈ B0.erase r1:=(mem_erase_of_ne (ne_of_gt hr12)).mpr hr2_B
             let Lb:=((B0.erase r1).erase r2).sort (· ≤ ·)
             let Lc:=(C0.erase c_gl).sort (· ≤ ·)
             have hLb_ms:(Lb:Multiset ℕ)=(B0.erase r1).erase r2:=sort_eq _ (· ≤ ·)
             have hLc_ms:(Lc:Multiset ℕ)=C0.erase c_gl:=sort_eq _ (· ≤ ·)
             have hB_eq:B0={r1,r2}+(Lb:Multiset ℕ):=by
               rw [hLb_ms];have h1:=cons_erase hr2_er;have h2:=cons_erase h1B
               conv_lhs => rw [← h2,← h1]
               simp only [insert_eq_cons,← singleton_add];abel
             have hC_eq:C0=c_gl::ₘ(0+(Lc:Multiset ℕ)):=by rw [zero_add,hLc_ms,cons_erase hcgl_mem]
             have hLb_len:Lb.length=B0.card - 2:=by have:=congrArg Multiset.card hB_eq;simp at this;clear * - this hB0_card3;omega
             have hLc_len:Lc.length=C0.card - 1:=by have:=congrArg Multiset.card hC_eq;simp at this;clear * - this hC0_card3;omega
             have hlohi:max (1 - ({r1,r2}:Multiset ℕ).card) (f - Lc.length)≤ min Lb.length (f - (1 - (0:Multiset ℕ).card)):=by
               simp only [card_pair,card_zero,show 1 - 2=0 from rfl,Nat.sub_zero,max_eq_right (Nat.zero_le _)];rw [hLb_len,hLc_len];clear * - h2f hB0_card3 hC0_card3 hf1;omega
             have hP_hi : -((b0 : ℤ) - 1)≤ (({r1,r2}:Multiset ℕ).sum : ℤ) - ((0:Multiset ℕ).sum : ℤ) +
                 (_f Lb (min Lb.length (f - (1 - (0:Multiset ℕ).card))) : ℤ) -
                 (_e Lc (f - min Lb.length (f - (1 - (0:Multiset ℕ).card))) : ℤ) :=
               _aE hm hp4 hpq hB0_ge2 hC0_ge2 hC0_le hcb hBsum hCsum hcard hB_eq hC_eq (by simp)
                 (fun h0 => absurd h0 (cons_ne_zero))
             by_cases hQ_lo:((r1+r2 : ℕ) : ℤ)+(_e Lb (f - Lc.length) : ℤ) -
                 (_f Lc (f - (f - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1
             · exact _a4 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
                 (pairwise_sort _ _) (pairwise_sort _ _)
                 (fun x hx => hB0_le x (mem_of_mem_erase (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx))))
                 (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
                 hB_eq hC_eq (by simp) (by simp) (by simp) (ne_of_lt hr12) hnodiv hr1_lt_b0 hr1_lt_cgl
                 hlohi hP_hi (by simp only [card_pair,sum_pair,sum_zero,show 1 - 2=0 from rfl,Nat.cast_zero,sub_zero,max_eq_right (Nat.zero_le _)];exact hQ_lo)
             · have hf_Lc:f≤ Lc.length:=by
                 by_contra hgt
                 have hLc_le_f:Lc.length≤ f:=by clear * - hgt;omega
                 have hok:=hQ_lo_of_eq hB_eq hC_eq (by simp) hLc_le_f
                 simp only [sum_pair,sum_zero,Nat.cast_zero,sub_zero] at hok;exact hQ_lo hok
               have h0:f - Lc.length=0:=by clear * - hf_Lc;omega
               rw [h0,Nat.sub_zero] at hQ_lo;simp only [_e,take_zero,sum_nil,Nat.cast_zero,add_zero] at hQ_lo
               exact _bP hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
                 hB0_card3 hC0_card3 hBsum hCsum hcard hB_eq (by simpa using hC_eq)
                 (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
                 hr1_min hr1_not_C hr2_min hndvd hf_Lc (by dsimp [f] at hQ_lo ⊢;clear * - hQ_lo;omega)
           ·
             have hr1_C:r1 ∈ C0:=by rcases mem_add.mp hr1_BC with hB | hC;exact absurd hB h1B;exact hC
             have hr2_not_B:r2 ∉ B0:=fun hB => h1C2B ⟨hr1_C,hB⟩
             have hr2_C:r2 ∈ C0:=by rcases mem_add.mp hr2_BC with hB | hC;exact absurd hB hr2_not_B;exact hC
             have hr2_er:r2 ∈ C0.erase r1:=(mem_erase_of_ne (ne_of_gt hr12)).mpr hr2_C
             have hCer2_ne:(C0.erase r1).erase r2≠ 0:=card_pos.mp (by
               rw [card_erase_of_mem hr2_er,card_erase_of_mem hr1_C,Nat.pred_eq_sub_one,Nat.pred_eq_sub_one]
               clear * - hC0_card3;omega)
             rcases _A hCer2_ne with ⟨c_gl,hcgl_mem,hcgl_max⟩
             let Lb:=B0.sort (· ≤ ·)
             let Lc:=(((C0.erase r1).erase r2).erase c_gl).sort (· ≤ ·)
             have hLb_ms:(Lb:Multiset ℕ)=B0:=sort_eq _ (· ≤ ·)
             have hLc_ms:(Lc:Multiset ℕ)=((C0.erase r1).erase r2).erase c_gl:=sort_eq _ (· ≤ ·)
             have hB_eq:B0=0+(Lb:Multiset ℕ):=by rw [zero_add,hLb_ms]
             have hC_eq:C0=c_gl::ₘ({r1,r2}+(Lc:Multiset ℕ)):=by
               rw [hLc_ms];have h1:=cons_erase hcgl_mem;have h2:=cons_erase hr2_er;have h3:=cons_erase hr1_C
               conv_lhs => rw [← h3,← h2,← h1]
               simp only [insert_eq_cons,← singleton_add];abel
             have hLb_len:Lb.length=B0.card:=by have:=congrArg Multiset.card hLb_ms;simpa using this
             have hLc_len:Lc.length=C0.card - 3:=by have:=congrArg Multiset.card hC_eq;simp at this;clear * - this hC0_card3;omega
             have hlohi:max (1 - (0:Multiset ℕ).card) (f - Lc.length)≤ min Lb.length (f - (1 - ({r1,r2}:Multiset ℕ).card)):=by
               simp only [card_zero,card_pair,show 1 - 2=0 from rfl,Nat.sub_zero];rw [hLb_len,hLc_len];clear * - h2f hB0_card3 hC0_card3 hf1;omega
             have hP_hi : -((b0 : ℤ) - 1)≤ ((0:Multiset ℕ).sum : ℤ) - (({r1,r2}:Multiset ℕ).sum : ℤ) +
                 (_f Lb (min Lb.length (f - (1 - ({r1,r2}:Multiset ℕ).card))) : ℤ) -
                 (_e Lc (f - min Lb.length (f - (1 - ({r1,r2}:Multiset ℕ).card))) : ℤ) :=
               _aE hm hp4 hpq hB0_ge2 hC0_ge2 hC0_le hcb hBsum hCsum hcard hB_eq hC_eq (by simp)
                 (fun _ x hx => ⟨r1,by simp,by
                   have hxB:x ∈ B0:=hLb_ms ▸ mem_coe.mpr hx;have h1:=hr1_min x (mem_add.mpr (Or.inl hxB));have h2:x≠ r1:=fun heq => h1B (heq ▸ hxB)
                   clear * - h1 h2;omega⟩)
             by_cases hr1_lt_cgl:r1 < c_gl
             · by_cases hQ_lo : -((r1+r2 : ℕ) : ℤ)+(_e Lb (max 1 (f - Lc.length)) : ℤ) -
                   (_f Lc (f - max 1 (f - Lc.length)) : ℤ)≤ (c_gl : ℤ) - 1
               · exact _a4 hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hb0_pos hc0_pos hBsum hCsum hcard
                   (pairwise_sort _ _) (pairwise_sort _ _)
                   (fun x hx => hB0_le x (hLb_ms ▸ mem_coe.mpr hx))
                   (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
                   hB_eq hC_eq (by simp) (by simp) (by simp) (ne_of_lt hr12) hnodiv hr1_lt_b0 hr1_lt_cgl
                   hlohi hP_hi (by simp only [card_zero,sum_zero,sum_pair,Nat.sub_zero,Nat.cast_zero,zero_sub];exact hQ_lo)
               ·
                 have hf_Lc:f≤ Lc.length:=by
                   by_contra hgt
                   have h1:max 1 (f - Lc.length)=f - Lc.length:=max_eq_right (by clear * - hgt;omega)
                   have hok:=hQ_lo_of_eq hB_eq hC_eq (by simp) (by clear * - hgt;omega)
                   rw [h1] at hQ_lo;simp only [sum_zero,sum_pair,Nat.cast_zero,zero_sub] at hok;exact hQ_lo hok
                 have hmax1:max 1 (f - Lc.length)=1:=max_eq_left (by clear * - hf_Lc;omega)
                 rw [hmax1] at hQ_lo
                 exact _bO hm hr hcop hp4 hpqs hB0_ge2 hC0_ge2 hB0_le hb0_pos hc0_pos
                   hBsum hCsum hcard (pairwise_sort _ _)
                   (fun y hy => hcgl_max y (mem_of_mem_erase (hLc_ms ▸ mem_coe.mpr hy)))
                   hLb_ms.symm hC_eq hnodiv hr1_lt_cgl (by rw [hLb_len];clear * - hB0_card3;omega) hf_Lc
                   (by dsimp [f,Lc] at hQ_lo ⊢;clear * - hQ_lo;omega)
             ·
               have hcgl_eq:c_gl=r1:=by
                 have:=hr1_min c_gl (mem_add.mpr (Or.inr (mem_of_mem_erase (mem_of_mem_erase hcgl_mem))));clear * - this hr1_lt_cgl;omega
               have hCer_all : ∀ y ∈ C0.erase r2,y=r1:=fun y hy => by
                 by_cases hy1:y=r1
                 · exact hy1
                 · have hy':y ∈ (C0.erase r1).erase r2:=by
                     rw [Multiset.erase_comm];exact (mem_erase_of_ne hy1).mpr hy
                   have h1:=hr1_min y (mem_add.mpr (Or.inr (mem_of_mem_erase hy)));have h2:=hcgl_max y hy';clear * - h1 h2 hcgl_eq;omega
               have hC_r2:C0=r2::ₘMultiset.replicate (C0.card - 1) r1:=by
                 have h1:=_B hCer_all;rw [card_erase_of_mem hr2_C,Nat.pred_eq_sub_one] at h1
                 conv_lhs => rw [← cons_erase hr2_C,h1]
               have hex_gt : ∃ x ∈ B0,r1 < x:=by
                 have hB0_ne:B0≠ 0:=card_pos.mp (by clear * - hB0_card3;omega)
                 rcases exists_mem_of_ne_zero hB0_ne with ⟨x,hx⟩;have h1:=hr1_min x (mem_add.mpr (Or.inl hx));have h2:x≠ r1:=fun heq => h1B (heq ▸ hx)
                 exact ⟨x,hx,by clear * - h1 h2;omega⟩
               exact _b2 hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
                 hB0_card3 hC0_card3 hBsum hCsum hcard hr1_min hr2_min hr12 hndvd hnodiv hC_r2 hex_gt

private lemma h1r1_h2_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2:=by
 intro d p q s m r b0 c0 B0 C0 hm hr hcop hp4 hpq hpqs
   hB0_ge2 hC0_ge2 hB0_le hC0_le hcb hB0_3 hC0_3 hBsum hCsum hcard hgcd0
 exact _c0 hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le hcb
   hB0_3 hC0_3 hBsum hCsum hcard hgcd0

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2.h1r1_h2_main
