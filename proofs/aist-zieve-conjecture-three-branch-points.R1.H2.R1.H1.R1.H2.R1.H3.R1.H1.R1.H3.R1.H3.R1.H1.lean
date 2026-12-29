import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Direct proof of H3.R1.H1 (v = 3 stratum: w = 4 and w >= 5 all subcases combined)
-- Credit: @pokemonlover1234
--
-- Combines all 4 subcases of v = 3 (w = 4 with >=2 or <=1 cross-pairs, w >= 5 with c2 <= 2 or c2 >= 3)
-- into a single self-contained proof, eliminating H3.R1.H1.R1.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open Multiset (add_cons card_add card_cons card_erase_of_mem card_pos card_replicate card_singleton card_zero coe_add coe_replicate cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_pos count_replicate eq_replicate exists_mem_of_ne_zero filter_add filter_cons filter_eq_nil gcd_dvd induction_on insert_eq_cons le_sum_of_mem length_sort map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_mem_erase mem_replicate mem_singleton_self mem_sort ofList pair_comm pairwise_sort replicate_add replicate_one replicate_succ replicate_zero singleton_add sort_eq sum_add sum_coe sum_cons sum_replicate sum_singleton sum_zero)
open List (drop_zero ext_getElem getElem_append_left getElem_append_right getElem_mem getElem_ofFn getElem_replicate getElem_take length_append length_drop length_replicate length_take mem_append mem_iff_getElem ofFn pairwise_iff_getElem sum_append sum_nil sum_ofFn take_zero)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_singleton mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private def root_H1 : Prop :=
  ∀ (d p q s : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d →
    B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    4 ∈ B → (∀ x ∈ B, x ≤ 4) → 3 ∈ C → (∀ y ∈ C, y ≤ 3) →
    2 ≤ min (B.count 2) (C.count 3 - 1) + min (B.count 3) (C.count 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    4 ∈ B → (∀ x ∈ B, x ≤ 4) → 3 ∈ C → (∀ y ∈ C, y ≤ 3) →
    (2 ∈ B ∨ 2 ∈ C) →
    min (B.count 2) (C.count 3 - 1) + min (B.count 3) (C.count 2) ≤ 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s w : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → (∀ y ∈ C, y ≤ 3) →
    5 ≤ w → (2 ∈ B ∨ 2 ∈ C) → C.count 2 ≤ 2 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H4 : Prop :=
  ∀ (d p q s w : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → 3 ∈ C → (∀ y ∈ C, y ≤ 3) →
    5 ≤ w → 3 ≤ C.count 2 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma _aB {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bf {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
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

private lemma _X {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ah {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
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

private lemma _P {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _a5 {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _r (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _m (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_r,_r,cons_swap]

private lemma _bM {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _bT {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _bj {m:Multiset ℕ} {v k : ℕ} (hk:k≤ m.count v) :
   ∃ r:Multiset ℕ,m=Multiset.replicate k v+r:=by
 induction k generalizing m with
 | zero => exact ⟨m,by simp⟩
 | succ k ih =>
   have hvm:v ∈ m:=count_pos.mp (by omega)
   have hk':k≤ (m.erase v).count v:=by
     rw [Multiset.count_erase_self];omega
   rcases ih hk' with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [replicate_succ,cons_add,← hr,cons_erase hvm]

private lemma _ba {M:Multiset ℕ} (hM : ∀ x ∈ M,Even x∧2≤ x) :
   M=Multiset.replicate (M.count 2) 2+M.filter (4≤ ·):=by
 ext x
 rw [count_add,count_replicate,Multiset.count_filter]
 by_cases hx2:x=2
 · subst hx2;simp
 · by_cases hx4:4≤ x
   · simp [Ne.symm hx2,hx4]
   · simp only [Ne.symm hx2,hx4,↓reduceIte,zero_add];rw [count_eq_zero];intro hxm;rcases (hM x hxm).1 with ⟨k,rfl⟩;have:=(hM (k+k) hxm).2;omega

private lemma _O {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private lemma _aO (M:Multiset ℕ) :
   M.sum % 2=(M.filter Odd).card % 2:=by
 induction M using induction_on with
 | empty => simp
 | cons a t ih =>
   simp only [sum_cons,Multiset.filter_cons]
   by_cases ha:Odd a
   · simp only [ha,ite_true,card_add,card_singleton];rcases ha with ⟨k,rfl⟩;omega
   · simp only [ha,ite_false,zero_add]
     have hev:a % 2=0:=by
       rcases Nat.even_or_odd a with ⟨k,hk⟩ | ho
       · omega
       · exact absurd ho ha
     omega

private lemma _am {m:Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m.card=m.count 1+m.count 2+m.count 3 ∧
   m.sum=m.count 1+2 * m.count 2+3 * m.count 3:=by
 induction m using induction_on with
 | empty => simp
 | cons x s ih =>
   have hxpos:0 < x:=hpos x (mem_cons_self _ _);have hxle:x≤ 3:=hle3 x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hpos y (mem_cons_of_mem hy))
     (fun y hy => hle3 y (mem_cons_of_mem hy))
   have hx123:x=1∨x=2∨x=3:=by omega
   rcases hx123 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _bo {m:Multiset ℕ}
   (hge2 : ∀ x ∈ m,2≤ x) (hle4 : ∀ x ∈ m,x≤ 4) :
   m.card=m.count 2+m.count 3+m.count 4 ∧
   m.sum=2 * m.count 2+3 * m.count 3+4 * m.count 4:=by
 induction m using induction_on with
 | empty => simp
 | cons x s ih =>
   have hxge:2≤ x:=hge2 x (mem_cons_self _ _);have hxle:x≤ 4:=hle4 x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hge2 y (mem_cons_of_mem hy))
     (fun y hy => hle4 y (mem_cons_of_mem hy))
   have hx234:x=2∨x=3∨x=4:=by omega
   rcases hx234 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _b2 {m:Multiset ℕ}
   (hge2 : ∀ x ∈ m,2≤ x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m=Multiset.replicate (m.count 2) 2+Multiset.replicate (m.count 3) 3:=by
 ext x
 simp only [count_add,count_replicate]
 by_cases h2:x=2
 · subst h2;simp
 · by_cases h3:x=3
   · subst h3;simp
   · simp only [Ne.symm h2,Ne.symm h3,↓reduceIte,add_zero];rw [count_eq_zero];intro hmem;have:=hge2 x hmem;have:=hle3 x hmem;omega

private def _c5 (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private lemma _ar (L:List ℕ) (k : ℕ) (hk:k≤ L.length) :
   ((L.take k:List ℕ):Multiset ℕ)+((L.drop k:List ℕ):Multiset ℕ)=(L:Multiset ℕ) ∧
   ((L.take k:List ℕ):Multiset ℕ).card=k ∧
   ((L.take k:List ℕ):Multiset ℕ).sum=_c5 L k:=by
 refine ⟨by rw [coe_add,List.take_append_drop],?_,?_⟩
 · simp [List.length_take,Nat.min_eq_left hk]
 · simp [_c5]

private lemma _bU {k : ℕ} (r:Fin k→ ℕ) {t1 : ℕ} (ht1:t1≤ ∑ i:Fin k,r i) :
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

private noncomputable def _H {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_H p a).card

private lemma _l {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _H p a↔p.SameCycle a x:=by
 classical
 simp [_H]

private lemma _bK {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _H p a :=
 _l.mpr (SameCycle.refl p a)

private lemma _bk {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_H p a=_H p b:=by
 ext x
 simp only [_l];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _aR {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_H p a) (_H p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_l.mp ha).trans (_l.mp hb).symm)

private lemma _aU {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_H p a={a}:=by
 ext x
 simp only [_l,mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ab {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_H p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_l,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bP {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bK p a⟩

private lemma _G {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ab hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_aU h]

private lemma _a9 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ab h]

private lemma _e {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bk h]

private lemma _a8 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_H p⁻¹ a=_H p a:=by
   ext x
   simp only [_l]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _ai {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _u {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _E {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _F {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _q {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _w {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_E p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_E p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_u p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_u p]
       exact _F h1
   exact _F (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_u p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_u p]
       exact (_F h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_u p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _F (by rw [hstep b n hr,hn])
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

private lemma _ax {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_F rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _F hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _F (by rw [hpow n,hn])

private lemma _i {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_u p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_w p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_w p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_u p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_ax p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aH {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_H (swap a b * p) a=_H p a ∪ _H p b:=by
   ext x
   simp only [_l,mem_union];exact _w p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aR hab)]

private lemma _Y {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_H (p * swap a b) a=_H p a ∪ _H p b:=by
   ext x
   simp only [_l,mem_union];exact _i p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aR hab)]

private lemma _b8 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_H (swap a b * p) x=_H p x:=by
   ext y
   simp only [_l];exact _ax p ha hb
 simp [oL,horb]

private lemma _ao {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_H (p * swap a b) x=_H p x:=by
   ext y
   simp only [_l];exact _W p ha hb
 simp [oL,horb]

private def _h {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _M {m : ℕ} (p:Perm (Fin m)):_h p 0=0:=rfl

private lemma _t {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _h p i.succ=(p i).succ:=rfl

private lemma _bD {m : ℕ}:_h (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _aZ {m : ℕ} (p q:Perm (Fin m)):_h (p * q)=_h p * _h q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _c0 {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _h (p ^ k)=(_h p) ^ k:=by
 induction k with
 | zero => exact _bD
 | succ k ih => rw [pow_succ,pow_succ,_aZ,ih]

private lemma _x {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_h p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _c0,_t] at hk;exact _F (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _F (by rw [← _c0,_t,hk])

private lemma _j {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_h p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_M p);exact Fin.succ_ne_zero i this.symm

private lemma _b0 {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_h p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_h p)⁻¹ = _h p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_M]
   · rw [Perm.inv_eq_iff_eq];simp [_t]
 have hpow : ∀ n : ℤ,(_h p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _t,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_t,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _C {m : ℕ} (p:Perm (Fin m)):oL (_h p) 0=1 :=
 (_G (_h p) 0).mpr (_M p)

private lemma _s {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_h p) i.succ=oL p i:=by
 have hbij:_H (_h p) i.succ=(_H p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_l,_j]
   · simp only [_l,mem_image,_x,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bN {m : ℕ} (p:Perm (Fin m)) :
   (_h p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_h p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_M]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_t]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _v {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_h p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_h p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_t]
 have hqu:q u.succ=0:=by simp [q,t,_M]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_t]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_u] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _Z {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _h p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _h p)⁻¹ = _h p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _q,hinv_eq,_v,_q]

private def _d {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _L {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_d]

private lemma _a0 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_d]

private lemma _b9 {d₁ d₂ : ℕ} :
   _d (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _aQ {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _d (p₁ * q₁) (p₂ * q₂)=_d p₁ p₂ * _d q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _ae {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_d p₁ p₂)⁻¹ = _d p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _aQ,mul_inv_cancel,mul_inv_cancel,_b9])).symm

private lemma _aI {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_L,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ae,_L,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bi {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a0,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ae,_a0,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aE {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aI] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aI p₁ p₂ k a⟩

private lemma _aF {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bi] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bi p₁ p₂ k a⟩

private lemma _n {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aI] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _V {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_H (_d p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_H p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_l,mem_image,_aE];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_l,mem_image];constructor
     · intro hsc;exact absurd hsc (_n p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _aa {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_H (_d p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_H p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_l,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_n p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_l,mem_image,_aF];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _b1 {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _p {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _a1 {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _k {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _a7 {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_u p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_u p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_u p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_u p]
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
 have horb_q:_H q a=_H p a ∪ _H p b:=by
   ext x
   simp only [_l,mem_union];exact _w p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_w p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _ab hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_aR hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_w p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_w p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_w p hab (p x)).mp h with h1 | h2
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
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_a9 hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_ai q;have hple:=_ai p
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

private lemma _J {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_b1];exact _a7 p hab

private lemma _ad {m : ℕ} {p:Perm (Fin m)}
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
   have horb:_H p u=Finset.univ:=by
     ext x
     simp only [_l,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _ay {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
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
     · rw [_a9 hpv,hcv,hc_mem.2]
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
     have hov:oL p v=k:=by rw [_a9 hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_e hsc,hov]),hov⟩

private lemma _I {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_h p)=fullCycleType p+{1}:=by
 have hle:=_ai p;simp only [fullCycleType,_bN]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,replicate_one,add_assoc]

private lemma _y {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bP p u).ne'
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
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aB];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_G p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _a9 hu_ne];exact ho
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
       rw [_a9 hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _f {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _y];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _aP {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_y p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _T {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_d p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_y,_y,_y]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_d p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_V]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_aa]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _bg {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _d y₁ y₂ = _d y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_L]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a0 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_L]
   | inr b =>
     simp only [Perm.mul_apply,_a0]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_L y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a0]
 calc (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂
     = _d x₁ x₂ * (swap j₁ j₂ * _d y₁ y₂) * swap i₁ i₂ * _d z₁ z₂ := by group
   _=_d x₁ x₂ * (_d y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _d z₁ z₂ := by rw [hcomm]
   _=_d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by group
   _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_aQ,_aQ]
   _=1:=by rw [hxyz₁,hxyz₂,_b9]

private lemma _bh {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_d x₁ x₂ * swap j₁ j₂) (_d y₁ y₂ * swap i₁ i₂) (_d z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_bg hxyz₁ hxyz₂ u₁ u₂;rw [_k hxyz'];set y':=_d y₁ y₂ * swap i₁ i₂;set z':=_d z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_d y₁ y₂).SameCycle i₁ a
     · have hb1:(_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_i (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_i (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_d y₁ y₂).SameCycle i₂ a
       · have hb2:(_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_i (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_i (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_W (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_k hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aE y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_L z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_u] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_k hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aF y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a0 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_u] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a0]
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

private lemma _c2 {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_h x * ty;let y':=_h y * t;let z':=_h z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_h y * t=ty * _h y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_M,_t]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_M,_t]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_t,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_h x * ty * (_h y * t) * _h z:=rfl
     _=_h x * ty * (ty * _h y) * _h z:=by rw [hty_conj]
     _=_h x * (ty * ty) * _h y * _h z:=by group
     _=_h x * _h y * _h z:=by simp [ty]
     _=_h (x * y * z):=by rw [← _aZ,← _aZ]
     _=1:=by rw [hxyz,_bD]
 have htr':Transitive x' y' z':=by
   rw [_k hmul];have htr_yz:=(_k hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_t]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_M,_t]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_t]⟩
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
       rw [← h',_E g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_h x).SameCycle (y u).succ 0:=_j x (y u);have hny : ¬ (_h y).SameCycle u.succ 0:=_j y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_J (_h x) hnx;rw [_I,_s,_C] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_J (_h y) hny;rw [_I,_s,_C] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_I z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_i (_h y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _e hy_sc0,_Y (_h y) hny,_s,_C]
 have hoL_z0:oL z' 0=1:=_C z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h y).SameCycle u.succ e.succ:=fun h =>
     hne ((_x y u e).mp h)
   have h2 : ¬ (_h y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _j y e h.symm
   refine ⟨by rw [_ao (_h y) h1 h2,_s],fun hsc => ?_⟩
   rcases (_i (_h y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_h y).SameCycle u.succ e.succ:=(_x y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_i (_h y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_Y (_h y) hny,_s,_C,
     _e hse]
 · intro e;exact ⟨_s z e,fun f => _x z e f⟩

private lemma _bt {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_h x * ty;let y':=_h y;let z':=t * _h z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _h y=_h y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_M,_t]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_M,_t]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_t,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_h x * (ty * _h y) * (t * _h z):=by simp [x',y',z',mul_assoc]
     _=_h x * (_h y * t) * (t * _h z):=by rw [hty_conj]
     _=_h x * _h y * (t * t) * _h z:=by group
     _=_h x * _h y * _h z:=by simp [t]
     _=_h (x * y * z):=by rw [← _aZ,← _aZ]
     _=1:=by rw [hxyz,_bD]
 have htr':Transitive x' y' z':=by
   rw [_k hmul];have htr_yz:=(_k hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_M]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_t,_M,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_E g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_h x).SameCycle (y u).succ 0:=_j x (y u);have hnz : ¬ (_h z).SameCycle u.succ 0:=_j z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_J (_h x) hnx;rw [_I,_s,_C] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_I y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a7 (_h z) hnz;rw [_I,_s,_C] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_w (_h z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_C y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _e hz_sc0,_aH (_h z) hnz,_s,_C]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h z).SameCycle u.succ e.succ:=fun h =>
     hne ((_x z u e).mp h)
   have h2 : ¬ (_h z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _j z e h.symm
   refine ⟨by rw [_b8 (_h z) h1 h2,_s],fun hsc => ?_⟩
   rcases (_w (_h z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_h z).SameCycle u.succ e.succ:=(_x z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_w (_h z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_aH (_h z) hnz,_s,_C,
     _e hse]
 · intro e;exact ⟨_s y e,fun f => _x y e f⟩

private lemma _br {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t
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
   calc x' * y' * z'=t * _h x * (t * t) * _h y * _h z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_h x * _h y * _h z) * t:=by simp [t,mul_assoc]
     _=t * _h (x * y * z) * t:=by rw [← _aZ,← _aZ]
     _=1:=by rw [hxyz,_bD,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_k hmul];have htr_yz:=(_k hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_M]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_t,_M,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_M,_t]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_t]⟩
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
       rw [← h',_E g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_h y).SameCycle u.succ 0:=_j y u;have hnz : ¬ (_h z).SameCycle u.succ 0:=_j z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _h x * t⁻¹ by rw [← htinv],_b1,_I]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a7 (_h y) hny;rw [_I,_s,_C] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_J (_h z) hnz;rw [_I,_s,_C] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h y).SameCycle u.succ e.succ:=fun h =>
     hne ((_x y u e).mp h)
   have h2 : ¬ (_h y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _j y e h.symm
   refine ⟨by rw [_b8 (_h y) h1 h2,_s],fun hsc => ?_⟩
   rcases (_w (_h y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_h y).SameCycle u.succ e.succ:=(_x y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_w (_h y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_aH (_h y) hny,_s,_C,
     _e hse]
 · intro e hne
   have h1 : ¬ (_h z).SameCycle u.succ e.succ:=fun h =>
     hne ((_x z u e).mp h)
   have h2 : ¬ (_h z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _j z e h.symm
   refine ⟨by rw [_ao (_h z) h1 h2,_s],fun hsc => ?_⟩
   rcases (_i (_h z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_h z).SameCycle u.succ e.succ:=(_x z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_i (_h z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _e hsc,_Y (_h z) hnz,_s,_C,
     _e hse]

private def _g (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _N {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_g d b c):_g d' b c:=by
 subst h;exact ht

private lemma _D {d : ℕ} {b c:Multiset ℕ}
   (ht:_g d b c):_g d c b:=by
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
   intro w;rw [_q,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_l];exact _q x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_p,hfx,add_comm]
 · rw [_p,hfz]
 · rw [_p,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_q z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_q y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bA:_g 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_aU (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bB (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _br hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_h x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _h x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _h x * t⁻¹) ^ n=t * (_h x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _h x * t⁻¹) ^ n=t * (_h x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_H x' g').card=(_H (_h x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_l] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_l] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_l,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_s,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _h x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_t]
     rw [h1,h2,_b0];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_M]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_M]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_Z y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_Z y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_v z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_v z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _K {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_g d b ((y0 - m)::ₘc)) :
   _g (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _f hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _e hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _e hu_face,hgoL]
 rcases _bt hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_h x * swap (y u).succ (0:Fin (d+1));let y1:=_h y;let z1:=swap u.succ (0:Fin (d+1)) * _h z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_v x (y u) g (y u)).mpr hu_face;rw [_e hsc_gu];have hns : ¬ (_h x).SameCycle (y u).succ 0:=_j x (y u);have ho:=_Y (_h x) hns;rw [_s,_C,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_v x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_M]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_M] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_b0 y e w).mpr hw1,
       by simpa [y1,_t] using (_v x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_M] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_Z z u e w).mpr hw1,
       by simpa [y1,_t] using (_v x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bB (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _N hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bF {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_g d b c) :
   _g (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_E,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_u,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_E,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_u,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_u]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_u]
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
   rw [_k hXYZ'];have htr_yz:=(_k hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_l] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_l,hsc_congr];exact _l.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_H Yp (e,k)=_H y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_H Zp (e,k)=_H z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_l,hXp_sc0] at h;exact _l.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_l,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_l.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_l.mp he'⟩),rfl⟩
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
       rcases _f h with ⟨u,hu⟩;exact (_bP _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _f hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _bP p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_y]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _y]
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
         rcases _f h with ⟨u,hu⟩;exact (_bP _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _f h with ⟨u,hu⟩;exact (_bP _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_y,count_add,mul_add,_y]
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
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,mem_singleton,mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_ai x;omega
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

private lemma _al {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _ah (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_X (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_X (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bM hyc_in hy2_er))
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

private lemma _R (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _g d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _g d b c:=by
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
         subst hd1;exact _bA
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
         have hsub_s:=_D hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_a (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_K (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_D (_N (d':=d) (by omega) hatt)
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
         have hatt:=_K (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_N (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _g d b' c':=by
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
             have hatt:=_K (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_N (d':=d) (by omega) hatt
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
               _ah (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _g d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_D hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_K (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_D (_N (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_X (by simp) (fun z hz => by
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
                 have hg2_pos:0 < g2:=_X (by simp) (fun z hz => by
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
               have hsub_s:=_D hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_K (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_D (_N (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _D (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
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
             · rcases _al hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ah hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_K (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_N (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _al hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ah hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_K (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_D (_N (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_X hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bf hg_pos hgb;have hdc:=_bf hg_pos hgc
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
     have hpos':0 < (b'+c').gcd:=_X (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bF hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _N (Nat.div_mul_cancel hdg) hinf

private def _b (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _aq {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_b d b c w v):_b d' b c w v:=by
 subst h;exact ht

private lemma _ac {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_b d b c w v):_b d c b v w:=by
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
 · rw [_p,hfx,add_comm c.card b.card]
 · rw [_p,hfz]
 · rw [_p,hfy]
 · rw [_a8,hzu]
 · rw [_a8,hyu]

private lemma _bn {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_d x₁ x₂) (_d y₁ y₂ * τ) (τ * _d z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_d x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_d y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _d z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _aQ]
     _=1:=by rw [hxyz₁,hxyz₂,_b9]
 rw [_ap hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_d y₁ y₂).SameCycle e₁ e₂ := _n y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_i (_d y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_i (_d y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _L y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_i (_d y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a0 y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_L]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ae,_L,_E]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_L]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ae]
           rw [hinv,Perm.mul_apply,_L,_E,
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a0]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ae,_a0,_E]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a0]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ae]
           rw [hinv,Perm.mul_apply,_a0,_E,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_ap hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_E,hgbe]

private lemma _bq {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _b d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _b d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_d x₁ x₂;let y':=_d y₁ y₂ * τ;let z' := τ * _d z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _aQ]
     _=1:=by rw [hxyz₁,hxyz₂,_b9]
 have htr':Transitive x' y' z' :=
   _bn hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_T,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_J (_d y₁ y₂) (_n y₁ y₂ u₁ u₂);rw [_V,_aa,hyu₁,hyu₂,_T,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_r,
             cons_add,add_cons,_r]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_a7 (_d z₁ z₂) (_n z₁ z₂ u₁ u₂);rw [_V,_aa,hzu₁,hzu₂,_T,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_r,
             cons_add,add_cons,_r]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _aY {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _b d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _P;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_g (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _R (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _f (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _e hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _e hxu₁,hgoL,hcard_sub]
 have hlift:=_bt hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _m _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_h y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_r]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _h z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_m _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _aq hdim
 refine ⟨_h x₀ * swap (y₀ u₁).succ 0,_h y₀,swap u₁.succ 0 * _h z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aA {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _b d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _P;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_g d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _R ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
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
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _f (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _aP y u;rcases mem_cons.mp hmem with heq | hbr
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
   rcases _f (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_k hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_G y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _e hsc,hu₀]⟩

private lemma _b6 {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _b d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _P (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_g (d - 2) (1::ₘb_sub) c_rem:=by
   apply _R ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _f (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _e hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_G y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _e hxu₁,hgoL,hcard0]

 have hW:=_c2 hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _h x₀ * swap (y₀ u₁).succ 0;let y₁ := _h y₀ * swap u₁.succ 0;let z₁ := _h z₀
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
           {b_rem.card+c_rem.card - 1}:=_m _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq:fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel:fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_m _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq:fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_r]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_t,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _h x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_Y (_h x₀) (_j x₀ u₁),
     _s,_C]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_bt hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _h x₁ * swap (y₁ 0).succ 0;let y₂ := _h y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _h z₁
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
           {b_rem.card+c_rem.card}:=_m _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq:fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_r,cons_swap]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel:fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_m _ _ _
   exact add_right_cancel hcancel
 have hoL_y2:oL y₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2:oL z₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim:d - 2+1+1=d:=by omega
 apply _aq hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _b4 :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _b d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _aY (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _ac (_aY (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aA hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _ac (_aA hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_a5 hx_big_mem;have hcr_ne:c_rem≠ 0:=_a5 hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_a5 hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_a5 hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_b (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_br hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _h x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _h y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _h y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _h y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_m _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_h z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_h z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_h z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_m _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _aq hdim
       refine ⟨swap u₀.succ 0 * _h x₀ * swap u₀.succ 0,swap u₀.succ 0 * _h y₀,
         _h z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _b6 hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _ac (_b6 (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _b d (w'::ₘbr) (v'::ₘcr) w' v':=by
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
       have hprev:_b (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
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
       rcases _ay z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_ad hfx0_sing (y₀ u₀);have hB:=_bt hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_h y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_r,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _h z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _h z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _h z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_m]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _aq hdim
       refine ⟨_h x₀ * swap (y₀ u₀).succ 0,_h y₀,swap u₀.succ 0 * _h z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _ac (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _aN {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_g (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _b d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _f (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _e hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _e hxu₁,hgoL,hcard_sub]
 rcases _bt hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_m _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_h y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_r]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _h z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_m _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _aq hdim
 refine ⟨_h x₀ * swap (y₀ u₁).succ 0,_h y₀,swap u₁.succ 0 * _h z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bu {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_g (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _b d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _ac (_aN hw2 hd1 (by omega) (_D hmt))

private lemma _b5 :
   ∀ (m : ℕ) {d : ℕ} {b_rem c_rem:Multiset ℕ},
   c_rem≠ 0 →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   2+(2 * m+1)+b_rem.sum=d →
   2+2 * m+c_rem.sum=d →
   b_rem.card+c_rem.card+2 * m+2≤ d →
   ∃ (x y z:Perm (Fin d)) (u_edge v_odd:Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(b_rem.card+c_rem.card+m+2) ::ₘ
       Multiset.replicate (d - (b_rem.card+c_rem.card+m+2)) 1 ∧
     fullCycleType y=2::ₘ(2 * m+1)::ₘb_rem ∧
     fullCycleType z=2::ₘ(Multiset.replicate m 2+c_rem) ∧
     oL y u_edge=2∧oL z u_edge=2 ∧
     oL y v_odd=2 * m+1∧oL x (y v_odd)=b_rem.card+c_rem.card+m+2 ∧
     ¬ y.SameCycle v_odd u_edge:=by
 intro m
 induction m with
 | zero =>
   intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle;have hcr_card:1≤ c_rem.card:=card_pos.mpr hcr_ne
   have hmt:=_b4 d (w:=2) (v:=2) (b_rem:=1::ₘb_rem) (c_rem:=c_rem)
     (by simp only [card_cons];omega) (by omega) (by omega) (by omega)
     (fun x hx => by rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hbr_pos x hxb)
     hcr_pos
     (by simp only [sum_cons];omega)
     (by omega)
     (by simp only [card_cons];omega)
     (Or.inl (mem_cons_self 1 b_rem))
   rcases hmt with ⟨x,y,z,u_edge,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
   have hcard_eq:(2::ₘ1::ₘb_rem).card+(2::ₘc_rem).card - 1 =
       b_rem.card+c_rem.card+0+2:=by
     simp only [card_cons];omega
   rw [hcard_eq] at hfx
   rcases _f
     (hfy ▸ mem_cons_of_mem (mem_cons_self 1 b_rem)) with ⟨v_odd,hv_oL⟩
   have hv_fix:y v_odd=v_odd:=(_G y v_odd).mp hv_oL
   have hv_ne_x:x v_odd≠ v_odd:=by
     intro hxfix
     have hzfix:z v_odd=v_odd:=by
       have h1:(x * y * z) v_odd=v_odd:=by rw [hxyz];rfl
       simp only [Perm.mul_apply] at h1
       exact y.injective (x.injective (by rw [hv_fix,hxfix];exact h1))
     have hne_u:u_edge≠ v_odd:=by
       intro h;subst h;omega
     let K:Subgroup (Perm (Fin d)):={
       carrier:={ g | g v_odd=v_odd }
       mul_mem':=fun ha hb => by simp only [Set.mem_ofPred_eq,Perm.mul_apply];rw [hb,ha]
       one_mem':=rfl
       inv_mem':=fun {a} ha => by
         simp only [Set.mem_ofPred_eq] at ha ⊢
         calc a⁻¹ v_odd=a⁻¹ (a v_odd):=by rw [ha]
           _=v_odd:=_E a v_odd
     }
     have hK:Subgroup.closure ({x,y,z}:Set (Perm (Fin d)))≤ K:=by
       rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
       rcases hg with hg | hg | hg <;> rw [hg] <;> assumption
     rcases htr v_odd u_edge with ⟨g,hg,hgu⟩;have:g v_odd=v_odd:=hK hg;exact hne_u (hgu.symm.trans this)
   have hxv_oL:oL x (y v_odd)=b_rem.card+c_rem.card+0+2:=by
     rw [hv_fix];have hmem:=_aP x v_odd;rw [hfx] at hmem;rcases mem_cons.mp hmem with heq | hrep
     · exact heq
     · have h1:oL x v_odd=1:=(mem_replicate.mp hrep).2;exact absurd ((_G x v_odd).mp h1) hv_ne_x
   have hnot_sc : ¬ y.SameCycle v_odd u_edge:=by
     intro hsc;have:=_e hsc;rw [hv_oL,hyu] at this;omega
   refine ⟨x,y,z,u_edge,v_odd,hxyz,htr,hfx,hfy,?_,hyu,hzu,hv_oL,hxv_oL,hnot_sc⟩;simpa using hfz
 | succ m ih =>
   intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
   have hd2:2≤ d:=by omega
   rcases ih (d:=d - 2) hcr_ne hbr_pos hcr_pos (by omega) (by omega) (by omega) with
     ⟨x₀,y₀,z₀,u_edge,v_odd,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀,hv_oL₀,hxv_oL₀,hnot_y₀⟩
   set f₀ := b_rem.card+c_rem.card+m+2
   rcases _c2 hxyz₀ htr₀ v_odd with
     ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,hy1_other,_,hz1_pres⟩
   let x₁ := _h x₀ * swap (y₀ v_odd).succ 0;let y₁ := _h y₀ * swap v_odd.succ 0;let z₁ := _h z₀
   have hfx₁_eq:fullCycleType x₁ = (f₀ + 1)::ₘMultiset.replicate (d - 1 - (f₀ + 1)) 1:=by
     change fullCycleType x₁ + {oL x₀ (y₀ v_odd)}=fullCycleType x₀ + {oL x₀ (y₀ v_odd)+1} at hfx₁;rw [hxv_oL₀,hfx₀] at hfx₁
     have hrep:d - 2 - f₀ = d - 1 - (f₀ + 1):=by omega
     rw [hrep] at hfx₁
     have hcancel:fullCycleType x₁ + {f₀} =
         ((f₀ + 1)::ₘMultiset.replicate (d - 1 - (f₀ + 1)) 1)+{f₀}:=by
       calc fullCycleType x₁ + {f₀}
           = (f₀ ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1)+{f₀ + 1}:=hfx₁
         _=((f₀ + 1)::ₘMultiset.replicate (d - 1 - (f₀ + 1)) 1)+{f₀} :=
             _m _ _ _
     exact add_right_cancel hcancel
   have hfy₁_eq:fullCycleType y₁ = 2::ₘ(2 * m+2)::ₘb_rem:=by
     change fullCycleType y₁ + {oL y₀ v_odd}=fullCycleType y₀ + {oL y₀ v_odd+1} at hfy₁;rw [hv_oL₀,hfy₀] at hfy₁
     have hcancel:fullCycleType y₁ + {2 * m+1}=(2::ₘ(2 * m+2)::ₘb_rem)+{2 * m+1}:=by
       rw [hfy₁,show 2 * m+1+1=2 * m+2 by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel hcancel
   have hfz₁_eq:fullCycleType z₁ = 1::ₘ2::ₘ(Multiset.replicate m 2+c_rem):=by
     change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_r]
   have hy1_apply0:y₁ 0=(y₀ v_odd).succ:=by
     simp only [y₁,Perm.mul_apply,swap_apply_right,_t]
   have hx1_y10:oL x₁ (y₁ 0)=f₀ + 1:=by
     rw [hy1_apply0];simp only [x₁]
     rw [_Y (_h x₀) (_j x₀ (y₀ v_odd)),
       _s,_C,hxv_oL₀]
   have hy1_u:oL y₁ u_edge.succ=2:=by
     rw [(hy1_other u_edge hnot_y₀).1,hyu₀]
   have hz1_u:oL z₁ u_edge.succ=2:=by
     rw [(hz1_pres u_edge).1,hzu₀]
   have hnot_y1 : ¬ y₁.SameCycle 0 u_edge.succ:=by
     intro hsc
     have hsc_v:y₁.SameCycle v_odd.succ 0 :=
       (_i (_h y₀) (_j y₀ v_odd) 0).mpr
         (Or.inr (SameCycle.refl _ _))
     have hsc_vu:y₁.SameCycle v_odd.succ u_edge.succ:=hsc_v.trans hsc
     have hsc_orig:y₀.SameCycle v_odd u_edge :=
       (_v y₀ v_odd v_odd u_edge).mp hsc_vu
     exact hnot_y₀ hsc_orig
   have hnot_z1 : ¬ z₁.SameCycle 0 u_edge.succ:=by
     intro hsc;exact _j z₀ u_edge hsc.symm
   rcases _br hxyz₁ htr₁ 0 with
     ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy2_other,hy2_same,hz2_other,_⟩
   let t:=swap (0:Fin (d - 2+1)).succ (0:Fin (d - 2+1+1));let x₂ := t * _h x₁ * t;let y₂ := t * _h y₁;let z₂ := _h z₁ * t
   have hfx₂_eq:fullCycleType x₂ = (f₀ + 1)::ₘMultiset.replicate (d - (f₀ + 1)) 1:=by
     change fullCycleType x₂ = fullCycleType x₁ + {1} at hfx₂;rw [hfx₂,hfx₁_eq,cons_add]
     have hrep:Multiset.replicate (d - 1 - (f₀ + 1)) 1+{1} =
         Multiset.replicate (d - (f₀ + 1)) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [hrep]
   have hfy₂_eq:fullCycleType y₂ = 2::ₘ(2 * (m+1)+1)::ₘb_rem:=by
     change fullCycleType y₂ + {oL y₁ 0}=fullCycleType y₁ + {oL y₁ 0+1} at hfy₂;rw [hy1_0,hv_oL₀,hfy₁_eq] at hfy₂
     have hcancel:fullCycleType y₂ + {2 * m+2} =
         (2::ₘ(2 * (m+1)+1)::ₘb_rem)+{2 * m+2}:=by
       rw [hfy₂,show 2 * m+1+1+1=2 * (m+1)+1 by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel hcancel
   have hfz₂_eq:fullCycleType z₂ = 2::ₘ(Multiset.replicate (m+1) 2+c_rem):=by
     change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
     have hcancel:fullCycleType z₂ + {1} =
         (2::ₘ(Multiset.replicate (m+1) 2+c_rem))+{1}:=by
       rw [hfz₂,replicate_succ];simp only [← singleton_add];abel
     exact add_right_cancel hcancel
   have hy2_u:oL y₂ u_edge.succ.succ=2:=by
     rw [(hy2_other u_edge.succ hnot_y1).1,hy1_u]
   have hz2_u:oL z₂ u_edge.succ.succ=2:=by
     rw [(hz2_other u_edge.succ hnot_z1).1,hz1_u]
   have hy2_v:oL y₂ (0:Fin (d - 2+1)).succ=2 * (m+1)+1:=by
     rw [(hy2_same 0 (SameCycle.refl _ _)).1,hy1_0,hv_oL₀];omega
   have hnot_y2 : ¬ y₂.SameCycle (0:Fin (d - 2+1)).succ u_edge.succ.succ:=by
     intro hsc;exact hnot_y1 ((_Z y₁ 0 0 u_edge.succ).mp hsc)
   have hx2_v:oL x₂ (y₂ (0:Fin (d - 2+1)).succ)=f₀ + 1:=by
     have hy10_ne0:y₁ 0≠ 0:=by rw [hy1_apply0];exact Fin.succ_ne_zero _
     have hy2_val:y₂ (0:Fin (d - 2+1)).succ=(y₁ 0).succ:=by
       show t (_h y₁ (0:Fin (d - 2+1)).succ)=(y₁ 0).succ
       rw [_t];exact swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
     rw [hy2_val]
     have hconj:x₂ = t * _h x₁ * t⁻¹ := by simp [x₂,t]
     have hcard:(_H x₂ (y₁ 0).succ).card=(_H (_h x₁) (t (y₁ 0).succ)).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_l] at ha ⊢;rcases ha with ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hconj,conj_zpow,Perm.mul_apply,Perm.mul_apply] at hk;have h2:=congrArg t hk
         have hti:t⁻¹ (y₁ 0).succ=t (y₁ 0).succ:=by simp [t]
         rw [hti] at h2;simpa [t] using h2
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_l] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_l];rcases hb with ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hconj,conj_zpow,Perm.mul_apply,Perm.mul_apply]
         have hti:t⁻¹ (y₁ 0).succ=t (y₁ 0).succ:=by simp [t]
         rw [hti,hk]
     have ht_fix:t (y₁ 0).succ=(y₁ 0).succ :=
       swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
     rw [oL,hcard,ht_fix,← oL,_s,hx1_y10]
   have hdim:d - 2+1+1=d:=by omega
   have hf1_eq:b_rem.card+c_rem.card+(m+1)+2=f₀ + 1:=by omega
   have hres : ∃ (x y z:Perm (Fin (d - 2+1+1))) (u_edge v_odd:Fin (d - 2+1+1)),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=(b_rem.card+c_rem.card+(m+1)+2) ::ₘ
         Multiset.replicate ((d - 2+1+1) - (b_rem.card+c_rem.card+(m+1)+2)) 1 ∧
       fullCycleType y=2::ₘ(2 * (m+1)+1)::ₘb_rem ∧
       fullCycleType z=2::ₘ(Multiset.replicate (m+1) 2+c_rem) ∧
       oL y u_edge=2∧oL z u_edge=2 ∧
       oL y v_odd=2 * (m+1)+1 ∧
       oL x (y v_odd)=b_rem.card+c_rem.card+(m+1)+2 ∧
       ¬ y.SameCycle v_odd u_edge:=by
     refine ⟨x₂,y₂,z₂,u_edge.succ.succ,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,
       ?_,hfy₂_eq,hfz₂_eq,hy2_u,hz2_u,hy2_v,?_,hnot_y2⟩
     · rw [hf1_eq,show d - 2+1+1 - (f₀ + 1)=d - (f₀ + 1) by omega];exact hfx₂_eq
     · rw [hf1_eq];exact hx2_v
   exact hdim ▸ hres

private lemma _ak {d m : ℕ} {b_rem c_rem:Multiset ℕ}
   (hcr_ne:c_rem≠ 0)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+(2 * m+1)+b_rem.sum=d)
   (hcsum:2+2 * m+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+2 * m+2≤ d) :
   _b d (2::ₘ(2 * m+1)::ₘb_rem) (2::ₘ(Multiset.replicate m 2+c_rem)) 2 2:=by
 rcases _b5 m hcr_ne hbr_pos hcr_pos hbsum hcsum hle with
   ⟨x,y,z,u_edge,_,hxyz,htr,hfx,hfy,hfz,hyu,hzu,_,_,_⟩
 refine ⟨x,y,z,u_edge,hxyz,htr,?_,hfy,hfz,hyu,hzu⟩
 have hcard:(2::ₘ(2 * m+1)::ₘb_rem).card +
     (2::ₘ(Multiset.replicate m 2+c_rem)).card - 1=b_rem.card+c_rem.card+m+2:=by
   simp only [card_cons,card_add,card_replicate];omega
 rw [hcard];exact hfx

private lemma _aM {d m : ℕ} {b_rem c_rem:Multiset ℕ}
   (hbr_ne:b_rem≠ 0)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+2 * m+b_rem.sum=d)
   (hcsum:2+(2 * m+1)+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+2 * m+2≤ d) :
   _b d (2::ₘ(Multiset.replicate m 2+b_rem)) (2::ₘ(2 * m+1)::ₘc_rem) 2 2 :=
 _ac (_ak hbr_ne hcr_pos hbr_pos hcsum hbsum (by omega))

private lemma _a3 {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_ai p;omega

private lemma _bI {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _h x * t;let y':=t * _h y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_t]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_h x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _h x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_h x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_l] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_l] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_s]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _x x (y a) (y b)

private lemma _bH {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_b d (w::ₘbr) (v::ₘcr) w v) :
   _b (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _br hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_a3 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
     rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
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

private lemma _b7 (t : ℕ) :
   ∀ {d w v : ℕ} {br cr:Multiset ℕ},
   _b d (w::ₘbr) (v::ₘcr) w v →
   _b (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_bH (ih ht);simpa [Nat.add_assoc] using h1

private lemma _aw {d w v : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w) (hv1:1≤ v) (hne:w≠ v)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hgcd:((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v) :
   _b d (w::ₘbr) (v::ₘcr) w v:=by
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hmin:min w v=w:=Nat.min_eq_left (le_of_lt hlt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=v - w:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((v - w)::ₘ(br+cr)).gcd :=
     _X cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:br.card+cr.card+1≤ d - (w - 1):=by
     have:1 * (br.card+cr.card)≤ ((v - w)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hw1 hbsum;omega
   have hmt:_g (d - w) br ((v - w)::ₘcr):=by
     apply _R (br.card+cr.card+1)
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
   have he1:_b (d - (w - 1)) (1::ₘbr) ((v - w+1)::ₘcr) 1 (v - w+1) :=
     _aN (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_b7 (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _aq h1 hsh
 · have hmin:min w v=v:=Nat.min_eq_right (le_of_lt hgt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=w - v:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((w - v)::ₘ(br+cr)).gcd :=
     _X cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:cr.card+br.card+1≤ d - (v - 1):=by
     have:1 * (br.card+cr.card)≤ ((w - v)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hv1 hcsum;omega
   have hmt:_g (d - v) ((w - v)::ₘbr) cr:=by
     apply _R (br.card+cr.card+1)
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
   have he1:_b (d - (v - 1)) ((w - v+1)::ₘbr) (1::ₘcr) (w - v+1) 1 :=
     _bu (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_b7 (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _aq h1 hsh

private lemma _Q {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_g d₂ B_t (v_t::ₘC_t)) :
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
 rcases _f hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _e hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _e hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_k hxyz₁'];rw [_k hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_k hxyz₂'];rw [_k hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_d x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_d z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_d y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_bg hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_bh hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_k hxyz];rw [_k halg'] at htr'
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
 have hnot_x : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _n x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _n z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_J (_d x₁⁻¹ x₂⁻¹) hnot_x
   rw [_T,_V,_aa,_p,_p,
     _a8,_a8,hfx₁,hfx₂,hfT_eq,_e hsc_x_z1,hxyu₀,
     _e hsc_x_z2,hxyu₂] at h
   rw [← _p X'] at h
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
 have hy_eq:y=_d y₁ y₂ := by simp [y,Y',_ae]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_T,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_J (_d z₁⁻¹ z₂⁻¹) hnot_z
   rw [_T,_V,_aa,_p,_p,
     _a8,_a8,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _p Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_d p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_L,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ae,_L,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_L,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ae,_L,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_L]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_W (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_W (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_a8,_ao (_d z₁⁻¹ z₂⁻¹) hw1 hw2,
     _V,_a8]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_a8,← _e hsc,
     _Y (_d z₁⁻¹ z₂⁻¹) hnot_z,_V,_aa,
     _a8,_a8,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _n x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a8,_ao (_d x₁⁻¹ x₂⁻¹) hw1 hw2,
       _V,_a8]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_a8,← _e hjw,
       _Y (_d x₁⁻¹ x₂⁻¹) hnot_x,_V,_aa,
       _a8,_a8,_e hsc_x_z1,hxyu₀,_e hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _n x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_W (_d x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_V]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _A {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_g d₂ (w_t::ₘB_t) C_t) :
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
   rw [_k hxyz₁'];rw [_k hxyz₁] at htr₁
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
   intro a b;rw [_q,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_a8,hz1_eq w]
   exact (_e (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _Q x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_p,hfx₁]) (by rw [_p,hfz₁])
   (by rw [_p,hfy₁]) (by rw [_a8,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_D ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_k hxyz];rw [_k hXYZ] at htrX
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
   rw [_a8];exact (_e (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_q]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_p,hfx,hcard_comm]
 · rw [_p,hfz]
 · rw [_p,hfy]
 · intro a b hab;rw [_q];exact hzsc a b ((_q _ _ _).mpr hab)
 · intro a b h1 h3;rw [_q];exact hzdisj a b (mt (_q _ _ _).mp h1) (mt (_q _ _ _).mp h3)
 · intro w hw;rw [_a8,hzo_out w (mt (_q _ _ _).mp hw),_a8]
 · intro w hw;rw [_a8,hzo_in w ((_q _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_a8,hyo w,_a8]
 · intro a b;rw [_q,hysc a b,_q]

private lemma _bs {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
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
 rcases _br hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t;have hxpres:=_bI (x:=x) (y:=y) u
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
           have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_t,swap_apply_of_ne_of_ne hne1 hne2]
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
         have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_t,swap_apply_of_ne_of_ne hne1 hne2]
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
           have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_t]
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
         have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_t]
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

private lemma _aT (t : ℕ) :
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
   rcases _bs x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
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

private lemma _bx (k : ℕ) (hk:2≤ k) :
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_E,hgeb]⟩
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
   · intro w hw;rw [_l] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_l];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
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
     rcases _f hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a3 y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _f hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a3 z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _f hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a3 x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _an (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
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
     dsimp only;rw [hD0,hY0,hZ0,Nat.sub_self];rcases _bx k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,hyd,hzd,hxsc⟩;refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,?_,hz1,hx1,hyd,hzd,hxsc⟩;intro i;have h1:=hy1 (predK i)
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
     rcases _aT tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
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
     rcases _aT tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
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
       exact ⟨hoL_E,by rw [← _e hsc12,hoL_E],hsc12⟩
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
       exact ⟨hoL_E,by rw [← _e hsc12,hoL_E],hsc12⟩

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

private lemma _as {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _g L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
 apply _R (L.card+1)
 · simp
 · exact hL_ne
 · exact Multiset.singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [Multiset.mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _bT (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_a (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _bL (L:List ℕ) (hk:2≤ L.length) (hL : ∀ x ∈ L,2≤ x) :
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
   conv_rhs => rw [h2,sum_ofFn]
 have hY:ofList (ofFn fun i:Fin L.length => eE i+eO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩) =
     (L:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp;intro i hi _
   have:=hL L[i] (getElem_mem (by simp at hi;exact hi));simp only [getElem_ofFn,eE,eO];omega
 have hval : ∀ i:Fin L.length,eE i+eO i=L[i.val]:=fun i => by
   have:=hL L[i.val] (getElem_mem i.isLt);dsimp [eE,eO];omega
 have hres:=_an L.length hk eE eO heE (fun _ => le_rfl);dsimp only at hres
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

private lemma _aV (Y Z:List ℕ) (hk:2≤ Y.length) (hlen:Z.length=Y.length)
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
 have hres:=_an k hk eE eO heE heO;dsimp only at hres;rw [hY_ms,hZ_ms] at hres;have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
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

private lemma _bc {d f1 f2 s dz : ℕ} {B_all Z_rem L1 L2:Multiset ℕ}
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
       fun w hw => (_e hw).symm.trans hz1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_e hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_g L1.sum L1 (L1.sum::ₘ0):=by simpa using _as hL10 hL1
     rcases _Q x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hz1 hx1 hst with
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
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_e hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_g L2.sum L2 (L2.sum::ₘ0):=by simpa using _as hL20 hL2
   have hz1_u2:oL z1 (emb1 u2)=dz+L1.sum:=hzo_in1 u2 hzsc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _Q x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hz1_u2 hx1_u2 hst2 with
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

private lemma _bb {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2:Multiset ℕ}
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
       fun w hw => (_e hw).symm.trans hy1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_e hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_g L1.sum (L1.sum::ₘ0) L1:=by simpa using _D (_as hL10 hL1)
     rcases _A x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hy1 hx1 hst with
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
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_e hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_g L2.sum (L2.sum::ₘ0) L2:=by simpa using _D (_as hL20 hL2)
   have hy1_u2:oL y1 (emb1 u2)=dy+L1.sum:=hyo_in1 u2 hysc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _A x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hy1_u2 hx1_u2 hst2 with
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

private lemma _bp {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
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
         exact Multiset.map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hz_erase with ⟨Rz,hRz0,hRz1⟩
     have hfz0':fullCycleType z0=Z_deg i0::ₘ(Rz+C_extra):=by rw [hfz0,hRz0,cons_add]
     rcases _bc (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _e hsc,hoE],hsc⟩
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

private lemma _aK {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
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
         exact Multiset.map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hy_erase with ⟨Ry,hRy0,hRy1⟩
     have hfy0':fullCycleType y0=Y_deg i0::ₘ(Ry+B_extra):=by rw [hfy0,hRy0,cons_add]
     have hx_not0 : ¬ x0.SameCycle (y0 (uO0 (predK i0))) (y0 (uE0 i0)):=fun h =>
       (hx0 i0).2.2 ((hxsc0 i0 (predK i0)).1.trans h)
     rcases _bb (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _e hsc,hoE],hsc⟩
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

private def _bX (d : ℕ) (a b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _bd {d : ℕ} {a b c:Multiset ℕ} {w v : ℕ}
   (ht:_bX d a b c w v) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩;exact ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩

private lemma _aD (Y Z:List ℕ) (hk:2≤ Y.length)
   (hlen:Z.length=Y.length) (hY2 : ∀ x ∈ Y,2≤ x) (hZ2 : ∀ y ∈ Z,2≤ y)
   (hsum:Y.sum=Z.sum) (r0 : ℤ) (hr0:0≤ r0)
   (hpref : ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,if j.val < i.val then (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ r0+Qcur∧r0+Qprev≤ (Y[i.val] : ℤ) - 2)
   {mb mc : ℕ} (hmb:2≤ mb) (hmc:2≤ mc)
   (rz1 rz2 ry1 ry2:Fin Y.length→ ℕ) (i₀ : Fin Y.length) :
   let k:=Y.length;let Tz1 := ∑ i:Fin k,rz1 i;let Tz2 := ∑ i:Fin k,rz2 i;let Ty1 := ∑ i:Fin k,ry1 i;let Ty2 := ∑ i:Fin k,ry2 i;let Y_new:Fin k→ ℕ := fun i => Y[i.val]+(ry1 i+ry2 i) * mc
   let Z_new:Fin k→ ℕ := fun i => Z[i.val]'(by omega)+(rz1 i+rz2 i) * mb
   _bX (Y.sum+(Tz1+Tz2) * mb+(Ty1+Ty2) * mc)
     ((k+Tz1+Ty1)::ₘ(k+Tz2+Ty2) ::ₘ
       Multiset.replicate (Y.sum - 2 * k+(Tz1+Tz2) * (mb - 1)+(Ty1+Ty2) * (mc - 1)) 1)
     (ofList (ofFn Y_new)+Multiset.replicate (Tz1+Tz2) mb)
     (ofList (ofFn Z_new)+Multiset.replicate (Ty1+Ty2) mc)
     (Y_new i₀) (Z_new i₀):=by
 intro k Tz1 Tz2 Ty1 Ty2 Y_new Z_new
 rcases _aV Y Z hk hlen hY2 hZ2 hsum r0 hr0 hpref with
   ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 have hofY:ofFn (fun i:Fin k => Y[i.val])=Y:=List.ofFn_getElem
 have hofZ:ofFn (fun i:Fin k => Z[i.val]'(by omega))=Z:=by
   apply ext_getElem (by rw [List.length_ofFn,hlen])
   intro n h1 h2;simp
 have hfy0':fullCycleType y0=ofList (ofFn (fun i:Fin k => Y[i.val]))+0:=by
   rw [hfy0,hofY,add_zero]
 have hfz0':fullCycleType z0=ofList (ofFn (fun i:Fin k => Z[i.val]'(by omega)))+0:=by
   rw [hfz0,hofZ,add_zero]
 rcases _bp hk (by omega:1≤ mb) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
   hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 rz1 rz2 with
   ⟨x1,y1,z1,uE1,uO1,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hz1,hx1,hyd1,hzd1,hxsc1⟩
 have hfy1':fullCycleType y1 =
     ofList (ofFn (fun i:Fin k => Y[i.val]))+Multiset.replicate (Tz1+Tz2) mb:=by
   rw [hfy1,add_zero]
 rcases _aK hk (by omega:1≤ mc) x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1
   hfy1' hfz1 hy1 hz1 hx1 hyd1 hzd1 hxsc1 ry1 ry2 with
   ⟨x2,y2,z2,uE2,uO2,hxyz2,htr2,hfx2,hfy2,hfz2,hy2,hz2,_,_,_,_⟩
 rw [add_zero] at hfz2;exact ⟨x2,y2,z2,uE2 i₀,hxyz2,htr2,hfx2,hfy2,hfz2,(hy2 i₀).1,(hz2 i₀).1⟩

private lemma _U {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (_hcr_ne:cr≠ 0) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hsum:v1+cr.sum=d) :
   _b d {d} (v1::ₘcr) d v1:=by
 have hne:(v1::ₘcr)≠ 0:=cons_ne_zero
 have hpos : ∀ y ∈ v1::ₘcr,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · omega
   · exact hcr_pos y hy'
 have hst:=_D (_as hne hpos)
 have hsum':(v1::ₘcr).sum=d:=by rw [sum_cons];exact hsum
 have hmt:_g d {d} (v1::ₘcr):=by
   rw [← hsum'];exact hst
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩
 have hv_mem:v1 ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _f hv_mem with ⟨u,hzu⟩;have hyu:oL y u=d:=_ad hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _aC {d w1 v1 : ℕ} {br cr:Multiset ℕ}
   (hbr2 : ∀ x ∈ br,2≤ x) (hcr2 : ∀ y ∈ cr,2≤ y)
   (hbsum:w1+br.sum=d) (hcsum:v1+cr.sum=d) :
   br.card+cr.card≤ d - min w1 v1:=by
 have h1:br.card * 2≤ br.sum:=_a hbr2;have h2:cr.card * 2≤ cr.sum:=_a hcr2;clear * - h1 h2 hbsum hcsum;omega

private lemma _aG {d w1 v1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hdiff:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=1)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr2 : ∀ x ∈ br,2≤ x) (hcr2 : ∀ y ∈ cr,2≤ y)
   (hbsum:w1+br.sum=d) (hcsum:v1+cr.sum=d) :
   _b d (w1::ₘbr) (v1::ₘcr) w1 v1:=by
 have hne:w1≠ v1:=by clear * - hdiff;omega
 have hg1:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd=1:=by
   rw [hdiff];exact _P (mem_cons_self _ _)
 have hcard:=_aC hbr2 hcr2 hbsum hcsum
 refine _aw hw1 hv1 hne hbr_ne hcr_ne
   (fun x hx => by have:=hbr2 x hx;omega) (fun y hy => by have:=hcr2 y hy;omega)
   hbsum hcsum ?_
 rw [hg1,one_mul];exact hcard

private lemma _aL {d w1 v1 a b : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hne:w1≠ v1)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr2 : ∀ x ∈ br,2≤ x) (hcr2 : ∀ y ∈ cr,2≤ y)
   (hbsum:w1+br.sum=d) (hcsum:v1+cr.sum=d)
   (ha:a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr))
   (hb:b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr))
   (hcop:Nat.Coprime a b) :
   _b d (w1::ₘbr) (v1::ₘcr) w1 v1:=by
 have hda:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd ∣ a:=gcd_dvd ha;have hdb:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd ∣ b:=gcd_dvd hb
 have hg1:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd=1 :=
   Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hda hdb)
 refine _aw hw1 hv1 hne hbr_ne hcr_ne
   (fun x hx => by have:=hbr2 x hx;omega) (fun y hy => by have:=hcr2 y hy;omega)
   hbsum hcsum ?_
 rw [hg1,one_mul];exact _aC hbr2 hcr2 hbsum hcsum

private lemma _a4 {d p q s wg vg w1 w2 v1 v2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hd_eq:p+q+s=d)
   (hB_eq:B=wg::ₘ(B1+B2)) (hC_eq:C=vg::ₘ(C1+C2))
   (hw_eq:w1+w2=wg) (hv_eq:v1+v2=vg)
   (hcard1:B1.card+C1.card+1=p) (hcard2:B2.card+C2.card+1=q)
   (hB_sum:B.sum=d)
   (hbal1:w1+B1.sum=v1+C1.sum)
   (hB1_ge2 : ∀ x ∈ B1,2≤ x) (hC1_ge2 : ∀ y ∈ C1,2≤ y)
   (hB2_ge2 : ∀ x ∈ B2,2≤ x) (hC2_ge2 : ∀ y ∈ C2,2≤ y)
   (hw1:1≤ w1) (hv1:1≤ v1) (hw2:1≤ w2) (hv2:1≤ v2)
   (ht1:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1)
   (ht2:_b (w2+B2.sum) (w2::ₘB2) (v2::ₘC2) w2 v2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hd12:(w1+B1.sum)+(w2+B2.sum)=d:=by
   have hBs:wg+(B1.sum+B2.sum)=d:=by
     simpa [hB_eq,sum_cons,sum_add] using hB_sum
   clear * - hBs hw_eq;omega
 have hp_le:p≤ w1+B1.sum:=by
   have h1:=_a hB1_ge2;have h2:=_a hC1_ge2;clear * - h1 h2 hcard1 hbal1 hw1 hv1;omega
 have hq_le:q≤ w2+B2.sum:=by
   have h1:=_a hB2_ge2;have h2:=_a hC2_ge2
   have hbal2:w2+B2.sum=v2+C2.sum:=by

     rcases ht2 with ⟨_,y2,z2,_,_,_,_,hy2,hz2,_,_⟩;have hsy:=_a3 y2;have hsz:=_a3 z2;rw [hy2,sum_cons] at hsy;rw [hz2,sum_cons] at hsz;clear * - hsy hsz;omega
   clear * - h1 h2 hcard2 hbal2 hw2 hv2;omega
 rcases _bq ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine _a1 hd12 ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,hcard1,hcard2]
   have hs_eq:(w1+B1.sum - p)+(w2+B2.sum - q)=s:=by
     clear * - hd12 hd_eq hp_le hq_le;omega
   rw [cons_add,add_cons,← replicate_add,hs_eq]
 · rw [hfy,hw_eq,← hB_eq]
 · rw [hfz,hv_eq,← hC_eq]

private lemma _bY {y0 y1 z0 z1 : ℕ}
   (hy0:2≤ y0) (hy1:2≤ y1) (hz0:2≤ z0) (hz1:2≤ z1)
   (hsum:y0+y1=z0+z1) :
   ∃ (x y z:Perm (Fin (y0+y1))) (uE uO:Fin 2→ Fin (y0+y1)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=2::ₘ2::ₘMultiset.replicate (y0+y1 - 4) 1 ∧
     fullCycleType y=y0::ₘ{y1} ∧
     fullCycleType z=z0::ₘ{z1} ∧
     oL y (uE 0)=y0∧oL y (uO 1)=y0∧y.SameCycle (uE 0) (uO 1) ∧
     oL y (uE 1)=y1∧oL y (uO 0)=y1∧y.SameCycle (uE 1) (uO 0) ∧
     ¬ y.SameCycle (uE 0) (uE 1) ∧
     oL z (uE 0)=z0∧oL z (uO 0)=z0∧z.SameCycle (uE 0) (uO 0) ∧
     oL z (uE 1)=z1∧oL z (uO 1)=z1∧z.SameCycle (uE 1) (uO 1) ∧
     ¬ z.SameCycle (uE 0) (uE 1) ∧
     (∀ i:Fin 2,oL x (y (uO i))=2∧oL x (y (uE i))=2 ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     x.SameCycle (y (uO 0)) (y (uO 1))∧x.SameCycle (y (uE 0)) (y (uE 1)):=by
 by_cases hle:y0≤ z0
 · let eE:Fin 2→ ℕ := ![y0 - 1,z1 - 1];let eO:Fin 2→ ℕ := ![z0 - y0+1,1]
   have heE : ∀ i:Fin 2,1≤ eE i:=by intro i;fin_cases i <;> dsimp [eE] <;> omega
   have heO : ∀ i:Fin 2,1≤ eO i:=by intro i;fin_cases i <;> dsimp [eO] <;> omega
   rcases _an 2 le_rfl eE eO heE heO with
     ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
   have hD:(∑ i:Fin 2,(eE i+eO i))=y0+y1:=by
     simp [Fin.sum_univ_two,eE,eO];clear * - hy0 hy1 hz0 hz1 hsum hle;omega
   have hfy':fullCycleType y=y0::ₘ{y1}:=by
     rw [hfy];simp [List.ofFn_succ,eE,eO]
     have h1:y0 - 1+1=y0:=by clear * - hy0;omega
     have h2:z1 - 1+(z0 - y0+1)=y1:=by clear * - hy0 hy1 hz0 hz1 hsum hle;omega
     rw [h1,h2];rfl
   have hfz':fullCycleType z=z0::ₘ{z1}:=by
     rw [hfz];simp [List.ofFn_succ,eE,eO]
     have h1:y0 - 1+(z0 - y0+1)=z0:=by clear * - hy0 hz0 hle;omega
     have h2:z1 - 1+1=z1:=by clear * - hz1;omega
     rw [h1,h2];rfl
   have hyE0:oL y (uE 0)=y0:=by have:=(hy 0).1;dsimp [eE,eO] at this;clear * - this hy0;omega
   have hyO1:oL y (uO 1)=y0:=by have:=(hy 0).2.1;dsimp [eE,eO] at this;clear * - this hy0;omega
   have hysc0:y.SameCycle (uE 0) (uO 1):=(hy 0).2.2
   have hyE1:oL y (uE 1)=y1:=by have:=(hy 1).1;dsimp [eE,eO] at this;clear * - this hy0 hy1 hz0 hz1 hsum hle;omega
   have hyO0:oL y (uO 0)=y1:=by have:=(hy 1).2.1;dsimp [eE,eO] at this;clear * - this hy0 hy1 hz0 hz1 hsum hle;omega
   have hysc1:y.SameCycle (uE 1) (uO 0):=(hy 1).2.2
   have hzE0:oL z (uE 0)=z0:=by have:=(hz 0).1;dsimp [eE,eO] at this;clear * - this hy0 hz0 hle;omega
   have hzO0:oL z (uO 0)=z0:=by have:=(hz 0).2.1;dsimp [eE,eO] at this;clear * - this hy0 hz0 hle;omega
   have hzsc0:z.SameCycle (uE 0) (uO 0):=(hz 0).2.2
   have hzE1:oL z (uE 1)=z1:=by have:=(hz 1).1;dsimp [eE,eO] at this;clear * - this hz1;omega
   have hzO1:oL z (uO 1)=z1:=by have:=(hz 1).2.1;dsimp [eE,eO] at this;clear * - this hz1;omega
   have hzsc1:z.SameCycle (uE 1) (uO 1):=(hz 1).2.2
   have hfx':fullCycleType x=2::ₘ2::ₘMultiset.replicate ((∑ i:Fin 2,(eE i+eO i)) - 4) 1:=by
     simpa using hfx
   have hyd01 : ¬ y.SameCycle (uE 0) (uE 1):=hyd 0 1 (by decide)
   have hzd01 : ¬ z.SameCycle (uE 0) (uE 1):=hzd 0 1 (by decide)
   have hxO01:x.SameCycle (y (uO 0)) (y (uO 1)):=(hxsc 0 1).1;have hxE01:x.SameCycle (y (uE 0)) (y (uE 1)):=(hxsc 0 1).2
   have hpack :
       ∃ (x y z:Perm (Fin (∑ i:Fin 2,(eE i+eO i)))) (uE uO:Fin 2→ Fin (∑ i:Fin 2,(eE i+eO i))),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=2::ₘ2::ₘMultiset.replicate ((∑ i:Fin 2,(eE i+eO i)) - 4) 1 ∧
         fullCycleType y=y0::ₘ{y1}∧fullCycleType z=z0::ₘ{z1} ∧
         oL y (uE 0)=y0∧oL y (uO 1)=y0∧y.SameCycle (uE 0) (uO 1) ∧
         oL y (uE 1)=y1∧oL y (uO 0)=y1∧y.SameCycle (uE 1) (uO 0) ∧
         ¬ y.SameCycle (uE 0) (uE 1) ∧
         oL z (uE 0)=z0∧oL z (uO 0)=z0∧z.SameCycle (uE 0) (uO 0) ∧
         oL z (uE 1)=z1∧oL z (uO 1)=z1∧z.SameCycle (uE 1) (uO 1) ∧
         ¬ z.SameCycle (uE 0) (uE 1) ∧
         (∀ i:Fin 2,oL x (y (uO i))=2∧oL x (y (uE i))=2 ∧
           ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
         x.SameCycle (y (uO 0)) (y (uO 1))∧x.SameCycle (y (uE 0)) (y (uE 1)) :=
     ⟨x,y,z,uE,uO,hxyz,htr,hfx',hfy',hfz',
       hyE0,hyO1,hysc0,hyE1,hyO0,hysc1,hyd01,
       hzE0,hzO0,hzsc0,hzE1,hzO1,hzsc1,hzd01,hx,hxO01,hxE01⟩
   rwa [hD] at hpack
 · let eE:Fin 2→ ℕ := ![z0 - 1,y1 - 1];let eO:Fin 2→ ℕ := ![1,y0 - z0+1]
   have heE : ∀ i:Fin 2,1≤ eE i:=by intro i;fin_cases i <;> dsimp [eE] <;> omega
   have heO : ∀ i:Fin 2,1≤ eO i:=by intro i;fin_cases i <;> dsimp [eO] <;> omega
   rcases _an 2 le_rfl eE eO heE heO with
     ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
   have hD:(∑ i:Fin 2,(eE i+eO i))=y0+y1:=by
     simp [Fin.sum_univ_two,eE,eO];clear * - hy0 hy1 hz0 hz1 hsum hle;omega
   have hfy':fullCycleType y=y0::ₘ{y1}:=by
     rw [hfy];simp [List.ofFn_succ,eE,eO]
     have h1:z0 - 1+(y0 - z0+1)=y0:=by clear * - hy0 hz0 hle;omega
     have h2:y1 - 1+1=y1:=by clear * - hy1;omega
     rw [h1,h2];rfl
   have hfz':fullCycleType z=z0::ₘ{z1}:=by
     rw [hfz];simp [List.ofFn_succ,eE,eO]
     have h1:z0 - 1+1=z0:=by clear * - hz0;omega
     have h2:y1 - 1+(y0 - z0+1)=z1:=by clear * - hy0 hy1 hz0 hz1 hsum hle;omega
     rw [h1,h2];rfl
   have hyE0:oL y (uE 0)=y0:=by have:=(hy 0).1;dsimp [eE,eO] at this;clear * - this hy0 hz0 hle;omega
   have hyO1:oL y (uO 1)=y0:=by have:=(hy 0).2.1;dsimp [eE,eO] at this;clear * - this hy0 hz0 hle;omega
   have hysc0:y.SameCycle (uE 0) (uO 1):=(hy 0).2.2
   have hyE1:oL y (uE 1)=y1:=by have:=(hy 1).1;dsimp [eE,eO] at this;clear * - this hy1;omega
   have hyO0:oL y (uO 0)=y1:=by have:=(hy 1).2.1;dsimp [eE,eO] at this;clear * - this hy1;omega
   have hysc1:y.SameCycle (uE 1) (uO 0):=(hy 1).2.2
   have hzE0:oL z (uE 0)=z0:=by have:=(hz 0).1;dsimp [eE,eO] at this;clear * - this hz0;omega
   have hzO0:oL z (uO 0)=z0:=by have:=(hz 0).2.1;dsimp [eE,eO] at this;clear * - this hz0;omega
   have hzsc0:z.SameCycle (uE 0) (uO 0):=(hz 0).2.2
   have hzE1:oL z (uE 1)=z1:=by have:=(hz 1).1;dsimp [eE,eO] at this;clear * - this hy0 hy1 hz0 hz1 hsum hle;omega
   have hzO1:oL z (uO 1)=z1:=by have:=(hz 1).2.1;dsimp [eE,eO] at this;clear * - this hy0 hy1 hz0 hz1 hsum hle;omega
   have hzsc1:z.SameCycle (uE 1) (uO 1):=(hz 1).2.2
   have hfx':fullCycleType x=2::ₘ2::ₘMultiset.replicate ((∑ i:Fin 2,(eE i+eO i)) - 4) 1:=by
     simpa using hfx
   have hyd01 : ¬ y.SameCycle (uE 0) (uE 1):=hyd 0 1 (by decide)
   have hzd01 : ¬ z.SameCycle (uE 0) (uE 1):=hzd 0 1 (by decide)
   have hxO01:x.SameCycle (y (uO 0)) (y (uO 1)):=(hxsc 0 1).1;have hxE01:x.SameCycle (y (uE 0)) (y (uE 1)):=(hxsc 0 1).2
   have hpack :
       ∃ (x y z:Perm (Fin (∑ i:Fin 2,(eE i+eO i)))) (uE uO:Fin 2→ Fin (∑ i:Fin 2,(eE i+eO i))),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=2::ₘ2::ₘMultiset.replicate ((∑ i:Fin 2,(eE i+eO i)) - 4) 1 ∧
         fullCycleType y=y0::ₘ{y1}∧fullCycleType z=z0::ₘ{z1} ∧
         oL y (uE 0)=y0∧oL y (uO 1)=y0∧y.SameCycle (uE 0) (uO 1) ∧
         oL y (uE 1)=y1∧oL y (uO 0)=y1∧y.SameCycle (uE 1) (uO 0) ∧
         ¬ y.SameCycle (uE 0) (uE 1) ∧
         oL z (uE 0)=z0∧oL z (uO 0)=z0∧z.SameCycle (uE 0) (uO 0) ∧
         oL z (uE 1)=z1∧oL z (uO 1)=z1∧z.SameCycle (uE 1) (uO 1) ∧
         ¬ z.SameCycle (uE 0) (uE 1) ∧
         (∀ i:Fin 2,oL x (y (uO i))=2∧oL x (y (uE i))=2 ∧
           ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
         x.SameCycle (y (uO 0)) (y (uO 1))∧x.SameCycle (y (uE 0)) (y (uE 1)) :=
     ⟨x,y,z,uE,uO,hxyz,htr,hfx',hfy',hfz',
       hyE0,hyO1,hysc0,hyE1,hyO0,hysc1,hyd01,
       hzE0,hzO0,hzsc0,hzE1,hzO1,hzsc1,hzd01,hx,hxO01,hxE01⟩
   rwa [hD] at hpack

private lemma _bO {d p q s y0 y1 z0 z1 w1 w2 d1 d2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy0:2≤ y0) (hy1:2≤ y1) (hz0:2≤ z0) (hz1:2≤ z1)
   (hsum0:y0+y1=z0+z1)
   (hd_eq:p+q+s=d) (hd12:y0+y1+d1+d2=d)
   (hB_eq:B=(y0+w1+w2)::ₘy1::ₘ(B1+B2))
   (hC_eq:C=z0::ₘz1::ₘ(C1+C2))
   (hcard1:2+(B1.card+C1.card)=p) (hcard2:2+(B2.card+C2.card)=q)
   (h1_le:B1.card+C1.card≤ d1) (h2_le:B2.card+C2.card≤ d2)
   (ht1:_g d1 (w1::ₘB1) C1)
   (ht2:_g d2 (w2::ₘB2) C2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _bY hy0 hy1 hz0 hz1 hsum0 with
   ⟨x0,y0p,z0p,uE,uO,hxyz0,htr0,hfx0,hfy0,hfz0,
    _,hyO1,hysc0,_,_,_,_,_,_,_,_,_,_,_,hx0,_,hxEsc⟩
 rcases _A x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
   hyO1 (hx0 1).1 ht1 with
   ⟨x1,y1p,z1p,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,_,hy_same,hx_other,_,_,_,_⟩
 have hE0_y:oL y1p (finSumFinEquiv (Sum.inl (uE 0)))=y0+w1 :=
   hy_same (uE 0) hysc0.symm
 have hE0_x:oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 0))))=2:=by
   have hnot : ¬ x0.SameCycle (y0p (uO 1)) (y0p (uE 0)):=fun hsc =>
     (hx0 1).2.2 (hsc.trans hxEsc)
   exact (hx_other (uE 0) hnot).1.trans (hx0 0).2.1
 have hfx1':fullCycleType x1=p::ₘ2::ₘMultiset.replicate ((y0+y1 - 4)+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,hcard1,cons_swap]
 rcases _A x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 0)))
   hxyz1 htr1 hfx1' hfy1 hfz1 hE0_y hE0_x ht2 with
   ⟨x2,y2p,z2p,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 refine _a1 hd12 ⟨x2,y2p,z2p,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard2]
   have hs_eq:(y0+y1 - 4)+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le;omega
   rw [hs_eq]
 · rw [hfy2,hB_eq];simp only [singleton_add,cons_add,add_assoc]
 · rw [hfz2,hC_eq];simp only [cons_add,singleton_add]

private lemma _aX {d1 w1 v1 a b : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hne:w1≠ v1)
   (hB1_ge2 : ∀ x ∈ B1,2≤ x) (hC1_ge2 : ∀ y ∈ C1,2≤ y)
   (hcard:1≤ B1.card+C1.card)
   (hBsum:w1+B1.sum=d1) (hCsum:v1+C1.sum=d1)
   (ha:a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(B1+C1))
   (hb:b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(B1+C1))
   (hcop:Nat.Coprime a b) :
   _b d1 (w1::ₘB1) (v1::ₘC1) w1 v1:=by
 by_cases hB0:B1=0
 · subst hB0
   have hC_ne:C1≠ 0:=by intro hC0;subst hC0;simp at hcard
   have hw_eq:w1=d1:=by simpa using hBsum
   subst hw_eq
   exact _U hv1 hC_ne (fun y hy => by have:=hC1_ge2 y hy;omega) hCsum
 · by_cases hC0:C1=0
   · subst hC0
     have hv_eq:v1=d1:=by simpa using hCsum
     subst hv_eq
     exact _ac (_U hw1 hB0
       (fun x hx => by have:=hB1_ge2 x hx;omega) hBsum)
   · exact _aL hw1 hv1 hne hB0 hC0 hB1_ge2 hC1_ge2
       hBsum hCsum ha hb hcop

private lemma _a6 {d1 w1 v1 : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hdiff:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=1)
   (hB1_ge2 : ∀ x ∈ B1,2≤ x) (hC1_ge2 : ∀ y ∈ C1,2≤ y)
   (hcard:1≤ B1.card+C1.card)
   (hBsum:w1+B1.sum=d1) (hCsum:v1+C1.sum=d1) :
   _b d1 (w1::ₘB1) (v1::ₘC1) w1 v1:=by
 by_cases hB0:B1=0
 · subst hB0
   have hC_ne:C1≠ 0:=by intro hC0;subst hC0;simp at hcard
   have hw_eq:w1=d1:=by simpa using hBsum
   subst hw_eq
   exact _U hv1 hC_ne (fun y hy => by have:=hC1_ge2 y hy;omega) hCsum
 · by_cases hC0:C1=0
   · subst hC0
     have hv_eq:v1=d1:=by simpa using hCsum
     subst hv_eq
     exact _ac (_U hw1 hB0
       (fun x hx => by have:=hB1_ge2 x hx;omega) hBsum)
   · exact _aG hw1 hv1 hdiff hB0 hC0 hB1_ge2 hC1_ge2 hBsum hCsum

private lemma _aW {B1 C1:Multiset ℕ}
   (hB1_ge2 : ∀ x ∈ B1,2≤ x) (hC1_ge2 : ∀ y ∈ C1,2≤ y)
   (hsum:B1.sum=C1.sum)
   (hcross:(2 ∈ B1∧3 ∈ C1)∨(3 ∈ B1∧2 ∈ C1)) :
   _b (2+B1.sum) (2::ₘB1) (2::ₘC1) 2 2:=by
 have h1:B1.card * 2≤ B1.sum:=_a hB1_ge2;have h2:C1.card * 2≤ C1.sum:=_a hC1_ge2;rcases hcross with ⟨h2b,h3c⟩ | ⟨h3b,h2c⟩
 · set br:=B1.erase 2;set cr:=C1.erase 3;have hBeq:2::ₘbr=B1:=cons_erase h2b;have hCeq:3::ₘcr=C1:=cons_erase h3c
   have hBsum:2+br.sum=B1.sum:=by
     simpa [sum_cons] using congrArg Multiset.sum hBeq
   have hCsum:3+cr.sum=C1.sum:=by
     simpa [sum_cons] using congrArg Multiset.sum hCeq
   have hbr_ne:br≠ 0:=by
     intro h0;rw [h0,sum_zero,add_zero] at hBsum;omega
   have hBcard:br.card+1=B1.card:=by
     have:=congrArg Multiset.card hBeq;simpa [card_cons] using this
   have hCcard:cr.card+1=C1.card:=by
     have:=congrArg Multiset.card hCeq;simpa [card_cons] using this
   have hmt:=_aM (d:=2+B1.sum) (m:=1) (b_rem:=br) (c_rem:=cr)
     hbr_ne
     (fun x hx => by have:=hB1_ge2 x (mem_of_mem_erase hx);omega)
     (fun y hy => by have:=hC1_ge2 y (mem_of_mem_erase hy);omega)
     (by clear * - hBsum;omega)
     (by clear * - hCsum hsum;omega)
     (by clear * - h1 h2 hsum hBcard hCcard;omega)
   simpa [replicate_one,singleton_add,hBeq,hCeq] using hmt
 · set br:=B1.erase 3;set cr:=C1.erase 2;have hBeq:3::ₘbr=B1:=cons_erase h3b;have hCeq:2::ₘcr=C1:=cons_erase h2c
   have hBsum:3+br.sum=B1.sum:=by
     simpa [sum_cons] using congrArg Multiset.sum hBeq
   have hCsum:2+cr.sum=C1.sum:=by
     simpa [sum_cons] using congrArg Multiset.sum hCeq
   have hcr_ne:cr≠ 0:=by
     intro h0;rw [h0,sum_zero,add_zero] at hCsum;omega
   have hBcard:br.card+1=B1.card:=by
     have:=congrArg Multiset.card hBeq;simpa [card_cons] using this
   have hCcard:cr.card+1=C1.card:=by
     have:=congrArg Multiset.card hCeq;simpa [card_cons] using this
   have hmt:=_ak (d:=2+B1.sum) (m:=1) (b_rem:=br) (c_rem:=cr)
     hcr_ne
     (fun x hx => by have:=hB1_ge2 x (mem_of_mem_erase hx);omega)
     (fun y hy => by have:=hC1_ge2 y (mem_of_mem_erase hy);omega)
     (by clear * - hBsum;omega)
     (by clear * - hCsum hsum;omega)
     (by clear * - h1 h2 hsum hBcard hCcard;omega)
   simpa [replicate_one,singleton_add,hBeq,hCeq] using hmt

private lemma _be {d a b : ℕ} {B1 C1:Multiset ℕ}
   (hB_ne:B1≠ 0) (hC_ne:C1≠ 0)
   (hB_pos : ∀ x ∈ B1,0 < x) (hC_pos : ∀ y ∈ C1,0 < y)
   (hB_sum:B1.sum=d) (hC_sum:C1.sum=d)
   (hcard_le:B1.card+C1.card - 1≤ d)
   (ha:a ∈ B1+C1) (hb:b ∈ B1+C1) (hcop:Nat.Coprime a b) :
   _g d B1 C1:=by
 have hg1:(B1+C1).gcd=1 :=
   Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (gcd_dvd ha) (gcd_dvd hb))
 refine _R (B1.card+C1.card) rfl hB_ne hC_ne hB_pos hC_pos hB_sum hC_sum ?_;rw [hg1,one_mul];exact hcard_le

private lemma _B {B1 C1:Multiset ℕ}
   (hC_ne:C1≠ 0) (hB_ge2 : ∀ x ∈ B1,2≤ x) (hC_ge2 : ∀ y ∈ C1,2≤ y)
   (hsum:1+B1.sum=C1.sum) :
   _g C1.sum (1::ₘB1) C1:=by
 have h1:B1.card * 2≤ B1.sum:=_a hB_ge2;have h2:C1.card * 2≤ C1.sum:=_a hC_ge2
 refine _be (a:=1) (b:=1) cons_ne_zero hC_ne
   (fun x hx => by rcases mem_cons.mp hx with rfl | h;exact Nat.one_pos;have:=hB_ge2 x h;omega)
   (fun y hy => by have:=hC_ge2 y hy;omega)
   (by rw [sum_cons];exact hsum) rfl
   (by rw [card_cons];clear * - h1 h2 hsum;omega)
   (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by decide)

private lemma _aj {B1 C1:Multiset ℕ}
   (hB_ne:B1≠ 0) (hB_ge2 : ∀ x ∈ B1,2≤ x) (hC_ge2 : ∀ y ∈ C1,2≤ y)
   (hsum:B1.sum=1+C1.sum) :
   _g B1.sum B1 (1::ₘC1) :=
 _D (_B hB_ne hC_ge2 hB_ge2 hsum.symm)

private lemma _S {d1 w1 v1 : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hne:w1≠ v1)
   (hB1_ge2 : ∀ x ∈ B1,2≤ x) (hC1_ge2 : ∀ y ∈ C1,2≤ y)
   (hcard:1≤ B1.card+C1.card)
   (hBsum:w1+B1.sum=d1) (hCsum:v1+C1.sum=d1)
   (hcond:B1=0∨C1=0∨Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=1 ∨
     ∃ a b,a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(B1+C1) ∧
            b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(B1+C1)∧Nat.Coprime a b) :
   _b d1 (w1::ₘB1) (v1::ₘC1) w1 v1:=by
 rcases hcond with rfl | rfl | h1 | ⟨a,b,ha,hb,hcop⟩
 · have hC_ne:C1≠ 0:=by intro h0;subst h0;simp at hcard
   have hw_eq:w1=d1:=by simpa using hBsum
   subst hw_eq
   exact _U hv1 hC_ne (fun y hy => by have:=hC1_ge2 y hy;omega) hCsum
 · have hB_ne:B1≠ 0:=by intro h0;subst h0;simp at hcard
   have hv_eq:v1=d1:=by simpa using hCsum
   subst hv_eq
   exact _ac (_U hw1 hB_ne (fun x hx => by have:=hB1_ge2 x hx;omega) hBsum)
 · exact _a6 hw1 hv1 h1 hB1_ge2 hC1_ge2 hcard hBsum hCsum
 · exact _aX hw1 hv1 hne hB1_ge2 hC1_ge2 hcard hBsum hCsum ha hb hcop

private lemma _bQ {d p q s wg : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hd_eq:p+q+s=d) (hp4:4≤ p) (hpq:p≤ q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hwg:4≤ wg)
   (hB_eq:B=wg::ₘ(B1+B2)) (hC_eq:C=2::ₘ(C1+C2))
   (hcard1:B1.card+C1.card+1=p) (hcard2:B2.card+C2.card+1=q)
   (hlo:(1 : ℤ)≤ (C1.sum : ℤ) - (B1.sum : ℤ))
   (hhi:(C1.sum : ℤ) - (B1.sum : ℤ)≤ (wg : ℤ) - 3)
   (hc1:B1=0∨C1=0∨(C1.sum : ℤ) - (B1.sum : ℤ)=1 ∨
     ∃ a b,a ∈ ((C1.sum - B1.sum)::ₘ(B1+C1)) ∧
            b ∈ ((C1.sum - B1.sum)::ₘ(B1+C1))∧Nat.Coprime a b)
   (hc2:B2=0∨C2=0∨(C1.sum : ℤ) - (B1.sum : ℤ)=(wg : ℤ) - 3 ∨
     ∃ a b,a ∈ ((wg - 2 - (C1.sum - B1.sum))::ₘ(B2+C2)) ∧
            b ∈ ((wg - 2 - (C1.sum - B1.sum))::ₘ(B2+C2))∧Nat.Coprime a b) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hsum_rel:wg+(B1.sum+B2.sum)=2+(C1.sum+C2.sum):=by
   have h1:wg+(B1.sum+B2.sum)=d:=by
     simpa [hB_eq,sum_cons,sum_add] using hB_sum
   have h2:2+(C1.sum+C2.sum)=d:=by
     simpa [hC_eq,sum_cons,sum_add] using hC_sum
   clear * - h1 h2;omega
 set Δ : ℕ := C1.sum - B1.sum with hΔ_def;set w1 : ℕ := Δ + 1;set w2 : ℕ := wg - w1
 have hΔ_ge1:1≤ Δ := by clear * - hlo hΔ_def;omega
 have hΔ_le : Δ ≤ wg - 3:=by clear * - hhi hΔ_def;omega
 have hw_eq:w1+w2=wg:=by dsimp only [w1,w2];clear * - hΔ_le hwg;omega
 have hbal1:w1+B1.sum=1+C1.sum:=by dsimp only [w1];clear * - hlo hΔ_def;omega
 have hbal2:w2+B2.sum=1+C2.sum:=by clear * - hsum_rel hw_eq hbal1;omega
 have habs1:Int.natAbs ((w1 : ℤ) - ((1 : ℕ) : ℤ)) = Δ := by dsimp only [w1];omega
 have habs2:Int.natAbs ((w2 : ℤ) - ((1 : ℕ) : ℤ))=wg - 2 - Δ := by
   dsimp only [w1,w2];clear * - hΔ_ge1 hΔ_le hwg;omega
 have ht1:_b (w1+B1.sum) (w1::ₘB1) (1::ₘC1) w1 1:=by
   refine _S (by dsimp only [w1];omega) (by decide) (by dsimp only [w1];omega)
     hB1_ge2 hC1_ge2 (by clear * - hp4 hcard1;omega) rfl hbal1.symm ?_
   rw [habs1];rcases hc1 with h | h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ_def;omega)))
   · exact Or.inr (Or.inr (Or.inr h))
 have ht2:_b (w2+B2.sum) (w2::ₘB2) (1::ₘC2) w2 1:=by
   refine _S (by dsimp only [w1,w2];clear * - hΔ_le hwg;omega) (by decide)
     (by dsimp only [w1,w2];clear * - hΔ_le hwg;omega)
     hB2_ge2 hC2_ge2 (by clear * - hp4 hpq hcard2;omega) rfl hbal2.symm ?_
   rw [habs2];rcases hc2 with h | h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ_def hwg hlo;omega)))
   · exact Or.inr (Or.inr (Or.inr h))
 exact _a4 hd_eq hB_eq hC_eq hw_eq (by decide) hcard1 hcard2 hB_sum hbal1
   hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 (by dsimp only [w1];omega) (by decide)
   (by dsimp only [w1,w2];clear * - hΔ_le hwg;omega) (by decide) ht1 ht2

private lemma _bR {d p q s wg : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hd_eq:p+q+s=d) (hp4:4≤ p) (hpq:p≤ q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hwg:4≤ wg)
   (hB_eq:B=wg::ₘ(B1+B2)) (hC_eq:C=3::ₘ(C1+C2))
   (hcard1:B1.card+C1.card+1=p) (hcard2:B2.card+C2.card+1=q)
   (hlo:(-1 : ℤ)≤ (C1.sum : ℤ) - (B1.sum : ℤ))
   (hhi:(C1.sum : ℤ) - (B1.sum : ℤ)≤ (wg : ℤ) - 2)
   (htie1:(C1.sum : ℤ) - (B1.sum : ℤ)≠ 0∨(2 ∈ B1∧3 ∈ C1)∨(3 ∈ B1∧2 ∈ C1))
   (htie2:(C1.sum : ℤ) - (B1.sum : ℤ)≠ (wg : ℤ) - 3∨(2 ∈ B2∧3 ∈ C2)∨(3 ∈ B2∧2 ∈ C2))
   (hc1:B1=0∨C1=0∨(C1.sum : ℤ) - (B1.sum : ℤ)≤ 1 ∨
     ∃ a b,a ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)) ∧
            b ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1))∧Nat.Coprime a b)
   (hc2:B2=0∨C2=0∨(wg : ℤ) - 4≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∨
     ∃ a b,a ∈ ((Int.natAbs (((wg : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)) ∧
            b ∈ ((Int.natAbs (((wg : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)) ∧
            Nat.Coprime a b) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hsum_rel:wg+(B1.sum+B2.sum)=3+(C1.sum+C2.sum):=by
   have h1:wg+(B1.sum+B2.sum)=d:=by
     simpa [hB_eq,sum_cons,sum_add] using hB_sum
   have h2:3+(C1.sum+C2.sum)=d:=by
     simpa [hC_eq,sum_cons,sum_add] using hC_sum
   clear * - h1 h2;omega
 have hc1_pos:1≤ B1.card+C1.card:=by clear * - hp4 hcard1;omega
 have hc2_pos:1≤ B2.card+C2.card:=by clear * - hp4 hpq hcard2;omega
 set Δ : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ) with hΔ_def
 by_cases hm1 : Δ = -1
 · have hbal1:1+B1.sum=2+C1.sum:=by clear * - hm1 hΔ_def;omega
   have hbal2:(wg - 1)+B2.sum=1+C2.sum:=by clear * - hsum_rel hbal1 hwg;omega
   have ht1:_b (1+B1.sum) (1::ₘB1) (2::ₘC1) 1 2 :=
     _a6 (by decide) (by decide) (by decide) hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
   have ht2:_b ((wg - 1)+B2.sum) ((wg - 1)::ₘB2) (1::ₘC2) (wg - 1) 1:=by
     refine _S (by clear * - hwg;omega) (by decide) (by clear * - hwg;omega)
       hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
     have habs2:Int.natAbs (((wg - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =
         Int.natAbs (((wg : ℤ) - 3) - Δ):=by clear * - hm1 hwg;omega
     rw [habs2];rcases hc2 with h | h | h | h
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
     · exact absurd h (by clear * - hm1 hwg;omega)
     · exact Or.inr (Or.inr (Or.inr h))
   exact _a4 hd_eq hB_eq hC_eq (by clear * - hwg;omega) (by decide)
     hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
     (by decide) (by decide) (by clear * - hwg;omega) (by decide) ht1 ht2
 · by_cases h0 : Δ = 0
   · rcases htie1 with hne | hcr
     · exact absurd h0 hne
     · have hbal1:2+B1.sum=2+C1.sum:=by clear * - h0 hΔ_def;omega
       have hbal2:(wg - 2)+B2.sum=1+C2.sum:=by clear * - hsum_rel hbal1 hwg;omega
       have ht1:_b (2+B1.sum) (2::ₘB1) (2::ₘC1) 2 2 :=
         _aW hB1_ge2 hC1_ge2 (by clear * - h0 hΔ_def;omega) hcr
       have ht2:_b ((wg - 2)+B2.sum) ((wg - 2)::ₘB2) (1::ₘC2) (wg - 2) 1:=by
         refine _S (by clear * - hwg;omega) (by decide) (by clear * - hwg;omega)
           hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
         have habs2:Int.natAbs (((wg - 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =
             Int.natAbs (((wg : ℤ) - 3) - Δ):=by clear * - h0 hwg;omega
         rw [habs2];rcases hc2 with h | h | h | h
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · exact Or.inr (Or.inr (Or.inl (by clear * - h h0 hwg;omega)))
         · exact Or.inr (Or.inr (Or.inr h))
       exact _a4 hd_eq hB_eq hC_eq (by clear * - hwg;omega) (by decide)
         hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
         (by decide) (by decide) (by clear * - hwg;omega) (by decide) ht1 ht2
   · by_cases hwm2 : Δ = (wg : ℤ) - 2
     · have hbal1:(wg - 1)+B1.sum=1+C1.sum:=by clear * - hwm2 hΔ_def hwg;omega
       have hbal2:1+B2.sum=2+C2.sum:=by clear * - hsum_rel hbal1 hwg;omega
       have ht1:_b ((wg - 1)+B1.sum) ((wg - 1)::ₘB1) (1::ₘC1) (wg - 1) 1:=by
         refine _S (by clear * - hwg;omega) (by decide) (by clear * - hwg;omega)
           hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
         have habs1:Int.natAbs (((wg - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))=Int.natAbs Δ := by
           clear * - hwm2 hwg;omega
         rw [habs1];rcases hc1 with h | h | h | h
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · exact absurd h (by clear * - hwm2 hwg;omega)
         · exact Or.inr (Or.inr (Or.inr h))
       have ht2:_b (1+B2.sum) (1::ₘB2) (2::ₘC2) 1 2 :=
         _a6 (by decide) (by decide) (by decide) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
       exact _a4 hd_eq hB_eq hC_eq (by clear * - hwg;omega) (by decide)
         hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
         (by clear * - hwg;omega) (by decide) (by decide) (by decide) ht1 ht2
     · by_cases hwm3 : Δ = (wg : ℤ) - 3
       · rcases htie2 with hne | hcr
         · exact absurd hwm3 hne
         · have hbal1:(wg - 2)+B1.sum=1+C1.sum:=by clear * - hwm3 hΔ_def hwg;omega
           have hbal2:2+B2.sum=2+C2.sum:=by clear * - hsum_rel hbal1 hwg;omega
           have ht1:_b ((wg - 2)+B1.sum) ((wg - 2)::ₘB1) (1::ₘC1) (wg - 2) 1:=by
             refine _S (by clear * - hwg;omega) (by decide) (by clear * - hwg;omega)
               hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
             have habs1:Int.natAbs (((wg - 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))=Int.natAbs Δ := by
               clear * - hwm3 hwg;omega
             rw [habs1];rcases hc1 with h | h | h | h
             · exact Or.inl h
             · exact Or.inr (Or.inl h)
             · exact Or.inr (Or.inr (Or.inl (by clear * - h hwm3 hwg;omega)))
             · exact Or.inr (Or.inr (Or.inr h))
           have ht2:_b (2+B2.sum) (2::ₘB2) (2::ₘC2) 2 2 :=
             _aW hB2_ge2 hC2_ge2 (by clear * - hbal2;omega) hcr
           exact _a4 hd_eq hB_eq hC_eq (by clear * - hwg;omega) (by decide)
             hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
             (by clear * - hwg;omega) (by decide) (by decide) (by decide) ht1 ht2
       ·
         have hΔ1:1≤ Δ := by clear * - hlo hm1 h0;omega
         have hΔhi : Δ ≤ (wg : ℤ) - 4:=by clear * - hhi hwm2 hwm3;omega
         set w1 : ℕ := Δ.toNat+1;set w2 : ℕ := wg - w1
         have hw_eq:w1+w2=wg:=by dsimp only [w1,w2];clear * - hΔ1 hΔhi hwg;omega
         have hbal1:w1+B1.sum=1+C1.sum:=by dsimp only [w1];clear * - hΔ1 hΔ_def;omega
         have hbal2:w2+B2.sum=2+C2.sum:=by clear * - hsum_rel hw_eq hbal1;omega
         have ht1:_b (w1+B1.sum) (w1::ₘB1) (1::ₘC1) w1 1:=by
           refine _S (by dsimp only [w1];omega) (by decide) (by dsimp only [w1];clear * - hΔ1;omega)
             hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
           have habs1:Int.natAbs ((w1 : ℤ) - ((1 : ℕ) : ℤ))=Int.natAbs Δ := by
             dsimp only [w1];clear * - hΔ1;omega
           rw [habs1];rcases hc1 with h | h | h | h
           · exact Or.inl h
           · exact Or.inr (Or.inl h)
           · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ1;omega)))
           · exact Or.inr (Or.inr (Or.inr h))
         have ht2:_b (w2+B2.sum) (w2::ₘB2) (2::ₘC2) w2 2:=by
           refine _S (by dsimp only [w1,w2];clear * - hΔ1 hΔhi hwg;omega) (by decide)
             (by dsimp only [w1,w2];clear * - hΔ1 hΔhi hwg;omega)
             hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
           have habs2:Int.natAbs ((w2 : ℤ) - ((2 : ℕ) : ℤ))=Int.natAbs (((wg : ℤ) - 3) - Δ):=by
             dsimp only [w1,w2];clear * - hΔ1 hΔhi hwg;omega
           rw [habs2];rcases hc2 with h | h | h | h
           · exact Or.inl h
           · exact Or.inr (Or.inl h)
           · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ1 hΔhi hwg;omega)))
           · exact Or.inr (Or.inr (Or.inr h))
         exact _a4 hd_eq hB_eq hC_eq hw_eq (by decide) hcard1 hcard2 hB_sum hbal1
           hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 (by dsimp only [w1];omega) (by decide)
           (by dsimp only [w1,w2];clear * - hΔ1 hΔhi hwg;omega) (by decide) ht1 ht2

private lemma _z (m : ℕ) :
   (List.flatten (List.replicate m [2,4])).length=2 * m:=by
 induction m with
 | zero => simp
 | succ m ih => simp [List.replicate_succ,List.flatten_cons,ih];omega

private lemma _ag (m : ℕ) :
   (List.flatten (List.replicate m [2,4])).sum=6 * m:=by
 induction m with
 | zero => simp
 | succ m ih => simp [List.replicate_succ,List.flatten_cons,ih];omega

private lemma _af (m j : ℕ)
   (hj:j < (List.flatten (List.replicate m [2,4])).length) :
   (List.flatten (List.replicate m [2,4]))[j]'hj=if j % 2=0 then 2 else 4:=by
 induction m generalizing j with
 | zero => simp at hj
 | succ m ih =>
   cases j with
   | zero => simp [List.replicate_succ,List.flatten_cons]
   | succ j1 =>
     cases j1 with
     | zero => simp [List.replicate_succ,List.flatten_cons]
     | succ j2 =>
       have hstep:List.flatten (List.replicate (m+1) [2,4]) =
           2 :: 4 :: List.flatten (List.replicate m [2,4]):=by
         simp [List.replicate_succ,List.flatten_cons]
       have hj2:j2 < (List.flatten (List.replicate m [2,4])).length:=by
         have:=_z (m+1);have:=_z m;omega
       have hget:(List.flatten (List.replicate (m+1) [2,4]))[j2+2]'hj =
           (List.flatten (List.replicate m [2,4]))[j2]'hj2:=by
         simp only [hstep,List.getElem_cons_succ]
       rw [hget,ih j2 hj2]
       have:(j2+2) % 2=j2 % 2:=by omega
       rw [this]

private lemma _b3 : ∀ (r : ℕ) (P Q:List ℕ) (hP:P.length=r) (hQ:Q.length=r),
   ofList (ofFn (fun i:Fin (2 * r) =>
     if i.val % 2=0 then P[i.val / 2]'(by rw [hP];omega) else Q[i.val / 2]'(by rw [hQ];omega))) =
   (P:Multiset ℕ)+(Q:Multiset ℕ):=by
 intro r
 induction r with
 | zero =>
   intro P Q hP hQ;have hP0:P=[]:=List.eq_nil_of_length_eq_zero hP;have hQ0:Q=[]:=List.eq_nil_of_length_eq_zero hQ;subst hP0;subst hQ0;simp
 | succ r ih =>
   intro P Q hP hQ
   rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega:0 < P.length)) with ⟨p0,Pt,rfl⟩
   rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega:0 < Q.length)) with ⟨q0,Qt,rfl⟩
   have hPt:Pt.length=r:=by simpa using hP
   have hQt:Qt.length=r:=by simpa using hQ
   have hlist:ofFn (fun i:Fin (2 * (r+1)) =>
         if i.val % 2=0 then (p0 :: Pt)[i.val / 2]'(by rw [hP];omega)
         else (q0 :: Qt)[i.val / 2]'(by rw [hQ];omega)) =
       p0 :: q0 :: ofFn (fun i:Fin (2 * r) =>
         if i.val % 2=0 then Pt[i.val / 2]'(by rw [hPt];omega)
         else Qt[i.val / 2]'(by rw [hQt];omega)):=by
     apply ext_getElem
     · simp only [List.length_ofFn,List.length_cons];omega
     · intro idx h1 h2
       cases idx with
       | zero => simp
       | succ idx1 =>
         cases idx1 with
         | zero => simp
         | succ idx2 =>
           simp only [getElem_ofFn,List.getElem_cons_succ]
           have hp:(idx2+1+1) % 2=idx2 % 2:=by omega
           have hd:(idx2+1+1) / 2=idx2 / 2+1:=by omega
           simp [hp,hd]
   rw [hlist,_O,_O,ih Pt Qt hPt hQt];simp only [_O,cons_add,add_cons];exact cons_swap p0 q0 _

private lemma _bC (m a b : ℕ) :
   let Y:List ℕ := List.flatten (List.replicate m [2,4]) ++ List.replicate a 2 ++ List.replicate b 3;let Z:List ℕ := List.replicate (2 * m) 3 ++ List.replicate a 2 ++ List.replicate b 3
   Y.length=2 * m+a+b∧Z.length=Y.length ∧
   (∀ x ∈ Y,2≤ x)∧(∀ y ∈ Z,2≤ y)∧Y.sum=Z.sum ∧
   ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,if j.val < i.val then
       (Z[j.val]'(by dsimp only [Y,Z];simp only [length_append,length_replicate];have h:=j.isLt;dsimp only [Y] at h;simp only [length_append,_z,length_replicate] at h;omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by dsimp only [Y,Z];simp only [length_append,length_replicate];have h:=i.isLt;dsimp only [Y] at h;simp only [length_append,_z,length_replicate] at h;omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ (0 : ℤ)+Qcur∧(0 : ℤ)+Qprev≤ (Y[i.val] : ℤ) - 2:=by
 intro Y Z;have hflat_len:=_z m;have hflat_sum:=_ag m
 have hYlen:Y.length=2 * m+a+b:=by
   dsimp only [Y];simp [length_append,hflat_len,length_replicate];omega
 have hZlen:Z.length=Y.length:=by
   rw [hYlen];dsimp only [Z];simp [length_append,length_replicate];omega
 have hY2 : ∀ x ∈ Y,2≤ x:=by
   intro x hx;dsimp only [Y] at hx;rcases List.mem_append.mp hx with h1 | h3
   · rcases List.mem_append.mp h1 with h1a | h2
     · rcases List.mem_flatten.mp h1a with ⟨l,hl,hxl⟩;rw [List.mem_replicate] at hl;rcases hl with ⟨_,rfl⟩;rcases List.mem_cons.mp hxl with rfl | hxl'
       · omega
       · rcases List.mem_singleton.mp hxl' with rfl;omega
     · rw [List.mem_replicate] at h2;omega
   · rw [List.mem_replicate] at h3;omega
 have hZ2 : ∀ y ∈ Z,2≤ y:=by
   intro y hy;dsimp only [Z] at hy;rcases List.mem_append.mp hy with h1 | h3
   · rcases List.mem_append.mp h1 with h1a | h2
     · rw [List.mem_replicate] at h1a;omega
     · rw [List.mem_replicate] at h2;omega
   · rw [List.mem_replicate] at h3;omega
 have hsum_eq:Y.sum=Z.sum:=by
   dsimp only [Y,Z];simp [List.sum_append,hflat_sum,List.sum_replicate];omega
 have hget_Y : ∀ (j : ℕ) (hj:j < Y.length),
     (j < 2 * m→ Y[j]'hj=if j % 2=0 then 2 else 4) ∧
     (2 * m≤ j→ j < 2 * m+a→ Y[j]'hj=2) ∧
     (2 * m+a≤ j→ Y[j]'hj=3):=by
   intro j hj;refine ⟨?_,?_,?_⟩
   · intro hlt;dsimp only [Y]
     rw [getElem_append_left (by simp [length_append,hflat_len];omega)]
     rw [getElem_append_left (by rw [hflat_len];exact hlt)]
     exact _af m j (by rw [hflat_len];exact hlt)
   · intro hge hlt;dsimp only [Y]
     rw [getElem_append_left (by simp [length_append,hflat_len,length_replicate];omega)]
     rw [getElem_append_right (by rw [hflat_len];exact hge)]
     simp [getElem_replicate]
   · intro hge;dsimp only [Y]
     rw [getElem_append_right (by simp [length_append,hflat_len,length_replicate];omega)]
     simp [getElem_replicate]
 have hget_Z : ∀ (j : ℕ) (hj:j < Z.length),
     (j < 2 * m→ Z[j]'hj=3) ∧
     (2 * m≤ j→ j < 2 * m+a→ Z[j]'hj=2) ∧
     (2 * m+a≤ j→ Z[j]'hj=3):=by
   intro j hj;refine ⟨?_,?_,?_⟩
   · intro hlt;dsimp only [Z]
     rw [getElem_append_left (by simp [length_append,length_replicate];omega)]
     rw [getElem_append_left (by simp [length_replicate];exact hlt)]
     simp [getElem_replicate]
   · intro hge hlt;dsimp only [Z]
     rw [getElem_append_left (by simp [length_append,length_replicate];omega)]
     rw [getElem_append_right (by simp [length_replicate];exact hge)]
     simp [getElem_replicate]
   · intro hge;dsimp only [Z]
     rw [getElem_append_right (by simp [length_append,length_replicate];omega)]
     simp [getElem_replicate]
 have hQ_val : ∀ (n : ℕ),n≤ Y.length →
     (∑ j:Fin Y.length,if j.val < n then (Z[j.val]'(by rw [hZlen];exact j.isLt) : ℤ) - (Y[j.val] : ℤ) else 0) =
     if n < 2 * m∧n % 2=1 then 1 else 0:=by
   intro n
   induction n with
   | zero => intro _;simp
   | succ n ih =>
     intro hn;have hlt:n < Y.length:=Nat.lt_of_succ_le hn
     have hstep :
         (∑ j:Fin Y.length,if j.val < n+1 then (Z[j.val]'(by rw [hZlen];exact j.isLt) : ℤ) - (Y[j.val] : ℤ) else 0) =
         (∑ j:Fin Y.length,if j.val < n then (Z[j.val]'(by rw [hZlen];exact j.isLt) : ℤ) - (Y[j.val] : ℤ) else 0) +
         ((Z[n]'(by rw [hZlen];exact hlt) : ℤ) - (Y[n]'hlt : ℤ)):=by
       rw [← add_sum_erase _ _ (mem_univ (⟨n,hlt⟩:Fin Y.length))];rw [← add_sum_erase _ _ (mem_univ (⟨n,hlt⟩:Fin Y.length))];simp only [Nat.lt_succ_self,↓reduceIte,lt_self_iff_false,zero_add]
       have hrest :
           ∑ x ∈ Finset.univ.erase (⟨n,hlt⟩:Fin Y.length),
             (if x.val < n+1 then (Z[x.val]'(by rw [hZlen];exact x.isLt) : ℤ) - (Y[x.val] : ℤ) else 0) =
           ∑ x ∈ Finset.univ.erase (⟨n,hlt⟩:Fin Y.length),
             (if x.val < n then (Z[x.val]'(by rw [hZlen];exact x.isLt) : ℤ) - (Y[x.val] : ℤ) else 0):=by
         refine sum_congr rfl (fun x hx => ?_);have hne:x.val≠ n:=fun h => (mem_erase.mp hx).1 (Fin.ext h)
         by_cases hxn:x.val < n
         · simp [hxn,Nat.lt_succ_of_lt hxn]
         · have hxn1 : ¬ x.val < n+1:=by omega
           simp [hxn,hxn1]
       rw [hrest,add_comm]
     rw [hstep,ih (Nat.le_of_lt hlt)]
     by_cases h1:n < 2 * m
     · rw [(hget_Y n hlt).1 h1,(hget_Z n (by rw [hZlen];exact hlt)).1 h1]
       by_cases hpar:n % 2=0
       · have h1p:(n+1) < 2 * m∧(n+1) % 2=1:=by omega
         simp [hpar,h1p]
       · have h1p : ¬ ((n+1) < 2 * m∧(n+1) % 2=1):=by omega
         have h0p:n < 2 * m∧n % 2=1:=by omega
         simp [h1p,h0p]
     · have h0p : ¬ (n < 2 * m∧n % 2=1):=by omega
       have h1p : ¬ ((n+1) < 2 * m∧(n+1) % 2=1):=by omega
       by_cases h2:n < 2 * m+a
       · rw [(hget_Y n hlt).2.1 (by omega) h2,(hget_Z n (by rw [hZlen];exact hlt)).2.1 (by omega) h2]
         simp [h0p,h1p]
       · rw [(hget_Y n hlt).2.2 (by omega),(hget_Z n (by rw [hZlen];exact hlt)).2.2 (by omega)]
         simp [h0p,h1p]
 refine ⟨hYlen,hZlen,hY2,hZ2,hsum_eq,fun i => ?_⟩;dsimp only
 have hQeq:(∑ j:Fin Y.length,if j.val < i.val then
     (Z[j.val]'(by dsimp only [Y,Z];simp only [length_append,length_replicate];have h:=j.isLt;dsimp only [Y] at h;simp only [length_append,_z,length_replicate] at h;omega) : ℤ) - (Y[j.val] : ℤ) else 0) =
     if i.val < 2 * m∧i.val % 2=1 then 1 else 0:=hQ_val i.val (Nat.le_of_lt i.isLt)
 rw [hQeq]
 by_cases h1:i.val < 2 * m
 · rw [(hget_Y i.val i.isLt).1 h1,(hget_Z i.val (by rw [hZlen];exact i.isLt)).1 h1]
   by_cases hpar:i.val % 2=0
   · simp [h1,hpar]
   · have hpar1:i.val % 2=1:=by omega
     simp [h1,hpar1]
 · by_cases h2:i.val < 2 * m+a
   · rw [(hget_Y i.val i.isLt).2.1 (by omega) h2,(hget_Z i.val (by rw [hZlen];exact i.isLt)).2.1 (by omega) h2]
     simp [h1]
   · rw [(hget_Y i.val i.isLt).2.2 (by omega),(hget_Z i.val (by rw [hZlen];exact i.isLt)).2.2 (by omega)]
     simp [h1]

private lemma _bl {m a b mc T1 T2 : ℕ}
   (hk2:2≤ 2 * m+a+b) (hmc:2≤ mc)
   (ry:Fin (2 * m+a+b)→ ℕ)
   (hT:T1+T2 = ∑ i:Fin (2 * m+a+b),ry i) :
   let k:=2 * m+a+b;let Y:List ℕ := List.flatten (List.replicate m [2,4]) ++ List.replicate a 2 ++ List.replicate b 3;let Z:List ℕ := List.replicate (2 * m) 3 ++ List.replicate a 2 ++ List.replicate b 3
   ∃ (hYlen:Y.length=k),
     let Y_new:Fin k→ ℕ := fun i => Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * mc
     ∃ x y z:Perm (Fin (Y.sum+(T1+T2) * mc)),
       fullCycleType x=(k+T1)::ₘ(k+T2) ::ₘ
         Multiset.replicate (Y.sum - 2 * k+(T1+T2) * (mc - 1)) 1 ∧
       fullCycleType y=ofList (ofFn Y_new) ∧
       fullCycleType z=(Z:Multiset ℕ)+Multiset.replicate (T1+T2) mc ∧
       x * y * z=1∧Transitive x y z:=by
 intro k Y Z;rcases _bC m a b with ⟨hYlen,hZlen,hY2,hZ2,hsum_eq,hpref⟩
 let ry':Fin Y.length→ ℕ := fun i => ry ⟨i.val,by rw [← hYlen];exact i.isLt⟩
 have hry'_sum : ∑ i:Fin Y.length,ry' i = ∑ i:Fin (2 * m+a+b),ry i :=
   Fintype.sum_equiv (finCongr hYlen) _ _ (fun _ => rfl)
 rcases _bU ry' (t1:=T1) (by rw [hry'_sum];clear * - hT;omega) with
   ⟨ry1,ry2,hry12,hT1_eq,hT2_eq⟩
 have hT2_val : ∑ i:Fin Y.length,ry2 i=T2:=by
   rw [hT2_eq,hry'_sum];clear * - hT;omega
 let hzero:Fin Y.length→ ℕ := fun _ => 0
 have hhe:=_aD Y Z (by rw [hYlen];exact hk2) hZlen hY2 hZ2 hsum_eq 0 le_rfl hpref
   (mb:=2) (mc:=mc) (by decide) hmc hzero hzero ry1 ry2 ⟨0,by rw [hYlen];clear * - hk2;omega⟩
 have hreal:=_bd hhe;refine ⟨hYlen,?_⟩;rcases hreal with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hD:Y.sum+((∑ i:Fin Y.length,hzero i)+(∑ i:Fin Y.length,hzero i)) * 2 +
     ((∑ i:Fin Y.length,ry1 i)+(∑ i:Fin Y.length,ry2 i)) * mc =
     Y.sum+(T1+T2) * mc:=by
   simp [hzero,hT1_eq,hT2_val]
 refine _a1 hD ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx];simp only [hzero,Finset.sum_const_zero,add_zero,hT1_eq,hT2_val,zero_mul];rw [hYlen]
 · rw [hfy];simp only [hzero,Finset.sum_const_zero,add_zero,replicate_zero]
   have hlist:ofFn (fun i:Fin Y.length => Y[i.val]+(ry1 i+ry2 i) * mc) =
       ofFn (fun i:Fin k => Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * mc):=by
     apply ext_getElem
     · simp only [List.length_ofFn];exact hYlen
     · intro idx h1 h2;simp only [getElem_ofFn]
       have h12:=hry12 ⟨idx,by simpa using h1⟩
       dsimp only [ry'] at h12;rw [h12]
   rw [hlist]
 · rw [hfz];simp only [hzero,add_zero,hT1_eq,hT2_val,zero_mul]
   have hZof:ofFn (fun i:Fin Y.length => Z[i.val]'(by rw [hZlen];exact i.isLt))=Z:=by
     apply ext_getElem
     · simp only [List.length_ofFn];exact hZlen.symm
     · intro idx h1 h2;simp
   rw [hZof]

private lemma _bE {d p q s : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hC3 : ∀ y ∈ C,y≤ 3)
   (hBp:B.card≤ p) (hpq:p≤ q)
   (hc3_le:C.count 3≤ B.card)
   (hnodd_le:(B.filter Odd).card≤ C.count 3)
   (hev4_ge:(C.count 3 - (B.filter Odd).card) / 2≤ (B.filter (fun x => Even x∧4≤ x)).card) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hC_eq:C=Multiset.replicate (C.count 2) 2+Multiset.replicate (C.count 3) 3 :=
   _b2 hC2 hC3
 have hC_cs:C.card=C.count 2+C.count 3∧C.sum=2 * C.count 2+3 * C.count 3:=by
   have h1:=_am (fun y hy => by have:=hC2 y hy;omega) hC3
   have h0:C.count 1=0:=count_eq_zero.mpr (fun h => by have:=hC2 1 h;omega)
   rw [h0] at h1;exact ⟨by omega,by omega⟩
 have hpar:(B.filter Odd).card % 2=C.count 3 % 2:=by
   have h1:=_aO B;rw [hB.2.1] at h1
   have h2:d=2 * C.count 2+3 * C.count 3:=by rw [← hC.2.1,hC_cs.2]
   clear * - h1 h2;omega
 set n_odd:=(B.filter Odd).card with hn_odd_def;set m:=(C.count 3 - n_odd) / 2 with hm_def
 have h2m_eq:2 * m+n_odd=C.count 3:=by clear * - hnodd_le hpar hm_def;omega
 set a:=B.card - C.count 3 with ha_def
 have hk_eq:2 * m+a+n_odd=B.card:=by clear * - hc3_le h2m_eq ha_def;omega
 set B_odd:=B.filter Odd;set B_ev:=B.filter (fun x => ¬ Odd x);have hB_sp1:B_odd+B_ev=B:=Multiset.filter_add_not Odd B
 have hBev_ev : ∀ x ∈ B_ev,Even x∧2≤ x:=fun x hx => by
   have hmem:=(Multiset.mem_filter.mp hx).1;have hnot:=(Multiset.mem_filter.mp hx).2;exact ⟨Nat.not_odd_iff_even.mp hnot,hB2 x hmem⟩
 set B_ev4:=B_ev.filter (4≤ ·)
 have hBev4_eq:B_ev4=B.filter (fun x => Even x∧4≤ x):=by
   dsimp only [B_ev4,B_ev];rw [Multiset.filter_filter]
   congr 1;funext x;apply propext;simp [Nat.not_odd_iff_even,and_comm]
 have hBev_sp:B_ev=Multiset.replicate (B_ev.count 2) 2+B_ev4 :=
   _ba hBev_ev
 have hm_le_ev4:m≤ B_ev4.card:=by rw [hBev4_eq];exact hev4_ge
 let L_ev4:=B_ev4.sort (· ≤ ·)
 have hLev4_len:L_ev4.length=B_ev4.card:=length_sort _
 have hsp_ev4:=_ar L_ev4 m (by omega)
 let L_4:List ℕ := L_ev4.take m;let L_ev_rem:List ℕ := (L_ev4.drop m) ++ List.replicate (B_ev.count 2) 2
 let L_odd:List ℕ := B_odd.sort (· ≤ ·)
 have hL4_len:L_4.length=m:=by simp [L_4,List.length_take,hLev4_len,Nat.min_eq_left hm_le_ev4]
 have hLodd_len:L_odd.length=n_odd:=length_sort _
 have hLev_rem_len:L_ev_rem.length=m+a:=by
   have hcard_ev:B_ev.card=B_ev.count 2+B_ev4.card:=by
     have:=congrArg Multiset.card hBev_sp;simpa [card_add,card_replicate] using this
   have hcard_B:n_odd+B_ev.card=B.card:=by
     have:=congrArg Multiset.card hB_sp1;simpa [card_add] using this
   dsimp only [L_ev_rem];simp [length_append,List.length_drop,length_replicate,hLev4_len];clear * - hcard_ev hcard_B hm_le_ev4 h2m_eq ha_def hc3_le;omega
 have hL4_ev4 : ∀ x ∈ L_4,Even x∧4≤ x:=fun x hx => by
   have h1:x ∈ B_ev4:=by
     have:x ∈ L_ev4:=List.mem_of_mem_take hx
     rwa [mem_sort] at this
   rw [hBev4_eq,Multiset.mem_filter] at h1;exact h1.2
 have hLev_rem_ev2 : ∀ x ∈ L_ev_rem,Even x∧2≤ x:=fun x hx => by
   rcases List.mem_append.mp hx with h1 | h2
   · have:x ∈ B_ev4:=by rw [← mem_sort (· ≤ ·)];exact List.mem_of_mem_drop h1
     rw [hBev4_eq,Multiset.mem_filter] at this;exact ⟨this.2.1,by omega⟩
   · rw [List.mem_replicate] at h2;rcases h2 with ⟨_,rfl⟩;exact ⟨⟨1,rfl⟩,le_rfl⟩
 have hLodd_odd3 : ∀ x ∈ L_odd,Odd x∧3≤ x:=fun x hx => by
   rw [mem_sort] at hx;have h1:=Multiset.mem_filter.mp hx;have h2:=hB2 x h1.1;rcases h1.2 with ⟨t,ht⟩
   exact ⟨⟨t,ht⟩,by omega⟩
 let L_2m:List ℕ := L_ev_rem.take m;let L_a:List ℕ := L_ev_rem.drop m
 have hL2m_len:L_2m.length=m:=by simp [L_2m,List.length_take,hLev_rem_len]
 have hLa_len:L_a.length=a:=by simp [L_a,List.length_drop,hLev_rem_len]
 let k:=2 * m+a+n_odd
 let B_ord:Fin k→ ℕ := fun i =>
   if h1:i.val < 2 * m then
     if i.val % 2=0 then L_2m[i.val / 2]'(by rw [hL2m_len];omega) else L_4[i.val / 2]'(by rw [hL4_len];omega)
   else if h2:i.val < 2 * m+a then
     L_a[i.val - 2 * m]'(by rw [hLa_len];omega)
   else
     L_odd[i.val - (2 * m+a)]'(by rw [hLodd_len];omega)
 have hBord_ms:ofList (ofFn B_ord)=B:=by
   have hsplit_ofFn:ofFn B_ord =
       ofFn (fun i:Fin (2 * m) =>
         if i.val % 2=0 then L_2m[i.val / 2]'(by rw [hL2m_len];omega) else L_4[i.val / 2]'(by rw [hL4_len];omega)) ++
       L_a ++ L_odd:=by
     apply ext_getElem
     · simp [k,hLa_len,hLodd_len];omega
     · intro idx h1 h2;simp only [getElem_ofFn,B_ord]
       by_cases hm1:idx < 2 * m
       · rw [getElem_append_left (by simp [hLa_len];omega)]
         rw [getElem_append_left (by simp;exact hm1)]
         simp [hm1]
       · by_cases hm2:idx < 2 * m+a
         · rw [getElem_append_left (by simp [hLa_len];omega)]
           rw [getElem_append_right (by simp;omega)]
           simp [hm1,hm2]
         · rw [getElem_append_right (by simp [hLa_len];omega)]
           simp [hm1,hm2,hLa_len]
   rw [hsplit_ofFn,← coe_add,← coe_add,_b3 m L_2m L_4 hL2m_len hL4_len]
   have h2ma:(L_2m:Multiset ℕ)+(L_a:Multiset ℕ)=(L_ev_rem:Multiset ℕ):=by
     rw [coe_add,List.take_append_drop]
   have hev_all:(L_4:Multiset ℕ)+(L_ev_rem:Multiset ℕ)=B_ev:=by
     have h1:(L_4:Multiset ℕ)+((L_ev4.drop m:List ℕ):Multiset ℕ)=B_ev4:=by
       rw [hsp_ev4.1];exact sort_eq _ _
     dsimp only [L_ev_rem];rw [← coe_add,← add_assoc,h1,coe_replicate,add_comm,← hBev_sp]
   have hodd_all:(L_odd:Multiset ℕ)=B_odd:=sort_eq _ _
   calc (L_2m:Multiset ℕ)+(L_4:Multiset ℕ)+(L_a:Multiset ℕ)+(L_odd:Multiset ℕ)
       = (L_4:Multiset ℕ)+((L_2m:Multiset ℕ)+(L_a:Multiset ℕ))+(L_odd:Multiset ℕ):=by abel
     _=(L_4:Multiset ℕ)+(L_ev_rem:Multiset ℕ)+(L_odd:Multiset ℕ):=by rw [h2ma]
     _=B_ev+B_odd:=by rw [hev_all,hodd_all]
     _=B:=by rw [add_comm,hB_sp1]
 let Y:List ℕ := List.flatten (List.replicate m [2,4]) ++ List.replicate a 2 ++ List.replicate n_odd 3;have hflat_len:=_z m;have hflat_sum:=_ag m
 have hYlen:Y.length=k:=by
   dsimp only [Y,k];simp [length_append,hflat_len,length_replicate];omega
 let ry:Fin k→ ℕ := fun i => (B_ord i - Y[i.val]'(by rw [hYlen];exact i.isLt)) / 2
 have hry_eq : ∀ i:Fin k,Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * 2=B_ord i:=by
   intro i;dsimp only [ry,B_ord]
   by_cases h1:i.val < 2 * m
   · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=if i.val % 2=0 then 2 else 4:=by
       dsimp only [Y]
       rw [getElem_append_left (by simp [length_append,hflat_len];omega)]
       rw [getElem_append_left (by rw [hflat_len];exact h1)]
       exact _af m i.val (by rw [hflat_len];exact h1)
     rw [hYi];simp only [h1,↓reduceDIte]
     by_cases hpar:i.val % 2=0
     · simp only [hpar,↓reduceIte]
       have hev:=hLev_rem_ev2 _ (List.mem_of_mem_take (getElem_mem (l:=L_2m) (n:=i.val / 2) (by rw [hL2m_len];omega)))
       rcases hev.1 with ⟨t,ht⟩;have hge:=hev.2;omega
     · simp only [hpar,↓reduceIte]
       have hev:=hL4_ev4 _ (getElem_mem (l:=L_4) (n:=i.val / 2) (by rw [hL4_len];omega))
       rcases hev.1 with ⟨t,ht⟩;have hge:=hev.2;omega
   · by_cases h2:i.val < 2 * m+a
     · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=2:=by
         dsimp only [Y]
         rw [getElem_append_left (by simp [length_append,hflat_len,length_replicate];omega)]
         rw [getElem_append_right (by rw [hflat_len];omega)]
         simp [getElem_replicate]
       rw [hYi];simp only [h1,h2,↓reduceDIte]
       have hev:=hLev_rem_ev2 _ (List.mem_of_mem_drop (getElem_mem (l:=L_a) (n:=i.val - 2 * m) (by rw [hLa_len];omega)))
       rcases hev.1 with ⟨t,ht⟩;have hge:=hev.2;omega
     · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=3:=by
         dsimp only [Y]
         rw [getElem_append_right (by simp [length_append,hflat_len,length_replicate];omega)]
         simp [getElem_replicate]
       rw [hYi];simp only [h1,h2,↓reduceDIte]
       have hodd:=hLodd_odd3 _ (getElem_mem (l:=L_odd) (n:=i.val - (2 * m+a)) (by rw [hLodd_len];omega))
       rcases hodd.1 with ⟨t,ht⟩;have hge:=hodd.2;omega
 have hY_sum:Y.sum=2 * B.card+C.count 3:=by
   dsimp only [Y];simp only [List.sum_append,hflat_sum,List.sum_replicate,smul_eq_mul];clear * - h2m_eq ha_def hc3_le;omega
 have hsum_ry:(∑ i:Fin k,ry i) * 2+Y.sum=d:=by
   have h1:(∑ i:Fin k,(Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * 2)) = ∑ i:Fin k,B_ord i :=
     sum_congr rfl (fun i _ => hry_eq i)
   rw [Finset.sum_add_distrib,← Finset.sum_mul] at h1
   have h2 : ∑ i:Fin k,Y[i.val]'(by rw [hYlen];exact i.isLt)=Y.sum:=by
     have hof:ofFn (fun i:Fin k => Y[i.val]'(by rw [hYlen];exact i.isLt))=Y:=by
       apply ext_getElem
       · simp only [List.length_ofFn];exact hYlen.symm
       · intro idx h1' h2';simp
     exact (sum_ofFn (f:=fun i:Fin k => Y[i.val]'(by rw [hYlen];exact i.isLt))).symm.trans
       (congrArg List.sum hof)
   have h3 : ∑ i:Fin k,B_ord i=d:=by
     rw [← sum_ofFn,← Multiset.sum_coe,hBord_ms,hB.2.1]
   rw [h2,h3] at h1;clear * - h1;omega
 have hT_eq:(p - B.card)+(q - B.card)=(∑ i:Fin k,ry i):=by
   have hCc:=hC_cs.1;have hCs:=hC_cs.2;have hCd:=hC.2.1;clear * - hsum_ry hY_sum hCd hCc hCs hBC_pq hBp hpq;omega
 rcases _bl (m:=m) (a:=a) (b:=n_odd) (mc:=2) (T1:=p - B.card) (T2:=q - B.card)
     (by clear * - hB4 hk_eq;omega) (by decide) ry hT_eq with ⟨hYl,x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hd_cast:Y.sum+((p - B.card)+(q - B.card)) * 2=d:=by
   rw [hT_eq,add_comm];exact hsum_ry
 refine _a1 hd_cast ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:2 * m+a+n_odd+(p - B.card)=p:=by clear * - hk_eq hBp;omega
   have h2:2 * m+a+n_odd+(q - B.card)=q:=by clear * - hk_eq hBp hpq;omega
   have h3:Y.sum - 2 * (2 * m+a+n_odd)+((p - B.card)+(q - B.card)) * (2 - 1)=s:=by
     have hCc:=hC_cs.1;have hCs:=hC_cs.2;have hCd:=hC.2.1;clear * - hk_eq hY_sum hT_eq hsum_ry hpqs hBp hpq hBC_pq hCc hCs hCd;omega
   rw [h1,h2,h3]
 · rw [hfy]
   have hfn:ofFn (fun i:Fin k => Y[i.val]'(by rw [hYl];exact i.isLt)+ry i * 2)=ofFn B_ord:=by
     apply ext_getElem
     · simp
     · intro idx h1 h2;simp only [getElem_ofFn];exact hry_eq ⟨idx,by simpa using h1⟩
   rw [hfn,hBord_ms]
 · rw [hfz,hC_eq]
   have hZ_ms:((List.replicate (2 * m) 3 ++ List.replicate a 2 ++ List.replicate n_odd 3:List ℕ):Multiset ℕ) =
       Multiset.replicate (C.count 3) 3+Multiset.replicate a 2:=by
     simp only [← coe_add,coe_replicate];rw [add_right_comm,← replicate_add,h2m_eq]
   rw [hZ_ms]
   have ha_c2:a+((p - B.card)+(q - B.card))=C.count 2:=by
     clear * - hBC_pq hC_cs hBp hpq ha_def hc3_le;omega
   rw [add_assoc,← replicate_add,ha_c2,add_comm]

private lemma _bZ {d p q s : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hC3 : ∀ y ∈ C,y≤ 3)
   (hBp:B.card≤ p) (hpq:p≤ q)
   (hc2_le:C.count 2≤ B.card)
   (hmod:(B.filter (fun x => x % 3=2)).card=(B.filter (fun x => x % 3=1)).card+C.count 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hC_eq:C=Multiset.replicate (C.count 2) 2+Multiset.replicate (C.count 3) 3 :=
   _b2 hC2 hC3
 have hC_cs:C.card=C.count 2+C.count 3∧C.sum=2 * C.count 2+3 * C.count 3:=by
   have h1:=_am (fun y hy => by have:=hC2 y hy;omega) hC3
   have h0:C.count 1=0:=count_eq_zero.mpr (fun h => by have:=hC2 1 h;omega)
   rw [h0] at h1;exact ⟨by omega,by omega⟩
 set B0:=B.filter (fun x => x % 3=0);set B1:=B.filter (fun x => x % 3=1);set B2:=B.filter (fun x => x % 3=2)
 have hB_part:B0+B1+B2=B:=by
   have h1:=Multiset.filter_add_not (fun x : ℕ => x % 3=0) B;have h2:=Multiset.filter_add_not (fun x : ℕ => x % 3=1) (B.filter (fun x => ¬ x % 3=0))
   have hB1_eq:(B.filter (fun x => ¬ x % 3=0)).filter (fun x => x % 3=1)=B1:=by
     rw [Multiset.filter_filter];congr 1;funext x;apply propext;omega
   have hB2_eq:(B.filter (fun x => ¬ x % 3=0)).filter (fun x => ¬ x % 3=1)=B2:=by
     rw [Multiset.filter_filter];congr 1;funext x;apply propext;omega
   rw [hB1_eq,hB2_eq] at h2;rw [add_assoc,h2,h1]
 set m:=B1.card;set a:=C.count 2;set b:=B0.card
 have hBcard_eq:2 * m+a+b=B.card:=by
   have h1:B0.card+B1.card+B2.card=B.card:=by
     have:=congrArg Multiset.card hB_part;simpa [card_add] using this
   clear * - h1 hmod;omega
 let L0:=B0.sort (· ≤ ·)
 let L1:=B1.sort (· ≤ ·)
 let L2:=B2.sort (· ≤ ·)
 have hL0_len:L0.length=b:=length_sort _;have hL1_len:L1.length=m:=length_sort _
 have hL2_len:L2.length=m+a:=by rw [length_sort];exact hmod
 let L_2m:=L2.take m;let L_a:=L2.drop m
 have hL2m_len:L_2m.length=m:=by simp [L_2m,List.length_take,hL2_len]
 have hLa_len:L_a.length=a:=by simp [L_a,List.length_drop,hL2_len]
 let k:=2 * m+a+b
 let B_ord:Fin k→ ℕ := fun i =>
   if h1:i.val < 2 * m then
     if i.val % 2=0 then L_2m[i.val / 2]'(by rw [hL2m_len];omega) else L1[i.val / 2]'(by rw [hL1_len];omega)
   else if h2:i.val < 2 * m+a then
     L_a[i.val - 2 * m]'(by rw [hLa_len];omega)
   else
     L0[i.val - (2 * m+a)]'(by rw [hL0_len];omega)
 have hBord_ms:ofList (ofFn B_ord)=B:=by
   have hsplit_ofFn:ofFn B_ord =
       ofFn (fun i:Fin (2 * m) =>
         if i.val % 2=0 then L_2m[i.val / 2]'(by rw [hL2m_len];omega) else L1[i.val / 2]'(by rw [hL1_len];omega)) ++
       L_a ++ L0:=by
     apply ext_getElem
     · simp [k,hLa_len,hL0_len];omega
     · intro idx h1 h2;simp only [getElem_ofFn,B_ord]
       by_cases hm1:idx < 2 * m
       · rw [getElem_append_left (by simp [hLa_len];omega)]
         rw [getElem_append_left (by simp;exact hm1)]
         simp [hm1]
       · by_cases hm2:idx < 2 * m+a
         · rw [getElem_append_left (by simp [hLa_len];omega)]
           rw [getElem_append_right (by simp;omega)]
           simp [hm1,hm2]
         · rw [getElem_append_right (by simp [hLa_len];omega)]
           simp [hm1,hm2,hLa_len]
   rw [hsplit_ofFn,← coe_add,← coe_add,_b3 m L_2m L1 hL2m_len hL1_len]
   have h2ma:(L_2m:Multiset ℕ)+(L_a:Multiset ℕ)=B2:=by
     rw [coe_add,List.take_append_drop];exact sort_eq _ _
   have h1_eq:(L1:Multiset ℕ)=B1:=sort_eq _ _;have h0_eq:(L0:Multiset ℕ)=B0:=sort_eq _ _
   calc (L_2m:Multiset ℕ)+(L1:Multiset ℕ)+(L_a:Multiset ℕ)+(L0:Multiset ℕ)
       = (L0:Multiset ℕ)+(L1:Multiset ℕ)+((L_2m:Multiset ℕ)+(L_a:Multiset ℕ)):=by abel
     _=B0+B1+B2:=by rw [h0_eq,h1_eq,h2ma]
     _=B:=hB_part
 let Y:List ℕ := List.flatten (List.replicate m [2,4]) ++ List.replicate a 2 ++ List.replicate b 3;have hflat_len:=_z m;have hflat_sum:=_ag m
 have hYlen:Y.length=k:=by
   dsimp only [Y,k];simp [length_append,hflat_len,length_replicate];omega
 let ry:Fin k→ ℕ := fun i => (B_ord i - Y[i.val]'(by rw [hYlen];exact i.isLt)) / 3
 have hry_eq : ∀ i:Fin k,Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * 3=B_ord i:=by
   intro i;dsimp only [ry,B_ord]
   by_cases h1:i.val < 2 * m
   · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=if i.val % 2=0 then 2 else 4:=by
       dsimp only [Y]
       rw [getElem_append_left (by simp [length_append,hflat_len];omega)]
       rw [getElem_append_left (by rw [hflat_len];exact h1)]
       exact _af m i.val (by rw [hflat_len];exact h1)
     rw [hYi];simp only [h1,↓reduceDIte]
     by_cases hpar:i.val % 2=0
     · simp only [hpar,↓reduceIte]
       have hm:=List.mem_of_mem_take (getElem_mem (l:=L_2m) (n:=i.val / 2) (by rw [hL2m_len];omega))
       rw [mem_sort] at hm;have hf:=Multiset.mem_filter.mp hm;have hge:=hB2 _ hf.1
       have hmod2:L_2m[i.val / 2]'(by rw [hL2m_len];omega) % 3=2:=hf.2
       omega
     · simp only [hpar,↓reduceIte]
       have hm:=getElem_mem (l:=L1) (n:=i.val / 2) (by rw [hL1_len];omega)
       rw [mem_sort] at hm;have hf:=Multiset.mem_filter.mp hm;have hge:=hB2 _ hf.1
       have hmod1:L1[i.val / 2]'(by rw [hL1_len];omega) % 3=1:=hf.2
       omega
   · by_cases h2:i.val < 2 * m+a
     · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=2:=by
         dsimp only [Y]
         rw [getElem_append_left (by simp [length_append,hflat_len,length_replicate];omega)]
         rw [getElem_append_right (by rw [hflat_len];omega)]
         simp [getElem_replicate]
       rw [hYi];simp only [h1,h2,↓reduceDIte]
       have hm:=List.mem_of_mem_drop (getElem_mem (l:=L_a) (n:=i.val - 2 * m) (by rw [hLa_len];omega))
       rw [mem_sort] at hm;have hf:=Multiset.mem_filter.mp hm;have hge:=hB2 _ hf.1
       have hmod2:L_a[i.val - 2 * m]'(by rw [hLa_len];omega) % 3=2:=hf.2
       omega
     · have hYi:Y[i.val]'(by rw [hYlen];exact i.isLt)=3:=by
         dsimp only [Y]
         rw [getElem_append_right (by simp [length_append,hflat_len,length_replicate];omega)]
         simp [getElem_replicate]
       rw [hYi];simp only [h1,h2,↓reduceDIte]
       have hm:=getElem_mem (l:=L0) (n:=i.val - (2 * m+a)) (by rw [hL0_len];omega)
       rw [mem_sort] at hm;have hf:=Multiset.mem_filter.mp hm;have hge:=hB2 _ hf.1
       have hmod0:L0[i.val - (2 * m+a)]'(by rw [hL0_len];omega) % 3=0:=hf.2
       omega
 have hY_sum:Y.sum=3 * B.card - C.count 2:=by
   dsimp only [Y];simp only [List.sum_append,hflat_sum,List.sum_replicate,smul_eq_mul];clear * - hBcard_eq hc2_le;omega
 have hsum_ry:(∑ i:Fin k,ry i) * 3+Y.sum=d:=by
   have h1:(∑ i:Fin k,(Y[i.val]'(by rw [hYlen];exact i.isLt)+ry i * 3)) = ∑ i:Fin k,B_ord i :=
     sum_congr rfl (fun i _ => hry_eq i)
   rw [Finset.sum_add_distrib,← Finset.sum_mul] at h1
   have h2 : ∑ i:Fin k,Y[i.val]'(by rw [hYlen];exact i.isLt)=Y.sum:=by
     have hof:ofFn (fun i:Fin k => Y[i.val]'(by rw [hYlen];exact i.isLt))=Y:=by
       apply ext_getElem
       · simp only [List.length_ofFn];exact hYlen.symm
       · intro idx h1' h2';simp
     exact (sum_ofFn (f:=fun i:Fin k => Y[i.val]'(by rw [hYlen];exact i.isLt))).symm.trans
       (congrArg List.sum hof)
   have h3 : ∑ i:Fin k,B_ord i=d:=by
     rw [← sum_ofFn,← Multiset.sum_coe,hBord_ms,hB.2.1]
   rw [h2,h3] at h1;clear * - h1;omega
 have hT_eq:(p - B.card)+(q - B.card)=(∑ i:Fin k,ry i):=by
   have hCc:=hC_cs.1;have hCs:=hC_cs.2;have hCd:=hC.2.1;clear * - hsum_ry hY_sum hCd hCc hCs hBC_pq hBp hpq hc2_le;omega
 rcases _bl (m:=m) (a:=a) (b:=b) (mc:=3) (T1:=p - B.card) (T2:=q - B.card)
     (by clear * - hB4 hBcard_eq;omega) (by decide) ry hT_eq with ⟨hYl,x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hd_cast:Y.sum+((p - B.card)+(q - B.card)) * 3=d:=by
   rw [hT_eq,add_comm];exact hsum_ry
 refine _a1 hd_cast ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:2 * m+a+b+(p - B.card)=p:=by clear * - hBcard_eq hBp;omega
   have h2:2 * m+a+b+(q - B.card)=q:=by clear * - hBcard_eq hBp hpq;omega
   have h3:Y.sum - 2 * (2 * m+a+b)+((p - B.card)+(q - B.card)) * (3 - 1)=s:=by
     have hCc:=hC_cs.1;have hCs:=hC_cs.2;have hCd:=hC.2.1;clear * - hBcard_eq hY_sum hT_eq hsum_ry hpqs hBp hpq hBC_pq hCc hCs hCd hc2_le;omega
   rw [h1,h2,h3]
 · rw [hfy]
   have hfn:ofFn (fun i:Fin k => Y[i.val]'(by rw [hYl];exact i.isLt)+ry i * 3)=ofFn B_ord:=by
     apply ext_getElem
     · simp
     · intro idx h1 h2;simp only [getElem_ofFn];exact hry_eq ⟨idx,by simpa using h1⟩
   rw [hfn,hBord_ms]
 · rw [hfz,hC_eq]
   have hZ_ms:((List.replicate (2 * m) 3 ++ List.replicate a 2 ++ List.replicate b 3:List ℕ):Multiset ℕ) =
       Multiset.replicate a 2+Multiset.replicate (2 * m+b) 3:=by
     simp only [← coe_add,coe_replicate];rw [add_right_comm,← replicate_add,add_comm]
   rw [hZ_ms]
   have hb_c3:(2 * m+b)+((p - B.card)+(q - B.card))=C.count 3:=by
     clear * - hBC_pq hC_cs hBp hpq hBcard_eq hc2_le;omega
   rw [add_assoc,← replicate_add,hb_c3]

private lemma _aS {d p q s : ℕ} {B C E B_rem:Multiset ℕ}
   (hp4:4≤ p) (hpqs:p+q+s=d) (hB:Branch d B) (hC:Branch d C)
   (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (_hC3 : ∀ y ∈ C,y≤ 3)
   (hvC:3 ∈ C)
   (hB_sp:E+B_rem=B) (hE_card:E.card=p) (hBrem_ne:B_rem≠ 0)
   (hE_ev : ∀ x ∈ E,Even x) (hE_sum:E.sum≤ 2 * C.count 2+2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hE_ge2 : ∀ x ∈ E,2≤ x:=fun x hx =>
   hB2 x (by rw [← hB_sp];exact mem_add.mpr (Or.inl hx))
 have hBrem_ge2 : ∀ x ∈ B_rem,2≤ x:=fun x hx =>
   hB2 x (by rw [← hB_sp];exact mem_add.mpr (Or.inr hx))
 let Le:=E.sort (· ≤ ·)
 have hLe_len:Le.length=p:=by rw [length_sort,hE_card]
 have hLe_ms:(Le:Multiset ℕ)=E:=sort_eq _ _;let r2:Fin p→ ℕ := fun i => (Le[i.val]'(hLe_len.symm ▸ i.isLt) - 2) / 2;let r1:Fin p→ ℕ := fun _ => 0
 have hr2_eq : ∀ i:Fin p,2+(r1 i+r2 i) * 2=Le[i.val]'(hLe_len.symm ▸ i.isLt):=by
   intro i;dsimp only [r1,r2]
   have hmem:Le[i.val]'(hLe_len.symm ▸ i.isLt) ∈ E:=by
     rw [← hLe_ms];exact mem_coe.mpr (getElem_mem _)
   rcases hE_ev _ hmem with ⟨t,ht⟩;have hge:=hE_ge2 _ hmem;omega
 set R : ℕ := ∑ i:Fin p,r2 i with hR_def
 have hE_sum_eq:2 * p+2 * R=E.sum:=by
   have h1:(∑ i:Fin p,(2+(r1 i+r2 i) * 2)) = ∑ i:Fin p,Le[i.val]'(hLe_len.symm ▸ i.isLt) :=
     sum_congr rfl (fun i _ => hr2_eq i)
   simp only [r1,zero_add,Finset.sum_add_distrib,Finset.sum_const,card_univ,
     Fintype.card_fin,smul_eq_mul,← Finset.sum_mul] at h1
   have h2 : ∑ i:Fin p,Le[i.val]'(hLe_len.symm ▸ i.isLt)=E.sum:=by
     rw [← sum_ofFn,← Multiset.sum_coe]
     have hof:ofFn (fun i:Fin p => Le[i.val]'(hLe_len.symm ▸ i.isLt))=Le:=by
       apply ext_getElem
       · simp [hLe_len]
       · intro idx h1' h2';simp
     rw [hof,hLe_ms]
   rw [h2] at h1;clear * - h1 hR_def;omega

 rcases _bx p (by omega) with
   ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 have hY0_eq:fullCycleType y0=ofList (ofFn (fun _:Fin p => 2))+0:=by
   rw [hfy0,add_zero,List.ofFn_const,coe_replicate]
 have hZ0_eq:fullCycleType z0=ofList (ofFn (fun _:Fin p => 2))+0:=by
   rw [hfz0,add_zero,List.ofFn_const,coe_replicate]
 have hy0' : ∀ i:Fin p,oL y0 (uE0 i)=2 ∧
     oL y0 (uO0 ⟨(i.val+p - 1) % p,Nat.mod_lt _ (by omega)⟩)=2 ∧
     y0.SameCycle (uE0 i) (uO0 ⟨(i.val+p - 1) % p,Nat.mod_lt _ (by omega)⟩):=by
   intro i
   let j:Fin p:=⟨(i.val+p - 1) % p,Nat.mod_lt _ (by omega)⟩
   have hj_succ:(j.val+1) % p=i.val:=by
     dsimp only [j];have hi:=i.isLt
     by_cases h0:i.val=0
     · have hm1:(p - 1) % p=p - 1:=Nat.mod_eq_of_lt (by clear * - hp4;omega)
       rw [h0,zero_add,hm1,show p - 1+1=p by clear * - hp4;omega,Nat.mod_self]
     · have hmod:(i.val+p - 1) % p=i.val - 1:=by
         rw [show i.val+p - 1=(i.val - 1)+p by clear * - h0 hp4;omega,
           Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - h0 hi;omega)]
       rw [hmod,show i.val - 1+1=i.val by clear * - h0;omega,Nat.mod_eq_of_lt hi]
   have hsc:=(hy0 j).2.2
   have heq:(⟨(j.val+1) % p,Nat.mod_lt _ (by omega)⟩:Fin p)=i:=Fin.ext hj_succ
   rw [heq] at hsc;exact ⟨(hy0 i).1,(hy0 j).2.1,hsc⟩
 rcases _aK (k:=p) (D:=2 * p) (f1:=p) (f2:=p) (s:=0) (m:=2)
     (by clear * - hp4;omega) (by decide) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0 hY0_eq hZ0_eq hy0' hz0 hx0 hyd0 hzd0 hxsc0 r1 r2 with
   ⟨x1,y1,z1,uE1,uO1,hxyz1,htr1,hfx1,hfy1,hfz1,_,hz1,hx1,_,_,_⟩
 have hT1_zero : ∑ i:Fin p,r1 i=0:=by simp [r1]
 have hfx1':fullCycleType x1=p::ₘ(p+R)::ₘMultiset.replicate R 1:=by
   simpa [hT1_zero,hR_def] using hfx1
 have hfy1':fullCycleType y1=E:=by
   rw [hfy1,add_zero]
   have hof:ofFn (fun i:Fin p => 2+(r1 i+r2 i) * 2)=Le:=by
     apply ext_getElem
     · simp [hLe_len]
     · intro idx h1 h2;simp only [getElem_ofFn];exact hr2_eq ⟨idx,by simpa using h1⟩
   rw [hof,hLe_ms]
 have hfz1':fullCycleType z1=2::ₘMultiset.replicate (p+R - 1) 2:=by
   rw [hfz1,add_zero,hT1_zero,zero_add,← hR_def,List.ofFn_const,coe_replicate,
     ← replicate_add]
   conv_lhs => rw [show p+R=(p+R - 1)+1 by clear * - hp4;omega,replicate_succ]
 have hpR_le:p+R - 1≤ C.count 2:=by clear * - hE_sum hE_sum_eq hp4;omega
 have hC_er3_cnt2:(C.erase 3).count 2=C.count 2:=Multiset.count_erase_of_ne (by decide) C
 rcases _bj (m:=C.erase 3) (v:=2) (k:=p+R - 1) (by rw [hC_er3_cnt2];exact hpR_le) with
   ⟨C_rem,hCer3_eq⟩
 have hC_decomp:C=3::ₘ(Multiset.replicate (p+R - 1) 2+C_rem):=by
   rw [← hCer3_eq,cons_erase hvC]
 have hCrem_ge2 : ∀ y ∈ C_rem,2≤ y:=fun y hy =>
   hC2 y (by rw [hC_decomp];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hBrem_sum:B_rem.sum=1+C_rem.sum:=by
   have hBs:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
   have hCs:3+((p+R - 1) * 2+C_rem.sum)=d:=by
     have h:=congrArg Multiset.sum hC_decomp;rw [hC.2.1,sum_cons,sum_add,sum_replicate,smul_eq_mul] at h;exact h.symm
   clear * - hBs hCs hE_sum_eq hp4;omega
 have hmt:_g B_rem.sum B_rem (1::ₘC_rem) :=
   _aj hBrem_ne hBrem_ge2 hCrem_ge2 hBrem_sum
 let i0:Fin p:=⟨0,by clear * - hp4;omega⟩
 have hzu0:oL z1 (uE1 i0)=2:=(hz1 i0).1
 have hxu0:oL x1 (y1 (uE1 i0))=p+R:=by
   have:=(hx1 i0).2.1;simpa [hT1_zero,← hR_def] using this
 rcases _Q x1 y1 z1 (uE1 i0) hxyz1 htr1 hfx1' hfy1' hfz1' hzu0 hxu0 hmt with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hd_cast:2 * p+((∑ i:Fin p,r1 i)+(∑ i:Fin p,r2 i)) * 2+B_rem.sum=d:=by
   have hBs:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
   rw [hT1_zero,← hR_def];clear * - hBs hE_sum_eq;omega
 have hq_eq:(p+R)+(B_rem.card+C_rem.card)=q:=by
   have hBc:p+B_rem.card=B.card:=by
     have:=congrArg Multiset.card hB_sp;rw [card_add,hE_card] at this;exact this
   have hCc:1+((p+R - 1)+C_rem.card)=C.card:=by
     have h:=congrArg Multiset.card hC_decomp;rw [card_cons,card_add,card_replicate] at h;clear * - h;omega
   clear * - hBc hCc hBC_pq hp4;omega
 have hs_eq:R+(B_rem.sum - (B_rem.card+C_rem.card))=s:=by
   have h1:=_a hBrem_ge2;have h2:=_a hCrem_ge2
   have hd_r:2 * p+R * 2+B_rem.sum=d:=by
     have hBs:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
     clear * - hBs hE_sum_eq;omega
   clear * - h1 h2 hBrem_sum hq_eq hd_r hpqs;omega
 refine _a1 hd_cast ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hq_eq,hs_eq]
 · rw [hfy2,hB_sp]
 · rw [hfz2,hC_decomp]

private lemma _bG {d p q s k_cyc : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hk2:2≤ k_cyc) (hpqs:p+q+s=d)
   (hB_eq:B=Multiset.replicate k_cyc 3+(B1+B2))
   (hC_eq:C=Multiset.replicate k_cyc 3+(C1+C2))
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hB_sum:B.sum=d)
   (hcard1:k_cyc+(B1.card+C1.card)=p)
   (hcard2:k_cyc+(B2.card+C2.card)=q)
   (hC1_ne:C1≠ 0) (hB2_ne:B2≠ 0)
   (hsum1:1+B1.sum=C1.sum) (hsum2:B2.sum=1+C2.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl hx))))
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hx))))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl hy))))
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hy))))
 let L:List ℕ := 2 :: List.replicate (k_cyc - 1) 3
 have hL_len:L.length=k_cyc:=by simp [L];omega
 have hL_sum:L.sum=3 * k_cyc - 1:=by
   dsimp only [L];simp only [List.sum_cons,List.sum_replicate,smul_eq_mul];clear * - hk2;omega
 have hL2 : ∀ x ∈ L,2≤ x:=fun x hx => by
   rcases List.mem_cons.mp hx with rfl | h
   · omega
   · rw [List.mem_replicate] at h;omega
 rcases _bL L (by rw [hL_len];exact hk2) hL2 with
   ⟨x0,y0,z0,uE,uO,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,_,_,hxsc0⟩
 have hfx0':fullCycleType x0=k_cyc::ₘk_cyc::ₘMultiset.replicate (k_cyc - 1) 1:=by
   rw [hfx0,hL_len,hL_sum];congr 3;omega
 have hfy0':fullCycleType y0=2::ₘMultiset.replicate (k_cyc - 1) 3:=by
   rw [hfy0];dsimp only [L];rw [_O,coe_replicate]
 have hfz0':fullCycleType z0=2::ₘMultiset.replicate (k_cyc - 1) 3:=by
   rw [hfz0];dsimp only [L];rw [_O,coe_replicate]
 let i0:Fin L.length:=⟨0,by rw [hL_len];omega⟩
 let j_pred:Fin L.length:=⟨(0+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩
 have hy_uO:oL y0 (uO j_pred)=2:=(hy0 i0).2.1
 have hx_uO:oL x0 (y0 (uO j_pred))=k_cyc:=by rw [← hL_len];exact (hx0 j_pred).1
 have hmt1:_g C1.sum (1::ₘB1) C1 :=
   _B hC1_ne hB1_ge2 hC1_ge2 hsum1
 have hmt2:_g B2.sum B2 (1::ₘC2) :=
   _aj hB2_ne hB2_ge2 hC2_ge2 hsum2
 rcases _A x0 y0 z0 (uO j_pred) hxyz0 htr0 hfx0' hfy0' hfz0'
     hy_uO hx_uO hmt1 with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,_,_,hx_oth1,_,_,hz_eq1,_⟩
 have hfx1':fullCycleType x1=p::ₘk_cyc ::ₘ
     Multiset.replicate ((k_cyc - 1)+(C1.sum - (B1.card+C1.card))) 1:=by
   rw [hfx1,hcard1,cons_swap]
 have hfz1':fullCycleType z1=2::ₘ(Multiset.replicate (k_cyc - 1) 3+C1):=by
   rw [hfz1,cons_add]
 have hzuE0:oL z1 (finSumFinEquiv (Sum.inl (uE i0)))=2 :=
   (hz_eq1 (uE i0)).trans (hz0 i0).1
 have hxuE0:oL x1 (y1 (finSumFinEquiv (Sum.inl (uE i0))))=k_cyc:=by
   have hnot : ¬ x0.SameCycle (y0 (uO j_pred)) (y0 (uE i0)):=fun hsc =>
     (hx0 i0).2.2 ((hxsc0 i0 j_pred).1.trans hsc)
   exact ((hx_oth1 (uE i0) hnot).1.trans (hx0 i0).2.1).trans hL_len
 rcases _Q x1 y1 z1 (finSumFinEquiv (Sum.inl (uE i0)))
     hxyz1 htr1 hfx1' hfy1 hfz1' hzuE0 hxuE0 hmt2 with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hd_cast:L.sum+C1.sum+B2.sum=d:=by
   have hBs:k_cyc * 3+(B1.sum+B2.sum)=d:=by
     have h:=congrArg Multiset.sum hB_eq;simp only [hB_sum,sum_add,sum_replicate,smul_eq_mul] at h;exact h.symm
   clear * - hBs hL_sum hsum1 hk2;omega
 have h1c:B1.card+C1.card≤ C1.sum:=by
   have h1b:=_a hB1_ge2;have h1c':=_a hC1_ge2;clear * - h1b h1c' hsum1;omega
 have h2c:B2.card+C2.card≤ B2.sum:=by
   have h2b:=_a hB2_ge2;have h2c':=_a hC2_ge2;clear * - h2b h2c' hsum2;omega
 have hs_eq:(k_cyc - 1)+(C1.sum - (B1.card+C1.card))+(B2.sum - (B2.card+C2.card))=s:=by
   clear * - hd_cast hL_sum hcard1 hcard2 hpqs h1c h2c hk2;omega
 have hrep_k:3::ₘMultiset.replicate (k_cyc - 1) 3=Multiset.replicate k_cyc 3:=by
   conv_rhs => rw [show k_cyc=(k_cyc - 1)+1 by omega,replicate_succ]
 refine _a1 hd_cast ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard2,hs_eq]
 · rw [hfy2,hB_eq,← hrep_k];simp only [cons_add];abel
 · rw [hfz2,hC_eq,← hrep_k];simp only [cons_add];abel

private lemma _bS : ∀ i:Fin ([2,4,3,3]:List ℕ).length,
   let Qprev : ℤ := ∑ j:Fin ([2,4,3,3]:List ℕ).length,
     if j.val < i.val then (([3,3,3,3]:List ℕ)[j.val]'(j.isLt) : ℤ) - (([2,4,3,3]:List ℕ)[j.val] : ℤ) else 0
   let Qcur : ℤ := Qprev+((([3,3,3,3]:List ℕ)[i.val]'(i.isLt) : ℤ) - (([2,4,3,3]:List ℕ)[i.val] : ℤ))
   0≤ (0 : ℤ)+Qcur∧(0 : ℤ)+Qprev≤ (([2,4,3,3]:List ℕ)[i.val] : ℤ) - 2:=by
 intro i;fin_cases i <;> decide

private lemma _by {d p q s w1 w2 d1 d2 : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hpqs:p+q+s=d) (hd_eq:12+d1+d2=d)
   (hB_eq:B=2::ₘ4::ₘ(3+w1)::ₘ(3+w2)::ₘ(B1+B2))
   (hC_eq:C=3::ₘ3::ₘ3::ₘ3::ₘ(C1+C2))
   (hcard1:4+(B1.card+C1.card)=p) (hcard2:4+(B2.card+C2.card)=q)
   (h1_le:B1.card+C1.card≤ d1) (h2_le:B2.card+C2.card≤ d2)
   (ht1:_g d1 (w1::ₘB1) C1)
   (ht2:_g d2 (w2::ₘB2) C2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let Y:List ℕ := [2,4,3,3];let Z:List ℕ := [3,3,3,3]
 rcases _aV Y Z (by decide) rfl (by decide) (by decide) rfl 0 le_rfl _bS with
   ⟨x0,y0,z0,uE,uO,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,_,hx0,hyd0,_,hxsc0⟩
 have hfx0':fullCycleType x0=4::ₘ4::ₘMultiset.replicate 4 1:=by simpa [Y] using hfx0
 have hfy0':fullCycleType y0=3::ₘ2::ₘ4::ₘ{3}:=by
   rw [hfy0];dsimp only [Y];simp only [_O,Multiset.coe_nil];rw [cons_swap 4 3,cons_swap 2 3];rfl
 have hfz0':fullCycleType z0=3::ₘ3::ₘ3::ₘ{3}:=by
   rw [hfz0];dsimp only [Z];simp only [_O,Multiset.coe_nil];rfl
 have hy0_2:=hy0 ⟨2,by decide⟩
 have hidx1:(⟨(2+Y.length - 1) % Y.length,by decide⟩:Fin Y.length)=⟨1,by decide⟩:=by decide
 have hy_uO1:oL y0 (uO ⟨1,by decide⟩)=3:=by
   have h:=hy0_2.2.1;rw [hidx1] at h;exact h
 have hsc_21:y0.SameCycle (uE ⟨2,by decide⟩) (uO ⟨1,by decide⟩):=by
   have h:=hy0_2.2.2;rw [hidx1] at h;exact h
 have hx_uO1:oL x0 (y0 (uO ⟨1,by decide⟩))=4:=(hx0 ⟨1,by decide⟩).1
 rcases _A x0 y0 z0 (uO ⟨1,by decide⟩) hxyz0 htr0 hfx0' hfy0' hfz0' hy_uO1 hx_uO1 ht1 with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hy_oth1,_,hx_oth1,_,_,_,_⟩
 have hfx1':fullCycleType x1=p::ₘ4::ₘMultiset.replicate (4+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,hcard1,cons_swap]
 have hfy1':fullCycleType y1=3::ₘ(2::ₘ4::ₘ(3+w1)::ₘB1):=by
   rw [hfy1];simp only [cons_add,singleton_add]
   rw [cons_swap (3+w1) 2,cons_swap (3+w1) 4,cons_swap (3+w1) 3,
     cons_swap 4 3,cons_swap 2 3]
 have hy_uE3:oL y1 (finSumFinEquiv (Sum.inl (uE ⟨3,by decide⟩)))=3:=by
   have hnot : ¬ y0.SameCycle (uO ⟨1,by decide⟩) (uE ⟨3,by decide⟩):=fun hsc =>
     hyd0 ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (hsc_21.trans hsc)
   exact (hy_oth1 (uE ⟨3,by decide⟩) hnot).trans (hy0 ⟨3,by decide⟩).1
 have hx_uE3:oL x1 (y1 (finSumFinEquiv (Sum.inl (uE ⟨3,by decide⟩))))=4:=by
   have hnot : ¬ x0.SameCycle (y0 (uO ⟨1,by decide⟩)) (y0 (uE ⟨3,by decide⟩)):=fun hsc =>
     (hx0 ⟨3,by decide⟩).2.2 ((hxsc0 ⟨3,by decide⟩ ⟨1,by decide⟩).1.trans hsc)
   exact (hx_oth1 (uE ⟨3,by decide⟩) hnot).1.trans (hx0 ⟨3,by decide⟩).2.1
 rcases _A x1 y1 z1 (finSumFinEquiv (Sum.inl (uE ⟨3,by decide⟩)))
     hxyz1 htr1 hfx1' hfy1' hfz1 hy_uE3 hx_uE3 ht2 with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hd_eq':Y.sum+d1+d2=d:=hd_eq;refine _a1 hd_eq' ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard2]
   have hs_eq:4+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hd_eq hpqs hcard1 hcard2 h1_le h2_le;omega
   rw [hs_eq]
 · rw [hfy2,hB_eq];simp only [cons_add];rw [cons_swap (3+w2) 2,cons_swap (3+w2) 4,cons_swap (3+w2) (3+w1)]
 · rw [hfz2,hC_eq];simp only [cons_add,singleton_add]

private lemma _bJ {B:Multiset ℕ} (hB2 : ∀ x ∈ B,2≤ x) (hB4 : ∀ x ∈ B,x≤ 4) :
   B=Multiset.replicate (B.count 4) 4+Multiset.replicate (B.count 3) 3 +
     Multiset.replicate (B.count 2) 2:=by
 rw [Multiset.ext];intro a;simp only [count_add,count_replicate]
 by_cases h4:a=4
 · subst h4;simp
 · by_cases h3:a=3
   · subst h3;simp
   · by_cases h2:a=2
     · subst h2;simp
     · simp only [if_neg (Ne.symm h4),if_neg (Ne.symm h3),if_neg (Ne.symm h2),add_zero]
       exact count_eq_zero.mpr (fun ha => by have:=hB2 a ha;have:=hB4 a ha;omega)

private lemma _a2 {α : Type*} (p : α → Prop) [DecidablePred p] (n : ℕ) (a : α) :
   (Multiset.replicate n a).filter p=if p a then Multiset.replicate n a else 0:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [replicate_succ,Multiset.filter_cons,ih]
   split_ifs <;> simp

private lemma _bm {d p q s y1 z0 z1 : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hy1:2≤ y1) (hz0:2≤ z0) (hz1:2≤ z1) (hsum0:2+y1=z0+z1)
   (hpqs:p+q+s=d) (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hB_eq:B=4::ₘy1::ₘ(B1+B2)) (hC_eq:C=z0::ₘz1::ₘ(C1+C2))
   (hcard1:2+(B1.card+C1.card)=p) (hcard2:2+(B2.card+C2.card)=q)
   (hbal1:1+B1.sum=C1.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hx))))
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx))))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy))))
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy))))
 have hbal2:1+B2.sum=C2.sum:=by
   have hb:4+(y1+(B1.sum+B2.sum))=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB_sum,sum_cons,sum_add] using h.symm
   have hc:z0+(z1+(C1.sum+C2.sum))=d:=by
     have h:=congrArg Multiset.sum hC_eq;simpa [hC_sum,sum_cons,sum_add] using h.symm
   clear * - hb hc hsum0 hbal1;omega
 have hC1_ne:C1≠ 0:=by intro h0;subst h0;simp at hbal1
 have hC2_ne:C2≠ 0:=by intro h0;subst h0;simp at hbal2
 have hd12:2+y1+C1.sum+C2.sum=d:=by
   have hc:z0+(z1+(C1.sum+C2.sum))=d:=by
     have h:=congrArg Multiset.sum hC_eq;simpa [hC_sum,sum_cons,sum_add] using h.symm
   clear * - hc hsum0;omega
 have h1_le:B1.card+C1.card≤ C1.sum:=by
   have h1:=_a hB1_ge2;have h2:=_a hC1_ge2;clear * - h1 h2 hbal1;omega
 have h2_le:B2.card+C2.card≤ C2.sum:=by
   have h1:=_a hB2_ge2;have h2:=_a hC2_ge2;clear * - h1 h2 hbal2;omega
 exact _bO (y0:=2) (y1:=y1) (z0:=z0) (z1:=z1) (w1:=1) (w2:=1)
   (d1:=C1.sum) (d2:=C2.sum) (by decide) hy1 hz0 hz1 hsum0 hpqs hd12 hB_eq hC_eq
   hcard1 hcard2 h1_le h2_le
   (_B hC1_ne hB1_ge2 hC1_ge2 hbal1)
   (_B hC2_ne hB2_ge2 hC2_ge2 hbal2)

private lemma _az {d p q s b4 b3 b2 c3 c2 x4 x3 x2 e3 e2 : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hp4:4≤ p) (hpq:p≤ q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hb4:1≤ b4) (hc2:1≤ c2)
   (hx4:x4≤ b4 - 1) (hx3:x3≤ b3) (hx2:x2≤ b2)
   (he3:e3≤ c3) (he2:e2≤ c2 - 1)
   (hcard:x4+x3+x2+e3+e2+1=p)
   (hbal:3 * e3+2 * e2=4 * x4+3 * x3+2 * x2+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let B1:=Multiset.replicate x4 4+Multiset.replicate x3 3+Multiset.replicate x2 2;let B2:=Multiset.replicate (b4 - 1 - x4) 4+Multiset.replicate (b3 - x3) 3+Multiset.replicate (b2 - x2) 2;let C1:=Multiset.replicate e3 3+Multiset.replicate e2 2;let C2:=Multiset.replicate (c3 - e3) 3+Multiset.replicate (c2 - 1 - e2) 2
 have hB_sp:B=4::ₘ(B1+B2):=by
   rw [hB_eq];dsimp only [B1,B2]
   have h4:b4=1+(x4+(b4 - 1 - x4)):=by clear * - hb4 hx4;omega
   have h3:b3=x3+(b3 - x3):=by clear * - hx3;omega
   have h2:b2=x2+(b2 - x2):=by clear * - hx2;omega
   conv_lhs => rw [h4,h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,cons_add]
   congr 1;abel
 have hC_sp:C=2::ₘ(C1+C2):=by
   rw [hC_eq];dsimp only [C1,C2]
   have h3:c3=e3+(c3 - e3):=by clear * - he3;omega
   have h2:c2=1+(e2+(c2 - 1 - e2)):=by clear * - hc2 he2;omega
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,
     add_cons]
   congr 1;abel
 have hcard1:B1.card+C1.card+1=p:=by
   dsimp only [B1,C1];simp only [card_add,card_replicate];clear * - hcard;omega
 have hcard2:B2.card+C2.card+1=q:=by
   have hBc:B.card=B1.card+B2.card+1:=by
     have h:=congrArg Multiset.card hB_sp;simpa [card_cons,card_add] using h
   have hCc:C.card=C1.card+C2.card+1:=by
     have h:=congrArg Multiset.card hC_sp;simpa [card_cons,card_add] using h
   clear * - hBc hCc hBC_pq hcard1;omega
 have hB1s:B1.sum=4 * x4+3 * x3+2 * x2:=by
   dsimp only [B1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 have hC1s:C1.sum=3 * e3+2 * e2:=by
   dsimp only [C1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 exact _bQ hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp hC_sp
   hcard1 hcard2 (by clear * - hB1s hC1s hbal;omega) (by clear * - hB1s hC1s hbal;omega)
   (Or.inr (Or.inr (Or.inl (by clear * - hB1s hC1s hbal;omega))))
   (Or.inr (Or.inr (Or.inl (by clear * - hB1s hC1s hbal;omega))))

private lemma _o {d p q s b4 b3 b2 c3 c2 x4 x3 x2 e3 e2 : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hp4:4≤ p) (hpq:p≤ q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hb4:1≤ b4) (hc3:1≤ c3)
   (hx4:x4≤ b4 - 1) (hx3:x3≤ b3) (hx2:x2≤ b2)
   (he3:e3≤ c3 - 1) (he2:e2≤ c2)
   (hcard:x4+x3+x2+e3+e2+1=p)
   (hlo:(-1 : ℤ)≤ (3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ))
   (hhi:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)≤ 2)
   (htie1:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)≠ 0 ∨
     (1≤ x2∧1≤ e3)∨(1≤ x3∧1≤ e2))
   (htie2:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)≠ 1 ∨
     (x2 < b2∧e3 < c3 - 1)∨(x3 < b3∧e2 < c2))
   (hcop1:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)≤ 1∨1≤ x3∨1≤ e3)
   (hcop2:0≤ (3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)∨x3 < b3∨e3 < c3 - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let B1:=Multiset.replicate x4 4+Multiset.replicate x3 3+Multiset.replicate x2 2;let B2:=Multiset.replicate (b4 - 1 - x4) 4+Multiset.replicate (b3 - x3) 3+Multiset.replicate (b2 - x2) 2;let C1:=Multiset.replicate e3 3+Multiset.replicate e2 2;let C2:=Multiset.replicate (c3 - 1 - e3) 3+Multiset.replicate (c2 - e2) 2
 have hB_sp:B=4::ₘ(B1+B2):=by
   rw [hB_eq];dsimp only [B1,B2]
   have h4:b4=1+(x4+(b4 - 1 - x4)):=by clear * - hb4 hx4;omega
   have h3:b3=x3+(b3 - x3):=by clear * - hx3;omega
   have h2:b2=x2+(b2 - x2):=by clear * - hx2;omega
   conv_lhs => rw [h4,h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,cons_add]
   congr 1;abel
 have hC_sp:C=3::ₘ(C1+C2):=by
   rw [hC_eq];dsimp only [C1,C2]
   have h3:c3=1+(e3+(c3 - 1 - e3)):=by clear * - hc3 he3;omega
   have h2:c2=e2+(c2 - e2):=by clear * - he2;omega
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,cons_add]
   congr 1;abel
 have hcard1:B1.card+C1.card+1=p:=by
   dsimp only [B1,C1];simp only [card_add,card_replicate];clear * - hcard;omega
 have hcard2:B2.card+C2.card+1=q:=by
   have hBc:B.card=B1.card+B2.card+1:=by
     have h:=congrArg Multiset.card hB_sp;simpa [card_cons,card_add] using h
   have hCc:C.card=C1.card+C2.card+1:=by
     have h:=congrArg Multiset.card hC_sp;simpa [card_cons,card_add] using h
   clear * - hBc hCc hBC_pq hcard1;omega
 have hB1s:B1.sum=4 * x4+3 * x3+2 * x2:=by
   dsimp only [B1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 have hC1s:C1.sum=3 * e3+2 * e2:=by
   dsimp only [C1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ):=by
   rw [hB1s,hC1s];push_cast;ring
 have h2B1:1≤ x2→ 2 ∈ B1:=fun h => by
   dsimp only [B1];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 have h3B1:1≤ x3→ 3 ∈ B1:=fun h => by
   dsimp only [B1];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))))
 have h3C1:1≤ e3→ 3 ∈ C1:=fun h => by
   dsimp only [C1];exact mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 have h2C1:1≤ e2→ 2 ∈ C1:=fun h => by
   dsimp only [C1];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 have h2B2:x2 < b2→ 2 ∈ B2:=fun h => by
   dsimp only [B2];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 have h3B2:x3 < b3→ 3 ∈ B2:=fun h => by
   dsimp only [B2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))))
 have h3C2:e3 < c3 - 1→ 3 ∈ C2:=fun h => by
   dsimp only [C2];exact mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 have h2C2:e2 < c2→ 2 ∈ C2:=fun h => by
   dsimp only [C2];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - h;omega,rfl⟩))
 refine _bR hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp hC_sp
   hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi) ?_ ?_ ?_ ?_
 · rw [hΔ_eq];rcases htie1 with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact Or.inl h
   · exact Or.inr (Or.inl ⟨h2B1 h1,h3C1 h2⟩)
   · exact Or.inr (Or.inr ⟨h3B1 h1,h2C1 h2⟩)
 · rw [hΔ_eq];rcases htie2 with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact Or.inl (by clear * - h;omega)
   · exact Or.inr (Or.inl ⟨h2B2 h1,h3C2 h2⟩)
   · exact Or.inr (Or.inr ⟨h3B2 h1,h2C2 h2⟩)
 · rw [hΔ_eq];rcases hcop1 with h | h | h
   · exact Or.inr (Or.inr (Or.inl h))
   · by_cases h2:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)=2
     · refine Or.inr (Or.inr (Or.inr ⟨2,3,?_,?_,by decide⟩))
       · rw [h2];exact mem_cons_self 2 _
       · exact mem_cons_of_mem (mem_add.mpr (Or.inl (h3B1 h)))
     · exact Or.inr (Or.inr (Or.inl (by clear * - hhi h2;omega)))
   · by_cases h2:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ)=2
     · refine Or.inr (Or.inr (Or.inr ⟨2,3,?_,?_,by decide⟩))
       · rw [h2];exact mem_cons_self 2 _
       · exact mem_cons_of_mem (mem_add.mpr (Or.inr (h3C1 h)))
     · exact Or.inr (Or.inr (Or.inl (by clear * - hhi h2;omega)))
 · rw [hΔ_eq];rcases hcop2 with h | h | h
   · exact Or.inr (Or.inr (Or.inl (by clear * - h;omega)))
   · by_cases hm1:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ) = -1
     · refine Or.inr (Or.inr (Or.inr ⟨2,3,?_,?_,by decide⟩))
       · rw [hm1];exact mem_cons_self 2 _
       · exact mem_cons_of_mem (mem_add.mpr (Or.inl (h3B2 h)))
     · exact Or.inr (Or.inr (Or.inl (by clear * - hlo hm1;omega)))
   · by_cases hm1:(3 * e3+2 * e2 : ℤ) - (4 * x4+3 * x3+2 * x2 : ℤ) = -1
     · refine Or.inr (Or.inr (Or.inr ⟨2,3,?_,?_,by decide⟩))
       · rw [hm1];exact mem_cons_self 2 _
       · exact mem_cons_of_mem (mem_add.mpr (Or.inr (h3C2 h)))
     · exact Or.inr (Or.inr (Or.inl (by clear * - hlo hm1;omega)))

private lemma _aJ {d p q s b4 b3 b2 c3 c2 x4 x3 x2 e3 e2 : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hb4:2≤ b4) (hc3:2≤ c3)
   (hx4:x4≤ b4 - 2) (hx3:x3≤ b3) (hx2:x2≤ b2)
   (he3:e3≤ c3 - 2) (he2:e2≤ c2)
   (hcard:x4+x3+x2+e3+e2+2=p)
   (hbal:3 * e3+2 * e2=4 * x4+3 * x3+2 * x2+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let B1:=Multiset.replicate x4 4+Multiset.replicate x3 3+Multiset.replicate x2 2;let B2:=Multiset.replicate (b4 - 2 - x4) 4+Multiset.replicate (b3 - x3) 3+Multiset.replicate (b2 - x2) 2;let C1:=Multiset.replicate e3 3+Multiset.replicate e2 2;let C2:=Multiset.replicate (c3 - 2 - e3) 3+Multiset.replicate (c2 - e2) 2
 have hB_sp:B=4::ₘ4::ₘ(B1+B2):=by
   rw [hB_eq];dsimp only [B1,B2]
   have h4:b4=1+1+(x4+(b4 - 2 - x4)):=by clear * - hb4 hx4;omega
   have h3:b3=x3+(b3 - x3):=by clear * - hx3;omega
   have h2:b2=x2+(b2 - x2):=by clear * - hx2;omega
   conv_lhs => rw [h4,h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,cons_add]
   congr 1;congr 1;abel
 have hC_sp:C=3::ₘ3::ₘ(C1+C2):=by
   rw [hC_eq];dsimp only [C1,C2]
   have h3:c3=1+1+(e3+(c3 - 2 - e3)):=by clear * - hc3 he3;omega
   have h2:c2=e2+(c2 - e2):=by clear * - he2;omega
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,singleton_add,cons_add]
   congr 1;congr 1;abel
 have hcard1:2+(B1.card+C1.card)=p:=by
   dsimp only [B1,C1];simp only [card_add,card_replicate];clear * - hcard;omega
 have hcard2:2+(B2.card+C2.card)=q:=by
   have hBc:B.card=B1.card+B2.card+1+1:=by
     have h:=congrArg Multiset.card hB_sp;simpa [card_cons,card_add] using h
   have hCc:C.card=C1.card+C2.card+1+1:=by
     have h:=congrArg Multiset.card hC_sp;simpa [card_cons,card_add] using h
   clear * - hBc hCc hBC_pq hcard1;omega
 have hB1s:B1.sum=4 * x4+3 * x3+2 * x2:=by
   dsimp only [B1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 have hC1s:C1.sum=3 * e3+2 * e2:=by
   dsimp only [C1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 exact _bm (y1:=4) (z0:=3) (z1:=3) (by decide) (by decide) (by decide) rfl
   hpqs hB_sum hC_sum hB_ge2 hC_ge2 hB_sp hC_sp hcard1 hcard2 (by clear * - hB1s hC1s hbal;omega)

private lemma _at {d p q s b4 b3 b2 c3 c2 x4 x3 x2 e3 e2 : ℕ} {B C:Multiset ℕ}
   (hpqs:p+q+s=d) (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hb4:1≤ b4) (hb3:1≤ b3) (hc3:1≤ c3) (hc2:1≤ c2)
   (hx4:x4≤ b4 - 1) (hx3:x3≤ b3 - 1) (hx2:x2≤ b2)
   (he3:e3≤ c3 - 1) (he2:e2≤ c2 - 1)
   (hcard:x4+x3+x2+e3+e2+2=p)
   (hbal:3 * e3+2 * e2=4 * x4+3 * x3+2 * x2+1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let B1:=Multiset.replicate x4 4+Multiset.replicate x3 3+Multiset.replicate x2 2;let B2:=Multiset.replicate (b4 - 1 - x4) 4+Multiset.replicate (b3 - 1 - x3) 3+Multiset.replicate (b2 - x2) 2;let C1:=Multiset.replicate e3 3+Multiset.replicate e2 2;let C2:=Multiset.replicate (c3 - 1 - e3) 3+Multiset.replicate (c2 - 1 - e2) 2
 have hB_sp:B=4::ₘ3::ₘ(B1+B2):=by
   rw [hB_eq];dsimp only [B1,B2]
   have h4:b4=1+(x4+(b4 - 1 - x4)):=by clear * - hb4 hx4;omega
   have h3:b3=1+(x3+(b3 - 1 - x3)):=by clear * - hb3 hx3;omega
   have h2:b2=x2+(b2 - x2):=by clear * - hx2;omega
   conv_lhs => rw [h4,h3,h2]
   simp only [replicate_add,replicate_one,← singleton_add];abel
 have hC_sp:C=2::ₘ3::ₘ(C1+C2):=by
   rw [hC_eq];dsimp only [C1,C2]
   have h3:c3=1+(e3+(c3 - 1 - e3)):=by clear * - hc3 he3;omega
   have h2:c2=1+(e2+(c2 - 1 - e2)):=by clear * - hc2 he2;omega
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,← singleton_add];abel
 have hcard1:2+(B1.card+C1.card)=p:=by
   dsimp only [B1,C1];simp only [card_add,card_replicate];clear * - hcard;omega
 have hcard2:2+(B2.card+C2.card)=q:=by
   have hBc:B.card=B1.card+B2.card+1+1:=by
     have h:=congrArg Multiset.card hB_sp;simpa [card_cons,card_add] using h
   have hCc:C.card=C1.card+C2.card+1+1:=by
     have h:=congrArg Multiset.card hC_sp;simpa [card_cons,card_add] using h
   clear * - hBc hCc hBC_pq hcard1;omega
 have hB1s:B1.sum=4 * x4+3 * x3+2 * x2:=by
   dsimp only [B1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 have hC1s:C1.sum=3 * e3+2 * e2:=by
   dsimp only [C1];simp only [sum_add,sum_replicate,smul_eq_mul];clear * -;omega
 exact _bm (y1:=3) (z0:=2) (z1:=3) (by decide) (by decide) (by decide) rfl
   hpqs hB_sum hC_sum hB_ge2 hC_ge2 hB_sp hC_sp hcard1 hcard2 (by clear * - hB1s hC1s hbal;omega)

private lemma _bW {d p q s b4 b3 b2 c3 c2 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hs2:2≤ s) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hBcard:B.card=b4+b3+b2) (hCcard:C.card=c3+c2)
   (_hB6:B.card+6≤ d) (hC6:C.card+6≤ d)
   (_hsb:B.card≤ s+2∨C.card≤ s+2)
   (hdB:4 * b4+3 * b3+2 * b2=d) (hdC:3 * c3+2 * c2=d)
   (hb23:b2+b3≤ 1) (hb4_ge3:3≤ b4) (hc2:1≤ c2) (hc3:3≤ c3)
   (hc3_b3:c3=3→ b3=1) (hc2_sm:3 * c2≤ 2 * p - 5)
   (hr_lo:(3 * p) % 7=0∨(3 * p) % 7=1∨(3 * p) % 7=2∨(3 * p) % 7=3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hr_lo with hr | hr | hr | hr
 · set k:=(3 * p - 7) / 7 with hk_def
   by_cases h33:c3=3
   · have hb3_1:b3=1:=hc3_b3 h33
     exact _at hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) (by clear * - hb3_1;omega) (by clear * - hc3;omega) hc2
       (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+5 - 2 * p) (e2:=0)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 h33 hb3_1 hc2_sm;omega)
       (Nat.zero_le _) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 h33 hb3_1 hc2_sm;omega)
       (Nat.zero_le _) (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
   · exact _aJ hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
       (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+5 - 2 * p) (e2:=0)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)
       (Nat.zero_le _) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)
       (Nat.zero_le _) (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
 · set k:=(3 * p - 8) / 7 with hk_def
   by_cases h33:c3=3
   · have hb3_1:b3=1:=hc3_b3 h33
     exact _at hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) (by clear * - hb3_1;omega) (by clear * - hc3;omega) hc2
       (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+5 - 2 * p) (e2:=1)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 h33 hb3_1 hc2 hc2_sm;omega)
       (Nat.zero_le _) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 h33 hb3_1 hc2 hc2_sm;omega)
       (by clear * - hdB hdC h33 hb3_1 hb4_ge3 hb23;omega)
       (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
   · exact _aJ hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
       (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+5 - 2 * p) (e2:=1)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)
       (Nat.zero_le _) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)
       hc2 (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
 · set k:=(3 * p - 2) / 7 with hk_def
   exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
     (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+1 - 2 * p) (e2:=0)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (Nat.zero_le _)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _)
     (by clear * - hp4 hr hk_def;omega)
     (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
     (Or.inl (by clear * - hp4 hr hk_def;omega)) (Or.inl (by clear * - hp4 hr hk_def;omega))
     (Or.inl (by clear * - hp4 hr hk_def;omega))
     (by by_cases h33:c3=3
         · exact Or.inr (Or.inl (by have:=hc3_b3 h33;clear * - this;omega))
         · exact Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)))
 · set k:=(3 * p - 3) / 7 with hk_def
   exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
     (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+1 - 2 * p) (e2:=1)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (Nat.zero_le _)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     hc2
     (by clear * - hp4 hr hk_def;omega)
     (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
     (Or.inl (by clear * - hp4 hr hk_def;omega)) (Or.inl (by clear * - hp4 hr hk_def;omega))
     (Or.inl (by clear * - hp4 hr hk_def;omega))
     (by by_cases h33:c3=3
         · exact Or.inr (Or.inl (by have:=hc3_b3 h33;clear * - this;omega))
         · exact Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 h33 hc2 hc2_sm hs2 hpqs hC6;omega)))

private lemma _bV {d p q s b4 b3 b2 c3 c2 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hs2:2≤ s) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hBcard:B.card=b4+b3+b2) (hCcard:C.card=c3+c2)
   (_hB6:B.card+6≤ d) (hC6:C.card+6≤ d)
   (_hsb:B.card≤ s+2∨C.card≤ s+2)
   (hdB:4 * b4+3 * b3+2 * b2=d) (hdC:3 * c3+2 * c2=d)
   (hb23:b2+b3≤ 1) (hb4_ge3:3≤ b4) (hc2:1≤ c2) (hc3:3≤ c3)
   (hc2_sm:3 * c2≤ 2 * p - 5)
   (hr_hi:(3 * p) % 7=4∨(3 * p) % 7=5∨(3 * p) % 7=6) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hr_hi with hr | hr | hr
 · set k:=(3 * p - 4) / 7 with hk_def
   exact _az hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     (by clear * - hb4_ge3;omega) hc2 (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+3 - 2 * p) (e2:=0)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (Nat.zero_le _)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
 · set k:=(3 * p - 5) / 7 with hk_def
   exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
     (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+4 - 2 * p) (e2:=0)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (Nat.zero_le _)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _)
     (by clear * - hp4 hr hk_def;omega)
     (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
     (Or.inl (by clear * - hp4 hr hk_def;omega)) (Or.inl (by clear * - hp4 hr hk_def;omega))
     (Or.inr (Or.inr (by clear * - hp4 hr hk_def;omega))) (Or.inl (by clear * - hp4 hr hk_def;omega))
 · set k:=(3 * p - 6) / 7 with hk_def
   exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
     (x4:=k) (x3:=0) (x2:=0) (e3:=6 * k+4 - 2 * p) (e2:=1)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     (Nat.zero_le _) (Nat.zero_le _)
     (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr hk_def hb23 hb4_ge3 hc3 hc2 hc2_sm hs2 hpqs hC6;omega)
     hc2
     (by clear * - hp4 hr hk_def;omega)
     (by clear * - hp4 hr hk_def;omega) (by clear * - hp4 hr hk_def;omega)
     (Or.inl (by clear * - hp4 hr hk_def;omega)) (Or.inl (by clear * - hp4 hr hk_def;omega))
     (Or.inr (Or.inr (by clear * - hp4 hr hk_def;omega))) (Or.inl (by clear * - hp4 hr hk_def;omega))

private lemma _c3 {d p q s b4 b3 b2 c3 c2 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hs2:2≤ s) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hBcard:B.card=b4+b3+b2) (hCcard:C.card=c3+c2)
   (hB6:B.card+6≤ d) (hC6:C.card+6≤ d)
   (hsb:B.card≤ s+2∨C.card≤ s+2)
   (hdB:4 * b4+3 * b3+2 * b2=d) (hdC:3 * c3+2 * c2=d)
   (hb23:b2+b3≤ 1) (hb4_ge3:3≤ b4) (hc2:1≤ c2) (hc3:3≤ c3)
   (hc3_b3:c3=3→ b3=1) (hc2_sm:3 * c2≤ 2 * p - 5) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 by_cases hlo:(3 * p) % 7≤ 3
 · exact _bW hp4 hpq hs2 hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     hBcard hCcard hB6 hC6 hsb hdB hdC hb23 hb4_ge3 hc2 hc3 hc3_b3 hc2_sm (by clear * - hlo;omega)
 · exact _bV hp4 hpq hs2 hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     hBcard hCcard hB6 hC6 hsb hdB hdC hb23 hb4_ge3 hc2 hc3 hc2_sm (by clear * - hlo;omega)

private lemma _bv {d p q s b4 b3 b2 c3 c2 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hs2:2≤ s) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hBcard:B.card=b4+b3+b2) (hCcard:C.card=c3+c2)
   (hB4:4≤ B.card) (hB6:B.card+6≤ d) (hC6:C.card+6≤ d)
   (hsb:B.card≤ s+2∨C.card≤ s+2)
   (hdB:4 * b4+3 * b3+2 * b2=d) (hdC:3 * c3+2 * c2=d)
   (hb23:b2+b3≤ 1) (hc2:1≤ c2) (hc3:3≤ c3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hb4_ge3:3≤ b4:=by clear * - hB4 hBcard hb23;omega
 have hc3_b3:c3=3→ b3=1:=by clear * - hdB hdC hb23;omega
 set k0:=p / 3 with hk0_def
 by_cases hR1 :
     (p % 3=0∧2 * k0 - 2≤ c2) ∨
     (p % 3=1∧2 * k0≤ c2) ∨
     (p % 3=2∧2 * k0 - 1≤ c2)
 · rcases hR1 with ⟨hr0,he2⟩ | ⟨hr1,he2⟩ | ⟨hr2,he2⟩
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
       (x4:=k0) (x3:=0) (x2:=0) (e3:=1) (e2:=2 * k0 - 2)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr0 hk0_def hb23 hb4_ge3 hc2 he2;omega)
       (Nat.zero_le _) (Nat.zero_le _) (by clear * - hc3;omega) he2
       (by clear * - hp4 hr0 hk0_def;omega)
       (by clear * - hp4 hr0 hk0_def;omega) (by clear * - hp4 hr0 hk0_def;omega)
       (Or.inl (by clear * - hp4 hr0 hk0_def;omega))
       (Or.inl (by clear * - hp4 hr0 hk0_def;omega))
       (Or.inl (by clear * - hp4 hr0 hk0_def;omega))
       (by by_cases h33:c3=3
           · exact Or.inr (Or.inl (by have:=hc3_b3 h33;clear * - this;omega))
           · exact Or.inr (Or.inr (by clear * - hc3 h33;omega)))
   · exact _az hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       (by clear * - hb4_ge3;omega) hc2 (x4:=k0) (x3:=0) (x2:=0) (e3:=1) (e2:=2 * k0 - 1)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr1 hk0_def hb23 hb4_ge3 hc2 he2;omega)
       (Nat.zero_le _) (Nat.zero_le _) (by clear * - hc3;omega) (by clear * - he2 hc2 hp4 hr1 hk0_def;omega)
       (by clear * - hp4 hr1 hk0_def;omega) (by clear * - hp4 hr1 hk0_def;omega)
   · by_cases h33:c3=3
     · have hb3_1:b3=1:=hc3_b3 h33
       have hc2_ge2:2≤ c2:=by clear * - hdB hdC h33 hb3_1 hb4_ge3 hb23;omega
       exact _at hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
         (by clear * - hb4_ge3;omega) (by clear * - hb3_1;omega) (by clear * - hc3;omega) hc2
         (x4:=k0) (x3:=0) (x2:=0) (e3:=1) (e2:=2 * k0 - 1)
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr2 hk0_def hb23 hb4_ge3 h33 hb3_1;omega)
         (Nat.zero_le _) (Nat.zero_le _) (by clear * - hc3;omega)
         (by clear * - he2 hc2_ge2 hp4 hr2 hk0_def hdB hdC h33 hb3_1 hBcard hCcard hBC_pq hpq;omega)
         (by clear * - hp4 hr2 hk0_def;omega) (by clear * - hp4 hr2 hk0_def;omega)
     · exact _aJ hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
         (by clear * - hb4_ge3;omega) (by clear * - hc3;omega)
         (x4:=k0) (x3:=0) (x2:=0) (e3:=1) (e2:=2 * k0 - 1)
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hr2 hk0_def hb23 hb4_ge3 hc2 he2 h33 hc3;omega)
         (Nat.zero_le _) (Nat.zero_le _) (by clear * - hc3 h33;omega) he2
         (by clear * - hp4 hr2 hk0_def;omega) (by clear * - hp4 hr2 hk0_def;omega)
 · exact _c3 hp4 hpq hs2 hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
     hBcard hCcard hB6 hC6 hsb hdB hdC hb23 hb4_ge3 hc2 hc3 hc3_b3
     (by clear * - hR1 hk0_def hp4;omega)

private lemma _c1 {d p q s b4 b3 c3 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (_hs2:2≤ s) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hBC_pq:B.card+C.card=p+q)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate 0 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate 1 2)
   (hBcard:B.card=b4+b3) (hCcard:C.card=c3+1)
   (hdB:4 * b4+3 * b3=d) (hdC:3 * c3+2=d)
   (hb4:1≤ b4) (hb3:2≤ b3) (hc3:3≤ c3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hb4_ge2:2≤ b4:=by clear * - hdB hdC hb4;omega
 by_cases hbig3:(p - 1) / 2≤ b3
 · by_cases hpar:p % 2=1
   · set t:=(p - 1) / 2 with ht_def
     exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=0) (x3:=t) (x2:=0) (e3:=t - 1) (e2:=1)
       (by omega) (by clear * - hbig3 ht_def;omega) (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge2 hb3 hc3;omega) (by decide)
       (by clear * - hp4 hpar ht_def;omega)
       (by clear * - hp4 hpar ht_def;omega) (by clear * - hp4 hpar ht_def;omega)
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge2 hb3 hc3;omega)))
   · set t:=p / 2 with ht_def
     exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=1) (x3:=t - 2) (x2:=0) (e3:=t) (e2:=0)
       (by clear * - hb4_ge2;omega) (by clear * - hbig3 ht_def hp4 hpar;omega) (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge2 hb3 hc3;omega) (by omega)
       (by clear * - hp4 hpar ht_def;omega)
       (by clear * - hp4 hpar ht_def;omega) (by clear * - hp4 hpar ht_def;omega)
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inr (Or.inr (by clear * - hp4 hpar ht_def;omega)))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
 · set k:=(3 * p - 2+b3) / 7 with hk_def;set jc:=p - 1 - k with hjc_def;set r : ℤ := (3 * (p : ℤ) - 3+(b3 : ℤ)) - 7 * (k : ℤ) with hr_def
   have hr_cases:r = -1∨r=0∨r=1∨r=2∨r=3∨r=4∨r=5:=by
     clear * - hr_def hk_def hp4 hb3;omega
   have hk_ge:b3≤ k:=by clear * - hbig3 hk_def hp4 hb3;omega
   have hk_le:k - b3≤ b4 - 1:=by
     clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def;omega
   rcases hr_cases with hr | hr | hr | hr | hr | hr | hr
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hr hr_def;omega) (by clear * - hk_ge hjc_def hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc - 1) (e2:=1)
       hk_le le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by decide)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)))
   · exact _az hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by decide) (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inr (Or.inl (by omega)))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc - 1) (e2:=1)
       hk_le le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by decide)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inr (Or.inl (by omega)))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (x4:=k - b3+1) (x3:=b3 - 1) (x2:=0) (e3:=jc - 1) (e2:=1)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hr hr_def;omega)
       (by omega) (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hjc_def hr hr_def;omega)
       (by decide)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
       (Or.inr (Or.inl (by omega)))
       (Or.inl (by clear * - hk_ge hjc_def hk_def hp4 hb3 hbig3 hr hr_def;omega))
   · exact _at hpqs hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 (by omega) (by omega) (by decide)
       (x4:=k - b3+1) (x3:=b3 - 1) (x2:=0) (e3:=p - 2 - k) (e2:=0)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hr hr_def;omega)
       le_rfl (by omega)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge2 hb3 hc3 hbig3 hk_def hr hr_def;omega)
       (by omega)
       (by clear * - hk_ge hk_def hp4 hb3 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hk_def hp4 hb3 hbig3 hr hr_def;omega)

private lemma _bw {d p q s b4 b3 c3 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBC_pq:B.card+C.card=p+q)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate 1 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate 0 2)
   (hBcard:B.card=b4+b3+1) (hCcard:C.card=c3)
   (hdB:4 * b4+3 * b3+2=d) (hdC:3 * c3=d)
   (hb4_ge4:4≤ b4) (hc3:4≤ c3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hb4:1≤ b4:=by clear * - hb4_ge4;omega
 have hc3_1:1≤ c3:=by clear * - hc3;omega
 by_cases hbig3:(p - 1) / 2≤ b3
 · by_cases hpar:p % 2=1
   · set t:=(p - 1) / 2 with ht_def
     exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=1) (x3:=t - 1) (x2:=0) (e3:=t) (e2:=0)
       (by clear * - hb4_ge4;omega) (by clear * - hbig3 ht_def;omega) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge4;omega) (Nat.zero_le _)
       (by clear * - hp4 hpar ht_def;omega)
       (by clear * - hp4 hpar ht_def;omega) (by clear * - hp4 hpar ht_def;omega)
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge4;omega)))
   · set t:=p / 2 with ht_def
     exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=1) (x3:=t - 2) (x2:=0) (e3:=t) (e2:=0)
       (by clear * - hb4_ge4;omega) (by clear * - hbig3 ht_def hp4 hpar;omega) (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hpar ht_def hb4_ge4;omega) (Nat.zero_le _)
       (by clear * - hp4 hpar ht_def;omega)
       (by clear * - hp4 hpar ht_def;omega) (by clear * - hp4 hpar ht_def;omega)
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
       (Or.inr (Or.inr (by clear * - hp4 hpar ht_def;omega)))
       (Or.inl (by clear * - hp4 hpar ht_def;omega))
 · set k:=(3 * p - 2+b3) / 7 with hk_def;set jc:=p - 1 - k with hjc_def;set r : ℤ := (3 * (p : ℤ) - 3+(b3 : ℤ)) - 7 * (k : ℤ) with hr_def
   have hr_cases:r = -1∨r=0∨r=1∨r=2∨r=3∨r=4∨r=5:=by
     clear * - hr_def hk_def hp4;omega
   have hk_ge:b3≤ k:=by clear * - hbig3 hk_def hp4;omega
   have hk_le:k - b3≤ b4 - 1:=by
     clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def;omega
   rcases hr_cases with hr | hr | hr | hr | hr | hr | hr
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
       (by clear * - hk_ge hjc_def hk_def hp4 hbig3;omega)
       (by clear * - hk_ge hjc_def hr hr_def;omega) (by clear * - hk_ge hjc_def hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega)))
   · by_cases hk_gt:b3+1≤ k
     · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
         hb4 hc3_1 (x4:=k - 1 - b3) (x3:=b3) (x2:=1) (e3:=jc) (e2:=0)
         (by clear * - hk_le;omega) le_rfl le_rfl
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
         (by clear * - hk_gt hjc_def hk_def hp4 hbig3;omega)
         (by clear * - hk_gt hjc_def hr hr_def;omega) (by clear * - hk_gt hjc_def hr hr_def;omega)
         (Or.inl (by clear * - hk_gt hjc_def hr hr_def;omega))
         (Or.inl (by clear * - hk_gt hjc_def hr hr_def;omega))
         (Or.inr (Or.inr (by clear * - hk_gt hjc_def hk_def hp4 hbig3 hr hr_def;omega)))
         (Or.inl (by clear * - hk_gt hjc_def hr hr_def;omega))
     · have hb3_pos:1≤ b3:=by clear * - hk_gt hk_def hp4;omega
       exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
         hb4 hc3_1 (x4:=1) (x3:=b3 - 1) (x2:=0) (e3:=jc) (e2:=0)
         (by clear * - hb4_ge4;omega) (Nat.sub_le _ _) (Nat.zero_le _)
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
         (by clear * - hk_ge hk_gt hb3_pos hjc_def hk_def hp4;omega)
         (by clear * - hk_ge hk_gt hb3_pos hjc_def hr hr_def;omega)
         (by clear * - hk_ge hk_gt hb3_pos hjc_def hr hr_def;omega)
         (Or.inl (by clear * - hk_ge hk_gt hb3_pos hjc_def hr hr_def;omega))
         (Or.inl (by clear * - hk_ge hk_gt hb3_pos hjc_def hr hr_def;omega))
         (Or.inl (by clear * - hk_ge hk_gt hb3_pos hjc_def hr hr_def;omega))
         (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega)))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
       (by clear * - hk_ge hjc_def hk_def hp4 hbig3;omega)
       (by clear * - hk_ge hjc_def hr hr_def;omega) (by clear * - hk_ge hjc_def hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inr (Or.inl ⟨by decide,by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega⟩))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=k - b3) (x3:=b3) (x2:=0) (e3:=jc) (e2:=0)
       hk_le le_rfl (Nat.zero_le _)
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
       (by clear * - hk_ge hjc_def hk_def hp4 hbig3;omega)
       (by clear * - hk_ge hjc_def hr hr_def;omega) (by clear * - hk_ge hjc_def hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
       (Or.inr (Or.inr (by clear * - hk_ge hjc_def hk_def hp4 hbig3 hr hr_def;omega)))
       (Or.inl (by clear * - hk_ge hjc_def hr hr_def;omega))
   · by_cases hb3_pos:1≤ b3
     · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
         hb4 hc3_1 (x4:=k - b3+1) (x3:=b3 - 1) (x2:=0) (e3:=jc) (e2:=0)
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hr hr_def hb3_pos;omega)
         (Nat.sub_le _ _) (Nat.zero_le _)
         (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hjc_def hr hr_def;omega) (Nat.zero_le _)
         (by clear * - hk_ge hjc_def hk_def hp4 hbig3 hb3_pos;omega)
         (by clear * - hk_ge hjc_def hr hr_def hb3_pos;omega) (by clear * - hk_ge hjc_def hr hr_def hb3_pos;omega)
         (Or.inl (by clear * - hk_ge hjc_def hr hr_def hb3_pos;omega))
         (Or.inl (by clear * - hk_ge hjc_def hr hr_def hb3_pos;omega))
         (Or.inr (Or.inr (by clear * - hk_ge hjc_def hk_def hp4 hbig3 hr hr_def hb3_pos;omega)))
         (Or.inl (by clear * - hk_ge hjc_def hr hr_def hb3_pos;omega))
     · have hb3_0:b3=0:=by clear * - hb3_pos;omega
       set m:=(b4 - 1) / 3 with hm_def
       have hb4_m:b4=3 * m+1:=by clear * - hdB hdC hb3_0 hb4_ge4 hm_def;omega
       have hc3_m:c3=4 * m+2:=by clear * - hdB hdC hb3_0 hb4_m;omega
       have hp_mod7:p % 7=2:=by clear * - hr hr_def hk_def hb3_0;omega
       have hp9:9≤ p:=by clear * - hp4 hp_mod7;omega
       have hq_mod7:q % 7=2:=by
         clear * - hBC_pq hBcard hCcard hb3_0 hb4_m hc3_m hp_mod7;omega
       set a:=(p - 9) / 7 with ha_def;set b:=(q - 9) / 7 with hb_def
       have hp_a:p=7 * a+9:=by clear * - hp9 hp_mod7 ha_def;omega
       have hq_b:q=7 * b+9:=by clear * - hp9 hpq hq_mod7 hb_def;omega
       have hab_m:a+b+2=m:=by
         clear * - hp_a hq_b hBC_pq hBcard hCcard hb3_0 hb4_m hc3_m;omega
       have hd_eq:12+(12 * a+9)+(12 * b+9)=d:=by
         clear * - hdC hc3_m hab_m;omega
       let B1:=Multiset.replicate (3 * a+2) 4;let B2:=Multiset.replicate (3 * b+2) 4;let C1:=Multiset.replicate (4 * a+3) 3;let C2:=Multiset.replicate (4 * b+3) 3
       have hB_c8:B=2::ₘ4::ₘ(3+1)::ₘ(3+1)::ₘ(B1+B2):=by
         rw [hB_eq,hb3_0,hb4_m];dsimp only [B1,B2]
         have h4:3 * m+1=1+1+1+((3 * a+2)+(3 * b+2)):=by clear * - hab_m;omega
         have h31:(3+1 : ℕ)=4:=by decide
         rw [h31]
         conv_lhs => rw [h4]
         simp only [replicate_add,replicate_zero,add_zero,replicate_one,
           ← singleton_add]
         abel
       have hC_c8:C=3::ₘ3::ₘ3::ₘ3::ₘ(C1+C2):=by
         rw [hC_eq,hc3_m];dsimp only [C1,C2]
         have h3:4 * m+2=1+1+1+1+((4 * a+3)+(4 * b+3)):=by clear * - hab_m;omega
         conv_lhs => rw [h3]
         simp only [replicate_add,replicate_zero,add_zero,replicate_one,
           singleton_add,cons_add]
       have hmt1:_g (12 * a+9) (1::ₘB1) C1:=by
         have h:=_B (B1:=B1) (C1:=C1)
           (by dsimp only [C1];simp)
           (fun x hx => by dsimp only [B1] at hx;rw [mem_replicate] at hx;clear * - hx;omega)
           (fun y hy => by dsimp only [C1] at hy;rw [mem_replicate] at hy;clear * - hy;omega)
           (by dsimp only [B1,C1];simp only [sum_replicate,smul_eq_mul];clear * -;omega)
         exact _N (by dsimp only [C1];simp only [sum_replicate,smul_eq_mul];clear * -;omega) h
       have hmt2:_g (12 * b+9) (1::ₘB2) C2:=by
         have h:=_B (B1:=B2) (C1:=C2)
           (by dsimp only [C2];simp)
           (fun x hx => by dsimp only [B2] at hx;rw [mem_replicate] at hx;clear * - hx;omega)
           (fun y hy => by dsimp only [C2] at hy;rw [mem_replicate] at hy;clear * - hy;omega)
           (by dsimp only [B2,C2];simp only [sum_replicate,smul_eq_mul];clear * -;omega)
         exact _N (by dsimp only [C2];simp only [sum_replicate,smul_eq_mul];clear * -;omega) h
       exact _by hpqs hd_eq hB_c8 hC_c8
         (by dsimp only [B1,C1];simp only [card_replicate];clear * - hp_a;omega)
         (by dsimp only [B2,C2];simp only [card_replicate];clear * - hq_b;omega)
         (by dsimp only [B1,C1];simp only [card_replicate];clear * -;omega)
         (by dsimp only [B2,C2];simp only [card_replicate];clear * -;omega)
         hmt1 hmt2
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=k - b3) (x3:=b3) (x2:=1) (e3:=p - 2 - k) (e2:=0)
       hk_le le_rfl le_rfl
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hr hr_def;omega) (Nat.zero_le _)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))
       (Or.inr (Or.inr (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hr hr_def;omega)))
   · exact _o hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 hBC_pq hB_eq hC_eq
       hb4 hc3_1 (x4:=k - b3) (x3:=b3) (x2:=1) (e3:=p - 2 - k) (e2:=0)
       hk_le le_rfl le_rfl
       (by clear * - hdB hdC hBcard hCcard hBC_pq hpq hp4 hb4_ge4 hbig3 hk_def hr hr_def;omega) (Nat.zero_le _)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega)
       (Or.inr (Or.inl ⟨le_rfl,by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega⟩))
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))
       (Or.inl (by clear * - hk_ge hk_def hp4 hbig3 hr hr_def;omega))

private lemma _bz {d p q s b4 b3 c3 : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y) (hC_le3 : ∀ y ∈ C,y≤ 3)
   (hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate 1 2)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate 0 2)
   (hBcard:B.card=b4+b3+1) (hCcard:C.card=c3)
   (hdB:4 * b4+3 * b3+2=d) (hdC:3 * c3=d)
   (_hb4:1≤ b4) (hc3:4≤ c3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 by_cases hb4_1:b4=1
 · by_cases hBp:B.card≤ p
   · have hc2_0:C.count 2=0:=by
       rw [hC_eq];simp only [replicate_zero,add_zero,count_replicate]
       rw [if_neg (by decide)]
     have hmod:(B.filter (fun x => x % 3=2)).card=(B.filter (fun x => x % 3=1)).card+C.count 2:=by
       rw [hB_eq,hb4_1,hc2_0];simp only [filter_add,_a2,card_add]
       have h41:4 % 3=1:=by decide
       have h42 : ¬ 4 % 3=2:=by decide
       have h31 : ¬ 3 % 3=1:=by decide
       have h32 : ¬ 3 % 3=2:=by decide
       have h21 : ¬ 2 % 3=1:=by decide
       have h22:2 % 3=2:=by decide
       simp [h41,h42,h31,h32,h21,h22]
     exact _bZ hpqs hB hC hB4 hBC_pq hB_ge2 hC_ge2 hC_le3 hBp hpq (by clear * - hc2_0;omega) hmod
   · set k_cyc:=if p % 2=0 then 2 else 3 with hk_def;set t:=(p - k_cyc) / 2 with ht_def
     have hk2:2≤ k_cyc:=by dsimp only [k_cyc];split_ifs <;> omega
     have h2t:k_cyc+2 * t=p:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have ht1:1≤ t:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have hb3_ge:k_cyc+t - 1≤ b3:=by clear * - hBp hBcard hb4_1 h2t hk2 ht1;omega
     have hc3_eq:c3=b3+2:=by clear * - hdB hdC hb4_1;omega
     let B1:=2::ₘMultiset.replicate (t - 1) 3;let B2:=4::ₘMultiset.replicate (b3+1 - k_cyc - t) 3;let C1:=Multiset.replicate t 3;let C2:=Multiset.replicate (c3 - k_cyc - t) 3
     have hB_sp:B=Multiset.replicate k_cyc 3+(B1+B2):=by
       rw [hB_eq,hb4_1];dsimp only [B1,B2]
       have h3:b3=k_cyc+((t - 1)+(b3+1 - k_cyc - t)):=by clear * - hb3_ge ht1 hk2;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_one,← singleton_add];abel
     have hC_sp:C=Multiset.replicate k_cyc 3+(C1+C2):=by
       rw [hC_eq];dsimp only [C1,C2]
       have h3:c3=k_cyc+(t+(c3 - k_cyc - t)):=by clear * - hb3_ge hc3_eq hk2 ht1;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_zero,add_zero]
     have hcard1:k_cyc+(B1.card+C1.card)=p:=by
       dsimp only [B1,C1];simp only [card_cons,card_replicate];clear * - h2t ht1;omega
     have hcard2:k_cyc+(B2.card+C2.card)=q:=by
       have hBc:B.card=k_cyc+(B1.card+B2.card):=by
         have h:=congrArg Multiset.card hB_sp;simpa [card_add,card_replicate] using h
       have hCc:C.card=k_cyc+(C1.card+C2.card):=by
         have h:=congrArg Multiset.card hC_sp;simpa [card_add,card_replicate] using h
       clear * - hBc hCc hBC_pq hcard1;omega
     have hsum1:1+B1.sum=C1.sum:=by
       dsimp only [B1,C1];simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - ht1;omega
     have hsum2:B2.sum=1+C2.sum:=by
       dsimp only [B2,C2];simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - hb3_ge hc3_eq ht1 hk2;omega
     exact _bG hk2 hpqs hB_sp hC_sp hB_ge2 hC_ge2 hB.2.1 hcard1 hcard2
       (by intro h0;have:=congrArg Multiset.card h0;dsimp only [C1] at this;simp only [card_replicate,card_zero] at this;clear * - this ht1;omega)
       (by dsimp only [B2];simp) hsum1 hsum2
 · exact _bw hp4 hpq hpqs hB.2.1 hC.2.1 hBC_pq hB_ge2 hC_ge2
     hB_eq hC_eq hBcard hCcard hdB hdC (by clear * - hdB hdC hb4_1;omega) hc3

private lemma _c4 {d p q s : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hs2:2≤ s) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hC4:4≤ C.card) (hBC_pq:B.card+C.card=p+q)
   (hB6:B.card+6≤ d) (hC6:C.card+6≤ d)
   (hsb:B.card≤ s+2∨C.card≤ s+2)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hwB:4 ∈ B) (hBmax : ∀ x ∈ B,x≤ 4) (hvC:3 ∈ C) (hCmax : ∀ y ∈ C,y≤ 3)
   (h2in:2 ∈ B∨2 ∈ C)
   (h2c_le1:min (B.count 2) (C.count 3 - 1)+min (B.count 3) (C.count 2)≤ 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set b4:=B.count 4;set b3:=B.count 3;set b2:=B.count 2;set c3:=C.count 3;set c2:=C.count 2
 have hB_eq:B=Multiset.replicate b4 4+Multiset.replicate b3 3+Multiset.replicate b2 2 :=
   _bJ hB2 hBmax
 have hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2:=by
   rw [add_comm];exact _b2 hC2 hCmax
 have hBcs:=_bo hB2 hBmax
 have hBcard:B.card=b4+b3+b2:=by have h:=hBcs.1;clear * - h;omega
 have hdB:4 * b4+3 * b3+2 * b2=d:=by
   have h:=hBcs.2;rw [hB.2.1] at h;clear * - h;omega
 have hCcs:=_am (fun y hy => by have:=hC2 y hy;omega) hCmax
 have hC1_0:C.count 1=0:=count_eq_zero.mpr (fun h => by have:=hC2 1 h;omega)
 have hCcard:C.card=c3+c2:=by rw [hC1_0] at hCcs;clear * - hCcs;omega
 have hdC:3 * c3+2 * c2=d:=by
   have h:=hCcs.2;rw [hC1_0,hC.2.1] at h;clear * - h;omega
 have hb4:1≤ b4:=count_pos.mpr hwB;have hc3:1≤ c3:=count_pos.mpr hvC
 have h2_pos:1≤ b2+c2:=by
   rcases h2in with h | h
   · have:=count_pos.mpr h;omega
   · have:=count_pos.mpr h;omega
 by_cases h2c:2≤ min b2 (c3 - 1)+min b3 c2
 · exfalso;clear * - h2c h2c_le1;omega
 ·
   by_cases hc3_1:c3=1
   · have hc2_3:3≤ c2:=by clear * - hC4 hCcard hc3_1;omega
     have hb3_1:b3=1:=by clear * - hdB hdC hc3_1 hc2_3 h2c;omega
     have hnodd:(B.filter Odd).card=1:=by
       rw [hB_eq,hb3_1];simp only [filter_add,_a2]
       have h4 : ¬ Odd 4:=by decide
       have h3:Odd 3:=by decide
       have h2 : ¬ Odd 2:=by decide
       simp [h4,h3,h2]
     have hC3_1:C.count 3=1:=hc3_1
     by_cases hBp:B.card≤ p
     · exact _bE hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq
         (by clear * - hB4 hC3_1;omega) (by rw [hnodd,hC3_1]) (by rw [hnodd,hC3_1];simp)
     · let Bev:=Multiset.replicate b4 4+Multiset.replicate b2 2
       have hB_ev:B=3::ₘBev:=by
         rw [hB_eq,hb3_1];dsimp only [Bev];simp only [replicate_one,← singleton_add];abel
       have hBev_card:Bev.card=b4+b2:=by dsimp only [Bev];simp
       have hL_len:(Bev.sort (· ≤ ·)).length=b4+b2:=by rw [length_sort,hBev_card]
       have hsp:=_ar (Bev.sort (· ≤ ·)) p (by clear * - hBp hBcard hb3_1 hL_len;omega)
       let E:Multiset ℕ := ((Bev.sort (· ≤ ·)).take p:List ℕ)
       let B_rem:Multiset ℕ := 3::ₘ(((Bev.sort (· ≤ ·)).drop p:List ℕ):Multiset ℕ)
       have hB_sp:E+B_rem=B:=by
         dsimp only [E,B_rem];rw [add_cons,hsp.1,sort_eq,hB_ev]
       have hE_ev : ∀ x ∈ E,Even x:=fun x hx => by
         have hse:((Bev.sort (· ≤ ·):List ℕ):Multiset ℕ)=Bev:=sort_eq _ _
         have hm:x ∈ Bev:=by
           rw [← hse];exact mem_coe.mpr (List.mem_of_mem_take (mem_coe.mp hx))
         dsimp only [Bev] at hm;rcases mem_add.mp hm with h1 | h2
         · rw [mem_replicate] at h1;rcases h1 with ⟨_,rfl⟩;exact ⟨2,rfl⟩
         · rw [mem_replicate] at h2;rcases h2 with ⟨_,rfl⟩;exact ⟨1,rfl⟩
       have hE_sum:E.sum≤ 2 * C.count 2+2:=by
         have h1:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
         have h3:3≤ B_rem.sum:=by dsimp only [B_rem];rw [sum_cons];clear * -;omega
         clear * - h1 h3 hdC hc3_1;omega
       exact _aS hp4 hpqs hB hC hBC_pq hB2 hC2 hCmax hvC hB_sp hsp.2.1
         (by dsimp only [B_rem];simp) hE_ev hE_sum
   · by_cases hc2_0:c2=0
     · have hb2_1:b2=1:=by clear * - h2_pos hc2_0 h2c hC4 hCcard;omega
       exact _bz hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax
         (by rw [hb2_1] at hB_eq;exact hB_eq) (by rw [hc2_0] at hC_eq;exact hC_eq)
         (by rw [hb2_1] at hBcard;exact hBcard) (by rw [hc2_0] at hCcard;clear * - hCcard;omega)
         (by rw [hb2_1] at hdB;clear * - hdB;omega) (by rw [hc2_0] at hdC;clear * - hdC;omega)
         hb4 (by clear * - hC4 hCcard hc2_0;omega)
     · by_cases hc3_2:c3=2
       · have hb3_0:b3=0:=by clear * - hdB hdC hc3_2 hc2_0 h2c;omega
         have hnodd:(B.filter Odd).card=0:=by
           rw [hB_eq,hb3_0];simp only [filter_add,_a2]
           have h4 : ¬ Odd 4:=by decide
           have h2 : ¬ Odd 2:=by decide
           simp [h4,h2]
         have hnev4:(B.filter (fun x => Even x∧4≤ x)).card=b4:=by
           rw [hB_eq,hb3_0];simp only [filter_add,_a2]
           have h4:Even 4∧4≤ 4:=by decide
           have h2 : ¬ (Even 2∧4≤ 2):=by decide
           simp [h4]
         have hC3_2:C.count 3=2:=hc3_2
         by_cases hBp:B.card≤ p
         · exact _bE hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq
             (by clear * - hB4 hC3_2;omega) (by rw [hnodd,hC3_2];decide) (by rw [hnodd,hC3_2,hnev4];clear * - hb4;omega)
         · let Bno4:=Multiset.replicate (b4 - 1) 4+Multiset.replicate b2 2
           have hB_no4:B=4::ₘBno4:=by
             rw [hB_eq,hb3_0];dsimp only [Bno4]
             conv_lhs => rw [show b4=1+(b4 - 1) by clear * - hb4;omega]
             simp only [replicate_add,replicate_one,replicate_zero,
               add_zero,← singleton_add];abel
           have hL_len:(Bno4.sort (· ≤ ·)).length=(b4 - 1)+b2:=by
             rw [length_sort];dsimp only [Bno4];simp
           have hsp:=_ar (Bno4.sort (· ≤ ·)) p (by clear * - hBp hBcard hb3_0 hb4 hL_len;omega)
           let E:Multiset ℕ := ((Bno4.sort (· ≤ ·)).take p:List ℕ)
           let B_rem:Multiset ℕ := 4::ₘ(((Bno4.sort (· ≤ ·)).drop p:List ℕ):Multiset ℕ)
           have hB_sp:E+B_rem=B:=by
             dsimp only [E,B_rem];rw [add_cons,hsp.1,sort_eq,hB_no4]
           have hE_ev : ∀ x ∈ E,Even x:=fun x hx => by
             have hse:((Bno4.sort (· ≤ ·):List ℕ):Multiset ℕ)=Bno4:=sort_eq _ _
             have hm:x ∈ Bno4:=by
               rw [← hse];exact mem_coe.mpr (List.mem_of_mem_take (mem_coe.mp hx))
             dsimp only [Bno4] at hm;rcases mem_add.mp hm with h1 | h2
             · rw [mem_replicate] at h1;rcases h1 with ⟨_,rfl⟩;exact ⟨2,rfl⟩
             · rw [mem_replicate] at h2;rcases h2 with ⟨_,rfl⟩;exact ⟨1,rfl⟩
           have hE_sum:E.sum≤ 2 * C.count 2+2:=by
             have h1:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
             have h4:4≤ B_rem.sum:=by dsimp only [B_rem];rw [sum_cons];clear * -;omega
             clear * - h1 h4 hdC hc3_2;omega
           exact _aS hp4 hpqs hB hC hBC_pq hB2 hC2 hCmax hvC hB_sp hsp.2.1
             (by dsimp only [B_rem];simp) hE_ev hE_sum
       · by_cases hb23:b2+b3≤ 1
         · exact _bv hp4 hpq hs2 hpqs hB.2.1 hC.2.1 hB2 hC2 hBC_pq
             hB_eq hC_eq hBcard hCcard hB4 hB6 hC6 hsb hdB hdC hb23
             (by clear * - hc2_0;omega) (by clear * - hc3 hc3_1 hc3_2;omega)
         · have hb2_0:b2=0:=by clear * - h2c hc3 hc3_1 hc3_2 hc2_0 hb23;omega
           have hc2_1:c2=1:=by clear * - h2c hc3 hc3_1 hc3_2 hc2_0 hb23 hb2_0;omega
           have hb3_2:2≤ b3:=by clear * - hb23 hb2_0;omega
           exact _c1 hp4 hpq hs2 hpqs hB.2.1 hC.2.1 hB2 hC2 hBC_pq
             (by rw [hb2_0] at hB_eq;exact hB_eq) (by rw [hc2_1] at hC_eq;exact hC_eq)
             (by rw [hb2_0] at hBcard;clear * - hBcard;omega) (by rw [hc2_1] at hCcard;exact hCcard)
             (by rw [hb2_0] at hdB;clear * - hdB;omega) (by rw [hc2_1] at hdC;clear * - hdC;omega)
             hb4 hb3_2 (by clear * - hc3 hc3_1 hc3_2;omega)

private lemma proof_H2 : root_H2 := by
 intro d p q s B C hp4 hpq hs2 hpqs hB hC hB4 hC4 hBC_pq hB6 hC6 hsb hB2 hC2 hwB hBmax hvC hCmax h2in h2c_le1;exact _c4 hp4 hpq hs2 hpqs hB hC hB4 hC4 hBC_pq hB6 hC6 hsb hB2 hC2 hwB hBmax hvC hCmax h2in h2c_le1

private def ch_H3__ac (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def ch_H3__x (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma ch_H3__aY {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma ch_H3__av {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_c5 L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_c5]
 | cons a t ih =>
   cases k with
   | zero => simp [_c5]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_c5] using ih hk'
     rw [_c5,List.take_succ_cons,List.sum_cons,← hih]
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

private lemma ch_H3__b4 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     ch_H3__x L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=ch_H3__av (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_c5,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,ch_H3__av (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [List.sum_append] at htd;rw [_c5] at hsum;rw [ch_H3__x];omega

private lemma ch_H3__aR {n k : ℕ} (hk:k≤ n) :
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

private lemma ch_H3__aQ {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,ch_H3__aR (by omega:n - k≤ n)] at h
 omega

private lemma ch_H3__bz {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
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
     have:=ch_H3__aQ (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [ch_H3__aQ hk,hcard]))

private lemma ch_H3__aq {L:List ℕ} (S:Finset (Fin L.length)) :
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

private lemma ch_H3__b5 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:ch_H3__ac G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_c5 L k≤ B) (hmax_ge:A≤ ch_H3__x L k)
   (hstep:A≤ _c5 L k∨ch_H3__x L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases ch_H3__aq (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,ch_H3__aR hk],by rw [hsum,ch_H3__av hk];exact hlo,
     by rw [hsum,ch_H3__av hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases ch_H3__aq (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,ch_H3__aQ hk],by rw [hsum,ch_H3__b4 hk];exact hmax_ge,
     by rw [hsum,ch_H3__b4 hk];exact hhi⟩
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
           have:=hmax_ge;simp [ch_H3__x] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,ch_H3__b4 hk] at hge;exact hge hmax_ge
         rcases ch_H3__bz hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases hwalk (k * L.length) S0 (ch_H3__aR hk) (by rw [ch_H3__av hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases ch_H3__aq (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma ch_H3__D (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _c5 L k+ch_H3__x L (L.length - k)=L.sum:=by
 rw [_c5,ch_H3__x,show L.length - (L.length - k)=k by omega,
   ← List.sum_append,List.take_append_drop]

private lemma ch_H3__bU {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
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

private lemma ch_H3__L {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ ch_H3__x L k:=by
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

private lemma ch_H3__bk {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma ch_H3__aX {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _c5 L (k+1)≤ ch_H3__x L k+L[0]'(by omega):=by
 have htake:L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_c5,htake,List.sum_cons,ch_H3__x]
 suffices h:((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1:((L.tail).take k).length=k:=by
   rw [List.length_take,List.length_tail];omega
 have hlen2:(L.drop (L.length - k)).length=k:=by
   rw [List.length_drop];omega
 apply ch_H3__bk (by omega)
 intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,List.getElem_drop]
 exact ch_H3__aY hsort (by omega) (by omega)

private lemma ch_H3__b7 {L:List ℕ} (hL : ∀ x ∈ L,2≤ x) :
   2 * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.length_cons,List.sum_cons]
   have ha:=hL a (by simp)
   have ht:=ih (fun x hx => hL x (List.mem_cons_of_mem _ hx));omega

private lemma ch_H3__bj {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,x=c) :
   L.sum=L.length * c:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
   simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul];have ha:=h a (List.mem_cons.mpr (Or.inl rfl));have ht:=ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)));omega

private lemma ch_H3__bu {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   ch_H3__x L k=k * c:=by
 rw [ch_H3__x,ch_H3__bj (fun x hx => h x (List.mem_of_mem_drop hx)),
   List.length_drop,show L.length - (L.length - k)=k by omega]

private lemma _ch (Lb Lc:List ℕ)
   (hLb:Lb.Pairwise (· ≤ ·)) (hLc:Lc.Pairwise (· ≤ ·))
   {Gb Gc k jc : ℕ} (hGb:ch_H3__ac Gb Lb) (hGc:ch_H3__ac Gc Lc)
   (hk:k≤ Lb.length) (hjc:jc≤ Lc.length)
   {A B : ℤ} (hAB:A≤ B)
   (hU:A≤ (ch_H3__x Lc jc : ℤ) - (_c5 Lb k : ℤ))
   (hL:(_c5 Lc jc : ℤ) - (ch_H3__x Lb k : ℤ)≤ B)
   (hGb_le:(Gb : ℤ)≤ B - A+1) (hGc_le:(Gc : ℤ)≤ B - A+1) :
   ∃ (B1 B2 C1 C2:Multiset ℕ),
     B1+B2=(Lb:Multiset ℕ)∧C1+C2=(Lc:Multiset ℕ) ∧
     B1.card=k∧C1.card=jc ∧
     A≤ (C1.sum : ℤ) - (B1.sum : ℤ)∧(C1.sum : ℤ) - (B1.sum : ℤ)≤ B:=by
 by_cases h1:(_c5 Lc jc : ℤ) - (_c5 Lb k : ℤ)≤ B
 · by_cases h1a:A≤ (_c5 Lc jc : ℤ) - (_c5 Lb k : ℤ)
   · have hsb:=_ar Lb k hk;have hsc:=_ar Lc jc hjc
     refine ⟨(Lb.take k:List ℕ),(Lb.drop k:List ℕ),
             (Lc.take jc:List ℕ),(Lc.drop jc:List ℕ),
             hsb.1,hsc.1,hsb.2.1,hsc.2.1,?_,?_⟩
     · rw [hsb.2.2,hsc.2.2];exact h1a
     · rw [hsb.2.2,hsc.2.2];exact h1
   · have hA_pos:0≤ (_c5 Lb k : ℤ)+A:=by clear * - h1a;omega
     have hB_pos:0≤ (_c5 Lb k : ℤ)+B:=by clear * - h1a hAB;omega
     set A' : ℕ := ((_c5 Lb k : ℤ)+A).toNat;set B' : ℕ := ((_c5 Lb k : ℤ)+B).toNat;have hA'_eq:(A' : ℤ)=(_c5 Lb k : ℤ)+A:=Int.toNat_of_nonneg hA_pos;have hB'_eq:(B' : ℤ)=(_c5 Lb k : ℤ)+B:=Int.toNat_of_nonneg hB_pos
     have hAB':A'≤ B':=by clear * - hA'_eq hB'_eq hAB;omega
     have hmin':_c5 Lc jc≤ B':=by clear * - hB'_eq h1;omega
     have hmax':A'≤ ch_H3__x Lc jc:=by clear * - hA'_eq hU;omega
     have hstep':A'≤ _c5 Lc jc∨ch_H3__x Lc jc≤ B'∨Gc≤ B' - A'+1:=by
       right;right;clear * - hA'_eq hB'_eq hGc_le hAB;omega
     rcases ch_H3__b5 hLc hGc hjc hAB' hmin' hmax' hstep' with
       ⟨C1,C2,hCeq,hCcard,hCA,hCB⟩
     have hsb:=_ar Lb k hk
     refine ⟨(Lb.take k:List ℕ),(Lb.drop k:List ℕ),C1,C2,
             hsb.1,hCeq.symm,hsb.2.1,hCcard,?_,?_⟩
     · rw [hsb.2.2];clear * - hA'_eq hCA;omega
     · rw [hsb.2.2];clear * - hB'_eq hCB;omega
 · have hA_pos:0≤ (_c5 Lc jc : ℤ) - B:=by clear * - h1;omega
   have hB_pos:0≤ (_c5 Lc jc : ℤ) - A:=by clear * - h1 hAB;omega
   set A' : ℕ := ((_c5 Lc jc : ℤ) - B).toNat;set B' : ℕ := ((_c5 Lc jc : ℤ) - A).toNat;have hA'_eq:(A' : ℤ)=(_c5 Lc jc : ℤ) - B:=Int.toNat_of_nonneg hA_pos;have hB'_eq:(B' : ℤ)=(_c5 Lc jc : ℤ) - A:=Int.toNat_of_nonneg hB_pos
   have hAB':A'≤ B':=by clear * - hA'_eq hB'_eq hAB;omega
   have hmin':_c5 Lb k≤ B':=by clear * - hB'_eq h1 hAB;omega
   have hmax':A'≤ ch_H3__x Lb k:=by clear * - hA'_eq hL;omega
   have hstep':A'≤ _c5 Lb k∨ch_H3__x Lb k≤ B'∨Gb≤ B' - A'+1:=by
     right;right;clear * - hA'_eq hB'_eq hGb_le hAB;omega
   rcases ch_H3__b5 hLb hGb hk hAB' hmin' hmax' hstep' with
     ⟨B1,B2,hBeq,hBcard,hBA,hBB⟩
   have hsc:=_ar Lc jc hjc
   refine ⟨B1,B2,(Lc.take jc:List ℕ),(Lc.drop jc:List ℕ),
           hBeq.symm,hsc.1,hBcard,hsc.2.1,?_,?_⟩
   · rw [hsc.2.2];clear * - hB'_eq hBB;omega
   · rw [hsc.2.2];clear * - hA'_eq hBA;omega

private lemma ch_H3__a3 (Lb Lc:List ℕ)
   (hLb:Lb.Pairwise (· ≤ ·)) (hLc:Lc.Pairwise (· ≤ ·))
   {Gb Gc f_free : ℕ} (hGb:ch_H3__ac Gb Lb) (hGc:ch_H3__ac Gc Lc)
   {dres A B : ℤ} (hAB:A≤ B)
   (hGb_le:(Gb : ℤ)≤ B - A+1) (hGc_le:(Gc : ℤ)≤ B - A+1)
   (hf_le:f_free≤ Lb.length+Lc.length)
   (hU_lo:A≤ dres+(ch_H3__x Lc (f_free - (f_free - Lc.length)) : ℤ) -
     (_c5 Lb (f_free - Lc.length) : ℤ))
   (hL_hi:dres+(_c5 Lc (f_free - min Lb.length f_free) : ℤ) -
     (ch_H3__x Lb (min Lb.length f_free) : ℤ)≤ B) :
   (∃ (B1 B2 C1 C2:Multiset ℕ),
     B1+B2=(Lb:Multiset ℕ)∧C1+C2=(Lc:Multiset ℕ) ∧
     B1.card+C1.card=f_free ∧
     A≤ dres+(C1.sum : ℤ) - (B1.sum : ℤ) ∧
     dres+(C1.sum : ℤ) - (B1.sum : ℤ)≤ B) ∨
   (∃ k0,f_free - Lc.length≤ k0∧k0 < min Lb.length f_free ∧
     B < dres+(_c5 Lc (f_free - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ) ∧
     dres+(ch_H3__x Lc (f_free - (k0+1)) : ℤ) - (_c5 Lb (k0+1) : ℤ) < A):=by
 have hk_le:f_free - Lc.length≤ min Lb.length f_free:=by clear * - hf_le;omega
 let P : ℕ → Prop:=fun k => A≤ dres+(ch_H3__x Lc (f_free - k) : ℤ) - (_c5 Lb k : ℤ);rcases ch_H3__bU (P:=P) hk_le hU_lo with ⟨k0,hk0_lo,hk0_hi,hUk0,hmax_k0⟩
 by_cases hLk0:dres+(_c5 Lc (f_free - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ)≤ B
 · left;have hk0_b:k0≤ Lb.length:=le_trans hk0_hi (min_le_left _ _)
   have hjc_c:f_free - k0≤ Lc.length:=by clear * - hk0_lo;omega
   have hAB':A - dres≤ B - dres:=by clear * - hAB;omega
   have hU':A - dres≤ (ch_H3__x Lc (f_free - k0) : ℤ) - (_c5 Lb k0 : ℤ):=by
     dsimp [P] at hUk0;clear * - hUk0;omega
   have hL':(_c5 Lc (f_free - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ)≤ B - dres:=by
     clear * - hLk0;omega
   have hGb':(Gb : ℤ)≤ (B - dres) - (A - dres)+1:=by clear * - hGb_le;omega
   have hGc':(Gc : ℤ)≤ (B - dres) - (A - dres)+1:=by clear * - hGc_le;omega
   rcases _ch Lb Lc hLb hLc hGb hGc hk0_b hjc_c hAB' hU' hL' hGb' hGc' with
     ⟨B1,B2,C1,C2,hBeq,hCeq,hBc,hCc,hlo,hhi⟩
   refine ⟨B1,B2,C1,C2,hBeq,hCeq,?_,?_,?_⟩
   · have hk0_f:k0≤ f_free:=le_trans hk0_hi (min_le_right _ _);clear * - hBc hCc hk0_f;omega
   · clear * - hlo;omega
   · clear * - hhi;omega
 · right
   have hk0_lt:k0 < min Lb.length f_free:=by
     rcases eq_or_lt_of_le hk0_hi with rfl | hlt
     · exact absurd hL_hi hLk0
     · exact hlt
   have hUk1 : ¬ P (k0+1):=hmax_k0 hk0_lt;dsimp [P] at hUk1
   exact ⟨k0,hk0_lo,hk0_lt,by clear * - hLk0;omega,by clear * - hUk1;omega⟩

private lemma ch_H3__J {L:List ℕ} {lo hi : ℕ}
   (hlo : ∀ x ∈ L,lo≤ x) (hhi : ∀ x ∈ L,x≤ hi) :
   ch_H3__ac (hi - lo) L:=by
 intro i hi_lt
 have h1:lo≤ L[i]'(by omega):=hlo _ (getElem_mem _)
 have h2:L[i+1]'hi_lt≤ hi:=hhi _ (getElem_mem _);clear * - h1 h2;omega

private lemma _c8 {d p q s y0 y1 z0 z1 w1 w2 d1 d2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy0:2≤ y0) (hy1:2≤ y1) (hz0:2≤ z0) (hz1:2≤ z1)
   (hsum0:y0+y1=z0+z1)
   (hd_eq:p+q+s=d) (hd12:y0+y1+d1+d2=d)
   (hB_eq:B=(y0+w1)::ₘ(y1+w2)::ₘ(B1+B2))
   (hC_eq:C=z0::ₘz1::ₘ(C1+C2))
   (hcard1:2+(B1.card+C1.card)=p) (hcard2:2+(B2.card+C2.card)=q)
   (h1_le:B1.card+C1.card≤ d1) (h2_le:B2.card+C2.card≤ d2)
   (ht1:_g d1 (w1::ₘB1) C1)
   (ht2:_g d2 (w2::ₘB2) C2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _bY hy0 hy1 hz0 hz1 hsum0 with
   ⟨x0,y0p,z0p,uE,uO,hxyz0,htr0,hfx0,hfy0,hfz0,
    _,hyO1,hysc0,hyE1,_,_,hy_disj,_,_,_,_,_,_,_,hx0,_,_⟩
 rcases _A x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
   hyO1 (hx0 1).1 ht1 with
   ⟨x1,y1p,z1p,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hy_other,_,hx_other,_,_,_,_⟩
 have hE1_y:oL y1p (finSumFinEquiv (Sum.inl (uE 1)))=y1:=by
   have hnot : ¬ y0p.SameCycle (uO 1) (uE 1):=fun hsc => hy_disj (hysc0.trans hsc);exact (hy_other (uE 1) hnot).trans hyE1
 have hE1_x:oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 1))))=2 :=
   (hx_other (uE 1) (hx0 1).2.2).1.trans (hx0 1).2.1
 have hfx1':fullCycleType x1=p::ₘ2::ₘMultiset.replicate ((y0+y1 - 4)+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,hcard1,cons_swap]
 have hfy1':fullCycleType y1p=y1::ₘ(y0+w1)::ₘB1:=by
   rw [hfy1,singleton_add,cons_swap]
 rcases _A x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 1)))
   hxyz1 htr1 hfx1' hfy1' hfz1 hE1_y hE1_x ht2 with
   ⟨x2,y2p,z2p,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 refine _a1 hd12 ⟨x2,y2p,z2p,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard2]
   have hs_eq:(y0+y1 - 4)+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le;omega
   rw [hs_eq]
 · rw [hfy2,hB_eq,cons_add,cons_swap]
 · rw [hfz2,hC_eq];simp only [cons_add,singleton_add]

private lemma ch_H3__af {w1 : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hC_ne:C1≠ 0) (hB_ge2 : ∀ x ∈ B1,2≤ x) (hC_ge2 : ∀ y ∈ C1,2≤ y)
   (hsum:w1+B1.sum=C1.sum)
   (hsafe:B1=0∨w1=1 ∨
     ∃ a b,a ∈ (w1::ₘB1)+C1∧b ∈ (w1::ₘB1)+C1∧Nat.Coprime a b) :
   _g C1.sum (w1::ₘB1) C1:=by
 rcases hsafe with rfl | rfl | ⟨a,b,ha,hb,hcop⟩
 · have hw_eq:w1=C1.sum:=by simpa using hsum
   rw [hw_eq]
   exact _D (_as hC_ne (fun y hy => by have:=hC_ge2 y hy;omega))
 · exact _B hC_ne hB_ge2 hC_ge2 hsum
 · have h1:B1.card * 2≤ B1.sum:=_a hB_ge2;have h2:C1.card * 2≤ C1.sum:=_a hC_ge2
   exact _be cons_ne_zero hC_ne
     (fun x hx => by rcases mem_cons.mp hx with rfl | h;omega;have:=hB_ge2 x h;omega)
     (fun y hy => by have:=hC_ge2 y hy;omega)
     (by rw [sum_cons];exact hsum) rfl
     (by rw [card_cons];clear * - h1 h2 hsum hw1;omega)
     ha hb hcop

private lemma _cc : ∀ i:Fin ([2,4,3]:List ℕ).length,
   let Qprev : ℤ := ∑ j:Fin ([2,4,3]:List ℕ).length,
     if j.val < i.val then (([3,3,3]:List ℕ)[j.val]'(j.isLt) : ℤ) - (([2,4,3]:List ℕ)[j.val] : ℤ) else 0
   let Qcur : ℤ := Qprev+((([3,3,3]:List ℕ)[i.val]'(i.isLt) : ℤ) - (([2,4,3]:List ℕ)[i.val] : ℤ))
   0≤ (0 : ℤ)+Qcur∧(0 : ℤ)+Qprev≤ (([2,4,3]:List ℕ)[i.val] : ℤ) - 2:=by
 intro i;fin_cases i <;> decide

private lemma ch_H3__bQ {d p q s w1 w2 d1 d2 : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hpqs:p+q+s=d) (hd_eq:9+d1+d2=d)
   (hB_eq:B=2::ₘ(4+w1)::ₘ(3+w2)::ₘ(B1+B2))
   (hC_eq:C=3::ₘ3::ₘ3::ₘ(C1+C2))
   (hcard1:3+(B1.card+C1.card)=p) (hcard2:3+(B2.card+C2.card)=q)
   (h1_le:B1.card+C1.card≤ d1) (h2_le:B2.card+C2.card≤ d2)
   (ht1:_g d1 (w1::ₘB1) C1)
   (ht2:_g d2 (w2::ₘB2) C2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let Y:List ℕ := [2,4,3];let Z:List ℕ := [3,3,3]
 rcases _aV Y Z (by decide) rfl (by decide) (by decide) rfl 0 le_rfl _cc with
   ⟨x0,y0,z0,uE,uO,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,_,hx0,hyd0,_,hxsc0⟩
 have hfx0':fullCycleType x0=3::ₘ3::ₘMultiset.replicate 3 1:=by simpa [Y] using hfx0
 have hfy0':fullCycleType y0=4::ₘ(2::ₘ{3}):=by
   rw [hfy0];dsimp only [Y];simp only [_O,Multiset.coe_nil];rw [cons_swap 2 4];rfl
 have hfz0':fullCycleType z0=3::ₘ3::ₘ{3}:=by
   rw [hfz0];dsimp only [Z];simp only [_O,Multiset.coe_nil];rfl
 have hy0_1:=hy0 ⟨1,by decide⟩
 have hidx0:(⟨(1+Y.length - 1) % Y.length,by decide⟩:Fin Y.length)=⟨0,by decide⟩:=by decide
 have hy_uO0:oL y0 (uO ⟨0,by decide⟩)=4:=by
   have h:=hy0_1.2.1;rw [hidx0] at h;exact h
 have hsc_10:y0.SameCycle (uE ⟨1,by decide⟩) (uO ⟨0,by decide⟩):=by
   have h:=hy0_1.2.2;rw [hidx0] at h;exact h
 have hx_uO0:oL x0 (y0 (uO ⟨0,by decide⟩))=3:=(hx0 ⟨0,by decide⟩).1
 rcases _A x0 y0 z0 (uO ⟨0,by decide⟩) hxyz0 htr0 hfx0' hfy0' hfz0' hy_uO0 hx_uO0 ht1 with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hy_oth1,_,hx_oth1,_,_,_,_⟩
 have hfx1':fullCycleType x1=p::ₘ3::ₘMultiset.replicate (3+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,hcard1,cons_swap]
 have hfy1':fullCycleType y1=3::ₘ(2::ₘ(4+w1)::ₘB1):=by
   rw [hfy1];simp only [cons_add,singleton_add];rw [cons_swap (4+w1) 2,cons_swap (4+w1) 3,cons_swap 2 3]
 have hy_uE2:oL y1 (finSumFinEquiv (Sum.inl (uE ⟨2,by decide⟩)))=3:=by
   have hnot : ¬ y0.SameCycle (uO ⟨0,by decide⟩) (uE ⟨2,by decide⟩):=fun hsc =>
     hyd0 ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (hsc_10.trans hsc)
   exact (hy_oth1 (uE ⟨2,by decide⟩) hnot).trans (hy0 ⟨2,by decide⟩).1
 have hx_uE2:oL x1 (y1 (finSumFinEquiv (Sum.inl (uE ⟨2,by decide⟩))))=3:=by
   have hnot : ¬ x0.SameCycle (y0 (uO ⟨0,by decide⟩)) (y0 (uE ⟨2,by decide⟩)):=fun hsc =>
     (hx0 ⟨2,by decide⟩).2.2 ((hxsc0 ⟨2,by decide⟩ ⟨0,by decide⟩).1.trans hsc)
   exact (hx_oth1 (uE ⟨2,by decide⟩) hnot).1.trans (hx0 ⟨2,by decide⟩).2.1
 rcases _A x1 y1 z1 (finSumFinEquiv (Sum.inl (uE ⟨2,by decide⟩)))
     hxyz1 htr1 hfx1' hfy1' hfz1 hy_uE2 hx_uE2 ht2 with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hd_eq':Y.sum+d1+d2=d:=hd_eq;refine _a1 hd_eq' ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard2]
   have hs_eq:3+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hd_eq hpqs hcard1 hcard2 h1_le h2_le;omega
   rw [hs_eq]
 · rw [hfy2,hB_eq];simp only [cons_add];rw [cons_swap (3+w2) 2,cons_swap (3+w2) (4+w1)]
 · rw [hfz2,hC_eq];simp only [cons_add,singleton_add]

private lemma ch_H3__bI (L:List ℕ) (k : ℕ) (hk:k≤ L.length) :
   ((L.drop (L.length - k):List ℕ):Multiset ℕ) +
     ((L.take (L.length - k):List ℕ):Multiset ℕ)=(L:Multiset ℕ) ∧
   ((L.drop (L.length - k):List ℕ):Multiset ℕ).card=k ∧
   ((L.drop (L.length - k):List ℕ):Multiset ℕ).sum=ch_H3__x L k:=by
 refine ⟨?_,?_,?_⟩
 · rw [add_comm,coe_add,List.take_append_drop]
 · simp [List.length_drop];omega
 · rfl

private lemma ch_H3__g {n : ℕ} (h:n % 3≠ 0):Nat.Coprime n 3:=by
 rw [Nat.coprime_comm]
 exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma ch_H3__B {M:Multiset ℕ} (h : ∀ x ∈ M,x % 3=0):M.sum % 3=0:=by
 induction M using induction_on with
 | empty => simp
 | cons a s ih =>
   have ha:a % 3=0:=h a (mem_cons_self _ _);have hs:s.sum % 3=0:=ih (fun x hx => h x (mem_cons_of_mem hx));rw [sum_cons];clear * - ha hs;omega

private lemma ch_H3__b8 {M:Multiset ℕ} (hne:M≠ 0) :
   ∃ m ∈ M,∀ x ∈ M,x≤ m:=by
 let L:=M.sort (· ≤ ·)
 have hL_ms:(L:Multiset ℕ)=M:=sort_eq _ _
 have hL_sort:L.Pairwise (· ≤ ·):=pairwise_sort _ _
 have hL_pos:0 < L.length:=by
   rw [length_sort];exact card_pos.mpr hne
 refine ⟨L[L.length - 1]'(by omega),?_,?_⟩
 · have hm:L[L.length - 1]'(by omega) ∈ (L:Multiset ℕ):=mem_coe.mpr (getElem_mem _)
   rwa [hL_ms] at hm
 · intro x hx;rw [← hL_ms,mem_coe] at hx;rcases List.mem_iff_getElem.mp hx with ⟨idx,hidx,rfl⟩;rcases (Nat.le_sub_one_of_lt hidx).eq_or_lt with heq | hlt
   · simp only [heq];exact le_rfl
   · exact List.pairwise_iff_getElem.mp hL_sort idx (L.length - 1) hidx (by omega) hlt

private lemma ch_H3__ap {d p q s wg vg k0 f_free : ℕ}
   {B C b1r b2r c1r c2r:Multiset ℕ} {Lb Lc:List ℕ}
   (hpqs:p+q+s=d) (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBC_pq:B.card+C.card=p+q)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hwg5:5≤ wg) (hvg_ge2:2≤ vg) (hvg_le3:vg≤ 3)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLc_sort:Lc.Pairwise (· ≤ ·))
   (hLb_le : ∀ x ∈ Lb,x≤ wg) (hLc_ge2 : ∀ y ∈ Lc,2≤ y) (hLc_le3 : ∀ y ∈ Lc,y≤ 3)
   (hB_eq:B=wg::ₘ(b1r+b2r+(Lb:Multiset ℕ)))
   (hC_eq:C=vg::ₘ(c1r+c2r+(Lc:Multiset ℕ)))
   (hf_eq:b1r.card+c1r.card+f_free+1=p)
   (hk0_lo:f_free - Lc.length≤ k0) (hk0_hi:k0 < min Lb.length f_free)
   (hL_ge:(wg : ℤ)+2 - (vg : ℤ) ≤
     ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(_c5 Lc (f_free - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ))
   (hU_le :
     ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(ch_H3__x Lc (f_free - k0 - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2 ∨
     (vg=2 ∧
      ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(ch_H3__x Lc (f_free - k0 - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -1 ∧
      ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(_c5 Lc (f_free - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ) ≤
        (wg : ℤ)+(Lc[f_free - k0 - 1]'(by
          have h1:k0 < f_free:=lt_of_lt_of_le hk0_hi (min_le_right _ _)
          clear * - hk0_lo h1;omega) : ℤ) - 2))
   (hcop1 : ∃ a b,a ∈ b1r+c1r∧b ∈ b1r+c1r∧Nat.Coprime a b)
   (hcop2 : ∃ a b,a ∈ b2r+c2r∧b ∈ b2r+c2r∧Nat.Coprime a b) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hk0_lt_b:k0 < Lb.length:=lt_of_lt_of_le hk0_hi (min_le_left _ _);have hk0_lt_f:k0 < f_free:=lt_of_lt_of_le hk0_hi (min_le_right _ _);set jc:=f_free - k0 with hjc_def
 have hjc_pos:1≤ jc:=by clear * - hk0_lt_f hjc_def;omega
 have hjc_le:jc≤ Lc.length:=by clear * - hk0_lo hjc_def hk0_lt_f;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk0_lt_b;omega
 have hLc_pos:0 < Lc.length:=by clear * - hjc_pos hjc_le;omega
 set yg:=Lb[0]'hLb_pos with hyg_def
 set zd:=Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega) with hzd_def
 have hyg_le:yg≤ wg:=hLb_le _ (getElem_mem hLb_pos);have hzd_ge2:2≤ zd:=hLc_ge2 _ (getElem_mem _);have hzd_le3:zd≤ 3:=hLc_le3 _ (getElem_mem _)
 have hLc0_le_zd:Lc[0]'hLc_pos≤ zd:=by
   dsimp only [zd];rcases (Nat.zero_le (jc - 1)).eq_or_lt with h0 | hlt
   · simp only [← h0];exact le_rfl
   · exact List.pairwise_iff_getElem.mp hLc_sort 0 (jc - 1) hLc_pos (by clear * - hjc_pos hjc_le;omega) hlt
 have hLc0_le3:Lc[0]'hLc_pos≤ 3:=hLc_le3 _ (getElem_mem hLc_pos);have hgc_b:=ch_H3__aX hLb_sort hk0_lt_b
 have hgc_c:=ch_H3__aX hLc_sort (k:=jc - 1) (by clear * - hjc_pos hjc_le;omega)
 have hjc_s:(jc - 1)+1=jc:=by clear * - hjc_pos;omega
 rw [hjc_s] at hgc_c;set Lk0 : ℤ := ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) with hLk0_def;set Uk1 : ℤ := ((c1r.sum : ℤ) - (b1r.sum : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) with hUk1_def
 have hLU:Lk0 - Uk1≤ (yg : ℤ)+(Lc[0]'hLc_pos : ℤ):=by
   clear * - hLk0_def hUk1_def hgc_b hgc_c hyg_def;omega
 have hw1_pos_z:1≤ Lk0 - (zd : ℤ):=by
   clear * - hL_ge hLk0_def hwg5 hvg_le3 hzd_le3;omega
 have hy0_ge2_z:2≤ (wg : ℤ) - (Lk0 - (zd : ℤ)):=by
   rcases hU_le with hU2 | ⟨_,_,hL_bd⟩
   · clear * - hLU hU2 hyg_le hLc0_le_zd hUk1_def;omega
   · clear * - hL_bd hLk0_def hzd_def hjc_def;omega
 have hy1_ge2_z:2≤ (vg : ℤ)+Lk0 - (wg : ℤ):=by clear * - hL_ge hLk0_def;omega
 have hw2_pos_z:1≤ (yg : ℤ) - ((vg : ℤ)+Lk0 - (wg : ℤ)):=by
   rcases hU_le with hU2 | ⟨hvg2,hU1,_⟩
   · clear * - hLU hU2 hwg5 hvg_le3 hLc0_le3 hUk1_def;omega
   · clear * - hLU hU1 hvg2 hwg5 hLc0_le3 hUk1_def;omega
 set w1 : ℕ := (Lk0 - (zd : ℤ)).toNat with hw1_def
 have hw1_z:(w1 : ℤ)=Lk0 - (zd : ℤ):=Int.toNat_of_nonneg (by clear * - hw1_pos_z;omega)
 set y0 : ℕ := wg - w1 with hy0_def;set y1 : ℕ := vg+zd - y0 with hy1_def;set w2 : ℕ := yg - y1 with hw2_def
 have hw1_ge1:1≤ w1:=by clear * - hw1_pos_z hw1_z;omega
 have hy0_ge2:2≤ y0:=by clear * - hy0_ge2_z hw1_z hy0_def;omega
 have hy1_ge2:2≤ y1:=by clear * - hy1_ge2_z hw1_z hy0_def hy1_def hy0_ge2_z;omega
 have hsum0:y0+y1=vg+zd:=by clear * - hy0_ge2_z hy1_ge2_z hw1_z hy0_def hy1_def;omega
 have hwy0:y0+w1=wg:=by clear * - hy0_ge2_z hw1_z hy0_def;omega
 have hw2_ge1:1≤ w2:=by clear * - hw2_pos_z hw1_z hsum0 hwy0 hw2_def;omega
 have hwy1:y1+w2=yg:=by clear * - hw2_pos_z hw1_z hsum0 hwy0 hw2_def;omega
 have hsb:=ch_H3__bI Lb k0 (by clear * - hk0_lt_b;omega)
 have hsc:=_ar Lc jc hjc_le
 have hyg_mem:yg ∈ ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ):=by
   rw [mem_coe,List.mem_iff_getElem]
   exact ⟨0,by rw [List.length_take];clear * - hk0_lt_b;omega,by simp [List.getElem_take,hyg_def]⟩
 have hzd_mem:zd ∈ ((Lc.take jc:List ℕ):Multiset ℕ):=by
   rw [mem_coe,List.mem_iff_getElem]
   exact ⟨jc - 1,by rw [List.length_take];clear * - hjc_pos hjc_le;omega,by simp [List.getElem_take,hzd_def]⟩
 let B2f':Multiset ℕ := ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ).erase yg;let C1f':Multiset ℕ := ((Lc.take jc:List ℕ):Multiset ℕ).erase zd;have hB2_er:yg::ₘB2f'=((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ):=cons_erase hyg_mem;have hC1_er:zd::ₘC1f'=((Lc.take jc:List ℕ):Multiset ℕ):=cons_erase hzd_mem;let B1:Multiset ℕ := b1r+((Lb.drop (Lb.length - k0):List ℕ):Multiset ℕ);let B2:Multiset ℕ := b2r+B2f';let C1:Multiset ℕ := c1r+C1f';let C2:Multiset ℕ := c2r+((Lc.drop jc:List ℕ):Multiset ℕ)
 have hB_c4:B=(y0+w1)::ₘ(y1+w2)::ₘ(B1+B2):=by
   rw [hwy0,hwy1,hB_eq,← hsb.1,← hB2_er];dsimp only [B1,B2];simp only [← singleton_add];abel
 have hC_c4:C=vg::ₘzd::ₘ(C1+C2):=by
   rw [hC_eq,← hsc.1,← hC1_er];dsimp only [C1,C2];simp only [← singleton_add];abel
 have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hx))))
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx))))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy))))
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy))))
 have hcard1:2+(B1.card+C1.card)=p:=by
   have hc1:C1f'.card+1=jc:=by
     have:=congrArg Multiset.card hC1_er;rw [card_cons,hsc.2.1] at this;exact this
   dsimp only [B1,C1];rw [card_add,card_add,hsb.2.1];clear * - hc1 hf_eq hjc_def hk0_lt_f;omega
 have hcard2:2+(B2.card+C2.card)=q:=by
   have hBc:B.card=B1.card+B2.card+1+1:=by
     have h:=congrArg Multiset.card hB_c4;simpa [card_cons,card_add] using h
   have hCc:C.card=C1.card+C2.card+1+1:=by
     have h:=congrArg Multiset.card hC_c4;simpa [card_cons,card_add] using h
   clear * - hBc hCc hBC_pq hcard1;omega
 have hbal1:w1+B1.sum=C1.sum:=by
   have hs1:zd+C1f'.sum=_c5 Lc jc:=by
     have:=congrArg Multiset.sum hC1_er;rw [sum_cons,hsc.2.2] at this;exact this
   dsimp only [B1,C1];rw [sum_add,sum_add,hsb.2.2];clear * - hs1 hLk0_def hw1_z;omega
 have hbal2:w2+B2.sum=C2.sum:=by
   have hBs:(y0+w1)+((y1+w2)+(B1.sum+B2.sum))=d:=by
     have h:=congrArg Multiset.sum hB_c4;simpa [hB_sum,sum_cons,sum_add] using h.symm
   have hCs:vg+(zd+(C1.sum+C2.sum))=d:=by
     have h:=congrArg Multiset.sum hC_c4;simpa [hC_sum,sum_cons,sum_add] using h.symm
   clear * - hBs hCs hsum0 hbal1;omega
 have hd12:y0+y1+C1.sum+C2.sum=d:=by
   have hCs:vg+(zd+(C1.sum+C2.sum))=d:=by
     have h:=congrArg Multiset.sum hC_c4;simpa [hC_sum,sum_cons,sum_add] using h.symm
   clear * - hCs hsum0;omega
 have h1_le:B1.card+C1.card≤ C1.sum:=by
   have h1:=_a hB1_ge2;have h2:=_a hC1_ge2;clear * - h1 h2 hbal1 hw1_ge1;omega
 have h2_le:B2.card+C2.card≤ C2.sum:=by
   have h1:=_a hB2_ge2;have h2:=_a hC2_ge2;clear * - h1 h2 hbal2 hw2_ge1;omega
 have hC1_ne:C1≠ 0:=by intro h0;rw [h0,sum_zero] at hbal1;clear * - hbal1 hw1_ge1;omega
 have hC2_ne:C2≠ 0:=by intro h0;rw [h0,sum_zero] at hbal2;clear * - hbal2 hw2_ge1;omega
 have hmt1:_g C1.sum (w1::ₘB1) C1:=by
   rcases hcop1 with ⟨a,b,ha,hb,hcop⟩
   refine ch_H3__af hw1_ge1 hC1_ne hB1_ge2 hC1_ge2 hbal1
     (Or.inr (Or.inr ⟨a,b,?_,?_,hcop⟩))
   · rcases mem_add.mp ha with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_add.mpr (Or.inl h))))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h)))
   · rcases mem_add.mp hb with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_add.mpr (Or.inl h))))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h)))
 have hmt2:_g C2.sum (w2::ₘB2) C2:=by
   rcases hcop2 with ⟨a,b,ha,hb,hcop⟩
   refine ch_H3__af hw2_ge1 hC2_ne hB2_ge2 hC2_ge2 hbal2
     (Or.inr (Or.inr ⟨a,b,?_,?_,hcop⟩))
   · rcases mem_add.mp ha with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_add.mpr (Or.inl h))))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h)))
   · rcases mem_add.mp hb with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_add.mpr (Or.inl h))))
     · exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h)))
 exact _c8 hy0_ge2 hy1_ge2 hvg_ge2 hzd_ge2 hsum0 hpqs hd12 hB_c4 hC_c4
   hcard1 hcard2 h1_le h2_le hmt1 hmt2

private lemma ch_H3__bR {d p q s w c3 : ℕ} {B C M:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hCmax : ∀ y ∈ C,y≤ 3)
   (hB_eq:B=w::ₘ2::ₘM) (hC_eq:C=Multiset.replicate c3 3)
   (hc3:4≤ c3) (hw5:5≤ w) (hM3 : ∀ x ∈ M,x % 3=0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3 * c3=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_replicate,smul_eq_mul] at h;clear * - h;omega
 have hM_sum3:M.sum % 3=0:=ch_H3__B hM3
 have hw_mod3:w % 3=1:=by
   have hBs:w+(2+M.sum)=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons] using h.symm
   clear * - hBs hdC hM_sum3;omega
 have hCc:C.card=c3:=by rw [hC_eq,card_replicate]
 have hBc:B.card=M.card+2:=by
   have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
 by_cases hBp:B.card≤ p
 · have hc2_0:C.count 2=0:=by
     rw [hC_eq,count_replicate,if_neg (by decide)]
   have hM_f1:M.filter (fun x => x % 3=1)=0 :=
     filter_eq_nil.mpr (fun x hx => by have:=hM3 x hx;omega)
   have hM_f2:M.filter (fun x => x % 3=2)=0 :=
     filter_eq_nil.mpr (fun x hx => by have:=hM3 x hx;omega)
   have hmod:(B.filter (fun x => x % 3=2)).card=(B.filter (fun x => x % 3=1)).card+C.count 2:=by
     rw [hB_eq,hc2_0,filter_cons,filter_cons,filter_cons,filter_cons];rw [hM_f1,hM_f2];have hw1:w % 3=1:=hw_mod3
     have h21 : ¬ 2 % 3=1:=by decide
     have h22:2 % 3=2:=by decide
     simp [hw1,h21,h22]
   exact _bZ hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq (by clear * - hc2_0;omega) hmod
 · have hM_ge2 : ∀ x ∈ M,2≤ x:=fun x hx =>
     hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))
   have hM_ne:M≠ 0:=by
     intro h0;rw [h0,card_zero] at hBc;clear * - hBc hB4;omega
   rcases ch_H3__b8 hM_ne with ⟨m,hm_mem,hm_max⟩;have hm3:m % 3=0:=hM3 m hm_mem
   have hm_ge3:3≤ m:=by have:=hM_ge2 m hm_mem;clear * - this hm3;omega
   by_cases hm_eq3:m=3
   · have hM_all3 : ∀ x ∈ M,x=3:=fun x hx => by
       have h1:=hM_ge2 x hx;have h2:=hM3 x hx;have h3:=hm_max x hx;clear * - h1 h2 h3 hm_eq3;omega
     have hM_rep:M=Multiset.replicate M.card 3:=eq_replicate.mpr ⟨rfl,hM_all3⟩;set k_cyc:=if p % 2=0 then 2 else 3 with hk_def;set t:=(p - k_cyc) / 2 with ht_def
     have hk2:2≤ k_cyc:=by dsimp only [k_cyc];split_ifs <;> omega
     have h2t:k_cyc+2 * t=p:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have ht1:1≤ t:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have hM_ge:k_cyc+t - 1≤ M.card:=by clear * - hBp hBc h2t hk2 ht1;omega
     have hc3_ge:k_cyc+t≤ c3:=by
       have hBs:w+(2+M.card * 3)=d:=by
         have h:=congrArg Multiset.sum hB_eq;rw [hB.2.1,sum_cons,sum_cons,hM_rep,sum_replicate,smul_eq_mul] at h;exact h.symm
       clear * - hBs hdC hw5 hM_ge hk2 ht1;omega
     let B1:=2::ₘMultiset.replicate (t - 1) 3;let B2:=w::ₘMultiset.replicate (M.card+1 - k_cyc - t) 3;let C1:=Multiset.replicate t 3;let C2:=Multiset.replicate (c3 - k_cyc - t) 3
     have hB_sp:B=Multiset.replicate k_cyc 3+(B1+B2):=by
       rw [hB_eq,hM_rep];dsimp only [B1,B2]
       have h3:M.card=k_cyc+((t - 1)+(M.card+1 - k_cyc - t)):=by clear * - hM_ge ht1 hk2;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,← singleton_add];abel
     have hC_sp:C=Multiset.replicate k_cyc 3+(C1+C2):=by
       rw [hC_eq];dsimp only [C1,C2]
       have h3:c3=k_cyc+(t+(c3 - k_cyc - t)):=by clear * - hc3_ge;omega
       conv_lhs => rw [h3]
       simp only [replicate_add]
     have hcard1:k_cyc+(B1.card+C1.card)=p:=by
       dsimp only [B1,C1];simp only [card_cons,card_replicate];clear * - h2t ht1;omega
     have hcard2:k_cyc+(B2.card+C2.card)=q:=by
       have h1:B.card=k_cyc+(B1.card+B2.card):=by
         have h:=congrArg Multiset.card hB_sp;simpa [card_add,card_replicate] using h
       have h2:C.card=k_cyc+(C1.card+C2.card):=by
         have h:=congrArg Multiset.card hC_sp;simpa [card_add,card_replicate] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hsum1:1+B1.sum=C1.sum:=by
       dsimp only [B1,C1];simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - ht1;omega
     have hsum2:B2.sum=1+C2.sum:=by
       have hBs:k_cyc * 3+(B1.sum+B2.sum)=d:=by
         have h:=congrArg Multiset.sum hB_sp;simpa [hB.2.1,sum_add,sum_replicate,smul_eq_mul] using h.symm
       have hCs:k_cyc * 3+(C1.sum+C2.sum)=d:=by
         have h:=congrArg Multiset.sum hC_sp;simpa [hC.2.1,sum_add,sum_replicate,smul_eq_mul] using h.symm
       clear * - hBs hCs hsum1;omega
     exact _bG hk2 hpqs hB_sp hC_sp hB2 hC2 hB.2.1 hcard1 hcard2
       (by intro h0;have:=congrArg Multiset.card h0;dsimp only [C1] at this;simp only [card_replicate,card_zero] at this;clear * - this ht1;omega)
       (by dsimp only [B2];simp) hsum1 hsum2
   · have hm6:6≤ m:=by clear * - hm3 hm_ge3 hm_eq3;omega
     let Bfree:=M.erase m;have hM_er:m::ₘBfree=M:=cons_erase hm_mem
     let Lb:=Bfree.sort (· ≤ ·)
     let Lc:=List.replicate (c3 - 3) 3;have hLb_ms:(Lb:Multiset ℕ)=Bfree:=sort_eq _ _
     have hLb_len:Lb.length=M.card - 1:=by
       rw [length_sort];have:=congrArg Multiset.card hM_er;rw [card_cons] at this;omega
     have hLc_len:Lc.length=c3 - 3:=length_replicate
     have hLc_sort:Lc.Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
     have hLb_ge3 : ∀ x ∈ Lb,3≤ x:=fun x hx => by
       have hm':x ∈ M:=mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx);have h1:=hM_ge2 x hm';have h2:=hM3 x hm';clear * - h1 h2;omega
     have hLb_le : ∀ x ∈ Lb,x≤ m:=fun x hx =>
       hm_max x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx))
     have hLb_m3 : ∀ x ∈ Lb,x % 3=0:=fun x hx =>
       hM3 x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx))
     have hLc_all3 : ∀ y ∈ Lc,y=3:=fun y hy => (List.mem_replicate.mp hy).2
     have hB_sp:B=m::ₘ({2}+{w}+(Lb:Multiset ℕ)):=by
       rw [hB_eq,← hM_er,hLb_ms];simp only [← singleton_add];abel
     have hC_sp:C=3::ₘ({3}+{3}+(Lc:Multiset ℕ)):=by
       rw [hC_eq];dsimp only [Lc]
       have h3:c3=1+1+1+(c3 - 3):=by clear * - hc3;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_one,coe_replicate,← singleton_add];abel
     have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
       clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc3 hB4;omega
     have hGb:ch_H3__ac (m - 2) Lb:=ch_H3__J (lo:=2) (hi:=m)
       (fun x hx => by have:=hLb_ge3 x hx;omega) hLb_le
     have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3)
       (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
     have hU_lo:(-1 : ℤ)≤ 1+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
         (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
       by_cases hf:p - 3≤ Lc.length
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
         have h0:(p - 3) - Lc.length=0:=by omega
         rw [hsub,h0];simp only [_c5,take_zero,sum_nil];omega
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
         rw [hsub];simp only [ch_H3__x,Nat.sub_self,drop_zero]
         have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
         have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
         rw [hrem] at hc
         have hsum_rel:m+(2+(w+Lb.sum))=3+(3+(3+Lc.sum)):=by
           have h1:m+(2+w+Lb.sum)=d:=by
             have h:=congrArg Multiset.sum hB_sp;simp only [hB.2.1,sum_cons,sum_add,sum_singleton,sum_coe] at h;clear * - h;omega
           have h2:3+(3+3+Lc.sum)=d:=by
             have h:=congrArg Multiset.sum hC_sp;simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe] at h;clear * - h;omega
           clear * - h1 h2;omega
         have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=q - 3)
           (by clear * - hlen hf hp4 hpq;omega)
         clear * - hc hsum_rel hge hm6 hw5 hp4 hpq;omega
     have hL_hi:1+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
         (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (m : ℤ) - 2:=by
       have hLb_big:p - 3≤ Lb.length:=by clear * - hBp hBc hLb_len hp4;omega
       have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right hLb_big;have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,take_zero,sum_nil]
       have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=p - 3) hLb_big
       clear * - hge hm6 hp4;omega
     rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
         (f_free:=p - 3) (dres:=1) (A := -1) (B:=(m : ℤ) - 2)
         (by clear * - hm6;omega) (by clear * - hm6;omega) (by clear * - hm6;omega)
         (by clear * - hlen;omega) hU_lo hL_hi with
       ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
     · let B1:=2::ₘB1f;let B2:=w::ₘB2f;let C1:=3::ₘC1f;let C2:=3::ₘC2f
       have hB_v2:B=m::ₘ(B1+B2):=by
         rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
       have hC_v2:C=3::ₘ(C1+C2):=by
         rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [← singleton_add];abel
       have hcard1:B1.card+C1.card+1=p:=by
         dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
       have hcard2:B2.card+C2.card+1=q:=by
         have h1:B.card=B1.card+B2.card+1:=by
           have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
         have h2:C.card=C1.card+C2.card+1:=by
           have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
         clear * - h1 h2 hBC_pq hcard1;omega
       have hB1f_m3:B1f.sum % 3=0:=ch_H3__B (fun x hx =>
         hLb_m3 x (mem_coe.mp (by rw [← hBe];exact mem_add.mpr (Or.inl hx))))
       have hC1f_m3:C1f.sum % 3=0:=ch_H3__B (fun y hy => by
         have:=hLc_all3 y (mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inl hy)));omega)
       have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=1+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
         dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
       have hΔ_ne0:(C1.sum : ℤ) - (B1.sum : ℤ)≠ 0:=by
         rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3;omega
       have hΔ_nem3:(C1.sum : ℤ) - (B1.sum : ℤ)≠ (m : ℤ) - 3:=by
         rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3 hm3;omega
       exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hm6;omega)
         hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi)
         (Or.inl hΔ_ne0) (Or.inl hΔ_nem3)
         (Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           by decide⟩)))
         (Or.inr (Or.inr (Or.inr ⟨w,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           ch_H3__g (by clear * - hw_mod3;omega)⟩)))
     · have hjc_s:(p - 3) - (k0+1)=(p - 3) - k0 - 1:=by omega
       rw [hjc_s] at hU_lt
       exact ch_H3__ap (wg:=m) (vg:=3) (b1r:={2}) (b2r:={w}) (c1r:={3}) (c2r:={3}) (Lb:=Lb) (Lc:=Lc)
         hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 (by clear * - hm6;omega) (by decide) (by decide)
         (pairwise_sort _ _) hLc_sort hLb_le
         (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
         hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
         (by simp only [sum_singleton];clear * - hL_gt;omega)
         (Or.inl (by simp only [sum_singleton];clear * - hU_lt;omega))
         ⟨2,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),by decide⟩
         ⟨w,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),
           ch_H3__g (by clear * - hw_mod3;omega)⟩

private lemma ch_H3__bV {d p q s w c3 u : ℕ} {B C Bfree:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hBmax : ∀ x ∈ B,x≤ w)
   (hB_eq:B=w::ₘ2::ₘu::ₘBfree) (hC_eq:C=Multiset.replicate c3 3)
   (hc3:4≤ c3) (hw5:5≤ w) (hu3:u % 3≠ 0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3 * c3=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_replicate,smul_eq_mul] at h;clear * - h;omega
 have hCc:C.card=c3:=by rw [hC_eq,card_replicate]
 have hBc:B.card=Bfree.card+3:=by
   have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
 have hu_ge2:2≤ u:=hB2 u (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
 have hu_le:u≤ w:=hBmax u (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
 let Lb:=Bfree.sort (· ≤ ·)
 let Lc:=List.replicate (c3 - 3) 3;have hLb_ms:(Lb:Multiset ℕ)=Bfree:=sort_eq _ _;have hLb_len:Lb.length=Bfree.card:=length_sort _;have hLc_len:Lc.length=c3 - 3:=length_replicate
 have hLc_sort:Lc.Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
 have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx =>
   hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))))
 have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx =>
   hBmax x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))))
 have hLc_all3 : ∀ y ∈ Lc,y=3:=fun y hy => (List.mem_replicate.mp hy).2
 have hB_sp:B=w::ₘ({2}+{u}+(Lb:Multiset ℕ)):=by
   rw [hB_eq,hLb_ms];simp only [← singleton_add];abel
 have hC_sp:C=3::ₘ({3}+{3}+(Lc:Multiset ℕ)):=by
   rw [hC_eq];dsimp only [Lc]
   have h3:c3=1+1+1+(c3 - 3):=by clear * - hc3;omega
   conv_lhs => rw [h3]
   simp only [replicate_add,replicate_one,coe_replicate,← singleton_add];abel
 have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
   clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc3;omega
 have hsum_rel:w+(2+(u+Lb.sum))=3+(3+(3+Lc.sum)):=by
   have h1:w+(2+(u+Lb.sum))=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
   have h2:3+(3+(3+Lc.sum))=d:=by
     have h:=congrArg Multiset.sum hC_sp;simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe] at h;clear * - h;omega
   clear * - h1 h2;omega
 have hGb:ch_H3__ac (w - 2) Lb:=ch_H3__J (lo:=2) (hi:=w) hLb_ge2 hLb_le
 have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3)
   (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
 have hU_lo:(-1 : ℤ)≤ 1+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
     (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
   by_cases hf:p - 3≤ Lc.length
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
     have h0:(p - 3) - Lc.length=0:=by omega
     rw [hsub,h0];simp only [_c5,take_zero,sum_nil];omega
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
     rw [hsub];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hge:=ch_H3__L hLb_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
     clear * - hc hsum_rel hge hw5 hu_ge2 hp4 hpq;omega
 have hL_hi:1+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
     (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (w : ℤ) - 2:=by
   by_cases hf:Lb.length≤ p - 3
   · have hm_min:min Lb.length (p - 3)=Lb.length:=Nat.min_eq_left hf;rw [hm_min];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lc (k:=(p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lc.length - ((p - 3) - Lb.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hmax3:ch_H3__x Lc (q - 3)=(q - 3) * 3:=ch_H3__bu hLc_all3 (by clear * - hlen hf hp4 hpq;omega)
     have hLb_s2:2 * Lb.length≤ Lb.sum:=ch_H3__b7 hLb_ge2
     have hBs:w+(2+(u+Lb.sum))=d:=by
       have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
     clear * - hc hmax3 hsum_rel hLb_s2 hBs hdC hBc hCc hBC_pq hB4 hLb_len hu_le hp4 hpq;omega
   · have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right (by omega)
     have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,take_zero,sum_nil]
     have hge:=ch_H3__L hLb_ge2 (k:=p - 3) (by omega)
     clear * - hge hw5 hp4;omega
 rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
     (f_free:=p - 3) (dres:=1) (A := -1) (B:=(w : ℤ) - 2)
     (by clear * - hw5;omega) (by clear * - hw5;omega) (by clear * - hw5;omega)
     (by clear * - hlen;omega) hU_lo hL_hi with
   ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
 · by_cases htie:1+(C1f.sum : ℤ) - (B1f.sum : ℤ)=(w : ℤ) - 3∧u≠ 2
   · rcases htie with ⟨hΔ_wm3,hu_ne2⟩
     have hu_ge4:4≤ u:=by clear * - hu_ge2 hu3 hu_ne2;omega
     by_cases hu_wm1:u=w - 1
     · have hw4_ge1:1≤ w - 4:=by clear * - hw5;omega
       have hw4_m3:(w - 4) % 3≠ 0:=by clear * - hu3 hu_wm1 hw5;omega
       have hB_c6:B=2::ₘ(4+(w - 4))::ₘ(3+(w - 4))::ₘ(B1f+B2f):=by
         have hw1:4+(w - 4)=w:=by clear * - hw5;omega
         have hw2:3+(w - 4)=u:=by clear * - hu_wm1 hw5;omega
         rw [hw1,hw2,hB_sp,← hBe];simp only [← singleton_add];abel
       have hC_c6:C=3::ₘ3::ₘ3::ₘ(C1f+C2f):=by
         rw [hC_sp,← hCe];simp only [← singleton_add];abel
       have hB1f_ge2 : ∀ x ∈ B1f,2≤ x:=fun x hx =>
         hB2 x (by rw [hB_c6];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hx)))))
       have hB2f_ge2 : ∀ x ∈ B2f,2≤ x:=fun x hx =>
         hB2 x (by rw [hB_c6];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx)))))
       have hC1f_ge2 : ∀ y ∈ C1f,2≤ y:=fun y hy =>
         hC2 y (by rw [hC_c6];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy)))))
       have hC2f_ge2 : ∀ y ∈ C2f,2≤ y:=fun y hy =>
         hC2 y (by rw [hC_c6];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy)))))
       have hbal1:(w - 4)+B1f.sum=C1f.sum:=by clear * - hΔ_wm3 hw5;omega
       have hbal2:(w - 4)+B2f.sum=C2f.sum:=by
         have h1:2+(4+(w - 4)+(3+(w - 4)+(B1f.sum+B2f.sum)))=d:=by
           have h:=congrArg Multiset.sum hB_c6;simpa [hB.2.1,sum_cons,sum_add] using h.symm
         have h2:3+(3+(3+(C1f.sum+C2f.sum)))=d:=by
           have h:=congrArg Multiset.sum hC_c6;simpa [hC.2.1,sum_cons,sum_add] using h.symm
         clear * - h1 h2 hbal1 hw5;omega
       have hC1_ne:C1f≠ 0:=by intro h0;rw [h0,sum_zero] at hbal1;clear * - hbal1 hw4_ge1;omega
       have hC2_ne:C2f≠ 0:=by intro h0;rw [h0,sum_zero] at hbal2;clear * - hbal2 hw4_ge1;omega
       have h3_C1:3 ∈ C1f:=by
         rcases exists_mem_of_ne_zero hC1_ne with ⟨y,hy⟩
         have hy3:y=3:=hLc_all3 y (mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inl hy)))
         rwa [hy3] at hy
       have h3_C2:3 ∈ C2f:=by
         rcases exists_mem_of_ne_zero hC2_ne with ⟨y,hy⟩
         have hy3:y=3:=hLc_all3 y (mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inr hy)))
         rwa [hy3] at hy
       have hcard1:3+(B1f.card+C1f.card)=p:=by clear * - hfc hp4;omega
       have hcard2:3+(B2f.card+C2f.card)=q:=by
         have h1:B.card=B1f.card+B2f.card+1+1+1:=by
           have h:=congrArg Multiset.card hB_c6;simpa [card_cons,card_add] using h
         have h2:C.card=C1f.card+C2f.card+1+1+1:=by
           have h:=congrArg Multiset.card hC_c6;simpa [card_cons,card_add] using h
         clear * - h1 h2 hBC_pq hcard1;omega
       have hd_eq:9+C1f.sum+C2f.sum=d:=by
         have h2:3+(3+(3+(C1f.sum+C2f.sum)))=d:=by
           have h:=congrArg Multiset.sum hC_c6;simpa [hC.2.1,sum_cons,sum_add] using h.symm
         clear * - h2;omega
       have h1_le:B1f.card+C1f.card≤ C1f.sum:=by
         have h1:=_a hB1f_ge2;have h2:=_a hC1f_ge2;clear * - h1 h2 hbal1 hw4_ge1;omega
       have h2_le:B2f.card+C2f.card≤ C2f.sum:=by
         have h1:=_a hB2f_ge2;have h2:=_a hC2f_ge2;clear * - h1 h2 hbal2 hw4_ge1;omega
       exact ch_H3__bQ hpqs hd_eq hB_c6 hC_c6 hcard1 hcard2 h1_le h2_le
         (ch_H3__af hw4_ge1 hC1_ne hB1f_ge2 hC1f_ge2 hbal1
           (Or.inr (Or.inr ⟨w - 4,3,
             mem_add.mpr (Or.inl (mem_cons_self _ _)),
             mem_add.mpr (Or.inr h3_C1),ch_H3__g hw4_m3⟩)))
         (ch_H3__af hw4_ge1 hC2_ne hB2f_ge2 hC2f_ge2 hbal2
           (Or.inr (Or.inr ⟨w - 4,3,
             mem_add.mpr (Or.inl (mem_cons_self _ _)),
             mem_add.mpr (Or.inr h3_C2),ch_H3__g hw4_m3⟩)))
     ·
       let B1:=u::ₘB1f;let B2:=2::ₘB2f;let C1:=3::ₘC1f;let C2:=3::ₘC2f
       have hB_v2:B=w::ₘ(B1+B2):=by
         rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
       have hC_v2:C=3::ₘ(C1+C2):=by
         rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [← singleton_add];abel
       have hcard1:B1.card+C1.card+1=p:=by
         dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
       have hcard2:B2.card+C2.card+1=q:=by
         have h1:B.card=B1.card+B2.card+1:=by
           have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
         have h2:C.card=C1.card+C2.card+1:=by
           have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
         clear * - h1 h2 hBC_pq hcard1;omega
       have hΔ':(C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 1 - (u : ℤ):=by
         dsimp only [B1,C1];simp only [sum_cons];clear * - hΔ_wm3;omega
       exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
         hB_v2 hC_v2 hcard1 hcard2
         (by rw [hΔ'];clear * - hu_le;omega) (by rw [hΔ'];clear * - hu_ge4;omega)
         (Or.inl (by rw [hΔ'];clear * - hu_wm1;omega))
         (Or.inl (by rw [hΔ'];clear * - hu_ge4;omega))
         (Or.inr (Or.inr (Or.inr ⟨u,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           ch_H3__g hu3⟩)))
         (Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           by decide⟩)))
   · let B1:=2::ₘB1f;let B2:=u::ₘB2f;let C1:=3::ₘC1f;let C2:=3::ₘC2f
     have hB_v2:B=w::ₘ(B1+B2):=by
       rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=1+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
       dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi)
       (Or.inr (Or.inl ⟨mem_cons_self _ _,mem_cons_self _ _⟩))
       (by rw [hΔ_eq]
           by_cases hu2:u=2
           · subst hu2;exact Or.inr (Or.inl ⟨mem_cons_self _ _,mem_cons_self _ _⟩)
           · exact Or.inl (fun heq => htie ⟨heq,hu2⟩))
       (Or.inr (Or.inr (Or.inr ⟨2,3,
         mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
         by decide⟩)))
       (Or.inr (Or.inr (Or.inr ⟨u,3,
         mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
         ch_H3__g hu3⟩)))
 · have hjc_s:(p - 3) - (k0+1)=(p - 3) - k0 - 1:=by omega
   rw [hjc_s] at hU_lt
   exact ch_H3__ap (wg:=w) (vg:=3) (b1r:={2}) (b2r:={u}) (c1r:={3}) (c2r:={3}) (Lb:=Lb) (Lc:=Lc)
     hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hw5 (by decide) (by decide)
     (pairwise_sort _ _) hLc_sort hLb_le
     (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
     hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
     (by simp only [sum_singleton];clear * - hL_gt;omega)
     (Or.inl (by simp only [sum_singleton];clear * - hU_lt;omega))
     ⟨2,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
       mem_add.mpr (Or.inr (mem_singleton_self _)),by decide⟩
     ⟨u,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
       mem_add.mpr (Or.inr (mem_singleton_self _)),
       ch_H3__g hu3⟩

private lemma _cg {d p q s w : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hC4:4≤ C.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hwB:w ∈ B) (hBmax : ∀ x ∈ B,x≤ w) (hCmax : ∀ y ∈ C,y≤ 3)
   (hw5:5≤ w) (h2in:2 ∈ B∨2 ∈ C) (hc2_0:C.count 2=0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hC_eq:C=Multiset.replicate (C.count 3) 3:=by
   have h:=_b2 hC2 hCmax;rw [hc2_0,replicate_zero,zero_add] at h;exact h
 have hc3_4:4≤ C.count 3:=by
   have:=congrArg Multiset.card hC_eq;rw [card_replicate] at this;clear * - this hC4;omega
 have h2B:2 ∈ B:=by
   rcases h2in with h | h
   · exact h
   · exact absurd (count_pos.mpr h) (by clear * - hc2_0;omega)
 let Br:=B.erase w;have hB_er:w::ₘBr=B:=cons_erase hwB
 have h2Br:2 ∈ Br:=by
   have:=mem_cons.mp (hB_er.symm ▸ h2B);rcases this with h2w | h
   · exact absurd h2w (by clear * - hw5;omega)
   · exact h
 let M:=Br.erase 2;have hBr_er:2::ₘM=Br:=cons_erase h2Br
 have hB_sp:B=w::ₘ2::ₘM:=by rw [← hB_er,← hBr_er]
 by_cases hnon3 : ∃ u ∈ M,u % 3≠ 0
 · rcases hnon3 with ⟨u,huM,hu3⟩;have hM_er:u::ₘ(M.erase u)=M:=cons_erase huM
   exact ch_H3__bV hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hBmax
     (by rw [hB_sp,← hM_er]) hC_eq hc3_4 hw5 hu3
 · exact ch_H3__bR hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax
     hB_sp hC_eq hc3_4 hw5 (fun x hx => by by_contra h;exact hnon3 ⟨x,hx,h⟩)

private lemma ch_H3__bK {d p q s w c2 c3 u : ℕ} {B C Bfree:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hBmax : ∀ x ∈ B,x≤ w)
   (hB_eq:B=w::ₘu::ₘBfree)
   (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2)
   (hc2_ge1:1≤ c2) (hc2_le2:c2≤ 2) (hc3_ge3:3≤ c3)
   (hw5:5≤ w) (hu3:u % 3≠ 0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3 * c3+2 * c2=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at h;clear * - h;omega
 have hCc:C.card=c3+c2:=by
   have h:=congrArg Multiset.card hC_eq;simpa [card_add,card_replicate] using h
 have hBc:B.card=Bfree.card+2:=by
   have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
 have hu_ge2:2≤ u:=hB2 u (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_self _ _))
 have hu_le:u≤ w:=hBmax u (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_self _ _))
 let Lb:=Bfree.sort (· ≤ ·)
 let Lc:=List.replicate (c2 - 1) 2 ++ List.replicate (c3 - 3) 3;have hLb_ms:(Lb:Multiset ℕ)=Bfree:=sort_eq _ _;have hLb_len:Lb.length=Bfree.card:=length_sort _
 have hLc_len:Lc.length=(c2 - 1)+(c3 - 3):=by
   dsimp only [Lc];simp [length_append,length_replicate]
 have hLc_sort:Lc.Pairwise (· ≤ ·):=by
   dsimp only [Lc];rw [List.pairwise_append];refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_replicate.mpr (Or.inr le_rfl),?_⟩;intro a ha b hb;rw [List.mem_replicate] at ha hb;rw [ha.2,hb.2];decide
 have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx =>
   hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx)))
 have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx =>
   hBmax x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx)))
 have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy => by
   dsimp only [Lc] at hy
   rcases List.mem_append.mp hy with h | h <;> (rw [List.mem_replicate] at h;omega)
 have hLc_le3 : ∀ y ∈ Lc,y≤ 3:=fun y hy => by
   dsimp only [Lc] at hy
   rcases List.mem_append.mp hy with h | h <;> (rw [List.mem_replicate] at h;omega)
 have hB_sp:B=w::ₘ(0+{u}+(Lb:Multiset ℕ)):=by
   rw [hB_eq,hLb_ms];simp only [zero_add,← singleton_add]
 have hC_sp:C=3::ₘ(({2,3}:Multiset ℕ)+{3}+(Lc:Multiset ℕ)):=by
   rw [hC_eq];dsimp only [Lc]
   have h3:c3=1+1+1+(c3 - 3):=by clear * - hc3_ge3;omega
   have h2:c2=1+(c2 - 1):=by clear * - hc2_ge1;omega
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,← coe_add,coe_replicate,
     insert_eq_cons,← singleton_add]
   abel
 have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
   clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc2_ge1 hc3_ge3;omega
 have hsum_rel:w+(u+Lb.sum)=3+(2+(3+(3+Lc.sum))):=by
   have h1:w+(u+Lb.sum)=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
   have h2:3+(2+(3+(3+Lc.sum)))=d:=by
     have h:=congrArg Multiset.sum hC_sp
     simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe,
       insert_eq_cons] at h
     clear * - h;omega
   clear * - h1 h2;omega
 have hGb:ch_H3__ac (w - 2) Lb:=ch_H3__J (lo:=2) (hi:=w) hLb_ge2 hLb_le;have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3) hLc_ge2 hLc_le3
 have hU_lo:(-1 : ℤ)≤ 5+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
     (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
   by_cases hf:p - 3≤ Lc.length
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
     have h0:(p - 3) - Lc.length=0:=by omega
     rw [hsub,h0];simp only [_c5,take_zero,sum_nil];omega
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
     rw [hsub];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hge:=ch_H3__L hLb_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
     clear * - hc hsum_rel hge hw5 hu_ge2 hp4 hpq;omega
 have hL_hi:5+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
     (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (w : ℤ) - 2:=by
   by_cases hf:Lb.length≤ p - 3
   · have hm_min:min Lb.length (p - 3)=Lb.length:=Nat.min_eq_left hf;rw [hm_min];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lc (k:=(p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lc.length - ((p - 3) - Lb.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hmax_c:3 * (q - 3) - 1≤ ch_H3__x Lc (q - 3):=by
       have hlen_d:(Lc.drop (Lc.length - (q - 3))).length=q - 3:=by
         rw [List.length_drop];clear * - hlen hf hp4 hpq;omega
       have hcnt2:((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ).count 2≤ 1:=by
         have hle:((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ)≤ (Lc:Multiset ℕ):=by
           have:=ch_H3__bI Lc (q - 3) (by clear * - hlen hf hp4 hpq;omega)
           rw [← this.1];exact Multiset.le_add_right _ _
         have h2le:((Lc:Multiset ℕ)).count 2≤ 1:=by
           dsimp only [Lc];simp only [← coe_add,coe_replicate,count_add,count_replicate,ite_true]
           rw [if_neg (by decide)];clear * - hc2_le2;omega
         exact le_trans (Multiset.count_le_of_le 2 hle) h2le
       have hcs:=_am
         (m:=((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ))
         (fun y hy => by have:=hLc_ge2 y (List.mem_of_mem_drop (mem_coe.mp hy));omega)
         (fun y hy => hLc_le3 y (List.mem_of_mem_drop (mem_coe.mp hy)))
       have h1_0:((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ).count 1=0 :=
         count_eq_zero.mpr (fun h => by have:=hLc_ge2 1 (List.mem_of_mem_drop (mem_coe.mp h));omega)
       have hcard_d:((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ).card=q - 3:=by
         simpa using hlen_d
       have hsum_d:((Lc.drop (Lc.length - (q - 3)):List ℕ):Multiset ℕ).sum=ch_H3__x Lc (q - 3):=rfl;rw [h1_0,hcard_d,hsum_d] at hcs;clear * - hcs hcnt2;omega
     have hLb_s2:2 * Lb.length≤ Lb.sum:=ch_H3__b7 hLb_ge2
     have hBs:w+(u+Lb.sum)=d:=by
       have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
     clear * - hc hmax_c hsum_rel hLb_s2 hBs hdC hBc hCc hBC_pq hB4 hLb_len hu_le hc2_ge1 hc2_le2 hp4 hpq;omega
   · have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right (by omega)
     have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,take_zero,sum_nil]
     have hge:=ch_H3__L hLb_ge2 (k:=p - 3) (by omega)
     clear * - hge hw5 hp4;omega
 rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
     (f_free:=p - 3) (dres:=5) (A := -1) (B:=(w : ℤ) - 2)
     (by clear * - hw5;omega) (by clear * - hw5;omega) (by clear * - hw5;omega)
     (by clear * - hlen;omega) hU_lo hL_hi with
   ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
 · by_cases h0:5+(C1f.sum : ℤ) - (B1f.sum : ℤ)=0
   ·
     let B1:=B1f;let B2:=u::ₘB2f;let C1:=3::ₘ3::ₘC1f;let C2:=2::ₘC2f
     have hB_v2:B=w::ₘ(B1+B2):=by
       rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔ1:(C1.sum : ℤ) - (B1.sum : ℤ)=1:=by
       dsimp only [B1,C1];simp only [sum_cons];clear * - h0;omega
     have hc2_ok:B2=0∨C2=0∨(w : ℤ) - 4≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∨
         ∃ a b,a ∈ ((Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)) ∧
                b ∈ ((Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)) ∧
                Nat.Coprime a b:=by
       by_cases hw5':w=5
       · exact Or.inr (Or.inr (Or.inl (by rw [hΔ1,hw5'];decide)))
       · have hw6:6≤ w:=by clear * - hw5 hw5';omega
         have h3_C2f:3 ∈ C2f:=by
           by_contra hno3
           have hC2f_2 : ∀ y ∈ C2f,y=2:=fun y hy => by
             have hmem:y ∈ Lc:=mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inr hy))
             have h1:=hLc_ge2 y hmem;have h2:=hLc_le3 y hmem;have hne3:y≠ 3:=fun h => hno3 (h ▸ hy);clear * - h1 h2 hne3;omega
           have hC2f_card_c2:C2f.card≤ c2 - 1:=by
             have hle:C2f≤ (Lc:Multiset ℕ):=by rw [← hCe];exact Multiset.le_add_left _ _
             have hcnt:C2f.count 2≤ c2 - 1:=by
               have h2le:((Lc:Multiset ℕ)).count 2≤ c2 - 1:=by
                 dsimp only [Lc];simp only [← coe_add,coe_replicate,count_add,count_replicate,ite_true]
                 rw [if_neg (by decide)];clear * -;omega
               exact le_trans (Multiset.count_le_of_le 2 hle) h2le
             have hrep:C2f=Multiset.replicate C2f.card 2:=eq_replicate.mpr ⟨rfl,hC2f_2⟩
             have hcc:C2f.count 2=C2f.card:=by
               conv_lhs => rw [hrep]
               rw [count_replicate,if_pos rfl]
             clear * - hcnt hcc;omega
           have hC2f_card:C2f.card≤ 1:=by clear * - hC2f_card_c2 hc2_le2;omega
           have hC2f_sum:C2f.sum≤ 2:=by
             have hrep:C2f=Multiset.replicate C2f.card 2:=eq_replicate.mpr ⟨rfl,hC2f_2⟩
             have hs:C2f.sum=C2f.card * 2:=by
               conv_lhs => rw [hrep]
               rw [sum_replicate,smul_eq_mul]
             clear * - hs hC2f_card;omega
           have hbal2:(w - 4)+(u+B2f.sum)=2+C2f.sum:=by
             have h1:w+(B1.sum+(u+B2f.sum))=d:=by
               have h:=congrArg Multiset.sum hB_v2;simp only [hB.2.1,sum_cons,sum_add,B2] at h;clear * - h;omega
             have h2:3+(C1.sum+(2+C2f.sum))=d:=by
               have h:=congrArg Multiset.sum hC_v2;simp only [hC.2.1,sum_cons,sum_add,C2] at h;clear * - h;omega
             clear * - h1 h2 hΔ1 hw6;omega
           have hB2f_0:B2f=0:=by
             by_contra hne
             rcases exists_mem_of_ne_zero hne with ⟨x,hx⟩
             have hx2:2≤ x:=hLb_ge2 x (mem_coe.mp (by rw [← hBe];exact mem_add.mpr (Or.inr hx)))
             have hxle:x≤ B2f.sum:=le_sum_of_mem hx;clear * - hx2 hxle hbal2 hw6 hu_ge2 hC2f_sum;omega
           have hB2c:B2.card=1:=by dsimp only [B2];rw [hB2f_0];simp
           have hC2c:C2.card=C2f.card+1:=by dsimp only [C2];rw [card_cons]
           clear * - hcard2 hB2c hC2c hC2f_card hC2f_card_c2 hp4 hpq hB4 hBC_pq hCc hc3_ge3 hc2_ge1;omega
         exact Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem h3_C2f))),
           by decide⟩))
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ1];decide) (by rw [hΔ1];clear * - hw5;omega)
       (Or.inl (by rw [hΔ1];decide)) (Or.inl (by rw [hΔ1];clear * - hw5;omega))
       (Or.inr (Or.inr (Or.inl (by rw [hΔ1])))) hc2_ok
   · by_cases hwm3:5+(C1f.sum : ℤ) - (B1f.sum : ℤ)=(w : ℤ) - 3∧u≠ 2
     · rcases hwm3 with ⟨hΔ_wm3,hu_ne2⟩
       have hu_ge4:4≤ u:=by clear * - hu_ge2 hu3 hu_ne2;omega
       by_cases hswap_ok:(w - 2) % 3≠ 0∨B1f=0∨(∃ x ∈ B1f,x % 3≠ 0)∨2 ∈ C1f
       ·
         let B1:=B1f;let B2:=u::ₘB2f;let C1:=3::ₘ3::ₘC1f;let C2:=2::ₘC2f
         have hB_v2:B=w::ₘ(B1+B2):=by
           rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
         have hC_v2:C=3::ₘ(C1+C2):=by
           rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
         have hcard1:B1.card+C1.card+1=p:=by
           dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
         have hcard2:B2.card+C2.card+1=q:=by
           have h1:B.card=B1.card+B2.card+1:=by
             have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
           have h2:C.card=C1.card+C2.card+1:=by
             have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
           clear * - h1 h2 hBC_pq hcard1;omega
         have hΔ2:(C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 2:=by
           dsimp only [B1,C1];simp only [sum_cons];clear * - hΔ_wm3;omega
         have hc1_ok:B1=0∨C1=0∨(C1.sum : ℤ) - (B1.sum : ℤ)≤ 1 ∨
             ∃ a b,a ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)) ∧
                    b ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1))∧Nat.Coprime a b:=by
           rcases hswap_ok with hw2_m3 | hB1_0 | ⟨x,hxB1,hx3⟩ | h2C1
           · refine Or.inr (Or.inr (Or.inr ⟨w - 2,3,?_,?_,ch_H3__g hw2_m3⟩))
             · have habs:Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))=w - 2:=by rw [hΔ2];clear * - hw5;omega
               rw [habs];exact mem_cons_self _ _
             · exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _)))
           · exact Or.inl hB1_0
           · exact Or.inr (Or.inr (Or.inr ⟨x,3,
               mem_cons_of_mem (mem_add.mpr (Or.inl hxB1)),
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
               ch_H3__g hx3⟩))
           · exact Or.inr (Or.inr (Or.inr ⟨2,3,
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_of_mem h2C1)))),
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
               by decide⟩))
         exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
           hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ2];clear * - hw5;omega) (by rw [hΔ2])
           (Or.inl (by rw [hΔ2];clear * - hw5;omega)) (Or.inl (by rw [hΔ2];clear * - hw5;omega))
           hc1_ok (Or.inr (Or.inr (Or.inl (by rw [hΔ2];clear * - hw5;omega))))
       ·
         have hw_m3:w % 3=2:=by
           have h1:(w - 2) % 3=0:=by by_contra h;exact hswap_ok (Or.inl h)
           clear * - h1 hw5;omega
         have hB1_ne:B1f≠ 0:=fun h => hswap_ok (Or.inr (Or.inl h));rcases exists_mem_of_ne_zero hB1_ne with ⟨b,hb_mem⟩
         have hb_m3:b % 3=0:=by by_contra h;exact hswap_ok (Or.inr (Or.inr (Or.inl ⟨b,hb_mem,h⟩)))
         have hb_ge3:3≤ b:=by
           have h2:=hLb_ge2 b (mem_coe.mp (by rw [← hBe];exact mem_add.mpr (Or.inl hb_mem)))
           clear * - h2 hb_m3;omega
         have hb_ne_u:b≠ u:=fun h => hu3 (h ▸ hb_m3);let B1f':=B1f.erase b;have hB1_er:b::ₘB1f'=B1f:=cons_erase hb_mem
         have hB1f'_c:B1f'.card+1=B1f.card:=by
           have:=congrArg Multiset.card hB1_er;rw [card_cons] at this;exact this
         have hB1f'_s:b+B1f'.sum=B1f.sum:=by
           have:=congrArg Multiset.sum hB1_er;rw [sum_cons] at this;exact this
         by_cases hbu:b < u
         · by_cases hbu0:(w : ℤ) - 3+(b : ℤ) - (u : ℤ)=0
           ·
             let B1:=u::ₘB1f';let B2:=b::ₘB2f;let C1:=3::ₘ3::ₘC1f;let C2:=2::ₘC2f
             have hB_v2:B=w::ₘ(B1+B2):=by
               rw [hB_sp,← hBe,← hB1_er];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
             have hC_v2:C=3::ₘ(C1+C2):=by
               rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
             have hcard1:B1.card+C1.card+1=p:=by
               dsimp only [B1,C1];simp only [card_cons];clear * - hB1f'_c hfc hp4;omega
             have hcard2:B2.card+C2.card+1=q:=by
               have h1:B.card=B1.card+B2.card+1:=by
                 have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
               have h2:C.card=C1.card+C2.card+1:=by
                 have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
               clear * - h1 h2 hBC_pq hcard1;omega
             have hΔ1:(C1.sum : ℤ) - (B1.sum : ℤ)=1:=by
               dsimp only [B1,C1];simp only [sum_cons];clear * - hB1f'_s hΔ_wm3 hbu0;omega
             have hb_eq3:b=3:=by clear * - hb_ge3 hu_le hbu0;omega
             exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
               hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ1];decide) (by rw [hΔ1];clear * - hw5;omega)
               (Or.inl (by rw [hΔ1];decide)) (Or.inl (by rw [hΔ1];clear * - hw5;omega))
               (Or.inr (Or.inr (Or.inl (by rw [hΔ1]))))
               (Or.inr (Or.inr (Or.inr ⟨3,2,
                 mem_cons_of_mem (mem_add.mpr (Or.inl (hb_eq3 ▸ mem_cons_self _ _))),
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
                 by decide⟩)))
           ·
             let B1:=u::ₘB1f';let B2:=b::ₘB2f;let C1:=2::ₘ3::ₘC1f;let C2:=3::ₘC2f
             have hB_v2:B=w::ₘ(B1+B2):=by
               rw [hB_sp,← hBe,← hB1_er];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
             have hC_v2:C=3::ₘ(C1+C2):=by
               rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
             have hcard1:B1.card+C1.card+1=p:=by
               dsimp only [B1,C1];simp only [card_cons];clear * - hB1f'_c hfc hp4;omega
             have hcard2:B2.card+C2.card+1=q:=by
               have h1:B.card=B1.card+B2.card+1:=by
                 have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
               have h2:C.card=C1.card+C2.card+1:=by
                 have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
               clear * - h1 h2 hBC_pq hcard1;omega
             have hΔ':(C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 3+(b : ℤ) - (u : ℤ):=by
               dsimp only [B1,C1];simp only [sum_cons];clear * - hB1f'_s hΔ_wm3;omega
             have habs2:Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ)))=u - b:=by
               rw [hΔ'];clear * - hbu;omega
             have hub3:(u - b) % 3≠ 0:=by clear * - hu3 hb_m3 hbu;omega
             exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
               hB_v2 hC_v2 hcard1 hcard2
               (by rw [hΔ'];clear * - hb_ge3 hu_le hbu0;omega)
               (by rw [hΔ'];clear * - hbu;omega)
               (Or.inl (by rw [hΔ'];clear * - hbu0;omega))
               (Or.inl (by rw [hΔ'];clear * - hbu;omega))
               (Or.inr (Or.inr (Or.inr ⟨2,3,
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
                 by decide⟩)))
               (Or.inr (Or.inr (Or.inr ⟨u - b,3,
                 by rw [habs2];exact mem_cons_self _ _,
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
                 ch_H3__g hub3⟩)))
         ·
           have hb6:6≤ b:=by clear * - hu_ge4 hb_m3 hbu hb_ne_u;omega
           let B1:=w::ₘB1f';let B2:=u::ₘB2f;let C1:=3::ₘ3::ₘC1f;let C2:=2::ₘC2f
           have hB_v2:B=b::ₘ(B1+B2):=by
             rw [hB_sp,← hBe,← hB1_er];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
           have hC_v2:C=3::ₘ(C1+C2):=by
             rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
           have hcard1:B1.card+C1.card+1=p:=by
             dsimp only [B1,C1];simp only [card_cons];clear * - hB1f'_c hfc hp4;omega
           have hcard2:B2.card+C2.card+1=q:=by
             have h1:B.card=B1.card+B2.card+1:=by
               have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
             have h2:C.card=C1.card+C2.card+1:=by
               have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
             clear * - h1 h2 hBC_pq hcard1;omega
           have hΔb:(C1.sum : ℤ) - (B1.sum : ℤ)=(b : ℤ) - 2:=by
             dsimp only [B1,C1];simp only [sum_cons];clear * - hB1f'_s hΔ_wm3;omega
           exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hb6;omega)
             hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔb];clear * - hb6;omega) (by rw [hΔb])
             (Or.inl (by rw [hΔb];clear * - hb6;omega)) (Or.inl (by rw [hΔb];clear * - hb6;omega))
             (Or.inr (Or.inr (Or.inr ⟨w,3,
               mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
               ch_H3__g (by clear * - hw_m3;omega)⟩)))
             (Or.inr (Or.inr (Or.inl (by rw [hΔb];clear * - hb6;omega))))
     ·
       let B1:=B1f;let B2:=u::ₘB2f;let C1:=2::ₘ3::ₘC1f;let C2:=3::ₘC2f
       have hB_v2:B=w::ₘ(B1+B2):=by
         rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
       have hC_v2:C=3::ₘ(C1+C2):=by
         rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
       have hcard1:B1.card+C1.card+1=p:=by
         dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
       have hcard2:B2.card+C2.card+1=q:=by
         have h1:B.card=B1.card+B2.card+1:=by
           have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
         have h2:C.card=C1.card+C2.card+1:=by
           have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
         clear * - h1 h2 hBC_pq hcard1;omega
       have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=5+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
         dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
       exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
         hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi)
         (Or.inl (by rw [hΔ_eq];exact h0))
         (by rw [hΔ_eq]
             by_cases hu2:u=2
             · subst hu2;exact Or.inr (Or.inl ⟨mem_cons_self _ _,mem_cons_self _ _⟩)
             · exact Or.inl (fun heq => hwm3 ⟨heq,hu2⟩))
         (Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
           by decide⟩)))
         (Or.inr (Or.inr (Or.inr ⟨u,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           ch_H3__g hu3⟩)))
 · have hjc_s:(p - 3) - (k0+1)=(p - 3) - k0 - 1:=by omega
   rw [hjc_s] at hU_lt
   exact ch_H3__ap (wg:=w) (vg:=3) (b1r:=0) (b2r:={u}) (c1r:={2,3}) (c2r:={3}) (Lb:=Lb) (Lc:=Lc)
     hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hw5 (by decide) (by decide)
     (pairwise_sort _ _) hLc_sort hLb_le hLc_ge2 hLc_le3
     hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
     (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hL_gt;omega)
     (Or.inl (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hU_lt;omega))
     ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩
     ⟨u,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
       mem_add.mpr (Or.inr (mem_singleton_self _)),
       ch_H3__g hu3⟩

private lemma ch_H3__bY {d p q s w c3 : ℕ} {B C Br:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hCmax : ∀ y ∈ C,y≤ 3)
   (hB_eq:B=w::ₘBr) (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate 1 2)
   (hc3_ge3:3≤ c3) (hw5:5≤ w) (hBr3 : ∀ x ∈ Br,x % 3=0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3 * c3+2=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at h;clear * - h;omega
 have hBr_sum3:Br.sum % 3=0:=ch_H3__B hBr3
 have hw_mod3:w % 3=2:=by
   have hBs:w+Br.sum=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons] using h.symm
   clear * - hBs hdC hBr_sum3;omega
 have hCc:C.card=c3+1:=by
   have h:=congrArg Multiset.card hC_eq;simpa [card_add,card_replicate] using h
 have hBc:B.card=Br.card+1:=by
   have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
 by_cases hBp:B.card≤ p
 · have hc2_1:C.count 2=1:=by
     rw [hC_eq,count_add,count_replicate,count_replicate,if_neg (by decide),if_pos rfl]
   have hBr_f1:Br.filter (fun x => x % 3=1)=0 :=
     filter_eq_nil.mpr (fun x hx => by have:=hBr3 x hx;omega)
   have hBr_f2:Br.filter (fun x => x % 3=2)=0 :=
     filter_eq_nil.mpr (fun x hx => by have:=hBr3 x hx;omega)
   have hmod:(B.filter (fun x => x % 3=2)).card=(B.filter (fun x => x % 3=1)).card+C.count 2:=by
     rw [hB_eq,hc2_1,filter_cons,filter_cons,hBr_f1,hBr_f2];simp [hw_mod3]
   exact _bZ hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq (by clear * - hc2_1 hB4;omega) hmod
 · have hBr_ge2 : ∀ x ∈ Br,2≤ x:=fun x hx =>
     hB2 x (by rw [hB_eq];exact mem_cons_of_mem hx)
   have hBr_ne:Br≠ 0:=by intro h0;rw [h0,card_zero] at hBc;clear * - hBc hB4;omega
   rcases ch_H3__b8 hBr_ne with ⟨m,hm_mem,hm_max⟩;have hm3:m % 3=0:=hBr3 m hm_mem
   have hm_ge3:3≤ m:=by have:=hBr_ge2 m hm_mem;clear * - this hm3;omega
   by_cases hm_eq3:m=3
   · have hBr_all3 : ∀ x ∈ Br,x=3:=fun x hx => by
       have h1:=hBr_ge2 x hx;have h2:=hBr3 x hx;have h3:=hm_max x hx;clear * - h1 h2 h3 hm_eq3;omega
     have hBr_rep:Br=Multiset.replicate Br.card 3:=eq_replicate.mpr ⟨rfl,hBr_all3⟩;set k_cyc:=if p % 2=0 then 2 else 3 with hk_def;set t:=(p - k_cyc) / 2 with ht_def
     have hk2:2≤ k_cyc:=by dsimp only [k_cyc];split_ifs <;> omega
     have h2t:k_cyc+2 * t=p:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have ht1:1≤ t:=by dsimp only [t,k_cyc];split_ifs <;> omega
     have hBr_ge:k_cyc+t≤ Br.card:=by clear * - hBp hBc h2t hk2 ht1;omega
     have hc3_ge:k_cyc+t≤ c3+1:=by
       have hBs:w+Br.card * 3=d:=by
         have h:=congrArg Multiset.sum hB_eq;rw [hB.2.1,sum_cons,hBr_rep,sum_replicate,smul_eq_mul] at h;exact h.symm
       clear * - hBs hdC hw5 hBr_ge;omega

     let B1:=w::ₘMultiset.replicate (Br.card - k_cyc - t) 3;let B2:=Multiset.replicate t 3;let C1:=Multiset.replicate (c3+1 - k_cyc - t) 3;let C2:=2::ₘMultiset.replicate (t - 1) 3
     have hB_sp:B=Multiset.replicate k_cyc 3+(B1+B2):=by
       rw [hB_eq,hBr_rep];dsimp only [B1,B2]
       have h3:Br.card=k_cyc+((Br.card - k_cyc - t)+t):=by clear * - hBr_ge;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,← singleton_add];abel
     have hC_sp:C=Multiset.replicate k_cyc 3+(C1+C2):=by
       rw [hC_eq];dsimp only [C1,C2]
       have h3:c3=k_cyc+((c3+1 - k_cyc - t)+(t - 1)):=by clear * - hc3_ge ht1 hk2;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_one,← singleton_add];abel
     have hcard2:k_cyc+(B2.card+C2.card)=p:=by
       dsimp only [B2,C2];simp only [card_cons,card_replicate];clear * - h2t ht1;omega
     have hcard1:k_cyc+(B1.card+C1.card)=q:=by
       have h1:B.card=k_cyc+(B1.card+B2.card):=by
         have h:=congrArg Multiset.card hB_sp;simpa [card_add,card_replicate] using h
       have h2:C.card=k_cyc+(C1.card+C2.card):=by
         have h:=congrArg Multiset.card hC_sp;simpa [card_add,card_replicate] using h
       clear * - h1 h2 hBC_pq hcard2;omega
     have hsum2:B2.sum=1+C2.sum:=by
       dsimp only [B2,C2];simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - ht1;omega
     have hsum1:1+B1.sum=C1.sum:=by
       have hBs:k_cyc * 3+(B1.sum+B2.sum)=d:=by
         have h:=congrArg Multiset.sum hB_sp;simpa [hB.2.1,sum_add,sum_replicate,smul_eq_mul] using h.symm
       have hCs:k_cyc * 3+(C1.sum+C2.sum)=d:=by
         have h:=congrArg Multiset.sum hC_sp;simpa [hC.2.1,sum_add,sum_replicate,smul_eq_mul] using h.symm
       clear * - hBs hCs hsum2;omega
     have hC1_ne:C1≠ 0:=by intro h0;rw [h0,sum_zero] at hsum1;clear * - hsum1;omega
     have hB2_ne:B2≠ 0:=by
       intro h0
       have h0c:B2.card=0:=by rw [h0];rfl
       have htc:B2.card=t:=card_replicate t 3;clear * - h0c htc ht1;omega
     rcases _bG (p:=q) (q:=p) (s:=s) hk2 (by clear * - hpqs;omega) hB_sp hC_sp
         hB2 hC2 hB.2.1 hcard1 hcard2 hC1_ne hB2_ne hsum1 hsum2 with
       ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩
   · have hm6:6≤ m:=by clear * - hm3 hm_ge3 hm_eq3;omega
     let Bfree:=Br.erase m;have hBr_er:m::ₘBfree=Br:=cons_erase hm_mem
     let Lb:=Bfree.sort (· ≤ ·)
     let Lc:=List.replicate (c3 - 3) 3;have hLb_ms:(Lb:Multiset ℕ)=Bfree:=sort_eq _ _
     have hLb_len:Lb.length=Br.card - 1:=by
       rw [length_sort];have:=congrArg Multiset.card hBr_er;rw [card_cons] at this;omega
     have hLc_len:Lc.length=c3 - 3:=length_replicate
     have hLc_sort:Lc.Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
     have hLb_ge3 : ∀ x ∈ Lb,3≤ x:=fun x hx => by
       have hm':x ∈ Br:=mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx);have h1:=hBr_ge2 x hm';have h2:=hBr3 x hm';clear * - h1 h2;omega
     have hLb_le : ∀ x ∈ Lb,x≤ m:=fun x hx =>
       hm_max x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx))
     have hLb_m3 : ∀ x ∈ Lb,x % 3=0:=fun x hx =>
       hBr3 x (mem_of_mem_erase (hLb_ms ▸ mem_coe.mpr hx))
     have hLc_all3 : ∀ y ∈ Lc,y=3:=fun y hy => (List.mem_replicate.mp hy).2
     have hB_sp:B=m::ₘ(0+{w}+(Lb:Multiset ℕ)):=by
       rw [hB_eq,← hBr_er,hLb_ms];simp only [zero_add,← singleton_add];abel
     have hC_sp:C=3::ₘ(({2,3}:Multiset ℕ)+{3}+(Lc:Multiset ℕ)):=by
       rw [hC_eq];dsimp only [Lc]
       have h3:c3=1+1+1+(c3 - 3):=by clear * - hc3_ge3;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_one,coe_replicate,
         insert_eq_cons,← singleton_add]
       abel
     have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
       clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc3_ge3 hB4;omega
     have hGb:ch_H3__ac (m - 2) Lb:=ch_H3__J (lo:=2) (hi:=m)
       (fun x hx => by have:=hLb_ge3 x hx;omega) hLb_le
     have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3)
       (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
     have hU_lo:(-1 : ℤ)≤ 5+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
         (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
       by_cases hf:p - 3≤ Lc.length
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
         have h0:(p - 3) - Lc.length=0:=by omega
         rw [hsub,h0];simp only [_c5,take_zero,sum_nil];omega
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
         rw [hsub];simp only [ch_H3__x,Nat.sub_self,drop_zero]
         have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
         have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
         rw [hrem] at hc
         have hsum_rel:m+(w+Lb.sum)=3+(2+3+3+Lc.sum):=by
           have h1:m+(w+Lb.sum)=d:=by
             have h:=congrArg Multiset.sum hB_sp
             simp only [hB.2.1,sum_cons,sum_add,sum_singleton,
               zero_add,sum_coe] at h;clear * - h;omega
           have h2:3+(2+3+3+Lc.sum)=d:=by
             have h:=congrArg Multiset.sum hC_sp
             simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe,
               insert_eq_cons] at h;clear * - h;omega
           clear * - h1 h2;omega
         have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=q - 3)
           (by clear * - hlen hf hp4 hpq;omega)
         clear * - hc hsum_rel hge hm6 hw5 hp4 hpq;omega
     have hL_hi:5+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
         (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (m : ℤ) - 2:=by
       have hLb_big:p - 3≤ Lb.length:=by clear * - hBp hBc hLb_len hp4;omega
       have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right hLb_big;have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,take_zero,sum_nil]
       have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=p - 3) hLb_big
       clear * - hge hm6 hp4;omega
     rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
         (f_free:=p - 3) (dres:=5) (A := -1) (B:=(m : ℤ) - 2)
         (by clear * - hm6;omega) (by clear * - hm6;omega) (by clear * - hm6;omega)
         (by clear * - hlen;omega) hU_lo hL_hi with
       ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
     · let B1:=B1f;let B2:=w::ₘB2f;let C1:=2::ₘ3::ₘC1f;let C2:=3::ₘC2f
       have hB_v2:B=m::ₘ(B1+B2):=by
         rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [zero_add,← singleton_add];abel
       have hC_v2:C=3::ₘ(C1+C2):=by
         rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
       have hcard1:B1.card+C1.card+1=p:=by
         dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
       have hcard2:B2.card+C2.card+1=q:=by
         have h1:B.card=B1.card+B2.card+1:=by
           have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
         have h2:C.card=C1.card+C2.card+1:=by
           have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
         clear * - h1 h2 hBC_pq hcard1;omega
       have hB1f_m3:B1f.sum % 3=0:=ch_H3__B (fun x hx =>
         hLb_m3 x (mem_coe.mp (by rw [← hBe];exact mem_add.mpr (Or.inl hx))))
       have hC1f_m3:C1f.sum % 3=0:=ch_H3__B (fun y hy => by
         have:=hLc_all3 y (mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inl hy)));omega)
       have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=5+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
         dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
       exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hm6;omega)
         hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi)
         (Or.inl (by rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3;omega))
         (Or.inl (by rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3 hm3;omega))
         (Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
           by decide⟩)))
         (Or.inr (Or.inr (Or.inr ⟨w,3,
           mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           ch_H3__g (by clear * - hw_mod3;omega)⟩)))
     · have hjc_s:(p - 3) - (k0+1)=(p - 3) - k0 - 1:=by omega
       rw [hjc_s] at hU_lt
       exact ch_H3__ap (wg:=m) (vg:=3) (b1r:=0) (b2r:={w}) (c1r:={2,3}) (c2r:={3}) (Lb:=Lb) (Lc:=Lc)
         hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 (by clear * - hm6;omega) (by decide) (by decide)
         (pairwise_sort _ _) hLc_sort hLb_le
         (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
         hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
         (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hL_gt;omega)
         (Or.inl (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hU_lt;omega))
         ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩
         ⟨w,3,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),
           ch_H3__g (by clear * - hw_mod3;omega)⟩

private lemma ch_H3__bZ {d p q s w c3 : ℕ} {B C Br:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hBmax : ∀ x ∈ B,x≤ w)
   (hB_eq:B=w::ₘBr) (hC_eq:C=Multiset.replicate c3 3+Multiset.replicate 2 2)
   (hc3_ge3:3≤ c3) (hw5:5≤ w) (hBr3 : ∀ x ∈ Br,x % 3=0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3 * c3+4=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at h;clear * - h;omega
 have hBr_sum3:Br.sum % 3=0:=ch_H3__B hBr3
 have hw_mod3:w % 3=1:=by
   have hBs:w+Br.sum=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons] using h.symm
   clear * - hBs hdC hBr_sum3;omega
 have hw7:7≤ w:=by clear * - hw5 hw_mod3;omega
 have hCc:C.card=c3+2:=by
   have h:=congrArg Multiset.card hC_eq;simpa [card_add,card_replicate] using h
 have hBc:B.card=Br.card+1:=by
   have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
 have hq5:5≤ q:=by clear * - hB4 hCc hc3_ge3 hBC_pq hpq;omega
 let Lb:=Br.sort (· ≤ ·)
 let Lc:=List.replicate (c3 - 3) 3;have hLb_ms:(Lb:Multiset ℕ)=Br:=sort_eq _ _;have hLb_len:Lb.length=Br.card:=length_sort _;have hLc_len:Lc.length=c3 - 3:=length_replicate
 have hLc_sort:Lc.Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
 have hLb_ge3 : ∀ x ∈ Lb,3≤ x:=fun x hx => by
   have hm':x ∈ Br:=hLb_ms ▸ mem_coe.mpr hx
   have h1:=hB2 x (by rw [hB_eq];exact mem_cons_of_mem hm')
   have h2:=hBr3 x hm';clear * - h1 h2;omega
 have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx =>
   hBmax x (by rw [hB_eq];exact mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))
 have hLb_m3 : ∀ x ∈ Lb,x % 3=0:=fun x hx => hBr3 x (hLb_ms ▸ mem_coe.mpr hx);have hLc_all3 : ∀ y ∈ Lc,y=3:=fun y hy => (List.mem_replicate.mp hy).2
 have hB_sp:B=w::ₘ(0+0+(Lb:Multiset ℕ)):=by
   rw [hB_eq,hLb_ms];simp
 have hC_sp:C=3::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+(Lc:Multiset ℕ)):=by
   rw [hC_eq];dsimp only [Lc]
   have h3:c3=1+1+1+(c3 - 3):=by clear * - hc3_ge3;omega
   have h2:(2 : ℕ)=1+1:=rfl
   conv_lhs => rw [h3,h2]
   simp only [replicate_add,replicate_one,coe_replicate,
     insert_eq_cons,← singleton_add]
   abel
 have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
   clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc3_ge3;omega
 have hsum_rel:w+Lb.sum=13+Lc.sum:=by
   have h1:w+Lb.sum=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
   have h2:3+(2+3+(2+3)+Lc.sum)=d:=by
     have h:=congrArg Multiset.sum hC_sp
     simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe,
       insert_eq_cons] at h;clear * - h;omega
   clear * - h1 h2;omega
 have hGb:ch_H3__ac (w - 2) Lb:=ch_H3__J (lo:=2) (hi:=w)
   (fun x hx => by have:=hLb_ge3 x hx;omega) hLb_le
 have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3)
   (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
 have hU_lo:(-1 : ℤ)≤ 5+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
     (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
   by_cases hf:p - 3≤ Lc.length
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
     have h0:(p - 3) - Lc.length=0:=by omega
     rw [hsub,h0];simp only [_c5,take_zero,sum_nil];omega
   · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
     rw [hsub];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=q - 3)
       (by clear * - hlen hf hp4 hpq;omega)
     clear * - hc hsum_rel hge hw7 hq5 hp4 hpq;omega
 have hL_hi:5+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
     (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (w : ℤ) - 2:=by
   by_cases hf:Lb.length≤ p - 3
   · have hm_min:min Lb.length (p - 3)=Lb.length:=Nat.min_eq_left hf;rw [hm_min];simp only [ch_H3__x,Nat.sub_self,drop_zero]
     have hc:=ch_H3__D Lc (k:=(p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq;omega)
     have hrem:Lc.length - ((p - 3) - Lb.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
     rw [hrem] at hc
     have hmax3:ch_H3__x Lc (q - 3)=(q - 3) * 3:=ch_H3__bu hLc_all3 (by clear * - hlen hf hp4 hpq;omega)
     clear * - hc hmax3 hsum_rel hq5;omega
   · have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right (by omega)
     have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,take_zero,sum_nil]
     have hge:=ch_H3__L (fun x hx => by have:=hLb_ge3 x hx;omega) (k:=p - 3) (by omega)
     clear * - hge hw7 hp4;omega
 rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
     (f_free:=p - 3) (dres:=5) (A := -1) (B:=(w : ℤ) - 2)
     (by clear * - hw7;omega) (by clear * - hw7;omega) (by clear * - hw7;omega)
     (by clear * - hlen;omega) hU_lo hL_hi with
   ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
 · let B1:=B1f;let B2:=B2f;let C1:=2::ₘ3::ₘC1f;let C2:=2::ₘ3::ₘC2f
   have hB_v2:B=w::ₘ(B1+B2):=by rw [hB_sp,← hBe];simp [B1,B2]
   have hC_v2:C=3::ₘ(C1+C2):=by
     rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
   have hcard1:B1.card+C1.card+1=p:=by
     dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
   have hcard2:B2.card+C2.card+1=q:=by
     have h1:B.card=B1.card+B2.card+1:=by
       have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
     have h2:C.card=C1.card+C2.card+1:=by
       have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1;omega
   have hB1f_m3:B1f.sum % 3=0:=ch_H3__B (fun x hx =>
     hLb_m3 x (mem_coe.mp (by rw [← hBe];exact mem_add.mpr (Or.inl hx))))
   have hC1f_m3:C1f.sum % 3=0:=ch_H3__B (fun y hy => by
     have:=hLc_all3 y (mem_coe.mp (by rw [← hCe];exact mem_add.mpr (Or.inl hy)));omega)
   have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=5+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
     dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
   exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw7;omega)
     hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];exact hlo) (by rw [hΔ_eq];exact hhi)
     (Or.inl (by rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3;omega))
     (Or.inl (by rw [hΔ_eq];clear * - hB1f_m3 hC1f_m3 hw_mod3;omega))
     (Or.inr (Or.inr (Or.inr ⟨2,3,
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
       by decide⟩)))
     (Or.inr (Or.inr (Or.inr ⟨2,3,
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
       by decide⟩)))
 · have hjc_s:(p - 3) - (k0+1)=(p - 3) - k0 - 1:=by omega
   rw [hjc_s] at hU_lt
   exact ch_H3__ap (wg:=w) (vg:=3) (b1r:=0) (b2r:=0) (c1r:={2,3}) (c2r:={2,3}) (Lb:=Lb) (Lc:=Lc)
     hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 (by clear * - hw7;omega) (by decide) (by decide)
     (pairwise_sort _ _) hLc_sort hLb_le
     (fun y hy => by rw [hLc_all3 y hy];decide) (fun y hy => by rw [hLc_all3 y hy])
     hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
     (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hL_gt;omega)
     (Or.inl (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];clear * - hU_lt;omega))
     ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩
     ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩

private lemma _ce {d p q s w : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hC4:4≤ C.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hwB:w ∈ B) (hBmax : ∀ x ∈ B,x≤ w) (hCmax : ∀ y ∈ C,y≤ 3)
   (hw5:5≤ w) (hc2_ge1:1≤ C.count 2) (hc2_le2:C.count 2≤ 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set c2:=C.count 2;set c3:=C.count 3
 have hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2:=by
   rw [add_comm];exact _b2 hC2 hCmax
 have hCcs:=_am (fun y hy => by have:=hC2 y hy;omega) hCmax
 have hC1_0:C.count 1=0:=count_eq_zero.mpr (fun h => by have:=hC2 1 h;omega)
 have hCc:C.card=c3+c2:=by rw [hC1_0] at hCcs;clear * - hCcs;omega
 have hdC:3 * c3+2 * c2=d:=by
   have h:=hCcs.2;rw [hC1_0,hC.2.1] at h;clear * - h;omega
 let Br:=B.erase w;have hB_er:w::ₘBr=B:=cons_erase hwB;have hBr_ge2 : ∀ x ∈ Br,2≤ x:=fun x hx => hB2 x (hB_er ▸ mem_cons_of_mem hx)
 have hBr_s2:2 * Br.card≤ Br.sum:=by
   have:=_a hBr_ge2;clear * - this;omega
 have hd_ge11:11≤ d:=by
   have hBs:w+Br.sum=d:=by
     have h:=congrArg Multiset.sum hB_er;simpa [hB.2.1,sum_cons] using h
   have hBc:Br.card+1=B.card:=by
     have h:=congrArg Multiset.card hB_er;simpa [card_cons] using h
   clear * - hBs hBc hB4 hBr_s2 hw5;omega
 have hc3_ge3:3≤ c3:=by clear * - hC4 hCc hdC hd_ge11 hc2_ge1 hc2_le2;omega
 by_cases hnon3 : ∃ u ∈ Br,u % 3≠ 0
 · rcases hnon3 with ⟨u,huBr,hu3⟩;have hBr_er:u::ₘ(Br.erase u)=Br:=cons_erase huBr
   exact ch_H3__bK hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hBmax
     (by rw [← hB_er,← hBr_er]) hC_eq hc2_ge1 hc2_le2 hc3_ge3 hw5 hu3
 · have hBr3 : ∀ x ∈ Br,x % 3=0:=fun x hx => by by_contra h;exact hnon3 ⟨x,hx,h⟩
   by_cases hc2_1:c2=1
   · exact ch_H3__bY hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax
       hB_er.symm (hc2_1 ▸ hC_eq) hc3_ge3 hw5 hBr3
   · have hc2_2:c2=2:=by clear * - hc2_ge1 hc2_le2 hc2_1;omega
     exact ch_H3__bZ hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hBmax
       hB_er.symm (hc2_2 ▸ hC_eq) hc3_ge3 hw5 hBr3

private lemma proof_H3 : root_H3 := by
 intro d p q s w B C hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hBmax hCmax hw5 h2in hc2_le2
 by_cases hc2_0:C.count 2=0
 · exact _cg hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hBmax hCmax hw5 h2in hc2_0
 · exact _ce hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hBmax hCmax hw5
     (by clear * - hc2_0;omega) hc2_le2

private lemma ch_H4__bx {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _c5 L k=k * c:=by
 rw [_c5,ch_H3__bj (fun x hx => h x (List.mem_of_mem_take hx)),
   List.length_take_of_le hk]

private lemma ch_H4__k {n : ℕ} (h:Odd n):Nat.Coprime n 2:=by
 rcases h with ⟨k,rfl⟩;rw [Nat.coprime_comm]
 exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)

private lemma ch_H4__c3 {d p q s w c2 o1 : ℕ} {B C Br:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hB_eq:B=w::ₘBr) (hC_eq:C=3::ₘMultiset.replicate c2 2)
   (hw5:5≤ w) (ho1_mem:o1 ∈ Br) (ho1_odd:Odd o1)
   (hstar:2 * (p - 1)≤ w - 2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3+2 * c2=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_cons,sum_replicate,smul_eq_mul] at h;clear * - h;omega
 have hBr_ge2 : ∀ x ∈ Br,2≤ x:=fun x hx => hB2 x (hB_eq ▸ mem_cons_of_mem hx)
 have hBr_s2:2 * Br.card≤ Br.sum:=by
   have:=_a hBr_ge2;clear * - this;omega
 have hc2_ge:p≤ c2:=by
   have hBs:w+Br.sum=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons] using h.symm
   have hBc:Br.card+1=B.card:=by
     have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h.symm
   clear * - hBs hdC hBc hB4 hBr_s2 hstar hp4;omega
 by_cases hwm3:2 * (p - 1)=w - 3
 · let C1:=Multiset.replicate (p - 1) 2;let C2:=3::ₘMultiset.replicate (c2 - p) 2
   have hB_v2:B=w::ₘ(0+Br):=by rw [hB_eq,zero_add]
   have hC_v2:C=2::ₘ(C1+C2):=by
     rw [hC_eq];dsimp only [C1,C2]
     have h2:c2=1+((p - 1)+(c2 - p)):=by clear * - hc2_ge hp4;omega
     conv_lhs => rw [h2]
     simp only [replicate_add,replicate_one,← singleton_add];abel
   have hcard1:(0:Multiset ℕ).card+C1.card+1=p:=by
     dsimp only [C1];simp only [card_zero,card_replicate];clear * - hp4;omega
   have hcard2:Br.card+C2.card+1=q:=by
     have hcard1':C1.card+1=p:=by simpa using hcard1
     have h1:B.card=Br.card+1:=by
       have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
     have h2:C.card=C1.card+C2.card+1:=by
       have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1';omega
   have hC1s:C1.sum=2 * (p - 1):=by
     dsimp only [C1];simp only [sum_replicate,smul_eq_mul];clear * -;omega
   exact _bQ hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
     hB_v2 hC_v2 hcard1 hcard2
     (by simp only [sum_zero,hC1s];clear * - hp4;omega)
     (by simp only [sum_zero,hC1s];clear * - hwm3 hw5;omega)
     (Or.inl rfl)
     (Or.inr (Or.inr (Or.inl (by simp only [sum_zero,hC1s];clear * - hwm3 hw5;omega))))
 · let C1:=Multiset.replicate (p - 1) 2;let C2:=Multiset.replicate (c2 - (p - 1)) 2
   have hB_v2:B=w::ₘ(0+Br):=by rw [hB_eq,zero_add]
   have hC_v2:C=3::ₘ(C1+C2):=by
     rw [hC_eq];dsimp only [C1,C2]
     have h2:c2=(p - 1)+(c2 - (p - 1)):=by clear * - hc2_ge hp4;omega
     conv_lhs => rw [h2]
     simp only [replicate_add]
   have hcard1:(0:Multiset ℕ).card+C1.card+1=p:=by
     dsimp only [C1];simp only [card_zero,card_replicate];clear * - hp4;omega
   have hcard2:Br.card+C2.card+1=q:=by
     have hcard1':C1.card+1=p:=by simpa using hcard1
     have h1:B.card=Br.card+1:=by
       have h:=congrArg Multiset.card hB_eq;simpa [card_cons] using h
     have h2:C.card=C1.card+C2.card+1:=by
       have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1';omega
   have hC1s:C1.sum=2 * (p - 1):=by
     dsimp only [C1];simp only [sum_replicate,smul_eq_mul];clear * -;omega
   have h2_C2:2 ∈ C2:=mem_replicate.mpr ⟨by clear * - hc2_ge hp4;omega,rfl⟩
   exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
     hB_v2 hC_v2 hcard1 hcard2
     (by simp only [sum_zero,hC1s];clear * - hp4;omega)
     (by simp only [sum_zero,hC1s];clear * - hstar hw5;omega)
     (Or.inl (by simp only [sum_zero,hC1s];clear * - hp4;omega))
     (Or.inl (by simp only [sum_zero,hC1s];clear * - hwm3 hw5;omega))
     (Or.inl rfl)
     (Or.inr (Or.inr (Or.inr ⟨o1,2,
       mem_cons_of_mem (mem_add.mpr (Or.inl ho1_mem)),
       mem_cons_of_mem (mem_add.mpr (Or.inr h2_C2)),
       ch_H4__k ho1_odd⟩)))

private lemma ch_H4__c8 {d p q s w c2 o1 o2 : ℕ} {B C Bfree:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y) (hBmax : ∀ x ∈ B,x≤ w)
   (hB_eq:B=w::ₘo1::ₘo2::ₘBfree) (hC_eq:C=3::ₘMultiset.replicate c2 2)
   (hw5:5≤ w) (ho1_odd:Odd o1) (ho2_odd:Odd o2)
   (hno_star:w - 1≤ 2 * (p - 1)) (hulo:2 * p - 3≤ o1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hdC:3+2 * c2=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_cons,sum_replicate,smul_eq_mul] at h;clear * - h;omega
 have ho1_le:o1≤ w:=hBmax o1 (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_self _ _))
 have ho2_ge2:2≤ o2:=hB2 o2 (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
 have hc2_ge:p≤ c2:=by
   have hBs:w+(o1+(o2+Bfree.sum))=d:=by
     have h:=congrArg Multiset.sum hB_eq;simpa [hB.2.1,sum_cons] using h.symm
   clear * - hBs hdC ho1_le ho2_ge2 hulo hp4;omega
 rcases ho1_odd with ⟨ko1,hko1⟩
 by_cases ho1_eq:o1=2 * p - 3
 · let B1:Multiset ℕ := {o1};let B2:Multiset ℕ := o2::ₘBfree;let C1:Multiset ℕ := Multiset.replicate (p - 2) 2;let C2:Multiset ℕ := Multiset.replicate (c2 - (p - 2)) 2
   have hB_v2:B=w::ₘ(B1+B2):=by
     rw [hB_eq];dsimp only [B1,B2];simp only [← singleton_add]
   have hC_v2:C=3::ₘ(C1+C2):=by
     rw [hC_eq];dsimp only [C1,C2]
     have h2:c2=(p - 2)+(c2 - (p - 2)):=by clear * - hc2_ge hp4;omega
     conv_lhs => rw [h2];simp only [replicate_add]
   have hcard1:B1.card+C1.card+1=p:=by
     dsimp only [B1,C1];simp only [card_singleton,card_replicate];clear * - hp4;omega
   have hcard2:B2.card+C2.card+1=q:=by
     have h1:B.card=B1.card+B2.card+1:=by
       have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
     have h2:C.card=C1.card+C2.card+1:=by
       have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1;omega
   have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by
     dsimp only [B1,C1];simp only [sum_singleton,sum_replicate,smul_eq_mul];clear * - ho1_eq hp4;omega
   have h2_C2:2 ∈ C2:=mem_replicate.mpr ⟨by clear * - hc2_ge hp4;omega,rfl⟩
   exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
     hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];clear * - hw5;omega)
     (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];clear * - hw5;omega))
     (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide))))
     (Or.inr (Or.inr (Or.inr ⟨o2,2,
       mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
       mem_cons_of_mem (mem_add.mpr (Or.inr h2_C2)),
       ch_H4__k ho2_odd⟩)))
 ·
   have ho1_w:o1=w:=by clear * - hno_star hulo ho1_le hko1 ho1_eq hp4 hw5;omega
   have hw_eq:w=2 * p - 1:=by clear * - hno_star hulo ho1_le hko1 ho1_eq hp4 hw5;omega
   let B1:Multiset ℕ := 0;let B2:Multiset ℕ := o2::ₘBfree;let C1:Multiset ℕ := 3::ₘMultiset.replicate (p - 3) 2;let C2:Multiset ℕ := Multiset.replicate (c2 - 2 - (p - 3)) 2
   have hw2_ge1:1≤ w - 2:=by clear * - hw5;omega
   have hB_c4:B=(2+(w - 2))::ₘ(2+(w - 2))::ₘ(B1+B2):=by
     have hww:2+(w - 2)=w:=by clear * - hw5;omega
     rw [hww,hB_eq,ho1_w];dsimp only [B1,B2];rw [zero_add]
   have hC_c4:C=2::ₘ2::ₘ(C1+C2):=by
     rw [hC_eq];dsimp only [C1,C2]
     have h2:c2=1+1+((p - 3)+(c2 - 2 - (p - 3))):=by clear * - hc2_ge hp4;omega
     conv_lhs => rw [h2]
     simp only [replicate_add,replicate_one,← singleton_add];abel
   have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
     hB2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx))))
   have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
     hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy))))
   have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
     hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy))))
   have hcard1:2+(B1.card+C1.card)=p:=by
     dsimp only [B1,C1];simp only [card_zero,card_cons,card_replicate];clear * - hp4;omega
   have hcard2:2+(B2.card+C2.card)=q:=by
     have h1:B.card=B1.card+B2.card+1+1:=by
       have h:=congrArg Multiset.card hB_c4;simpa [card_cons,card_add] using h
     have h2:C.card=C1.card+C2.card+1+1:=by
       have h:=congrArg Multiset.card hC_c4;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1;omega
   have hbal1:(w - 2)+B1.sum=C1.sum:=by
     dsimp only [B1,C1];simp only [sum_zero,sum_cons,sum_replicate,smul_eq_mul];clear * - hw_eq hp4;omega
   have hbal2:(w - 2)+B2.sum=C2.sum:=by
     have h1:(2+(w - 2))+((2+(w - 2))+(B1.sum+B2.sum))=d:=by
       have h:=congrArg Multiset.sum hB_c4;simpa [hB.2.1,sum_cons,sum_add] using h.symm
     have h2:2+(2+(C1.sum+C2.sum))=d:=by
       have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
     clear * - h1 h2 hbal1;omega
   have hd12:2+2+C1.sum+C2.sum=d:=by
     have h2:2+(2+(C1.sum+C2.sum))=d:=by
       have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
     clear * - h2;omega
   have h1_le:B1.card+C1.card≤ C1.sum:=by
     have h2:=_a hC1_ge2;dsimp only [B1];simp only [card_zero];clear * - h2;omega
   have h2_le:B2.card+C2.card≤ C2.sum:=by
     have h1:=_a hB2_ge2;have h2:=_a hC2_ge2;clear * - h1 h2 hbal2 hw2_ge1;omega
   have hC2_ne:C2≠ 0:=by intro h0;rw [h0,sum_zero] at hbal2;clear * - hbal2 hw2_ge1;omega
   have h2_C2:2 ∈ C2:=mem_replicate.mpr ⟨by clear * - hc2_ge hp4;omega,rfl⟩
   exact _c8 (by decide) (by decide) (by decide) (by decide) rfl hpqs hd12 hB_c4 hC_c4
     hcard1 hcard2 h1_le h2_le
     (ch_H3__af hw2_ge1 (by dsimp only [C1];simp) (fun _ h => by simp [B1] at h) hC1_ge2 hbal1 (Or.inl rfl))
     (ch_H3__af hw2_ge1 hC2_ne hB2_ge2 hC2_ge2 hbal2
       (Or.inr (Or.inr ⟨o2,2,
         mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))),
         mem_add.mpr (Or.inr h2_C2),ch_H4__k ho2_odd⟩)))

private lemma ch_H4__c2 {d p q s w c2 o1 o2 k0 : ℕ} {B C:Multiset ℕ} {Lb Lc:List ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hw5:5≤ w) (hc2_4:4≤ c2) (ho1_odd:Odd o1) (ho2_odd:Odd o2)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLb_le : ∀ x ∈ Lb,x≤ w)
   (hLc_def:Lc=List.replicate (c2 - 3) 2 ++ [3])
   (hB_sp:B=w::ₘ({o1}+{o2}+(Lb:Multiset ℕ)))
   (hC_sp:C=2::ₘ({2}+{2}+(Lc:Multiset ℕ)))
   (hk0_lo:(p - 3) - Lc.length≤ k0)
   (hk0_hi:k0 < min Lb.length (p - 3))
   (hL_gt:(w : ℤ) - 2 < (2 - (o1 : ℤ))+(_c5 Lc ((p - 3) - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ))
   (hU_lt:(2 - (o1 : ℤ))+(ch_H3__x Lc ((p - 3) - (k0+1)) : ℤ) - (_c5 Lb (k0+1) : ℤ) < 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hLc_len:Lc.length=c2 - 2:=by rw [hLc_def];simp;clear * - hc2_4;omega
 have hLc_sort:Lc.Pairwise (· ≤ ·):=by
   rw [hLc_def,List.pairwise_append];refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_singleton _ _,?_⟩;intro a ha b hb;rw [List.mem_replicate] at ha;rw [List.mem_singleton] at hb;rw [ha.2,hb];decide
 have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy => by
   rw [hLc_def] at hy;rcases mem_append.mp hy with h | h
   · rw [List.mem_replicate] at h;omega
   · rw [List.mem_singleton] at h;omega
 have hLc_le3 : ∀ y ∈ Lc,y≤ 3:=fun y hy => by
   rw [hLc_def] at hy;rcases mem_append.mp hy with h | h
   · rw [List.mem_replicate] at h;omega
   · rw [List.mem_singleton] at h;omega
 have hk0_lt_b:k0 < Lb.length:=lt_of_lt_of_le hk0_hi (min_le_left _ _);have hk0_lt_f:k0 < p - 3:=lt_of_lt_of_le hk0_hi (min_le_right _ _);set jc:=(p - 3) - k0 with hjc_def
 have hjc_pos:1≤ jc:=by clear * - hk0_lt_f hjc_def;omega
 have hjc_le:jc≤ Lc.length:=by clear * - hk0_lo hjc_def hk0_lt_f;omega
 have hjc_s:(p - 3) - (k0+1)=jc - 1:=by clear * - hjc_def hk0_lt_f;omega
 rw [hjc_s] at hU_lt
 have hLc_drop_sum : ∀ r,1≤ r→ r≤ Lc.length→ ch_H3__x Lc r=2 * r+1 ∧
     3 ∈ ((Lc.drop (Lc.length - r):List ℕ):Multiset ℕ):=by
   intro r hr1 hrle
   have hdrop:Lc.drop (Lc.length - r)=List.replicate (r - 1) 2 ++ [3]:=by
     rw [hLc_len,hLc_def]
     rw [List.drop_append_of_le_length (by simp;clear * - hc2_4 hLc_len hr1 hrle;omega)]
     rw [List.drop_replicate]
     congr 1;congr 1;clear * - hc2_4 hLc_len hr1 hrle;omega
   refine ⟨?_,?_⟩
   · dsimp only [ch_H3__x];rw [hdrop,sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul];clear * - hr1;omega
   · rw [hdrop,mem_coe,mem_append];exact Or.inr (List.mem_singleton_self 3)
 have hLc_take_sum : ∀ r,r < Lc.length→ _c5 Lc r=2 * r:=by
   intro r hrlt
   have htake:Lc.take r=List.replicate r 2:=by
     rw [hLc_def]
     rw [List.take_append_of_le_length (by simp;clear * - hc2_4 hLc_len hrlt;omega)]
     rw [List.take_replicate,Nat.min_eq_left (by clear * - hc2_4 hLc_len hrlt;omega)]
   dsimp only [_c5];rw [htake,List.sum_replicate,smul_eq_mul];clear * -;omega

 by_cases hU0:(2 - (o1 : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)=0
 · have hsb:=_ar Lb (k0+1) (by clear * - hk0_lt_b;omega)
   have hsc:=ch_H3__bI Lc (jc - 1) (by clear * - hjc_pos hjc_le;omega)
   by_cases hjc1:jc=1
   ·
     have h3_C2f:3 ∈ ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=by
       rw [hjc1];simp only [Nat.sub_self,Nat.sub_zero,List.take_length];rw [hLc_def,mem_coe,mem_append];exact Or.inr (List.mem_singleton_self 3)
     let C2f_er:=((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ).erase 3;have hC2_er:3::ₘC2f_er=((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=cons_erase h3_C2f;let B1:Multiset ℕ := o1::ₘ((Lb.take (k0+1):List ℕ):Multiset ℕ);let B2:Multiset ℕ := o2::ₘ((Lb.drop (k0+1):List ℕ):Multiset ℕ);let C1:Multiset ℕ := 3::ₘ((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ);let C2:Multiset ℕ := 2::ₘ2::ₘC2f_er
     have hB_v2:B=w::ₘ(B1+B2):=by
       rw [hB_sp,← hsb.1];dsimp only [B1,B2];simp only [← singleton_add];abel
     have hC_v2:C=2::ₘ(C1+C2):=by
       rw [hC_sp,← hsc.1,← hC2_er];dsimp only [C1,C2];simp only [← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];rw [card_cons,card_cons,hsb.2.1,hsc.2.1];clear * - hjc_def hk0_lt_f hjc_pos hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔ1:(C1.sum : ℤ) - (B1.sum : ℤ)=1:=by
       dsimp only [B1,C1];rw [sum_cons,sum_cons,hsb.2.2,hsc.2.2];clear * - hU0;omega
     exact _bQ hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by clear * - hΔ1;omega) (by clear * - hΔ1 hw5;omega)
       (Or.inr (Or.inr (Or.inl (by clear * - hΔ1;omega))))
       (Or.inr (Or.inr (Or.inr ⟨o2,2,
         mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
         ch_H4__k ho2_odd⟩)))
   ·
     have h3_C1f:=(hLc_drop_sum (jc - 1) (by clear * - hjc_pos hjc1;omega) (by clear * - hjc_le;omega)).2
     let C1f_er:=((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ).erase 3;have hC1_er:3::ₘC1f_er=((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=cons_erase h3_C1f;let B1:Multiset ℕ := o1::ₘ((Lb.take (k0+1):List ℕ):Multiset ℕ);let B2:Multiset ℕ := o2::ₘ((Lb.drop (k0+1):List ℕ):Multiset ℕ);let C1:Multiset ℕ := 2::ₘ2::ₘC1f_er;let C2:Multiset ℕ := 2::ₘ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ)
     have hB_v2:B=w::ₘ(B1+B2):=by
       rw [hB_sp,← hsb.1];dsimp only [B1,B2];simp only [← singleton_add];abel
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_sp,← hsc.1,← hC1_er];dsimp only [C1,C2];simp only [← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       have hc1:C1f_er.card+1=jc - 1:=by
         have:=congrArg Multiset.card hC1_er;rw [card_cons,hsc.2.1] at this;exact this
       dsimp only [B1,C1];rw [card_cons,card_cons,card_cons,hsb.2.1];clear * - hc1 hjc_def hk0_lt_f hjc_pos hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by
       have hs1:3+C1f_er.sum=ch_H3__x Lc (jc - 1):=by
         have:=congrArg Multiset.sum hC1_er;rw [sum_cons,hsc.2.2] at this;exact this
       dsimp only [B1,C1];rw [sum_cons,sum_cons,sum_cons,hsb.2.2];clear * - hs1 hU0;omega
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];clear * - hw5;omega)
       (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];clear * - hw5;omega))
       (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide))))
       (Or.inr (Or.inr (Or.inr ⟨o2,2,
         mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
         ch_H4__k ho2_odd⟩)))
 ·
   by_cases hUm1_j1:(2 - (o1 : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1∧jc=1
   · rcases hUm1_j1 with ⟨hUm1,hjc1⟩
     have hsb:=_ar Lb (k0+1) (by clear * - hk0_lt_b;omega)
     have h3_Lc:3 ∈ (Lc:Multiset ℕ):=by
       rw [hLc_def,mem_coe,mem_append];exact Or.inr (List.mem_singleton_self 3)
     let Lc_er:=(Lc:Multiset ℕ).erase 3;have hLc_er:3::ₘLc_er=(Lc:Multiset ℕ):=cons_erase h3_Lc;let B1:Multiset ℕ := o1::ₘ((Lb.take (k0+1):List ℕ):Multiset ℕ);let B2:Multiset ℕ := o2::ₘ((Lb.drop (k0+1):List ℕ):Multiset ℕ);let C1:Multiset ℕ := {2};let C2:Multiset ℕ := 2::ₘ2::ₘLc_er
     have hB_v2:B=w::ₘ(B1+B2):=by
       rw [hB_sp,← hsb.1];dsimp only [B1,B2];simp only [← singleton_add];abel
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_sp,← hLc_er];dsimp only [C1,C2];simp only [← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];rw [card_cons,card_singleton,hsb.2.1];clear * - hjc_def hjc1 hk0_lt_f hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by
       dsimp only [B1,C1];rw [sum_singleton,sum_cons,hsb.2.2];rw [hjc1] at hUm1;simp only [Nat.sub_self,ch_H3__x,Nat.sub_zero,List.drop_length,List.sum_nil] at hUm1;clear * - hUm1;omega
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];clear * - hw5;omega)
       (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];clear * - hw5;omega))
       (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide))))
       (Or.inr (Or.inr (Or.inr ⟨o2,2,
         mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
         mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
         ch_H4__k ho2_odd⟩)))
   ·
     by_cases hLw:(w : ℤ)≤ (2 - (o1 : ℤ))+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ)
     · have hU_cond :
           (((({2}:Multiset ℕ).sum : ℤ) - (({o1}:Multiset ℕ).sum : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2) ∨
           (2=2 ∧
            (((({2}:Multiset ℕ).sum : ℤ) - (({o1}:Multiset ℕ).sum : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -1) ∧
            (((({2}:Multiset ℕ).sum : ℤ) - (({o1}:Multiset ℕ).sum : ℤ))+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) ≤
              (w : ℤ)+(Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega) : ℤ) - 2)):=by
         simp only [sum_singleton]
         by_cases hU2:(2 - (o1 : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2
         · exact Or.inl hU2
         · right
           have hUm1:(2 - (o1 : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1:=by
             clear * - hU_lt hU0 hU2;omega
           have hjc2:2≤ jc:=by
             by_contra h1;exact hUm1_j1 ⟨hUm1,by clear * - hjc_pos h1;omega⟩
           have hgc_b:=ch_H3__aX hLb_sort hk0_lt_b
           have hLb0_le:Lb[0]'(by clear * - hk0_lt_b;omega)≤ w:=hLb_le _ (getElem_mem _)
           have hmax_c:=(hLc_drop_sum (jc - 1) (by clear * - hjc2;omega) (by clear * - hjc_le;omega)).1
           refine ⟨trivial,by clear * - hUm1;omega,?_⟩
           by_cases hjc_lt:jc < Lc.length
           · have hmin_c:=hLc_take_sum jc hjc_lt
             have hzd2:2≤ Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega):=hLc_ge2 _ (getElem_mem _)
             clear * - hUm1 hgc_b hLb0_le hmax_c hmin_c hzd2 hjc2;omega
           · have hjc_eq:jc=Lc.length:=by clear * - hjc_le hjc_lt;omega
             have hmin_c:_c5 Lc jc=2 * jc+1:=by
               dsimp only [_c5];rw [hjc_eq,List.take_length,hLc_def]
               rw [sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul,
                 length_append,length_replicate,List.length_singleton]
               clear * - hc2_4;omega
             have hzd3:Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega)=3:=by
               have h1:(List.replicate (c2 - 3) 2 ++ [3])[jc - 1]'(by simp;clear * - hLc_len hc2_4 hjc_eq;omega)=3:=by
                 rw [getElem_append_right (by simp;clear * - hLc_len hc2_4 hjc_eq;omega)];simp
               simpa [hLc_def] using h1
             clear * - hUm1 hgc_b hLb0_le hmax_c hmin_c hzd3 hjc2;omega
       exact ch_H3__ap (wg:=w) (vg:=2) (b1r:={o1}) (b2r:={o2}) (c1r:={2}) (c2r:={2}) (Lb:=Lb) (Lc:=Lc)
         hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hw5 (by decide) (by decide)
         hLb_sort hLc_sort hLb_le hLc_ge2 hLc_le3
         hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
         (by simp only [sum_singleton];rw [← hjc_def];clear * - hLw;omega)
         (by simpa [hjc_def] using hU_cond)
         ⟨o1,2,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),ch_H4__k ho1_odd⟩
         ⟨o2,2,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),ch_H4__k ho2_odd⟩
     ·
       have hL_wm1:(2 - (o1 : ℤ))+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ)=(w : ℤ) - 1:=by
         clear * - hL_gt hLw;omega
       have hjc_lt:jc < Lc.length:=by
         by_contra hge
         have hjc_eq:jc=Lc.length:=by clear * - hjc_le hge;omega
         have hsb:=ch_H3__bI Lb k0 (by clear * - hk0_lt_b;omega)
         have hB2_sum:2≤ ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ).sum:=by
           have h0:0 < (Lb.take (Lb.length - k0)).length:=by rw [length_take];clear * - hk0_lt_b;omega
           have hmem:(Lb.take (Lb.length - k0))[0]'h0 ∈ ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ) :=
             mem_coe.mpr (getElem_mem h0)
           have hge2:2≤ (Lb.take (Lb.length - k0))[0]'h0:=by
             have hm:(Lb.take (Lb.length - k0))[0]'h0 ∈ B:=by
               rw [hB_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_coe.mpr (List.mem_of_mem_take (getElem_mem h0)))))
             exact hB2 _ hm
           exact le_trans hge2 (le_sum_of_mem hmem)
         have ho2_ge3:3≤ o2:=by
           have h2:=hB2 o2 (by rw [hB_sp];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self _))))))
           rcases ho2_odd with ⟨k,rfl⟩;omega
         have hBs:w+(o1+o2+(ch_H3__x Lb k0+((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ).sum))=d:=by
           have h:=congrArg Multiset.sum hB_sp
           rw [← hsb.1,hB.2.1,sum_cons,sum_add,sum_add,
             sum_singleton,sum_singleton,sum_add,hsb.2.2] at h
           exact h.symm
         have hCs:2+(2+2+_c5 Lc jc)=d:=by
           have h:=congrArg Multiset.sum hC_sp
           have hmin_all:_c5 Lc jc=Lc.sum:=by dsimp only [_c5];rw [hjc_eq,List.take_length]
           simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe] at h;rw [hmin_all];exact h.symm
         clear * - hBs hCs hL_wm1 hB2_sum ho2_ge3;omega
       let Lc':List ℕ := List.replicate (c2 - 2) 2;have hLc'_len:Lc'.length=c2 - 2:=length_replicate
       have hLc'_sort:Lc'.Pairwise (· ≤ ·):=List.pairwise_replicate.mpr (Or.inr le_rfl)
       have hLc'_all2 : ∀ y ∈ Lc',y=2:=fun y hy => (List.mem_replicate.mp hy).2
       have hC_sp':C=3::ₘ({2}+{2}+(Lc':Multiset ℕ)):=by
         rw [hC_sp,hLc_def];dsimp only [Lc']
         have h2:c2 - 2=1+(c2 - 3):=by clear * - hc2_4;omega
         conv_rhs => rw [h2]
         simp only [← coe_add,coe_replicate,replicate_add,replicate_one,
           _O,Multiset.coe_nil,← singleton_add]
         abel
       have hmin':_c5 Lc' jc=_c5 Lc jc:=by
         rw [hLc_take_sum jc hjc_lt,ch_H4__bx hLc'_all2 (by clear * - hjc_le hLc_len hLc'_len;omega)];ring
       have hUk1':(2 - (o1 : ℤ))+(ch_H3__x Lc' (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2:=by
         have hmax':ch_H3__x Lc' (jc - 1)=2 * (jc - 1):=by
           rw [ch_H3__bu hLc'_all2 (by clear * - hjc_le hLc_len hLc'_len;omega)];ring
         by_cases hjc1:jc=1
         · have hne:(2 - (o1 : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≠ -1 :=
             fun h => hUm1_j1 ⟨h,hjc1⟩
           have hmax0:ch_H3__x Lc (jc - 1)=0:=by
             rw [hjc1];simp [ch_H3__x]
           clear * - hU_lt hU0 hne hmax0 hmax' hjc1;omega
         · have hmax_old:=(hLc_drop_sum (jc - 1) (by clear * - hjc_pos hjc1;omega) (by clear * - hjc_le;omega)).1
           clear * - hU_lt hU0 hmax_old hmax';omega
       exact ch_H3__ap (wg:=w) (vg:=3) (b1r:={o1}) (b2r:={o2}) (c1r:={2}) (c2r:={2}) (Lb:=Lb) (Lc:=Lc')
         hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hw5 (by decide) (by decide)
         hLb_sort hLc'_sort hLb_le
         (fun y hy => by rw [hLc'_all2 y hy]) (fun y hy => by rw [hLc'_all2 y hy];decide)
         hB_sp hC_sp' (by simp;clear * - hp4;omega) (by clear * - hk0_lo hLc_len hLc'_len;omega) hk0_hi
         (by simp only [sum_singleton];rw [← hjc_def,hmin'];clear * - hL_wm1;omega)
         (Or.inl (by simp only [sum_singleton];rw [← hjc_def];exact hUk1'))
         ⟨o1,2,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),ch_H4__k ho1_odd⟩
         ⟨o2,2,mem_add.mpr (Or.inl (mem_singleton_self _)),
           mem_add.mpr (Or.inr (mem_singleton_self _)),ch_H4__k ho2_odd⟩

private lemma ch_H4__ch {d p q s w : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (_hC4:4≤ C.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hwB:w ∈ B) (hBmax : ∀ x ∈ B,x≤ w) (hvC:3 ∈ C) (hCmax : ∀ y ∈ C,y≤ 3)
   (hw5:5≤ w) (hc3_1:C.count 3=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set c2:=C.count 2
 have hC_eq:C=3::ₘMultiset.replicate c2 2:=by
   have h:=_b2 hC2 hCmax;rw [hc3_1,replicate_one,add_comm,singleton_add] at h;exact h
 have hCc:C.card=c2+1:=by
   have h:=congrArg Multiset.card hC_eq;simpa [card_cons,card_replicate] using h
 have hdC:3+2 * c2=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_cons,sum_replicate,smul_eq_mul] at h;clear * - h;omega
 let Br:=B.erase w;have hB_er:w::ₘBr=B:=cons_erase hwB
 have hc2_4:4≤ c2:=by
   have hBr_ge2 : ∀ x ∈ Br,2≤ x:=fun x hx => hB2 x (hB_er ▸ mem_cons_of_mem hx);have hBr_s2:=_a hBr_ge2
   have hBs:w+Br.sum=d:=by
     have h:=congrArg Multiset.sum hB_er;simpa [hB.2.1,sum_cons] using h
   have hBc:Br.card+1=B.card:=by
     have h:=congrArg Multiset.card hB_er;simpa [card_cons] using h
   clear * - hBs hBc hB4 hBr_s2 hw5 hdC;omega
 have hpar_odd:(B.filter Odd).card % 2=1:=by
   have h1:=_aO B;rw [hB.2.1] at h1;clear * - h1 hdC;omega

 by_cases hnodd1:(B.filter Odd).card=1
 · by_cases hBp:B.card≤ p
   · exact _bE hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq
       (by clear * - hB4 hc3_1;omega) (by clear * - hnodd1 hc3_1;omega)
       (by rw [hnodd1,hc3_1];simp)
   · let Bev:=B.filter (fun x => ¬ Odd x);have hB_part:B.filter Odd+Bev=B:=Multiset.filter_add_not Odd B
     have hBev_card:Bev.card=B.card - 1:=by
       have:=congrArg Multiset.card hB_part;rw [card_add,hnodd1] at this;omega
     have hL_len:(Bev.sort (· ≤ ·)).length=B.card - 1:=by rw [length_sort,hBev_card]
     have hsp:=_ar (Bev.sort (· ≤ ·)) p (by clear * - hBp hL_len;omega)
     let E:Multiset ℕ := ((Bev.sort (· ≤ ·)).take p:List ℕ)
     let B_rem:Multiset ℕ := B.filter Odd+(((Bev.sort (· ≤ ·)).drop p:List ℕ):Multiset ℕ)
     have hB_sp:E+B_rem=B:=by
       dsimp only [E,B_rem]
       calc E+(B.filter Odd+((Bev.sort (· ≤ ·)).drop p:List ℕ))
           = B.filter Odd+(E+((Bev.sort (· ≤ ·)).drop p:List ℕ)):=by abel
         _=B.filter Odd+Bev:=by rw [hsp.1,sort_eq]
         _=B:=hB_part
     have hE_ev : ∀ x ∈ E,Even x:=fun x hx => by
       have hse:((Bev.sort (· ≤ ·):List ℕ):Multiset ℕ)=Bev:=sort_eq _ _
       have hm:x ∈ Bev:=by
         rw [← hse];exact mem_coe.mpr (List.mem_of_mem_take (mem_coe.mp hx))
       exact Nat.not_odd_iff_even.mp (Multiset.mem_filter.mp hm).2
     have hBrem_ne:B_rem≠ 0:=by
       intro h0;have hc:=congrArg Multiset.card h0;dsimp only [B_rem] at hc;rw [card_add,card_zero,hnodd1] at hc;omega
     have hE_sum:E.sum≤ 2 * C.count 2+2:=by
       have h1:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
       have hodd_ne:B.filter Odd≠ 0:=by
         intro h0;rw [h0,card_zero] at hnodd1;omega
       rcases exists_mem_of_ne_zero hodd_ne with ⟨o,ho⟩
       have ho3:3≤ o:=by
         have hmem:=(Multiset.mem_filter.mp ho).1;have h2:=hB2 o hmem;rcases (Multiset.mem_filter.mp ho).2 with ⟨k,hk⟩;omega
       have hrem3:3≤ B_rem.sum:=by
         have hle:o≤ (B.filter Odd).sum:=le_sum_of_mem ho;dsimp only [B_rem];rw [sum_add];clear * - ho3 hle;omega
       clear * - h1 hrem3 hdC;omega
     exact _aS hp4 hpqs hB hC hBC_pq hB2 hC2 hCmax hvC hB_sp hsp.2.1 hBrem_ne hE_ev hE_sum
 ·
   have hnodd3:3≤ (B.filter Odd).card:=by clear * - hpar_odd hnodd1;omega
   have hBr_odd2:2≤ (Br.filter Odd).card:=by
     have h:=congrArg (fun M => (M.filter Odd).card) hB_er;rw [filter_cons,card_add] at h
     split_ifs at h
     · rw [card_singleton] at h;clear * - h hnodd3;omega
     · rw [card_zero] at h;clear * - h hnodd3;omega
   have hBr_odd_ne:Br.filter Odd≠ 0:=by
     intro h0;rw [h0,card_zero] at hBr_odd2;omega
   rcases exists_mem_of_ne_zero hBr_odd_ne with ⟨o1,ho1_f⟩;have ho1_Br:o1 ∈ Br:=(Multiset.mem_filter.mp ho1_f).1;have ho1_odd:Odd o1:=(Multiset.mem_filter.mp ho1_f).2;let Br1:=Br.erase o1;have hBr_er1:o1::ₘBr1=Br:=cons_erase ho1_Br
   have hBr1_odd_ne:Br1.filter Odd≠ 0:=by
     intro h0;have h:=congrArg (fun M => (M.filter Odd).card) hBr_er1;rw [filter_cons,if_pos ho1_odd,card_add,card_singleton,h0,card_zero] at h;clear * - h hBr_odd2;omega
   rcases exists_mem_of_ne_zero hBr1_odd_ne with ⟨o2,ho2_f⟩;have ho2_Br1:o2 ∈ Br1:=(Multiset.mem_filter.mp ho2_f).1;have ho2_odd:Odd o2:=(Multiset.mem_filter.mp ho2_f).2;let Bfree:=Br1.erase o2;have hBr1_er2:o2::ₘBfree=Br1:=cons_erase ho2_Br1
   have hB_sp0:B=w::ₘo1::ₘo2::ₘBfree:=by rw [← hB_er,← hBr_er1,← hBr1_er2]

   by_cases hstar:2 * (p - 1)≤ w - 2
   · exact ch_H4__c3 hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hB_er.symm hC_eq hw5 ho1_Br ho1_odd hstar
   ·
     let Lb:=Bfree.sort (· ≤ ·)
     let Lc:List ℕ := List.replicate (c2 - 3) 2 ++ [3];have hLb_ms:(Lb:Multiset ℕ)=Bfree:=sort_eq _ _;have hLb_len:Lb.length=Bfree.card:=length_sort _
     have hLc_len:Lc.length=c2 - 2:=by dsimp only [Lc];simp;clear * - hc2_4;omega
     have hLc_sort:Lc.Pairwise (· ≤ ·):=by
       dsimp only [Lc];rw [List.pairwise_append];refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_singleton _ _,?_⟩;intro a ha b hb;rw [List.mem_replicate] at ha;rw [List.mem_singleton] at hb;rw [ha.2,hb];decide
     have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx =>
       hB2 x (by rw [hB_sp0];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))))
     have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx =>
       hBmax x (by rw [hB_sp0];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))))
     have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy => by
       dsimp only [Lc] at hy;rcases mem_append.mp hy with h | h
       · rw [List.mem_replicate] at h;omega
       · rw [List.mem_singleton] at h;omega
     have hLc_le3 : ∀ y ∈ Lc,y≤ 3:=fun y hy => by
       dsimp only [Lc] at hy;rcases mem_append.mp hy with h | h
       · rw [List.mem_replicate] at h;omega
       · rw [List.mem_singleton] at h;omega
     have hB_sp:B=w::ₘ({o1}+{o2}+(Lb:Multiset ℕ)):=by
       rw [hB_sp0,hLb_ms];simp only [← singleton_add];abel
     have hC_sp:C=2::ₘ({2}+{2}+(Lc:Multiset ℕ)):=by
       rw [hC_eq];dsimp only [Lc]
       have h2:c2=1+1+1+(c2 - 3):=by clear * - hc2_4;omega
       conv_lhs => rw [h2]
       simp only [replicate_add,replicate_one,← coe_add,coe_replicate,
         _O,Multiset.coe_nil,← singleton_add]
       abel
     have hBc:B.card=Bfree.card+3:=by
       have h:=congrArg Multiset.card hB_sp0;simpa [card_cons] using h
     have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
       clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc2_4;omega
     have hsum_rel:w+(o1+(o2+Lb.sum))=2+(2+(2+Lc.sum)):=by
       have h1:w+(o1+(o2+Lb.sum))=d:=by
         have h:=congrArg Multiset.sum hB_sp0;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
       have h2:2+(2+(2+Lc.sum))=d:=by
         have h:=congrArg Multiset.sum hC_sp;simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe] at h;clear * - h;omega
       clear * - h1 h2;omega
     by_cases hU_lo:(1 : ℤ)≤ (2 - (o1 : ℤ))+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
         (_c5 Lb ((p - 3) - Lc.length) : ℤ)
     · have hL_hi:(2 - (o1 : ℤ))+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
           (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (w : ℤ) - 2:=by
         have ho1_ge3:3≤ o1:=by
           have h2:=hB2 o1 (by rw [hB_sp0];exact mem_cons_of_mem (mem_cons_self _ _))
           rcases ho1_odd with ⟨k,rfl⟩;omega
         by_cases hf:Lb.length≤ p - 3
         · have hm_min:min Lb.length (p - 3)=Lb.length:=Nat.min_eq_left hf;rw [hm_min];simp only [ch_H3__x,Nat.sub_self,List.drop_zero]
           have hc:=ch_H3__D Lc (k:=(p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq;omega)
           have hrem:Lc.length - ((p - 3) - Lb.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
           rw [hrem] at hc
           have hge:=ch_H3__L hLc_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
           have ho2_le:o2≤ w:=hBmax o2 (by rw [hB_sp0];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
           have hq5:5≤ q:=by clear * - hB4 hCc hc2_4 hBC_pq hpq;omega
           have hLb_s2:=ch_H3__b7 hLb_ge2
           have hBs:w+(o1+(o2+Lb.sum))=d:=by
             have h:=congrArg Multiset.sum hB_sp0;simpa [hB.2.1,sum_cons,← hLb_ms] using h.symm
           clear * - hc hge hsum_rel hBs hdC hBc hCc hBC_pq hB4 hLb_len hLb_s2 ho1_ge3 ho2_le hp4 hpq hq5;omega
         · have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right (by omega)
           have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,List.take_zero,List.sum_nil]
           have hge:=ch_H3__L hLb_ge2 (k:=p - 3) (by omega)
           clear * - hge hw5 ho1_ge3 hp4;omega
       have hGb:ch_H3__ac (w - 2) Lb:=ch_H3__J (lo:=2) (hi:=w) hLb_ge2 hLb_le;have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3) hLc_ge2 hLc_le3
       rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
           (f_free:=p - 3) (dres:=2 - (o1 : ℤ)) (A:=1) (B:=(w : ℤ) - 2)
           (by clear * - hw5;omega) (by clear * - hw5;omega) (by clear * - hw5;omega)
           (by clear * - hlen;omega) hU_lo hL_hi with
         ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
       · by_cases hle3:(2 - (o1 : ℤ))+(C1f.sum : ℤ) - (B1f.sum : ℤ)≤ (w : ℤ) - 3
         · let B1:=o1::ₘB1f;let B2:=o2::ₘB2f;let C1:=2::ₘC1f;let C2:=2::ₘC2f
           have hB_v2:B=w::ₘ(B1+B2):=by
             rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
           have hC_v2:C=2::ₘ(C1+C2):=by
             rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [← singleton_add];abel
           have hcard1:B1.card+C1.card+1=p:=by
             dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
           have hcard2:B2.card+C2.card+1=q:=by
             have h1:B.card=B1.card+B2.card+1:=by
               have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
             have h2:C.card=C1.card+C2.card+1:=by
               have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
             clear * - h1 h2 hBC_pq hcard1;omega
           have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ)=(2 - (o1 : ℤ))+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
             dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
           exact _bQ hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
             hB_v2 hC_v2 hcard1 hcard2 (by clear * - hΔ hlo;omega) (by clear * - hΔ hle3;omega)
             (Or.inr (Or.inr (Or.inr ⟨o1,2,
               mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
               ch_H4__k ho1_odd⟩)))
             (Or.inr (Or.inr (Or.inr ⟨o2,2,
               mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
               mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
               ch_H4__k ho2_odd⟩)))
         ·
           have hΔ_wm2:(2 - (o1 : ℤ))+(C1f.sum : ℤ) - (B1f.sum : ℤ)=(w : ℤ) - 2:=by
             clear * - hhi hle3;omega
           have h3_in:3 ∈ C1f+C2f:=by
             rw [hCe];dsimp only [Lc];rw [mem_coe,mem_append];exact Or.inr (List.mem_singleton_self 3)
           rcases mem_add.mp h3_in with h3_1 | h3_2
           ·
             let C1f':=C1f.erase 3;have hC1_er:3::ₘC1f'=C1f:=cons_erase h3_1;let B1:=o1::ₘB1f;let B2:=o2::ₘB2f;let C1:=2::ₘ2::ₘC1f';let C2:=3::ₘC2f
             have hB_v2:B=w::ₘ(B1+B2):=by
               rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
             have hC_v2:C=2::ₘ(C1+C2):=by
               rw [hC_sp,← hCe,← hC1_er];dsimp only [C1,C2];simp only [← singleton_add];abel
             have hcard1:B1.card+C1.card+1=p:=by
               have hc1:C1f'.card+1=C1f.card:=by
                 have:=congrArg Multiset.card hC1_er;rw [card_cons] at this;exact this
               dsimp only [B1,C1];simp only [card_cons];clear * - hc1 hfc hp4;omega
             have hcard2:B2.card+C2.card+1=q:=by
               have h1:B.card=B1.card+B2.card+1:=by
                 have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
               have h2:C.card=C1.card+C2.card+1:=by
                 have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
               clear * - h1 h2 hBC_pq hcard1;omega
             have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 3:=by
               have hs1:3+C1f'.sum=C1f.sum:=by
                 have:=congrArg Multiset.sum hC1_er;rw [sum_cons] at this;exact this
               dsimp only [B1,C1];simp only [sum_cons];clear * - hs1 hΔ_wm2;omega
             exact _bQ hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
               hB_v2 hC_v2 hcard1 hcard2 (by clear * - hΔ_eq hw5;omega) (by clear * - hΔ_eq hw5;omega)
               (Or.inr (Or.inr (Or.inr ⟨o1,2,
                 mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
                 ch_H4__k ho1_odd⟩)))
               (Or.inr (Or.inr (Or.inl (by clear * - hΔ_eq hw5;omega))))
           ·
             let C2f':=C2f.erase 3;have hC2_er:3::ₘC2f'=C2f:=cons_erase h3_2;let B1:=o1::ₘB1f;let B2:=o2::ₘB2f;let C1:=2::ₘC1f;let C2:=2::ₘ2::ₘC2f'
             have hB_v2:B=w::ₘ(B1+B2):=by
               rw [hB_sp,← hBe];dsimp only [B1,B2];simp only [← singleton_add];abel
             have hC_v2:C=3::ₘ(C1+C2):=by
               rw [hC_sp,← hCe,← hC2_er];dsimp only [C1,C2];simp only [← singleton_add];abel
             have hcard1:B1.card+C1.card+1=p:=by
               dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
             have hcard2:B2.card+C2.card+1=q:=by
               have h1:B.card=B1.card+B2.card+1:=by
                 have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
               have h2:C.card=C1.card+C2.card+1:=by
                 have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
               clear * - h1 h2 hBC_pq hcard1;omega
             have hΔ_eq:(C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 2:=by
               dsimp only [B1,C1];simp only [sum_cons];clear * - hΔ_wm2;omega
             exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
               hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ_eq];clear * - hw5;omega) (by rw [hΔ_eq])
               (Or.inl (by rw [hΔ_eq];clear * - hw5;omega)) (Or.inl (by rw [hΔ_eq];clear * - hw5;omega))
               (Or.inr (Or.inr (Or.inr ⟨o1,2,
                 mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))),
                 mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
                 ch_H4__k ho1_odd⟩)))
               (Or.inr (Or.inr (Or.inl (by rw [hΔ_eq];clear * - hw5;omega))))
       · exact ch_H4__c2 (Lb:=Lb) (Lc:=Lc) hp4 hpq hpqs hB hC hBC_pq hB2 hC2 hw5 hc2_4 ho1_odd ho2_odd
           (pairwise_sort _ _) hLb_le rfl hB_sp hC_sp hk0_lo hk0_hi hL_gt hU_lt
     ·
       have hulo:2 * p - 3≤ o1:=by
         by_cases hf:p - 3≤ Lc.length
         · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
           have h0:(p - 3) - Lc.length=0:=by omega
           rw [hsub,h0] at hU_lo;simp only [_c5,List.take_zero,List.sum_nil] at hU_lo
           have hdrop:Lc.drop (Lc.length - (p - 3))=List.replicate (p - 4) 2 ++ [3]:=by
             rw [hLc_len];dsimp only [Lc]
             rw [List.drop_append_of_le_length (by simp;clear * - hc2_4 hLc_len hf hp4;omega)]
             rw [List.drop_replicate];congr 1;congr 1;clear * - hc2_4 hLc_len hf hp4;omega
           have hmax:ch_H3__x Lc (p - 3)=2 * (p - 3)+1:=by
             dsimp only [ch_H3__x];rw [hdrop,sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul];clear * - hp4;omega
           clear * - hU_lo hmax hp4;omega
         · exfalso
           have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
           rw [hsub] at hU_lo;simp only [ch_H3__x,Nat.sub_self,List.drop_zero] at hU_lo
           have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
           have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
           rw [hrem] at hc
           have hge:=ch_H3__L hLb_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
           have ho2_ge2:2≤ o2:=hB2 o2 (by rw [hB_sp0];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
           clear * - hU_lo hc hsum_rel hge hw5 ho2_ge2 hp4 hpq;omega
       exact ch_H4__c8 hp4 hpq hpqs hB hC hBC_pq hB2 hC2 hBmax hB_sp0 hC_eq hw5 ho1_odd ho2_odd
         (by clear * - hstar;omega) hulo

private lemma ch_H4__bG {d p q s w k0 jc yg b_swap : ℕ}
   {B C B1 B2f' C1f' C2f:Multiset ℕ}
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hw5:5≤ w) (hyg_ge2:2≤ yg) (hbswap_eq:b_swap=yg+1) (hbswap_mem:b_swap ∈ B1)
   (hB_eq:B=w::ₘ(B1+(yg::ₘB2f')))
   (hC_eq:C=2::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+((2::ₘC1f')+C2f)))
   (hB1c:B1.card=k0) (hC1fc:C1f'.card+1=jc) (hkj:k0+jc=p - 3)
   (hL_wm1:5+((2+C1f'.sum : ℕ) : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 let B1_er:=B1.erase b_swap;have hB1_er:b_swap::ₘB1_er=B1:=cons_erase hbswap_mem;let B1_new:=yg::ₘB1_er;let C1:=2::ₘ3::ₘC1f';let C2_new:=2::ₘ3::ₘC2f
 have hw2_ge1:1≤ w - 2:=by clear * - hw5;omega
 have hbs2_ge1:1≤ b_swap - 2:=by clear * - hyg_ge2 hbswap_eq;omega
 have hB_c4:B=(2+(w - 2))::ₘ(2+(b_swap - 2))::ₘ(B1_new+B2f'):=by
   have h1:2+(w - 2)=w:=by clear * - hw5;omega
   have h2:2+(b_swap - 2)=b_swap:=by clear * - hyg_ge2 hbswap_eq;omega
   rw [h1,h2,hB_eq,← hB1_er];dsimp only [B1_new];simp only [← singleton_add];abel
 have hC_c4:C=2::ₘ2::ₘ(C1+C2_new):=by
   rw [hC_eq];dsimp only [C1,C2_new];simp only [insert_eq_cons,← singleton_add];abel
 have hB1n_ge2 : ∀ x ∈ B1_new,2≤ x:=fun x hx =>
   hB2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hx))))
 have hB2_ge2 : ∀ x ∈ B2f',2≤ x:=fun x hx =>
   hB2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx))))
 have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy))))
 have hC2n_ge2 : ∀ y ∈ C2_new,2≤ y:=fun y hy =>
   hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy))))
 have hcard1:2+(B1_new.card+C1.card)=p:=by
   have hb1:B1_er.card+1=k0:=by
     have:=congrArg Multiset.card hB1_er;rw [card_cons,hB1c] at this;exact this
   dsimp only [B1_new,C1];rw [card_cons,card_cons,card_cons];clear * - hb1 hC1fc hkj hp4;omega
 have hcard2:2+(B2f'.card+C2_new.card)=q:=by
   have h1:B.card=B1_new.card+B2f'.card+1+1:=by
     have h:=congrArg Multiset.card hB_c4;simpa [card_cons,card_add] using h
   have h2:C.card=C1.card+C2_new.card+1+1:=by
     have h:=congrArg Multiset.card hC_c4;simpa [card_cons,card_add] using h
   clear * - h1 h2 hBC_pq hcard1;omega
 have hbal1:(w - 2)+B1_new.sum=C1.sum:=by
   have hb1:b_swap+B1_er.sum=B1.sum:=by
     have:=congrArg Multiset.sum hB1_er;rw [sum_cons] at this;exact this
   dsimp only [B1_new,C1];rw [sum_cons,sum_cons,sum_cons];clear * - hb1 hL_wm1 hbswap_eq hw5;omega
 have hbal2:(b_swap - 2)+B2f'.sum=C2_new.sum:=by
   have h1:(2+(w - 2))+((2+(b_swap - 2))+(B1_new.sum+B2f'.sum))=d:=by
     have h:=congrArg Multiset.sum hB_c4;simpa [hB.2.1,sum_cons,sum_add] using h.symm
   have h2:2+(2+(C1.sum+C2_new.sum))=d:=by
     have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
   clear * - h1 h2 hbal1;omega
 have hd12:2+2+C1.sum+C2_new.sum=d:=by
   have h2:2+(2+(C1.sum+C2_new.sum))=d:=by
     have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
   clear * - h2;omega
 have h1_le:B1_new.card+C1.card≤ C1.sum:=by
   have h1:=_a hB1n_ge2;have h2:=_a hC1_ge2;clear * - h1 h2 hbal1 hw2_ge1;omega
 have h2_le:B2f'.card+C2_new.card≤ C2_new.sum:=by
   have h1:=_a hB2_ge2;have h2:=_a hC2n_ge2;clear * - h1 h2 hbal2 hbs2_ge1;omega
 exact _c8 (by decide) (by decide) (by decide) (by decide) rfl hpqs hd12 hB_c4 hC_c4
   hcard1 hcard2 h1_le h2_le
   (ch_H3__af hw2_ge1 (by dsimp only [C1];simp) hB1n_ge2 hC1_ge2 hbal1
     (Or.inr (Or.inr ⟨2,3,
       mem_add.mpr (Or.inr (mem_cons_self _ _)),
       mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))),by decide⟩)))
   (ch_H3__af hbs2_ge1 (by dsimp only [C2_new];simp) hB2_ge2 hC2n_ge2 hbal2
     (Or.inr (Or.inr ⟨2,3,
       mem_add.mpr (Or.inr (mem_cons_self _ _)),
       mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))),by decide⟩)))

private lemma ch_H4__bZ {d p q s w c2 c3 k0 : ℕ} {B C:Multiset ℕ} {Lb Lc:List ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C) (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hw5:5≤ w) (hc3_2:2≤ c3)
   (hodd_of_c3_2:c3=2→ ∃ x ∈ B,Odd x)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLc_sort:Lc.Pairwise (· ≤ ·))
   (hLb_ge2 : ∀ x ∈ Lb,2≤ x) (hLb_le : ∀ x ∈ Lb,x≤ w)
   (hLc_ge2 : ∀ y ∈ Lc,2≤ y) (hLc_le3 : ∀ y ∈ Lc,y≤ 3)
   (hLc_def:Lc=List.replicate (c2 - 3) 2 ++ List.replicate (c3 - 2) 3)
   (hB_sp:B=w::ₘ(0+0+(Lb:Multiset ℕ)))
   (hC_sp:C=2::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+(Lc:Multiset ℕ)))
   (hk0_lo:(p - 3) - Lc.length≤ k0) (hk0_hi:k0 < min Lb.length (p - 3))
   (hL_wm1:5+(_c5 Lc ((p - 3) - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ)=(w : ℤ) - 1)
   (hU_lt:5+(ch_H3__x Lc ((p - 3) - k0 - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) < 1)
   (hU0:5+(ch_H3__x Lc ((p - 3) - k0 - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≠ 0)
   (hUm1_ok : ¬ (5+(ch_H3__x Lc ((p - 3) - k0 - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1 ∧
       (Odd w∨3 ∈ ((Lc.take (Lc.length - ((p - 3) - k0 - 1)):List ℕ):Multiset ℕ)))) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hk0_lt_b:k0 < Lb.length:=lt_of_lt_of_le hk0_hi (min_le_left _ _);have hk0_lt_f:k0 < p - 3:=lt_of_lt_of_le hk0_hi (min_le_right _ _);set jc:=(p - 3) - k0 with hjc_def
 have hjc_pos:1≤ jc:=by clear * - hk0_lt_f hjc_def;omega
 have hjc_le:jc≤ Lc.length:=by clear * - hk0_lo hjc_def hk0_lt_f;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk0_lt_b;omega
 have hLc_pos:0 < Lc.length:=by clear * - hjc_pos hjc_le;omega
 set yg:=Lb[0]'hLb_pos with hyg_def
 set zd:=Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega) with hzd_def
 have hyg_ge2:2≤ yg:=hLb_ge2 _ (getElem_mem hLb_pos);have hyg_le:yg≤ w:=hLb_le _ (getElem_mem hLb_pos);have hzd_ge2:2≤ zd:=hLc_ge2 _ (getElem_mem _);have hzd_le3:zd≤ 3:=hLc_le3 _ (getElem_mem _);have hLc0_le3:Lc[0]'hLc_pos≤ 3:=hLc_le3 _ (getElem_mem hLc_pos);have hgc_b:=ch_H3__aX hLb_sort hk0_lt_b
 have hgc_c:=ch_H3__aX hLc_sort (k:=jc - 1) (by clear * - hjc_pos hjc_le;omega)
 have hjc_1:(jc - 1)+1=jc:=by clear * - hjc_pos;omega
 rw [hjc_1] at hgc_c
 have hyg_ge3:3≤ yg:=by
   by_contra hlt
   have hyg2:yg=2:=by clear * - hyg_ge2 hlt;omega
   have hUm1:5+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1:=by
     clear * - hL_wm1 hU_lt hU0 hgc_b hgc_c hyg2 hLc0_le3 hw5 hyg_def hjc_def;omega
   have hLc0_3:Lc[0]'hLc_pos=3:=by
     clear * - hL_wm1 hUm1 hgc_b hgc_c hyg2 hLc0_le3 hw5 hyg_def hjc_def;omega
   have h3_c2:3 ∈ ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=by
     rw [mem_coe,mem_iff_getElem]
     exact ⟨0,by rw [length_take];clear * - hjc_pos hjc_le;omega,by simp [getElem_take,hLc0_3]⟩
   exact hUm1_ok ⟨by simpa [hjc_def] using hUm1,Or.inr (by simpa [hjc_def] using h3_c2)⟩
 have hsb:=ch_H3__bI Lb k0 (by clear * - hk0_lt_b;omega)
 have hsc:=_ar Lc jc hjc_le
 have hyg_mem:yg ∈ ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ):=by
   rw [mem_coe,mem_iff_getElem]
   exact ⟨0,by rw [length_take];clear * - hk0_lt_b;omega,by simp [getElem_take,hyg_def]⟩
 have hzd_mem:zd ∈ ((Lc.take jc:List ℕ):Multiset ℕ):=by
   rw [mem_coe,mem_iff_getElem]
   exact ⟨jc - 1,by rw [length_take];clear * - hjc_pos hjc_le;omega,by simp [getElem_take,hzd_def]⟩
 let B2f':Multiset ℕ := ((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ).erase yg;let C1f':Multiset ℕ := ((Lc.take jc:List ℕ):Multiset ℕ).erase zd;have hB2_er:yg::ₘB2f'=((Lb.take (Lb.length - k0):List ℕ):Multiset ℕ):=cons_erase hyg_mem;have hC1_er:zd::ₘC1f'=((Lc.take jc:List ℕ):Multiset ℕ):=cons_erase hzd_mem;let B1:Multiset ℕ := ((Lb.drop (Lb.length - k0):List ℕ):Multiset ℕ);let C1:Multiset ℕ := 2::ₘ3::ₘC1f';let C2f:Multiset ℕ := ((Lc.drop jc:List ℕ):Multiset ℕ)
 by_cases hodd_t2:Odd yg∨(∃ x ∈ B2f',Odd x)∨3 ∈ C2f
 ·
   let C2:Multiset ℕ := 2::ₘ2::ₘC2f;set w1 : ℕ := w - 1 - zd;set y0 : ℕ := 1+zd;set w2 : ℕ := yg - 2
   have hw1_ge1:1≤ w1:=by dsimp only [w1];clear * - hw5 hzd_le3;omega
   have hw2_ge1:1≤ w2:=by dsimp only [w2];clear * - hyg_ge3;omega
   have hy0_ge2:2≤ y0:=by dsimp only [y0];clear * - hzd_ge2;omega
   have hB_c4:B=(y0+w1)::ₘ(2+w2)::ₘ(B1+B2f'):=by
     have h1:y0+w1=w:=by dsimp only [y0,w1];clear * - hw5 hzd_le3;omega
     have h2:2+w2=yg:=by dsimp only [w2];clear * - hyg_ge3;omega
     rw [h1,h2,hB_sp,← hsb.1,← hB2_er];dsimp only [B1];simp only [zero_add,← singleton_add];abel
   have hC_c4:C=3::ₘzd::ₘ(C1+C2):=by
     rw [hC_sp,← hsc.1,← hC1_er];dsimp only [C1,C2,C2f];simp only [insert_eq_cons,← singleton_add];abel
   have hB1_ge2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
     hB2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hx))))
   have hB2_ge2 : ∀ x ∈ B2f',2≤ x:=fun x hx =>
     hB2 x (by rw [hB_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hx))))
   have hC1_ge2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
     hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hy))))
   have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
     hC2 y (by rw [hC_c4];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hy))))
   have hcard1:2+(B1.card+C1.card)=p:=by
     have hc1:C1f'.card+1=jc:=by
       have:=congrArg Multiset.card hC1_er;rw [card_cons,hsc.2.1] at this;exact this
     dsimp only [B1,C1];rw [card_cons,card_cons,hsb.2.1];clear * - hc1 hjc_def hk0_lt_f hp4;omega
   have hcard2:2+(B2f'.card+C2.card)=q:=by
     have h1:B.card=B1.card+B2f'.card+1+1:=by
       have h:=congrArg Multiset.card hB_c4;simpa [card_cons,card_add] using h
     have h2:C.card=C1.card+C2.card+1+1:=by
       have h:=congrArg Multiset.card hC_c4;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1;omega
   have hbal1:w1+B1.sum=C1.sum:=by
     have hs1:zd+C1f'.sum=_c5 Lc jc:=by
       have:=congrArg Multiset.sum hC1_er;rw [sum_cons,hsc.2.2] at this;exact this
     dsimp only [B1,C1,w1];rw [sum_cons,sum_cons,hsb.2.2];clear * - hs1 hL_wm1 hjc_def hw5 hzd_le3;omega
   have hbal2:w2+B2f'.sum=C2.sum:=by
     have h1:(y0+w1)+((2+w2)+(B1.sum+B2f'.sum))=d:=by
       have h:=congrArg Multiset.sum hB_c4;simpa [hB.2.1,sum_cons,sum_add] using h.symm
     have h2:3+(zd+(C1.sum+C2.sum))=d:=by
       have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
     dsimp only [y0] at h1;clear * - h1 h2 hbal1;omega
   have hd12:y0+2+C1.sum+C2.sum=d:=by
     have h2:3+(zd+(C1.sum+C2.sum))=d:=by
       have h:=congrArg Multiset.sum hC_c4;simpa [hC.2.1,sum_cons,sum_add] using h.symm
     dsimp only [y0];clear * - h2;omega
   have h1_le:B1.card+C1.card≤ C1.sum:=by
     have h1:=_a hB1_ge2;have h2:=_a hC1_ge2;clear * - h1 h2 hbal1 hw1_ge1;omega
   have h2_le:B2f'.card+C2.card≤ C2.sum:=by
     have h1:=_a hB2_ge2;have h2:=_a hC2_ge2;clear * - h1 h2 hbal2 hw2_ge1;omega
   have hmt1:_g C1.sum (w1::ₘB1) C1 :=
     ch_H3__af hw1_ge1 (by dsimp only [C1];simp) hB1_ge2 hC1_ge2 hbal1
       (Or.inr (Or.inr ⟨2,3,
         mem_add.mpr (Or.inr (mem_cons_self _ _)),
         mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))),by decide⟩))
   have hmt2:_g C2.sum (w2::ₘB2f') C2:=by
     refine ch_H3__af hw2_ge1 (by dsimp only [C2];simp) hB2_ge2 hC2_ge2 hbal2 ?_
     rcases hodd_t2 with h1 | ⟨x,hx,hxo⟩ | h3
     · exact Or.inr (Or.inr ⟨w2,2,
         mem_add.mpr (Or.inl (mem_cons_self _ _)),
         mem_add.mpr (Or.inr (mem_cons_self _ _)),
         ch_H4__k (by dsimp only [w2];rcases h1 with ⟨k,hk⟩;exact ⟨k - 1,by clear * - hk hyg_ge3;omega⟩)⟩)
     · exact Or.inr (Or.inr ⟨x,2,
         mem_add.mpr (Or.inl (mem_cons_of_mem hx)),
         mem_add.mpr (Or.inr (mem_cons_self _ _)),
         ch_H4__k hxo⟩)
     · exact Or.inr (Or.inr ⟨2,3,
         mem_add.mpr (Or.inr (mem_cons_self _ _)),
         mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_of_mem h3))),by decide⟩)
   exact _c8 hy0_ge2 (by decide) (by decide) hzd_ge2 (by dsimp only [y0];clear * -;omega)
     hpqs hd12 hB_c4 hC_c4 hcard1 hcard2 h1_le h2_le hmt1 hmt2
 ·
   have hyg_ev:Even yg:=Nat.not_odd_iff_even.mp (fun h => hodd_t2 (Or.inl h))
   have hB2f'_ev : ∀ x ∈ B2f',Even x:=fun x hx =>
     Nat.not_odd_iff_even.mp (fun h => hodd_t2 (Or.inr (Or.inl ⟨x,hx,h⟩)))
   have hno3_C2f:3 ∉ C2f:=fun h => hodd_t2 (Or.inr (Or.inr h))
   have hc3_eq2:c3=2:=by
     by_contra hne
     have h3_Lc:3 ∈ Lc:=by
       rw [hLc_def,mem_append];exact Or.inr (List.mem_replicate.mpr ⟨by clear * - hc3_2 hne;omega,rfl⟩)
     have hC2f_0:C2f=0:=by
       by_contra hne0
       have hlen_d:0 < (Lc.drop jc).length:=by
         dsimp only [C2f] at hne0;have h:=card_pos.mpr hne0;simpa using h
       have hlast3:Lc[Lc.length - 1]'(by clear * - hLc_pos;omega)=3:=by
         rcases mem_iff_getElem.mp h3_Lc with ⟨idx,hidx,hval⟩
         have hge:Lc[idx]'hidx≤ Lc[Lc.length - 1]'(by clear * - hLc_pos;omega):=by
           rcases (Nat.le_sub_one_of_lt hidx).eq_or_lt with heq | hlt
           · simp only [heq];exact le_rfl
           · exact pairwise_iff_getElem.mp hLc_sort idx (Lc.length - 1) hidx (by clear * - hLc_pos;omega) hlt
         have hle:=hLc_le3 _ (getElem_mem (n:=Lc.length - 1) (by clear * - hLc_pos;omega))
         clear * - hge hle hval;omega
       apply hno3_C2f;dsimp only [C2f];rw [mem_coe,mem_iff_getElem]
       refine ⟨(Lc.drop jc).length - 1,by clear * - hlen_d;omega,?_⟩
       simp only [List.getElem_drop,length_drop]
       have hidx:jc+(Lc.length - jc - 1)=Lc.length - 1:=by
         rw [length_drop] at hlen_d;clear * - hlen_d hjc_le;omega
       simp only [hidx];exact hlast3
     have hB2_sum:(yg - 2)+B2f'.sum=4:=by
       have hBs:w+(B1.sum+(yg+B2f'.sum))=d:=by
         have h:=congrArg Multiset.sum hB_sp
         rw [← hsb.1,← hB2_er,hB.2.1,sum_cons,zero_add,zero_add,
           sum_add,sum_cons] at h;exact h.symm
       have hCs:2+(5+_c5 Lc jc+5)=d:=by
         have h:=congrArg Multiset.sum hC_sp
         rw [← hsc.1,hC.2.1,sum_cons,sum_add,sum_add,
           insert_eq_cons,sum_cons,sum_singleton,
           sum_add,hsc.2.2] at h
         have h0:C2f.sum=0:=by rw [hC2f_0];rfl
         dsimp only [C2f] at h0;rw [h0,add_zero] at h;clear * - h;omega
       dsimp only [B1] at hBs;rw [hsb.2.2] at hBs;clear * - hBs hCs hL_wm1 hjc_def hyg_ge3;omega
     have hB2f'_0:B2f'=0:=by
       by_contra hne0
       rcases exists_mem_of_ne_zero hne0 with ⟨x,hx⟩
       have hx_ge:yg≤ x:=by
         have hm:x ∈ Lb:=mem_coe.mp (by rw [← hsb.1];exact mem_add.mpr (Or.inr (by rw [← hB2_er];exact mem_cons_of_mem hx)))
         rcases mem_iff_getElem.mp hm with ⟨idx,hidx,rfl⟩;dsimp only [yg];rcases (Nat.zero_le idx).eq_or_lt with h0 | hlt
         · subst h0;exact le_rfl
         · exact pairwise_iff_getElem.mp hLb_sort 0 idx hLb_pos hidx hlt
       have hxle:=le_sum_of_mem hx
       have hyg_ge4:4≤ yg:=by rcases hyg_ev with ⟨k,hk⟩;clear * - hk hyg_ge3;omega
       clear * - hx_ge hxle hB2_sum hyg_ge4;omega
     have hq4:q=4:=by
       have hBc:B.card=B1.card+2:=by
         have h:=congrArg Multiset.card hB_sp;rw [← hsb.1,← hB2_er,hB2f'_0] at h;simp only [zero_add,card_cons,card_add,card_zero] at h;dsimp only [B1];clear * - h;omega
       have hCc:C.card=jc+5:=by
         have h:=congrArg Multiset.card hC_sp;rw [← hsc.1] at h
         have h0c:C2f.card=0:=by rw [hC2f_0];rfl
         dsimp only [C2f] at h0c
         simp only [insert_eq_cons,card_cons,card_singleton,
           card_add,hsc.2.1,h0c] at h
         clear * - h;omega
       have hB1c:B1.card=k0:=hsb.2.1;clear * - hBc hCc hB1c hBC_pq hjc_def hk0_lt_f hp4 hpq;omega
     have hC_ge5:5≤ C.card:=by
       have h:=congrArg Multiset.card hC_sp;simp only [insert_eq_cons,card_cons,card_singleton,card_add] at h;clear * - h;omega
     clear * - hq4 hp4 hpq hB4 hC_ge5 hBC_pq;omega
   have hLc_all2 : ∀ y ∈ Lc,y=2:=fun y hy => by
     rw [hLc_def,hc3_eq2,Nat.sub_self,List.replicate_zero,List.append_nil,List.mem_replicate] at hy;exact hy.2
   have hzd2:zd=2:=hLc_all2 _ (getElem_mem _)
   have hminC:_c5 Lc jc=2 * jc:=by rw [ch_H4__bx hLc_all2 hjc_le];ring
   have hmaxC:ch_H3__x Lc (jc - 1)=2 * (jc - 1):=by
     rw [ch_H3__bu hLc_all2 (by clear * - hjc_pos hjc_le;omega)];ring
   have hyg_ge_wm2:w - 2≤ yg:=by
     clear * - hL_wm1 hU_lt hU0 hgc_b hminC hmaxC hjc_pos hjc_def hyg_def;omega

   have hex_swap : ∃ b_swap,b_swap=yg+1∧b_swap ∈ B1:=by
     by_cases hw_odd:Odd w
     · have hyg_wm1:yg=w - 1:=by
         rcases hyg_ev with ⟨kg,hkg⟩;rcases hw_odd with ⟨kw,hkw⟩;clear * - hyg_ge_wm2 hyg_le hkg hkw hw5;omega
       have hodd_B : ∃ x ∈ Lb,Odd x:=by
         have hpar:=_aO B
         have hd_ev:d % 2=0:=by
           have h:=congrArg Multiset.sum hC_sp;have hLcs:Lc.sum=Lc.length * 2:=ch_H3__bj hLc_all2
           simp only [hC.2.1,sum_cons,sum_add,insert_eq_cons,
             sum_singleton,sum_coe,hLcs] at h
           clear * - h;omega
         rw [hB.2.1] at hpar
         have hBf_ge2:2≤ (B.filter Odd).card:=by
           have h1:w ∈ B.filter Odd:=Multiset.mem_filter.mpr ⟨by rw [hB_sp];exact mem_cons_self _ _,hw_odd⟩
           have hpos:1≤ (B.filter Odd).card:=card_pos.mpr (fun h0 => by simp [h0] at h1)
           clear * - hpar hd_ev hpos;omega
         have hLb_odd_ne:(Lb:Multiset ℕ).filter Odd≠ 0:=by
           intro h0;have h:=congrArg (fun M => (M.filter Odd).card) hB_sp;simp only [zero_add,filter_cons,if_pos hw_odd,h0,card_add,card_singleton,card_zero] at h;clear * - h hBf_ge2;omega
         rcases exists_mem_of_ne_zero hLb_odd_ne with ⟨x,hx⟩;exact ⟨x,mem_coe.mp (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
       rcases hodd_B with ⟨x,hxLb,hxo⟩
       have hx_w:x=w:=by
         have hx_ge:yg≤ x:=by
           rcases mem_iff_getElem.mp hxLb with ⟨idx,hidx,rfl⟩;dsimp only [yg];rcases (Nat.zero_le idx).eq_or_lt with h0 | hlt
           · subst h0;exact le_rfl
           · exact pairwise_iff_getElem.mp hLb_sort 0 idx hLb_pos hidx hlt
         have hx_le:=hLb_le x hxLb;rcases hxo with ⟨kx,hkx⟩;rcases hw_odd with ⟨kw,hkw⟩;clear * - hx_ge hx_le hyg_wm1 hkx hkw hw5;omega
       subst x
       have hmem_add:w ∈ B1+(yg::ₘB2f'):=by
         rw [hB2_er];dsimp only [B1];rw [hsb.1];exact mem_coe.mpr hxLb
       refine ⟨w,by clear * - hyg_wm1 hw5;omega,?_⟩
       rcases mem_add.mp hmem_add with h1 | h2
       · exact h1
       · exfalso;rcases mem_cons.mp h2 with hwy | hb2
         · clear * - hwy hyg_wm1 hw5;omega
         · exact (Nat.not_odd_iff_even.mpr (hB2f'_ev w hb2)) hw_odd
     · have hw_ev:Even w:=Nat.not_odd_iff_even.mp hw_odd;rcases hodd_of_c3_2 hc3_eq2 with ⟨x,hxB,hxo⟩
       have hxLb:x ∈ Lb:=by
         rw [hB_sp,zero_add,zero_add] at hxB;rcases mem_cons.mp hxB with rfl | hm
         · exact absurd hxo hw_odd
         · exact mem_coe.mp hm
       have hx_ge:yg≤ x:=by
         rcases mem_iff_getElem.mp hxLb with ⟨idx,hidx,rfl⟩;dsimp only [yg];rcases (Nat.zero_le idx).eq_or_lt with h0 | hlt
         · subst h0;exact le_rfl
         · exact pairwise_iff_getElem.mp hLb_sort 0 idx hLb_pos hidx hlt
       have hx_le:=hLb_le x hxLb
       have hx_eq:x=w - 1:=by
         rcases hxo with ⟨kx,hkx⟩;rcases hw_ev with ⟨kw,hkw⟩;clear * - hx_ge hx_le hyg_ge_wm2 hkx hkw hw5;omega
       subst hx_eq
       have hyg_wm2:yg=w - 2:=by
         rcases hyg_ev with ⟨kg,hkg⟩;rcases hw_ev with ⟨kw,hkw⟩;clear * - hyg_ge_wm2 hx_ge hkg hkw hw5;omega
       have hmem_add:w - 1 ∈ B1+(yg::ₘB2f'):=by
         rw [hB2_er];dsimp only [B1];rw [hsb.1];exact mem_coe.mpr hxLb
       refine ⟨w - 1,by clear * - hyg_wm2 hw5;omega,?_⟩
       rcases mem_add.mp hmem_add with h1 | h2
       · exact h1
       · exfalso;rcases mem_cons.mp h2 with heq | hb2
         · exact (Nat.not_odd_iff_even.mpr hyg_ev) (heq ▸ hxo)
         · exact (Nat.not_odd_iff_even.mpr (hB2f'_ev _ hb2)) hxo
   rcases hex_swap with ⟨b_swap,hbswap_eq,hbswap_mem⟩
   have hB_eq:B=w::ₘ(B1+(yg::ₘB2f')):=by
     rw [hB_sp,zero_add,zero_add,← hsb.1,← hB2_er]
   have hC_eq:C=2::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+((2::ₘC1f')+C2f)):=by
     rw [hC_sp,← hsc.1,← hC1_er,hzd2]
   have hC1fc:C1f'.card+1=jc:=by
     have:=congrArg Multiset.card hC1_er;rw [card_cons,hsc.2.1] at this;exact this
   have hL_eq:5+((2+C1f'.sum : ℕ) : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 1:=by
     have hs1:2+C1f'.sum=_c5 Lc jc:=by
       have:=congrArg Multiset.sum hC1_er;rw [sum_cons,hsc.2.2,hzd2] at this;exact this
     dsimp only [B1];rw [hsb.2.2,hs1];simpa [hjc_def] using hL_wm1
   exact ch_H4__bG hp4 hpqs hB hC hBC_pq hB2 hC2 hw5 hyg_ge2 hbswap_eq hbswap_mem
     hB_eq hC_eq hsb.2.1 hC1fc (by clear * - hjc_def hk0_lt_f;omega) hL_eq

private lemma ch_H4__ce {d p q s w c2 c3 k0 : ℕ} {B C:Multiset ℕ} {Lb Lc:List ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C) (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hw5:5≤ w) (hc2_3:3≤ c2) (hc3_2:2≤ c3)
   (hodd_of_c3_2:c3=2→ ∃ x ∈ B,Odd x)
   (hLb_sort:Lb.Pairwise (· ≤ ·)) (hLc_sort:Lc.Pairwise (· ≤ ·))
   (hLb_ge2 : ∀ x ∈ Lb,2≤ x) (hLb_le : ∀ x ∈ Lb,x≤ w)
   (hLc_ge2 : ∀ y ∈ Lc,2≤ y) (hLc_le3 : ∀ y ∈ Lc,y≤ 3)
   (hLc_def:Lc=List.replicate (c2 - 3) 2 ++ List.replicate (c3 - 2) 3)
   (hB_sp:B=w::ₘ(0+0+(Lb:Multiset ℕ)))
   (hC_sp:C=2::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+(Lc:Multiset ℕ)))
   (hk0_lo:(p - 3) - Lc.length≤ k0) (hk0_hi:k0 < min Lb.length (p - 3))
   (hL_gt:(w : ℤ) - 2 < 5+(_c5 Lc ((p - 3) - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ))
   (hU_lt:5+(ch_H3__x Lc ((p - 3) - (k0+1)) : ℤ) - (_c5 Lb (k0+1) : ℤ) < 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have _:=hc2_3;have hk0_lt_b:k0 < Lb.length:=lt_of_lt_of_le hk0_hi (min_le_left _ _);have hk0_lt_f:k0 < p - 3:=lt_of_lt_of_le hk0_hi (min_le_right _ _);set jc:=(p - 3) - k0 with hjc_def
 have hjc_pos:1≤ jc:=by clear * - hk0_lt_f hjc_def;omega
 have hjc_le:jc≤ Lc.length:=by clear * - hk0_lo hjc_def hk0_lt_f;omega
 have hjc_s:(p - 3) - (k0+1)=jc - 1:=by clear * - hjc_def hk0_lt_f;omega
 rw [hjc_s] at hU_lt
 have hLb_pos:0 < Lb.length:=by clear * - hk0_lt_b;omega
 have hLc_pos:0 < Lc.length:=by clear * - hjc_pos hjc_le;omega
 set yg:=Lb[0]'hLb_pos with hyg_def
 set zd:=Lc[jc - 1]'(by clear * - hjc_pos hjc_le;omega) with hzd_def
 have hyg_le:yg≤ w:=hLb_le _ (getElem_mem hLb_pos);have hzd_ge2:2≤ zd:=hLc_ge2 _ (getElem_mem _);have hzd_le3:zd≤ 3:=hLc_le3 _ (getElem_mem _);have hLc0_le3:Lc[0]'hLc_pos≤ 3:=hLc_le3 _ (getElem_mem hLc_pos);have hgc_b:=ch_H3__aX hLb_sort hk0_lt_b
 have hgc_c:=ch_H3__aX hLc_sort (k:=jc - 1) (by clear * - hjc_pos hjc_le;omega)
 have hjc_1:(jc - 1)+1=jc:=by clear * - hjc_pos;omega
 rw [hjc_1] at hgc_c

 by_cases hU0:5+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)=0
 · have hsb:=_ar Lb (k0+1) (by clear * - hk0_lt_b;omega)
   have hsc:=ch_H3__bI Lc (jc - 1) (by clear * - hjc_pos hjc_le;omega)
   let B1:Multiset ℕ := ((Lb.take (k0+1):List ℕ):Multiset ℕ);let B2:Multiset ℕ := ((Lb.drop (k0+1):List ℕ):Multiset ℕ);let C1:Multiset ℕ := 2::ₘ2::ₘ((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ);let C2:Multiset ℕ := 2::ₘ3::ₘ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ)
   have hB_v2:B=w::ₘ(B1+B2):=by rw [hB_sp,← hsb.1];simp [B1,B2]
   have hC_v2:C=3::ₘ(C1+C2):=by
     rw [hC_sp,← hsc.1];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
   have hcard1:B1.card+C1.card+1=p:=by
     dsimp only [B1,C1];rw [card_cons,card_cons,hsb.2.1,hsc.2.1];clear * - hjc_def hk0_lt_f hjc_pos hp4;omega
   have hcard2:B2.card+C2.card+1=q:=by
     have h1:B.card=B1.card+B2.card+1:=by
       have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
     have h2:C.card=C1.card+C2.card+1:=by
       have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
     clear * - h1 h2 hBC_pq hcard1;omega
   have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by
     dsimp only [B1,C1];rw [sum_cons,sum_cons,hsb.2.2,hsc.2.2];clear * - hU0;omega
   exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
     hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];clear * - hw5;omega)
     (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];clear * - hw5;omega))
     (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide))))
     (Or.inr (Or.inr (Or.inr ⟨2,3,
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
       mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
       by decide⟩)))
 ·
   by_cases hUm1_ok:5+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1 ∧
       (Odd w∨3 ∈ ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ))
   · rcases hUm1_ok with ⟨hUm1,hcop_t2⟩
     have hsb:=_ar Lb (k0+1) (by clear * - hk0_lt_b;omega)
     have hsc:=ch_H3__bI Lc (jc - 1) (by clear * - hjc_pos hjc_le;omega)
     let B1:Multiset ℕ := ((Lb.take (k0+1):List ℕ):Multiset ℕ);let B2:Multiset ℕ := ((Lb.drop (k0+1):List ℕ):Multiset ℕ);let C1:Multiset ℕ := 2::ₘ3::ₘ((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ);let C2:Multiset ℕ := 2::ₘ2::ₘ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ)
     have hB_v2:B=w::ₘ(B1+B2):=by rw [hB_sp,← hsb.1];simp [B1,B2]
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_sp,← hsc.1];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];rw [card_cons,card_cons,hsb.2.1,hsc.2.1];clear * - hjc_def hk0_lt_f hjc_pos hp4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by
       dsimp only [B1,C1];rw [sum_cons,sum_cons,hsb.2.2,hsc.2.2];clear * - hUm1;omega
     have hc2_t2:B2=0∨C2=0∨(w : ℤ) - 4≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∨
         ∃ a b,a ∈ ((Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)) ∧
                b ∈ ((Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2))∧Nat.Coprime a b:=by
       rcases hcop_t2 with hwo | h3c2
       · refine Or.inr (Or.inr (Or.inr ⟨w - 2,2,?_,?_,ch_H4__k (by rcases hwo with ⟨k,rfl⟩;exact ⟨k - 1,by clear * - hw5;omega⟩)⟩))
         · have habs:Int.natAbs (((w : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ)))=w - 2:=by
             rw [hΔm1];clear * - hw5;omega
           rw [habs];exact mem_cons_self _ _
         · exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _)))
       · exact Or.inr (Or.inr (Or.inr ⟨2,3,
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
           mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_of_mem h3c2)))),
           by decide⟩))
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];clear * - hw5;omega)
       (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];clear * - hw5;omega))
       (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide)))) hc2_t2
   ·
     by_cases hLw:(w : ℤ)≤ 5+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ)
     · have hU_cond :
           (((({2,3}:Multiset ℕ).sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2) ∨
           (2=2 ∧
            (((({2,3}:Multiset ℕ).sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -1) ∧
            (((({2,3}:Multiset ℕ).sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ)≤ (w : ℤ)+(zd : ℤ) - 2)):=by
         simp only [insert_eq_cons,sum_cons,sum_singleton,sum_zero]
         by_cases hU2:5+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ)≤ -2
         · exact Or.inl hU2
         · right
           have hUm1:5+(ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0+1) : ℤ) = -1:=by
             clear * - hU_lt hU0 hU2;omega
           have hno3_c2:3 ∉ ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ) :=
             fun h => hUm1_ok ⟨hUm1,Or.inr h⟩
           have hLc0_2:Lc[0]'hLc_pos=2:=by
             have h0_mem:Lc[0]'hLc_pos ∈ ((Lc.take (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=by
               rw [mem_coe,mem_iff_getElem]
               exact ⟨0,by rw [length_take];clear * - hjc_pos hjc_le;omega,by simp [getElem_take]⟩
             have hne3:Lc[0]'hLc_pos≠ 3:=fun h => hno3_c2 (h ▸ h0_mem);have hge2:=hLc_ge2 _ (getElem_mem hLc_pos);clear * - hge2 hLc0_le3 hne3;omega
           refine ⟨trivial,by clear * - hUm1;omega,?_⟩
           by_cases hzd3:zd=3
           · clear * - hUm1 hgc_b hgc_c hyg_le hLc0_2 hzd3 hyg_def;omega
           · have hzd2:zd=2:=by clear * - hzd_ge2 hzd_le3 hzd3;omega
             by_contra hbig
             have hLk_wp1:5+(_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ)=(w : ℤ)+1:=by
               clear * - hUm1 hgc_b hgc_c hyg_le hLc0_2 hzd2 hbig hyg_def;omega
             have hyg_w:yg=w:=by
               clear * - hUm1 hLk_wp1 hgc_b hgc_c hyg_le hLc0_2 hyg_def;omega
             have hB_allw : ∀ x ∈ B,x=w:=fun x hx => by
               rw [hB_sp,zero_add,zero_add] at hx;rcases mem_cons.mp hx with rfl | hmem
               · rfl
               · rw [mem_coe] at hmem;rcases mem_iff_getElem.mp hmem with ⟨idx,hidx,rfl⟩
                 have hge:Lb[0]'hLb_pos≤ Lb[idx]'hidx:=by
                   rcases (Nat.zero_le idx).eq_or_lt with h0 | hlt
                   · subst h0;exact le_rfl
                   · exact pairwise_iff_getElem.mp hLb_sort 0 idx hLb_pos hidx hlt
                 have hle:=hLb_le _ (getElem_mem hidx);clear * - hge hle hyg_w hyg_def;omega
             have hno_w_odd : ¬ Odd w:=fun h => hUm1_ok ⟨hUm1,Or.inl h⟩
             have hc3_ne2:c3≠ 2:=fun hc => by
               rcases hodd_of_c3_2 hc with ⟨x,hxB,hxO⟩;exact hno_w_odd (hB_allw x hxB ▸ hxO)
             have h3_in_Lc:3 ∈ Lc:=by
               rw [hLc_def,mem_append];exact Or.inr (List.mem_replicate.mpr ⟨by clear * - hc3_2 hc3_ne2;omega,rfl⟩)
             by_cases hjc1:jc=1
             · apply hno3_c2;rw [hjc1];simp only [Nat.sub_self,Nat.sub_zero,List.take_length];exact mem_coe.mpr h3_in_Lc
             · have hmin_2j:_c5 Lc jc=2 * jc:=by
                 have hall2 : ∀ y ∈ Lc.take jc,y=2:=fun y hy => by
                   rcases mem_iff_getElem.mp hy with ⟨idx,hidx,rfl⟩
                   have hidx_lt:idx < jc:=by rw [length_take] at hidx;clear * - hidx hjc_le;omega
                   have hle:Lc[idx]'(by clear * - hidx_lt hjc_le;omega)≤ zd:=by
                     dsimp only [zd];rcases (Nat.le_sub_one_of_lt hidx_lt).eq_or_lt with heq | hlt
                     · simp only [heq];exact le_rfl
                     · exact pairwise_iff_getElem.mp hLc_sort idx (jc - 1) (by clear * - hidx_lt hjc_le;omega) (by clear * - hjc_pos hjc_le;omega) hlt
                   have hge:2≤ Lc[idx]'(by clear * - hidx_lt hjc_le;omega):=hLc_ge2 _ (getElem_mem _)
                   rw [getElem_take];clear * - hle hge hzd2;omega
                 have hrep:Lc.take jc=List.replicate jc 2 :=
                   List.eq_replicate_iff.mpr ⟨by rw [length_take,Nat.min_eq_left hjc_le],hall2⟩
                 dsimp only [_c5];rw [hrep,List.sum_replicate,smul_eq_mul];clear * -;omega
               have hmax_ge:2 * (jc - 1)+1≤ ch_H3__x Lc (jc - 1):=by
                 have h3_last:Lc[Lc.length - 1]'(by clear * - hLc_pos;omega)=3:=by
                   rcases mem_iff_getElem.mp h3_in_Lc with ⟨idx,hidx,hval⟩
                   have hge:Lc[idx]'hidx≤ Lc[Lc.length - 1]'(by clear * - hLc_pos;omega):=by
                     rcases (Nat.le_sub_one_of_lt hidx).eq_or_lt with heq | hlt
                     · simp only [heq];exact le_rfl
                     · exact pairwise_iff_getElem.mp hLc_sort idx (Lc.length - 1) hidx (by clear * - hLc_pos;omega) hlt
                   have hle:=hLc_le3 _ (getElem_mem (n:=Lc.length - 1) (by clear * - hLc_pos;omega))
                   clear * - hge hle hval;omega
                 have h3_drop:3 ∈ ((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ):=by
                   rw [mem_coe,mem_iff_getElem]
                   refine ⟨jc - 2,by rw [length_drop];clear * - hjc_pos hjc1 hjc_le;omega,?_⟩
                   simp only [List.getElem_drop]
                   have hidx:Lc.length - (jc - 1)+(jc - 2)=Lc.length - 1:=by clear * - hjc_pos hjc1 hjc_le;omega
                   simp only [hidx];exact h3_last
                 let D:Multiset ℕ := ((Lc.drop (Lc.length - (jc - 1)):List ℕ):Multiset ℕ);have hDer:3::ₘD.erase 3=D:=cons_erase h3_drop
                 have hDcard:D.card=jc - 1:=by
                   dsimp only [D];rw [Multiset.coe_card,length_drop];clear * - hjc_le;omega
                 have hDer_ge2 : ∀ y ∈ D.erase 3,2≤ y:=fun y hy =>
                   hLc_ge2 y (List.mem_of_mem_drop (mem_coe.mp (mem_of_mem_erase hy)))
                 have hDer_s2:=_a hDer_ge2
                 have hDer_c:(D.erase 3).card+1=jc - 1:=by
                   have:=congrArg Multiset.card hDer;rw [card_cons,hDcard] at this;exact this
                 have hDsum:3+(D.erase 3).sum=ch_H3__x Lc (jc - 1):=by
                   have:=congrArg Multiset.sum hDer;rw [sum_cons] at this;exact this
                 clear * - hDsum hDer_s2 hDer_c hjc_pos hjc1;omega
               clear * - hUm1 hLk_wp1 hgc_b hyg_le hmin_2j hmax_ge hyg_def hjc_pos hjc1;omega
       exact ch_H3__ap (wg:=w) (vg:=2) (b1r:=0) (b2r:=0) (c1r:={2,3}) (c2r:={2,3}) (Lb:=Lb) (Lc:=Lc)
         hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hw5 (by decide) (by decide)
         hLb_sort hLc_sort hLb_le hLc_ge2 hLc_le3
         hB_sp hC_sp (by simp;clear * - hp4;omega) hk0_lo hk0_hi
         (by simp only [sum_zero,insert_eq_cons,sum_cons,sum_singleton];rw [← hjc_def];clear * - hLw;omega)
         (by simpa [hjc_def,hzd_def] using hU_cond)
         ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩
         ⟨2,3,mem_add.mpr (Or.inr (by simp)),mem_add.mpr (Or.inr (by simp)),by decide⟩
     ·
       have hL_wm1:5+(_c5 Lc ((p - 3) - k0) : ℤ) - (ch_H3__x Lb k0 : ℤ)=(w : ℤ) - 1:=by
         rw [← hjc_def];clear * - hL_gt hLw;omega
       exact ch_H4__bZ (Lb:=Lb) (Lc:=Lc) hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hw5 hc3_2
         hodd_of_c3_2 hLb_sort hLc_sort hLb_ge2 hLb_le hLc_ge2 hLc_le3 hLc_def hB_sp hC_sp
         hk0_lo hk0_hi hL_wm1 (by simpa [hjc_def] using hU_lt) (by simpa [hjc_def] using hU0)
         (by simpa [hjc_def] using hUm1_ok)

private lemma ch_H4__bN {d p q s w : ℕ} {B C:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB:Branch d B) (hC:Branch d C)
   (hB4:4≤ B.card) (hBC_pq:B.card+C.card=p+q)
   (hB2 : ∀ x ∈ B,2≤ x) (hC2 : ∀ y ∈ C,2≤ y)
   (hwB:w ∈ B) (hBmax : ∀ x ∈ B,x≤ w) (hvC:3 ∈ C) (hCmax : ∀ y ∈ C,y≤ 3)
   (hw5:5≤ w) (hc2_3:3≤ C.count 2) (hc3_2:2≤ C.count 3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 set c2:=C.count 2;set c3:=C.count 3
 have hC_eq:C=Multiset.replicate c3 3+Multiset.replicate c2 2:=by
   rw [add_comm];exact _b2 hC2 hCmax
 have hCcs:=_am (fun y hy => by have:=hC2 y hy;omega) hCmax
 have hC1_0:C.count 1=0:=count_eq_zero.mpr (fun h => by have:=hC2 1 h;omega)
 have hCc:C.card=c3+c2:=by rw [hC1_0] at hCcs;clear * - hCcs;omega
 have hdC:3 * c3+2 * c2=d:=by
   have h:=hCcs.2;rw [hC1_0,hC.2.1] at h;clear * - h;omega
 have hq5:5≤ q:=by clear * - hB4 hCc hc2_3 hc3_2 hBC_pq hpq;omega
 let Br:=B.erase w;have hB_er:w::ₘBr=B:=cons_erase hwB

 by_cases halleven:c3=2 ∧ ∀ x ∈ B,Even x
 · rcases halleven with ⟨hc3_eq2,hB_ev⟩;have hC3_2:C.count 3=2:=hc3_eq2
   by_cases hBp:B.card≤ p
   · have hnodd0:(B.filter Odd).card=0:=by
       rw [Multiset.filter_eq_nil.mpr (fun x hx => Nat.not_odd_iff_even.mpr (hB_ev x hx))];rfl
     have hw_ev4:w ∈ B.filter (fun x => Even x∧4≤ x) :=
       Multiset.mem_filter.mpr ⟨hwB,hB_ev w hwB,by clear * - hw5;omega⟩
     have hnev4_pos:1≤ (B.filter (fun x => Even x∧4≤ x)).card :=
       card_pos.mpr (fun h0 => by simp [h0] at hw_ev4)
     exact _bE hpqs hB hC hB4 hBC_pq hB2 hC2 hCmax hBp hpq
       (by clear * - hB4 hC3_2;omega) (by rw [hnodd0,hC3_2];decide)
       (by rw [hnodd0,hC3_2];clear * - hnev4_pos;omega)
   · have hL_len:(Br.sort (· ≤ ·)).length=B.card - 1:=by
       rw [length_sort];have:=congrArg Multiset.card hB_er;rw [card_cons] at this;omega
     have hsp:=_ar (Br.sort (· ≤ ·)) p (by clear * - hBp hL_len;omega)
     let E:Multiset ℕ := ((Br.sort (· ≤ ·)).take p:List ℕ)
     let B_rem:Multiset ℕ := w::ₘ(((Br.sort (· ≤ ·)).drop p:List ℕ):Multiset ℕ)
     have hB_sp:E+B_rem=B:=by
       dsimp only [E,B_rem];rw [add_cons,hsp.1,sort_eq,hB_er]
     have hE_ev : ∀ x ∈ E,Even x:=fun x hx =>
       hB_ev x (by rw [← hB_sp];exact mem_add.mpr (Or.inl hx))
     have hE_sum:E.sum≤ 2 * C.count 2+2:=by
       have h1:E.sum+B_rem.sum=d:=by rw [← sum_add,hB_sp,hB.2.1]
       have hw_le:w≤ B_rem.sum:=le_sum_of_mem (mem_cons_self _ _);clear * - h1 hw_le hw5 hdC hc3_eq2;omega
     exact _aS hp4 hpqs hB hC hBC_pq hB2 hC2 hCmax hvC hB_sp hsp.2.1
       (by dsimp only [B_rem];simp) hE_ev hE_sum
 · have hodd_of_c3_2:c3=2→ ∃ x ∈ B,Odd x:=fun hc => by
     by_contra hall
     exact halleven ⟨hc,fun x hx => Nat.not_odd_iff_even.mp (fun ho => hall ⟨x,hx,ho⟩)⟩

   by_cases h52:p=4∧w=5 ∧ ∀ x ∈ Br,x=2
   · rcases h52 with ⟨hp_4,hw_5,hBr_2⟩;have hBr_rep:Br=Multiset.replicate Br.card 2:=eq_replicate.mpr ⟨rfl,hBr_2⟩
     have hBr_c3:3≤ Br.card:=by
       have:=congrArg Multiset.card hB_er;rw [card_cons] at this;clear * - this hB4;omega
     have hc3_3:3≤ c3:=by
       have hBs:5+Br.card * 2=d:=by
         have h:=congrArg Multiset.sum hB_er;rw [hB.2.1,sum_cons,hBr_rep,sum_replicate,smul_eq_mul,hw_5] at h;exact h
       clear * - hBs hdC hc3_2;omega
     let B1:Multiset ℕ := Multiset.replicate 2 2;let B2:Multiset ℕ := Multiset.replicate (Br.card - 2) 2;let C1:Multiset ℕ := {3};let C2:Multiset ℕ := Multiset.replicate (c3 - 2) 3+Multiset.replicate c2 2
     have hB_v2:B=5::ₘ(B1+B2):=by
       rw [← hB_er,hw_5,hBr_rep];dsimp only [B1,B2]
       have h2:Br.card=2+(Br.card - 2):=by clear * - hBr_c3;omega
       conv_lhs => rw [h2];simp only [replicate_add]
     have hC_v2:C=3::ₘ(C1+C2):=by
       rw [hC_eq];dsimp only [C1,C2]
       have h3:c3=1+1+(c3 - 2):=by clear * - hc3_3;omega
       conv_lhs => rw [h3]
       simp only [replicate_add,replicate_one,← singleton_add];abel
     have hcard1:B1.card+C1.card+1=p:=by
       dsimp only [B1,C1];simp only [card_replicate,card_singleton];clear * - hp_4;omega
     have hcard2:B2.card+C2.card+1=q:=by
       have h1:B.card=B1.card+B2.card+1:=by
         have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
       have h2:C.card=C1.card+C2.card+1:=by
         have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
       clear * - h1 h2 hBC_pq hcard1;omega
     have hΔm1:(C1.sum : ℤ) - (B1.sum : ℤ) = -1:=by dsimp only [B1,C1];decide
     have h3_C2:3 ∈ C2:=mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hc3_3;omega,rfl⟩))
     have h2_C2:2 ∈ C2:=mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hc2_3;omega,rfl⟩))
     exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by decide)
       hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1];decide)
       (Or.inl (by rw [hΔm1];decide)) (Or.inl (by rw [hΔm1];decide))
       (Or.inr (Or.inr (Or.inl (by rw [hΔm1];decide))))
       (Or.inr (Or.inr (Or.inr ⟨2,3,
         mem_cons_of_mem (mem_add.mpr (Or.inr h2_C2)),
         mem_cons_of_mem (mem_add.mpr (Or.inr h3_C2)),by decide⟩)))
   ·
     let Lb:=Br.sort (· ≤ ·)
     let Lc:=List.replicate (c2 - 3) 2 ++ List.replicate (c3 - 2) 3
     have hLb_sort:Lb.Pairwise (· ≤ ·):=pairwise_sort _ _
     have hLb_ms:(Lb:Multiset ℕ)=Br:=sort_eq _ _;have hLb_len:Lb.length=Br.card:=length_sort _
     have hLc_len:Lc.length=(c2 - 3)+(c3 - 2):=by dsimp only [Lc];simp
     have hLc_sort:Lc.Pairwise (· ≤ ·):=by
       dsimp only [Lc];rw [List.pairwise_append];refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_replicate.mpr (Or.inr le_rfl),?_⟩;intro a ha b hb;rw [List.mem_replicate] at ha hb;rw [ha.2,hb.2];decide
     have hLb_ge2 : ∀ x ∈ Lb,2≤ x:=fun x hx => hB2 x (hB_er ▸ mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx));have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => hBmax x (hB_er ▸ mem_cons_of_mem (hLb_ms ▸ mem_coe.mpr hx))
     have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy => by
       dsimp only [Lc] at hy;rcases mem_append.mp hy with h | h <;> (rw [List.mem_replicate] at h;omega)
     have hLc_le3 : ∀ y ∈ Lc,y≤ 3:=fun y hy => by
       dsimp only [Lc] at hy;rcases mem_append.mp hy with h | h <;> (rw [List.mem_replicate] at h;omega)
     have hB_sp:B=w::ₘ(0+0+(Lb:Multiset ℕ)):=by rw [← hB_er,hLb_ms];simp
     have hC_sp:C=2::ₘ(({2,3}:Multiset ℕ)+({2,3}:Multiset ℕ)+(Lc:Multiset ℕ)):=by
       rw [hC_eq];dsimp only [Lc]
       have h3:c3=1+1+(c3 - 2):=by clear * - hc3_2;omega
       have h2:c2=1+1+1+(c2 - 3):=by clear * - hc2_3;omega
       conv_lhs => rw [h3,h2]
       simp only [replicate_add,replicate_one,← coe_add,coe_replicate,
         insert_eq_cons,← singleton_add]
       abel
     have hBc:B.card=Br.card+1:=by
       have h:=congrArg Multiset.card hB_er;simpa [card_cons] using h.symm
     have hlen:Lb.length+Lc.length=(p - 3)+(q - 3):=by
       clear * - hLb_len hLc_len hBc hCc hBC_pq hp4 hpq hc2_3 hc3_2;omega
     have hsum_rel:w+Lb.sum=12+Lc.sum:=by
       have h1:w+Lb.sum=d:=by
         have h:=congrArg Multiset.sum hB_er;simpa [hB.2.1,sum_cons,← hLb_ms] using h
       have h2:2+(2+3+(2+3)+Lc.sum)=d:=by
         have h:=congrArg Multiset.sum hC_sp
         simp only [hC.2.1,sum_cons,sum_add,sum_singleton,sum_coe,
           insert_eq_cons] at h;clear * - h;omega
       clear * - h1 h2;omega
     have hU_lo:(1 : ℤ)≤ 5+(ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
         (_c5 Lb ((p - 3) - Lc.length) : ℤ):=by
       by_cases hf:p - 3≤ Lc.length
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=p - 3:=by omega
         have h0:(p - 3) - Lc.length=0:=by omega
         rw [hsub,h0];simp only [_c5,List.take_zero,List.sum_nil];omega
       · have hsub:(p - 3) - ((p - 3) - Lc.length)=Lc.length:=by omega
         rw [hsub];simp only [ch_H3__x,Nat.sub_self,List.drop_zero]
         have hc:=ch_H3__D Lb (k:=(p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq;omega)
         have hrem:Lb.length - ((p - 3) - Lc.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
         rw [hrem] at hc
         have hge:=ch_H3__L hLb_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
         clear * - hc hsum_rel hge hw5 hq5 hp4 hpq;omega
     have hL_hi:5+(_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
         (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ)≤ (w : ℤ) - 2:=by
       by_cases hf:Lb.length≤ p - 3
       · have hm_min:min Lb.length (p - 3)=Lb.length:=Nat.min_eq_left hf;rw [hm_min];simp only [ch_H3__x,Nat.sub_self,List.drop_zero]
         have hc:=ch_H3__D Lc (k:=(p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq;omega)
         have hrem:Lc.length - ((p - 3) - Lb.length)=q - 3:=by clear * - hlen hf hp4 hpq;omega
         rw [hrem] at hc
         have hge:=ch_H3__L hLc_ge2 (k:=q - 3) (by clear * - hlen hf hp4 hpq;omega)
         clear * - hc hsum_rel hge hq5;omega
       · have hm_min:min Lb.length (p - 3)=p - 3:=Nat.min_eq_right (by omega)
         have h0:(p - 3) - (p - 3)=0:=Nat.sub_self _;rw [hm_min,h0];simp only [_c5,List.take_zero,List.sum_nil]
         by_cases hpw:p=4∧w=5
         · rcases hpw with ⟨hp_4,hw_5⟩
           have hex3 : ∃ x ∈ Lb,3≤ x:=by
             by_contra hno
             apply h52;refine ⟨hp_4,hw_5,fun x hx => ?_⟩;have hxm:x ∈ Lb:=mem_coe.mp (hLb_ms.symm ▸ hx);have h2:=hLb_ge2 x hxm;have hle : ¬ 3≤ x:=fun h => hno ⟨x,hxm,h⟩;clear * - h2 hle;omega
           rcases hex3 with ⟨x,hxLb,hx3⟩
           have hlast3:3≤ Lb[Lb.length - 1]'(by clear * - hf hp4;omega):=by
             rcases mem_iff_getElem.mp hxLb with ⟨idx,hidx,rfl⟩
             have hge:Lb[idx]'hidx≤ Lb[Lb.length - 1]'(by clear * - hf hp4;omega):=by
               rcases (Nat.le_sub_one_of_lt hidx).eq_or_lt with heq | hlt
               · simp only [heq];exact le_rfl
               · exact pairwise_iff_getElem.mp hLb_sort idx (Lb.length - 1) hidx (by clear * - hf hp4;omega) hlt
             clear * - hx3 hge;omega
           have hmax1:ch_H3__x Lb 1=Lb[Lb.length - 1]'(by clear * - hf hp4;omega):=by
             dsimp only [ch_H3__x]
             have hd:Lb.drop (Lb.length - 1)=[Lb[Lb.length - 1]'(by clear * - hf hp4;omega)]:=by
               apply ext_getElem
               · simp [length_drop];clear * - hf hp4;omega
               · intro idx h1 h2;simp [List.getElem_drop];have hi0:idx=0:=by simp at h2;exact h2
                 subst hi0;simp
             rw [hd,List.sum_singleton]
           rw [hp_4,hw_5];simp only [Nat.reduceSub,hmax1];clear * - hlast3;omega
         · have hge:=ch_H3__L hLb_ge2 (k:=p - 3) (by omega)
           clear * - hge hp4 hw5 hpw;omega
     have hGb:ch_H3__ac (w - 2) Lb:=ch_H3__J (lo:=2) (hi:=w) hLb_ge2 hLb_le;have hGc:ch_H3__ac 1 Lc:=ch_H3__J (lo:=2) (hi:=3) hLc_ge2 hLc_le3
     rcases ch_H3__a3 Lb Lc (pairwise_sort _ _) hLc_sort hGb hGc
         (f_free:=p - 3) (dres:=5) (A:=1) (B:=(w : ℤ) - 2)
         (by clear * - hw5;omega) (by clear * - hw5;omega) (by clear * - hw5;omega)
         (by clear * - hlen;omega) hU_lo hL_hi with
       ⟨B1f,B2f,C1f,C2f,hBe,hCe,hfc,hlo,hhi⟩ | ⟨k0,hk0_lo,hk0_hi,hL_gt,hU_lt⟩
     · by_cases hle3:5+(C1f.sum : ℤ) - (B1f.sum : ℤ)≤ (w : ℤ) - 3
       · let B1:=B1f;let B2:=B2f;let C1:=2::ₘ3::ₘC1f;let C2:=2::ₘ3::ₘC2f
         have hB_v2:B=w::ₘ(B1+B2):=by rw [hB_sp,← hBe];simp [B1,B2]
         have hC_v2:C=2::ₘ(C1+C2):=by
           rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
         have hcard1:B1.card+C1.card+1=p:=by
           dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
         have hcard2:B2.card+C2.card+1=q:=by
           have h1:B.card=B1.card+B2.card+1:=by
             have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
           have h2:C.card=C1.card+C2.card+1:=by
             have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
           clear * - h1 h2 hBC_pq hcard1;omega
         have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ)=5+(C1f.sum : ℤ) - (B1f.sum : ℤ):=by
           dsimp only [B1,C1];simp only [sum_cons];push_cast;ring
         exact _bQ hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
           hB_v2 hC_v2 hcard1 hcard2 (by clear * - hΔ hlo;omega) (by clear * - hΔ hle3;omega)
           (Or.inr (Or.inr (Or.inr ⟨2,3,
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
             by decide⟩)))
           (Or.inr (Or.inr (Or.inr ⟨2,3,
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
             by decide⟩)))
       ·
         have hΔ_wm2:5+(C1f.sum : ℤ) - (B1f.sum : ℤ)=(w : ℤ) - 2:=by clear * - hhi hle3;omega
         let B1:=B1f;let B2:=B2f;let C1:=2::ₘ3::ₘC1f;let C2:=2::ₘ2::ₘC2f
         have hB_v2:B=w::ₘ(B1+B2):=by rw [hB_sp,← hBe];simp [B1,B2]
         have hC_v2:C=3::ₘ(C1+C2):=by
           rw [hC_sp,← hCe];dsimp only [C1,C2];simp only [insert_eq_cons,← singleton_add];abel
         have hcard1:B1.card+C1.card+1=p:=by
           dsimp only [B1,C1];simp only [card_cons];clear * - hfc hp4;omega
         have hcard2:B2.card+C2.card+1=q:=by
           have h1:B.card=B1.card+B2.card+1:=by
             have h:=congrArg Multiset.card hB_v2;simpa [card_cons,card_add] using h
           have h2:C.card=C1.card+C2.card+1:=by
             have h:=congrArg Multiset.card hC_v2;simpa [card_cons,card_add] using h
           clear * - h1 h2 hBC_pq hcard1;omega
         have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ)=(w : ℤ) - 2:=by
           dsimp only [B1,C1];simp only [sum_cons];clear * - hΔ_wm2;omega
         exact _bR hpqs hp4 hpq hB.2.1 hC.2.1 hB2 hC2 (by clear * - hw5;omega)
           hB_v2 hC_v2 hcard1 hcard2 (by rw [hΔ];clear * - hw5;omega) (by rw [hΔ])
           (Or.inl (by rw [hΔ];clear * - hw5;omega)) (Or.inl (by rw [hΔ];clear * - hw5;omega))
           (Or.inr (Or.inr (Or.inr ⟨2,3,
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))),
             mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))),
             by decide⟩)))
           (Or.inr (Or.inr (Or.inl (by rw [hΔ];clear * - hw5;omega))))
     · exact ch_H4__ce (Lb:=Lb) (Lc:=Lc) hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hw5 hc2_3 hc3_2
         hodd_of_c3_2 (pairwise_sort _ _) hLc_sort hLb_ge2 hLb_le hLc_ge2 hLc_le3 rfl
         hB_sp hC_sp hk0_lo hk0_hi hL_gt hU_lt

private lemma proof_H4 : root_H4 := by
 intro d p q s w B C hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hBmax hvC hCmax hw5 hc2_3
 by_cases hc3_1:C.count 3=1
 · exact ch_H4__ch hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hBmax hvC hCmax hw5 hc3_1
 · have hc3_ge1:1≤ C.count 3:=count_pos.mpr hvC
   exact ch_H4__bN hp4 hpq hpqs hB hC hB4 hBC_pq hB2 hC2 hwB hBmax hvC hCmax hw5
     hc2_3 (by clear * - hc3_ge1 hc3_1;omega)

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    _c5 L k ≤ ch_H3__x L k := by
  have h1 : _c5 L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [_c5]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : ch_H3__x L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [ch_H3__x]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact ch_H3__aY hsort (by omega) (by omega))

private lemma minSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ _c5 L k := by
  have hlen : (L.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have htake2 : ∀ x ∈ L.take k, 2 ≤ x := fun x hx => h2 x (List.mem_of_mem_take hx)
  have hsum : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → 2 * A.length ≤ A.sum := by
    intro A hA
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have := hA a (by simp)
      have := ih (fun x hx => hA x (by simp [hx]))
      omega
  have := hsum (L.take k) htake2
  rw [hlen] at this; exact this

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (_G p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (_G p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (_G p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (_G p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [_a9 hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [_a9 hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [_e hsc, hov]), hov⟩

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [_q, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [_l]; exact _q x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [_p, hfx, add_comm]
  · rw [_p, hfz]
  · rw [_p, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (_q z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (_q y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, _aU (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases _br hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * _h x * t
    let y' := t * _h y
    let z' := _h z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (_h x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * _h x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * _h x * t⁻¹) ^ n = t * (_h x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * _h x * t⁻¹) ^ n = t * (_h x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (_H x' g').card = (_H (_h x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [_l] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [_l] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [_l, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, _s, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * _h x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, _t]
      rw [h1, h2, _b0]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, _M]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, _M]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((_Z y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (_Z y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((_v z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (_v z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases _f hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← _e hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← _e hu_face, hgoL]
  rcases _bt hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := _h x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := _h y
  let z1 := swap u.succ (0 : Fin (d + 1)) * _h z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (_v x (y u) g (y u)).mpr hu_face
    rw [_e hsc_gu]
    have hns : ¬ (_h x).SameCycle (y u).succ 0 := _j x (y u)
    have ho := _Y (_h x) hns
    rw [_s, _C, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (_v x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, _M]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, _M] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (_b0 y e w).mpr hw1,
        by simpa [y1, _t] using (_v x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, _M] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (_Z z u e w).mpr hw1,
        by simpa [y1, _t] using (_v x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, _E, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, _u, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, _E, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, _u, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, _u]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, _u]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [_k hXYZ']
    have htr_yz := (_k hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [_l] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [_l, hsc_congr]; exact _l.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : _H Yp (e, k) = _H y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [_l, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : _H Zp (e, k) = _H z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [_l, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [_l, hXp_sc0] at h; exact _l.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [_l, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), _l.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, _l.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (_G Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases _f h with ⟨u, hu⟩; exact (_bP _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases _f hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ _bP p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [_y]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← _y]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases _f h with ⟨u, hu⟩; exact (_bP _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases _f h with ⟨u, hu⟩; exact (_bP _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [_y, Multiset.count_add, mul_add, _y]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := _ai x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      _ah (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := _X (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := _X (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (_bM hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply _a
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply _a
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              _a (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := _a (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              _a (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := _a (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases _au hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  _a (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := _a (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases _av hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                _ah (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := _X (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := _a (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact _a (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := _X (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases _av hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases _av hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases _au hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases _au hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  _ah hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  _ah hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := _X hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := _bf hg_pos hgb
    have hdc := _bf hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := _X (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/

private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [_p, hfx, add_comm c.card b.card]
  · rw [_p, hfz]
  · rw [_p, hfy]
  · rw [_a8, hzu]
  · rw [_a8, hyu]

private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := _d x₁ x₂
  let y' := _d y₁ y₂ * τ
  let z' := τ * _d z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = _d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = _d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← _aQ]
      _ = 1 := by rw [hxyz₁, hxyz₂, _b9]
  have htr' : Transitive x' y' z' :=
    _bn hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [_T, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := _J (_d y₁ y₂) (_n y₁ y₂ u₁ u₂)
    rw [_V, _aa, hyu₁, hyu₂, _T, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := _a7 (_d z₁ z₂) (_n z₁ z₂ u₁ u₂)
    rw [_V, _aa, hzu₁, hzu₂, _T, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply _P
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases _f (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← _e hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← _e hxu₁, hgoL, hcard_sub]
  have hlift := _bt hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (_h y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * _h z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * _h z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * _h z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨_h x₀ * swap (y₀ u₁).succ 0, _h y₀, swap u₁.succ 0 * _h z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply _P
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases _f (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ _aP y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (_G y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases _f (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((_k hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (_G y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← _e hsc, hu₀]⟩

private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    _P (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases _f (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← _e hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (_G y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← _e hxu₁, hgoL, hcard0]
  -- Step 1: _c2 at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := _c2 hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := _h x₀ * swap (y₀ u₁).succ 0
  let y₁ := _h y₀ * swap u₁.succ 0
  let z₁ := _h z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, _t, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = _h x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, _Y (_h x₀) (_j x₀ u₁),
      _s, _C]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: _bt at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := _bt hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := _h x₁ * swap (y₁ 0).succ 0
  let y₂ := _h y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * _h z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/

private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := _a5 hx_big_mem
    have hcr_ne : c_rem ≠ 0 := _a5 hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (_a5 hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (_a5 hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via _br
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := _br hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * _h x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * _h y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * _h y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * _h y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (_h z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (_h z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (_h z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * _h x₀ * swap u₀.succ 0, swap u₀.succ 0 * _h y₀,
          _h z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via _bt
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := _ad hfx0_sing (y₀ u₀)
        have hB := _bt hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (_h x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (_h x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (_h y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * _h z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * _h z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * _h z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨_h x₀ * swap (y₀ u₀).succ 0, _h y₀, swap u₀.succ 0 * _h z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases _f (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← _e hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← _e hxu₁, hgoL, hcard_sub]
  rcases _bt hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (_h y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * _h z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * _h z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * _h z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨_h x₀ * swap (y₀ u₁).succ 0, _h y₀, swap u₁.succ 0 * _h z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

/-- Induction helper for `multiTree_edge_22_of_odd_twos`: constructs a marked `(2, 2)` edge
    together with a disjoint white `(2m + 1)`-cycle incident to the big face. -/

private lemma multiTree_edge_22_odd_aux :
    ∀ (m : ℕ) {d : ℕ} {b_rem c_rem : Multiset ℕ},
    c_rem ≠ 0 →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    2 + (2 * m + 1) + b_rem.sum = d →
    2 + 2 * m + c_rem.sum = d →
    b_rem.card + c_rem.card + 2 * m + 2 ≤ d →
    ∃ (x y z : Perm (Fin d)) (u_edge v_odd : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (b_rem.card + c_rem.card + m + 2) ::ₘ
        Multiset.replicate (d - (b_rem.card + c_rem.card + m + 2)) 1 ∧
      fullCycleType y = 2 ::ₘ (2 * m + 1) ::ₘ b_rem ∧
      fullCycleType z = 2 ::ₘ (Multiset.replicate m 2 + c_rem) ∧
      oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
      oL y v_odd = 2 * m + 1 ∧ oL x (y v_odd) = b_rem.card + c_rem.card + m + 2 ∧
      ¬ y.SameCycle v_odd u_edge := by
  intro m
  induction m with
  | zero =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hcr_card : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
    have hmt := universal_multiTree_edgeAt d (w := 2) (v := 2) (b_rem := 1 ::ₘ b_rem) (c_rem := c_rem)
      (by simp only [Multiset.card_cons]; omega) (by omega) (by omega) (by omega)
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hbr_pos x hxb)
      hcr_pos
      (by simp only [Multiset.sum_cons]; omega)
      (by omega)
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b_rem))
    rcases hmt with ⟨x, y, z, u_edge, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hcard_eq : (2 ::ₘ 1 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 =
        b_rem.card + c_rem.card + 0 + 2 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_eq] at hfx
    rcases _f
      (hfy ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 b_rem)) with ⟨v_odd, hv_oL⟩
    have hv_fix : y v_odd = v_odd := (_G y v_odd).mp hv_oL
    have hv_ne_x : x v_odd ≠ v_odd := by
      intro hxfix
      have hzfix : z v_odd = v_odd := by
        have h1 : (x * y * z) v_odd = v_odd := by rw [hxyz]; rfl
        simp only [Perm.mul_apply] at h1
        exact y.injective (x.injective (by rw [hv_fix, hxfix]; exact h1))
      have hne_u : u_edge ≠ v_odd := by
        intro h; subst h; omega
      let K : Subgroup (Perm (Fin d)) := {
        carrier := { g | g v_odd = v_odd }
        mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Perm.mul_apply]; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          calc a⁻¹ v_odd = a⁻¹ (a v_odd) := by rw [ha]
            _ = v_odd := _E a v_odd
      }
      have hK : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤ K := by
        rw [Subgroup.closure_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg <;> rw [hg] <;> assumption
      rcases htr v_odd u_edge with ⟨g, hg, hgu⟩
      have : g v_odd = v_odd := hK hg
      exact hne_u (hgu.symm.trans this)
    have hxv_oL : oL x (y v_odd) = b_rem.card + c_rem.card + 0 + 2 := by
      rw [hv_fix]
      have hmem := _aP x v_odd
      rw [hfx] at hmem
      rcases Multiset.mem_cons.mp hmem with heq | hrep
      · exact heq
      · have h1 : oL x v_odd = 1 := (Multiset.mem_replicate.mp hrep).2
        exact absurd ((_G x v_odd).mp h1) hv_ne_x
    have hnot_sc : ¬ y.SameCycle v_odd u_edge := by
      intro hsc; have := _e hsc; rw [hv_oL, hyu] at this; omega
    refine ⟨x, y, z, u_edge, v_odd, hxyz, htr, hfx, hfy, ?_, hyu, hzu, hv_oL, hxv_oL, hnot_sc⟩
    simpa using hfz
  | succ m ih =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hd2 : 2 ≤ d := by omega
    rcases ih (d := d - 2) hcr_ne hbr_pos hcr_pos (by omega) (by omega) (by omega) with
      ⟨x₀, y₀, z₀, u_edge, v_odd, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀, hv_oL₀, hxv_oL₀, hnot_y₀⟩
    set f₀ := b_rem.card + c_rem.card + m + 2
    rcases _c2 hxyz₀ htr₀ v_odd with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, hy1_other, _, hz1_pres⟩
    let x₁ := _h x₀ * swap (y₀ v_odd).succ 0
    let y₁ := _h y₀ * swap v_odd.succ 0
    let z₁ := _h z₀
    have hfx₁_eq : fullCycleType x₁ = (f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1 := by
      change fullCycleType x₁ + {oL x₀ (y₀ v_odd)} = fullCycleType x₀ + {oL x₀ (y₀ v_odd) + 1} at hfx₁
      rw [hxv_oL₀, hfx₀] at hfx₁
      have hrep : d - 2 - f₀ = d - 1 - (f₀ + 1) := by omega
      rw [hrep] at hfx₁
      have hcancel : fullCycleType x₁ + {f₀} =
          ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} := by
        calc fullCycleType x₁ + {f₀}
            = (f₀ ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀ + 1} := hfx₁
          _ = ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} :=
              multiset_cons_add_singleton _ _ _
      exact add_right_cancel hcancel
    have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ (2 * m + 2) ::ₘ b_rem := by
      change fullCycleType y₁ + {oL y₀ v_odd} = fullCycleType y₀ + {oL y₀ v_odd + 1} at hfy₁
      rw [hv_oL₀, hfy₀] at hfy₁
      have hcancel : fullCycleType y₁ + {2 * m + 1} = (2 ::ₘ (2 * m + 2) ::ₘ b_rem) + {2 * m + 1} := by
        rw [hfy₁, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ 2 ::ₘ (Multiset.replicate m 2 + c_rem) := by
      change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
      rw [hfz₁, hfz₀, multiset_add_singleton]
    have hy1_apply0 : y₁ 0 = (y₀ v_odd).succ := by
      simp only [y₁, Perm.mul_apply, swap_apply_right, _t]
    have hx1_y10 : oL x₁ (y₁ 0) = f₀ + 1 := by
      rw [hy1_apply0]
      simp only [x₁]
      rw [_Y (_h x₀) (_j x₀ (y₀ v_odd)),
        _s, _C, hxv_oL₀]
    have hy1_u : oL y₁ u_edge.succ = 2 := by
      rw [(hy1_other u_edge hnot_y₀).1, hyu₀]
    have hz1_u : oL z₁ u_edge.succ = 2 := by
      rw [(hz1_pres u_edge).1, hzu₀]
    have hnot_y1 : ¬ y₁.SameCycle 0 u_edge.succ := by
      intro hsc
      have hsc_v : y₁.SameCycle v_odd.succ 0 :=
        (_i (_h y₀) (_j y₀ v_odd) 0).mpr
          (Or.inr (SameCycle.refl _ _))
      have hsc_vu : y₁.SameCycle v_odd.succ u_edge.succ := hsc_v.trans hsc
      have hsc_orig : y₀.SameCycle v_odd u_edge :=
        (_v y₀ v_odd v_odd u_edge).mp hsc_vu
      exact hnot_y₀ hsc_orig
    have hnot_z1 : ¬ z₁.SameCycle 0 u_edge.succ := by
      intro hsc
      exact _j z₀ u_edge hsc.symm
    rcases _br hxyz₁ htr₁ 0 with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, hy2_same, hz2_other, _⟩
    let t := swap (0 : Fin (d - 2 + 1)).succ (0 : Fin (d - 2 + 1 + 1))
    let x₂ := t * _h x₁ * t
    let y₂ := t * _h y₁
    let z₂ := _h z₁ * t
    have hfx₂_eq : fullCycleType x₂ = (f₀ + 1) ::ₘ Multiset.replicate (d - (f₀ + 1)) 1 := by
      change fullCycleType x₂ = fullCycleType x₁ + {1} at hfx₂
      rw [hfx₂, hfx₁_eq, Multiset.cons_add]
      have hrep : Multiset.replicate (d - 1 - (f₀ + 1)) 1 + {1} =
          Multiset.replicate (d - (f₀ + 1)) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem := by
      change fullCycleType y₂ + {oL y₁ 0} = fullCycleType y₁ + {oL y₁ 0 + 1} at hfy₂
      rw [hy1_0, hv_oL₀, hfy₁_eq] at hfy₂
      have hcancel : fullCycleType y₂ + {2 * m + 2} =
          (2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem) + {2 * m + 2} := by
        rw [hfy₂, show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) := by
      change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
      rw [hz1_0, hfz₁_eq] at hfz₂
      have hcancel : fullCycleType z₂ + {1} =
          (2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem)) + {1} := by
        rw [hfz₂, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hy2_u : oL y₂ u_edge.succ.succ = 2 := by
      rw [(hy2_other u_edge.succ hnot_y1).1, hy1_u]
    have hz2_u : oL z₂ u_edge.succ.succ = 2 := by
      rw [(hz2_other u_edge.succ hnot_z1).1, hz1_u]
    have hy2_v : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 * (m + 1) + 1 := by
      rw [(hy2_same 0 (SameCycle.refl _ _)).1, hy1_0, hv_oL₀]; omega
    have hnot_y2 : ¬ y₂.SameCycle (0 : Fin (d - 2 + 1)).succ u_edge.succ.succ := by
      intro hsc
      exact hnot_y1 ((_Z y₁ 0 0 u_edge.succ).mp hsc)
    have hx2_v : oL x₂ (y₂ (0 : Fin (d - 2 + 1)).succ) = f₀ + 1 := by
      have hy10_ne0 : y₁ 0 ≠ 0 := by rw [hy1_apply0]; exact Fin.succ_ne_zero _
      have hy2_val : y₂ (0 : Fin (d - 2 + 1)).succ = (y₁ 0).succ := by
        show t (_h y₁ (0 : Fin (d - 2 + 1)).succ) = (y₁ 0).succ
        rw [_t]
        exact swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [hy2_val]
      have hconj : x₂ = t * _h x₁ * t⁻¹ := by simp [x₂, t]
      have hcard : (_H x₂ (y₁ 0).succ).card = (_H (_h x₁) (t (y₁ 0).succ)).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha
          rw [_l] at ha ⊢
          rcases ha with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply] at hk
          have h2 := congrArg t hk
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti] at h2
          simpa [t] using h2
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb
          rw [_l] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [_l]
          rcases hb with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply]
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti, hk]
      have ht_fix : t (y₁ 0).succ = (y₁ 0).succ :=
        swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [oL, hcard, ht_fix, ← oL, _s, hx1_y10]
    have hdim : d - 2 + 1 + 1 = d := by omega
    have hf1_eq : b_rem.card + c_rem.card + (m + 1) + 2 = f₀ + 1 := by omega
    have hres : ∃ (x y z : Perm (Fin (d - 2 + 1 + 1))) (u_edge v_odd : Fin (d - 2 + 1 + 1)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (b_rem.card + c_rem.card + (m + 1) + 2) ::ₘ
          Multiset.replicate ((d - 2 + 1 + 1) - (b_rem.card + c_rem.card + (m + 1) + 2)) 1 ∧
        fullCycleType y = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem ∧
        fullCycleType z = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) ∧
        oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
        oL y v_odd = 2 * (m + 1) + 1 ∧
        oL x (y v_odd) = b_rem.card + c_rem.card + (m + 1) + 2 ∧
        ¬ y.SameCycle v_odd u_edge := by
      refine ⟨x₂, y₂, z₂, u_edge.succ.succ, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂,
        ?_, hfy₂_eq, hfz₂_eq, hy2_u, hz2_u, hy2_v, ?_, hnot_y2⟩
      · rw [hf1_eq, show d - 2 + 1 + 1 - (f₀ + 1) = d - (f₀ + 1) by omega]; exact hfx₂_eq
      · rw [hf1_eq]; exact hx2_v
    exact hdim ▸ hres

/-- Marked `(2, 2)` multi-tree edge whenever `b` contains an odd `2m + 1` and `c` contains
    at least `m` copies of `2`. -/

private lemma multiTree_edge_22_of_odd_twos {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hcr_ne : c_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + (2 * m + 1) + b_rem.sum = d)
    (hcsum : 2 + 2 * m + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (2 * m + 1) ::ₘ b_rem) (2 ::ₘ (Multiset.replicate m 2 + c_rem)) 2 2 := by
  rcases multiTree_edge_22_odd_aux m hcr_ne hbr_pos hcr_pos hbsum hcsum hle with
    ⟨x, y, z, u_edge, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _⟩
  refine ⟨x, y, z, u_edge, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  have hcard : (2 ::ₘ (2 * m + 1) ::ₘ b_rem).card +
      (2 ::ₘ (Multiset.replicate m 2 + c_rem)).card - 1 = b_rem.card + c_rem.card + m + 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
  rw [hcard]; exact hfx

private lemma multiTree_edge_22_of_twos_odd {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_ne : b_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + 2 * m + b_rem.sum = d)
    (hcsum : 2 + (2 * m + 1) + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (Multiset.replicate m 2 + b_rem)) (2 ::ₘ (2 * m + 1) ::ₘ c_rem) 2 2 :=
  edgeAt_symm (multiTree_edge_22_of_odd_twos hbr_ne hcr_pos hbr_pos hcsum hbsum (by omega))

private lemma edgeAt_lift_opA {d w v : ℕ} {br cr : Multiset ℕ}
    (ht : HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v) :
    HasMultiTreeEdgeAt (d + 1) ((w + 1) ::ₘ br) ((v + 1) ::ₘ cr) (w + 1) (v + 1) := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  have hcard' : ((w + 1) ::ₘ br).card + ((v + 1) ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  rw [hcard] at hfx
  rcases _br hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * _h x * t
  let y' := t * _h y
  let z' := _h z * t
  have hfx_eq : fullCycleType x' = (br.card + cr.card + 1) ::ₘ Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add]
    have hrep : Multiset.replicate (d - (br.card + cr.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
      have hle : br.card + cr.card + 1 ≤ d := by
        have hsum_x : (fullCycleType x).sum = d := _a3 x
        rw [hfx, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hsum_x; omega
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy_eq : fullCycleType y' = (w + 1) ::ₘ br := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    have h2 : fullCycleType y' + {w} = ((w + 1) ::ₘ br) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = (v + 1) ::ₘ cr := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    have h2 : fullCycleType z' + {v} = ((v + 1) ::ₘ cr) + {v} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  refine ⟨x', y', z', u.succ, hxyz', htr', ?_, hfy_eq, hfz_eq,
    by rw [(hy_same u (SameCycle.refl _ _)).1, hyu],
    by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]⟩
  rw [hcard']; exact hfx_eq

private lemma edgeAt_shift_iter (t : ℕ) :
    ∀ {d w v : ℕ} {br cr : Multiset ℕ},
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v →
    HasMultiTreeEdgeAt (d + t) ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d w v br cr ht; simpa using ht
  | succ t ih =>
    intro d w v br cr ht
    have h1 := edgeAt_lift_opA (ih ht)
    simpa [Nat.add_assoc] using h1

private lemma hasMultiTreeEdgeAt_of_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hne : w ≠ v)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w + br.sum = d) (hcsum : v + cr.sum = d)
    (hgcd : ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w v) :
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min w v = w := Nat.min_eq_left (le_of_lt hlt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = v - w := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((v - w) ::ₘ (br + cr)).gcd :=
      _X Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : br.card + cr.card + 1 ≤ d - (w - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((v - w) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hw1 hbsum; omega
    have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact hbr_ne
      · exact Multiset.cons_ne_zero
      · exact hbr_pos
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hcr_pos y hy'
      · omega
      · simp only [Multiset.sum_cons]; omega
      · have hcomm : br + ((v - w) ::ₘ cr) = (v - w) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]; exact hgcd
    have he1 : HasMultiTreeEdgeAt (d - (w - 1)) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
      multiTree_to_edge_1v (by omega) (by clear * - hw1 hlt hbsum; omega) hle_d
        (by simpa [show d - (w - 1) - 1 = d - w by omega, show v - w + 1 - 1 = v - w by omega] using hmt)
    have hsh := edgeAt_shift_iter (w - 1) he1
    have h1 : d - (w - 1) + (w - 1) = d := by clear * - hw1 hbsum; omega
    have h2 : 1 + (w - 1) = w := by omega
    have h3 : v - w + 1 + (w - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh
  · have hmin : min w v = v := Nat.min_eq_right (le_of_lt hgt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = w - v := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((w - v) ::ₘ (br + cr)).gcd :=
      _X Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : cr.card + br.card + 1 ≤ d - (v - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((w - v) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hv1 hcsum; omega
    have hmt : HasMultiTree (d - v) ((w - v) ::ₘ br) cr := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact Multiset.cons_ne_zero
      · exact hcr_ne
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hbr_pos x hx'
      · exact hcr_pos
      · simp only [Multiset.sum_cons]; omega
      · omega
      · have hcomm : ((w - v) ::ₘ br) + cr = (w - v) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]
        rwa [show br.card + 1 + cr.card - 1 = br.card + cr.card by omega]
    have he1 : HasMultiTreeEdgeAt (d - (v - 1)) ((w - v + 1) ::ₘ br) (1 ::ₘ cr) (w - v + 1) 1 :=
      multiTree_to_edge_w1 (by omega) (by clear * - hv1 hgt hcsum; omega)
        (by clear * - hle_d; omega)
        (by simpa [show d - (v - 1) - 1 = d - v by omega, show w - v + 1 - 1 = w - v by omega] using hmt)
    have hsh := edgeAt_shift_iter (v - 1) he1
    have h1 : d - (v - 1) + (v - 1) = d := by clear * - hv1 hcsum; omega
    have h2 : w - v + 1 + (v - 1) = w := by omega
    have h3 : 1 + (v - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh

private lemma glue_multiTree_at_z_track {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
    {B₁ C₁_rem B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = B₁)
    (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
    (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ B_t (v_t ::ₘ C_t)) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = B₁ + B_t ∧
      fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ a b : Fin d₁, z₁.SameCycle a b → z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ a b : Fin d₁, ¬ z₁.SameCycle u₀ a → ¬ z₁.SameCycle a b →
        ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ w : Fin d₁, ¬ z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = oL z₁ w) ∧
      (∀ w : Fin d₁, z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = v₀ + v_t) ∧
      (∀ w : Fin d₁, ¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = oL x₁ (y₁ w) ∧
        ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ w : Fin d₁, x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = f₂ + (B_t.card + C_t.card) ∧
        x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ a b : Fin d₁, x₁.SameCycle (y₁ a) (y₁ b) →
        x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
      (∀ w : Fin d₁, oL y (finSumFinEquiv (Sum.inl w)) = oL y₁ w) ∧
      (∀ a b : Fin d₁, y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
        y₁.SameCycle a b) := by
  rcases ht with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, _, hzf₂⟩
  have hv_mem : v_t ∈ fullCycleType z₂ := by rw [hfz₂]; exact Multiset.mem_cons_self _ _
  rcases _f hv_mem with ⟨w₂0, hw₂0⟩
  rcases hzf₂ w₂0 with ⟨u₂, hzsc₂, hxsc₂⟩
  have hzu₂ : oL z₂ u₂ = v_t := by rw [← _e hzsc₂, hw₂0]
  have hfT_eq : B_t.card + (v_t ::ₘ C_t).card - 1 = B_t.card + C_t.card := by simp
  have hxyu₂ : oL x₂ (y₂ u₂) = B_t.card + C_t.card := by rw [← _e hxsc₂, hgoL₂, hfT_eq]
  have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have hxyz₂' : x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1 := by
    have h1 : y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    rw [_k hxyz₁']; rw [_k hxyz₁] at htr₁
    have hle : Subgroup.closure ({y₁, z₁} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({z₁⁻¹, y₁⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₁]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₁]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₁ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have htr₂' : Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
    rw [_k hxyz₂']; rw [_k hxyz₂] at htr₂
    have hle : Subgroup.closure ({y₂, z₂} : Set (Perm (Fin d₂))) ≤
        Subgroup.closure ({z₂⁻¹, y₂⁻¹} : Set (Perm (Fin d₂))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₂]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₂]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₂ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₀)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (z₁⁻¹ u₀))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (z₂⁻¹ u₂))
  let X' := _d x₁⁻¹ x₂⁻¹ * swap j₁ j₂
  let Z' := _d z₁⁻¹ z₂⁻¹ * swap i₁ i₂
  let Y' := _d y₁⁻¹ y₂⁻¹
  have halg' : X' * Z' * Y' = 1 := _bg hxyz₁' hxyz₂' u₀ u₂
  have htr' : Transitive X' Z' Y' := _bh hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂
  let x := X'⁻¹
  let y := Y'⁻¹
  let z := Z'⁻¹
  have hxyz : x * y * z = 1 := by
    have h1 : Z' * Y' = X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
    have h2 : Y'⁻¹ * Z'⁻¹ = X' := by rw [← mul_inv_rev, h1, inv_inv]
    rw [mul_assoc, h2, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [_k hxyz]; rw [_k halg'] at htr'
    have hle : Subgroup.closure ({Z', Y'} : Set (Perm (Fin (d₁ + d₂)))) ≤
        Subgroup.closure ({y, z} : Set (Perm (Fin (d₁ + d₂)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqz | hq'
      · rw [hqz, ← inv_inv Z']; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [z]))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv Y']
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y]))
    intro a b; rcases htr' a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hsc_x_z1 : x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀) := by
    have h1 : x₁ (y₁ u₀) = z₁⁻¹ u₀ := by
      have ha : (x₁ * y₁ * z₁) (z₁⁻¹ u₀) = z₁⁻¹ u₀ := by rw [hxyz₁]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₁ z₁⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hsc_x_z2 : x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂) := by
    have h1 : x₂ (y₂ u₂) = z₂⁻¹ u₂ := by
      have ha : (x₂ * y₂ * z₂) (z₂⁻¹ u₂) = z₂⁻¹ u₂ := by rw [hxyz₂]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₂ z₂⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hnot_x : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
    _n x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
  have hnot_z : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
    _n z₁⁻¹ z₂⁻¹ u₀ u₂
  have hfx : fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
      Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 := by
    have h := _J (_d x₁⁻¹ x₂⁻¹) hnot_x
    rw [_T, _V, _aa, _p, _p,
      _a8, _a8, hfx₁, hfx₂, hfT_eq, _e hsc_x_z1, hxyu₀,
      _e hsc_x_z2, hxyu₂] at h
    rw [← _p X'] at h
    have h2 : fullCycleType x + ({f₂} + {B_t.card + C_t.card}) =
        (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
        ({f₂} + {B_t.card + C_t.card}) := by
      calc fullCycleType x + ({f₂} + {B_t.card + C_t.card})
          = fullCycleType x + {f₂, B_t.card + C_t.card} := rfl
        _ = (f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
            ((B_t.card + C_t.card) ::ₘ Multiset.replicate (d₂ - (B_t.card + C_t.card)) 1) +
            {f₂ + (B_t.card + C_t.card)} := h
        _ = (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
            ({f₂} + {B_t.card + C_t.card}) := by
            rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy_eq : y = _d y₁ y₂ := by simp [y, Y', _ae]
  have hfy : fullCycleType y = B₁ + B_t := by rw [hy_eq, _T, hfy₁, hfy₂]
  have hfz : fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) := by
    have h := _J (_d z₁⁻¹ z₂⁻¹) hnot_z
    rw [_T, _V, _aa, _p, _p,
      _a8, _a8, hfz₁, hfz₂, hzu₀, hzu₂] at h
    rw [← _p Z'] at h
    have h2 : fullCycleType z + ({v₀} + {v_t}) = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by
      calc fullCycleType z + ({v₀} + {v_t})
          = fullCycleType z + {v₀, v_t} := rfl
        _ = (v₀ ::ₘ C₁_rem) + (v_t ::ₘ C_t) + {v₀ + v_t} := h
        _ = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hsc_inv_iff : ∀ {n : ℕ} (p : Perm (Fin n)) (a b : Fin n), p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
    fun p a b => ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩⟩
  have hps_sc_inl : ∀ {n m : ℕ} (p : Perm (Fin n)) (q : Perm (Fin m)) (a b : Fin n),
      (_d p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ p.SameCycle a b := by
    intro n m p q a b
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, _L, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, _ae, _L, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow] at hk; exact Sum.inl.inj (finSumFinEquiv.injective hk)
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, _L, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, _ae, _L, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow, hk]
  have hy_inl : ∀ w : Fin d₁, y (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl (y₁ w)) := fun w => by
    rw [hy_eq, _L]
  refine ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : z₁.SameCycle u₀ a
    · have h1 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
      have h2 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
        (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
        ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
      have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
        _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
      exact (_W (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro a b ha hab hsc
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff] at hsc
    have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
      ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
    exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
      ((_W (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
  · intro w hw
    have hw1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)) := fun h =>
      hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have hw2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)) := fun h =>
      _n z₁⁻¹ z₂⁻¹ w u₂ h.symm
    rw [show z = Z'⁻¹ from rfl, _a8, _ao (_d z₁⁻¹ z₂⁻¹) hw1 hw2,
      _V, _a8]
  · intro w hw
    have hsc : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
      (_i (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
    rw [show z = Z'⁻¹ from rfl, _a8, ← _e hsc,
      _Y (_d z₁⁻¹ z₂⁻¹) hnot_z, _V, _aa,
      _a8, _a8, hzu₀, hzu₂]
  · intro w hw
    have hw1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
    have hw2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      _n x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, _a8, _ao (_d x₁⁻¹ x₂⁻¹) hw1 hw2,
        _V, _a8]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      intro hsc
      have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
        (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
      have hjw := (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc)
      rcases hjw with h1 | h2
      · exact hw1 h1
      · exact hw2 h2
  · intro w hw
    have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
      (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
    have hjw : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
      (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, _a8, ← _e hjw,
        _Y (_d x₁⁻¹ x₂⁻¹) hnot_x, _V, _aa,
        _a8, _a8, _e hsc_x_z1, hxyu₀, _e hsc_x_z2, hxyu₂]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      exact hj1.symm.trans hjw
  · intro a b hab
    rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : x₁.SameCycle (y₁ u₀) (y₁ a)
    · have h1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
        (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
      have h2 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
        (_i (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
      have ha2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        _n x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
      exact (_W (_d x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro w; rw [hy_eq, _V]
  · intro a b; rw [hy_eq]; exact hps_sc_inl y₁ y₂ a b

private lemma glue_multiTree_at_y_track {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
    {B₁_rem C₁ B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
    (hfz₁ : fullCycleType z₁ = C₁)
    (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ (w_t ::ₘ B_t) C_t) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = (w₀ + w_t) ::ₘ (B₁_rem + B_t) ∧
      fullCycleType z = C₁ + C_t ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ a b : Fin d₁, y₁.SameCycle a b → y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ a b : Fin d₁, ¬ y₁.SameCycle u₀ a → ¬ y₁.SameCycle a b →
        ¬ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ w : Fin d₁, ¬ y₁.SameCycle u₀ w → oL y (finSumFinEquiv (Sum.inl w)) = oL y₁ w) ∧
      (∀ w : Fin d₁, y₁.SameCycle u₀ w → oL y (finSumFinEquiv (Sum.inl w)) = w₀ + w_t) ∧
      (∀ w : Fin d₁, ¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = oL x₁ (y₁ w) ∧
        ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ w : Fin d₁, x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = f₂ + (B_t.card + C_t.card) ∧
        x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ a b : Fin d₁, x₁.SameCycle (y₁ a) (y₁ b) →
        x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
      (∀ w : Fin d₁, oL z (finSumFinEquiv (Sum.inl w)) = oL z₁ w) ∧
      (∀ a b : Fin d₁, z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
        z₁.SameCycle a b) := by
  have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    rw [_k hxyz₁']; rw [_k hxyz₁] at htr₁
    have hle : Subgroup.closure ({y₁, z₁} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({z₁⁻¹, y₁⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₁]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₁]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₁ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hz1_eq : ∀ w : Fin d₁, z₁⁻¹ w = x₁ (y₁ w) := fun w => by
    have h1 : z₁⁻¹ = x₁ * y₁ := by
      calc z₁⁻¹ = (x₁ * y₁ * z₁) * z₁⁻¹ := by rw [hxyz₁, one_mul]
        _ = x₁ * y₁ := by group
    rw [h1, Perm.mul_apply]
  have hsc_x1 : ∀ a b : Fin d₁, x₁⁻¹.SameCycle (z₁⁻¹ a) (z₁⁻¹ b) ↔ x₁.SameCycle (y₁ a) (y₁ b) := by
    intro a b
    rw [_q, hz1_eq a, hz1_eq b]
    have h1 : x₁.SameCycle (y₁ a) (x₁ (y₁ a)) := ⟨1, by simp⟩
    have h2 : x₁.SameCycle (y₁ b) (x₁ (y₁ b)) := ⟨1, by simp⟩
    exact ⟨fun h => h1.trans (h.trans h2.symm), fun h => h1.symm.trans (h.trans h2)⟩
  have hoL_x1 : ∀ w : Fin d₁, oL x₁⁻¹ (z₁⁻¹ w) = oL x₁ (y₁ w) := fun w => by
    rw [_a8, hz1_eq w]
    exact (_e (⟨1, by simp⟩ : x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
  rcases glue_multiTree_at_z_track x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
    (by rw [_p, hfx₁]) (by rw [_p, hfz₁])
    (by rw [_p, hfy₁]) (by rw [_a8, hyu₀])
    (by rw [hoL_x1, hxyu₀]) (multiTree_symm ht) with
    ⟨X, Y, Z, hfx, hfy, hfz, hXYZ, htrX, hzsc, hzdisj, hzo_out, hzo_in,
      hxo_out, hxo_in, hxsc, hyo, hysc⟩
  let x := X⁻¹; let y := Z⁻¹; let z := Y⁻¹
  have hxyz : x * y * z = 1 := by
    have h1 : Y * Z = X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
    have h2 : Z⁻¹ * Y⁻¹ = X := by rw [← mul_inv_rev, h1, inv_inv]
    rw [mul_assoc, h2, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [_k hxyz]; rw [_k hXYZ] at htrX
    have hle : Subgroup.closure ({Y, Z} : Set (Perm (Fin (d₁ + d₂)))) ≤
        Subgroup.closure ({y, z} : Set (Perm (Fin (d₁ + d₂)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqY | hq'
      · rw [hqY, ← inv_inv Y]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [z]))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv Z]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y]))
    intro a b; rcases htrX a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hY_eq : ∀ w : Fin (d₁ + d₂), y w = x⁻¹ (Y w) := fun w => by
    have h1 : Z⁻¹ = X * Y := by
      calc Z⁻¹ = (X * Y * Z) * Z⁻¹ := by rw [hXYZ, one_mul]
        _ = X * Y := by group
    change Z⁻¹ w = X (Y w); rw [h1, Perm.mul_apply]
  have hoL_x : ∀ w : Fin (d₁ + d₂), oL x (y w) = oL X (Y w) := fun w => by
    rw [hY_eq w]; change oL X⁻¹ (X (Y w)) = oL X (Y w)
    rw [_a8]; exact (_e (⟨1, by simp⟩ : X.SameCycle (Y w) (X (Y w)))).symm
  have hsc_x : ∀ a b : Fin (d₁ + d₂), x.SameCycle (y a) (y b) ↔ X.SameCycle (Y a) (Y b) := by
    intro a b; rw [hY_eq a, hY_eq b]; change X⁻¹.SameCycle (X (Y a)) (X (Y b)) ↔ _
    rw [_q]
    have h1 : X.SameCycle (Y a) (X (Y a)) := ⟨1, by simp⟩
    have h2 : X.SameCycle (Y b) (X (Y b)) := ⟨1, by simp⟩
    exact ⟨fun h => h1.trans (h.trans h2.symm), fun h => h1.symm.trans (h.trans h2)⟩
  have hcard_comm : C_t.card + B_t.card = B_t.card + C_t.card := add_comm _ _
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [_p, hfx, hcard_comm]
  · rw [_p, hfz]
  · rw [_p, hfy]
  · intro a b hab; rw [_q]; exact hzsc a b ((_q _ _ _).mpr hab)
  · intro a b h1 h3; rw [_q]
    exact hzdisj a b (mt (_q _ _ _).mp h1) (mt (_q _ _ _).mp h3)
  · intro w hw; rw [_a8, hzo_out w (mt (_q _ _ _).mp hw), _a8]
  · intro w hw; rw [_a8, hzo_in w ((_q _ _ _).mpr hw)]
  · intro w hw
    have h1 := hxo_out w (mt (hsc_x1 u₀ w).mp hw)
    rw [hoL_x, h1.1, hoL_x1, hsc_x]; exact ⟨rfl, h1.2⟩
  · intro w hw
    have h1 := hxo_in w ((hsc_x1 u₀ w).mpr hw)
    rw [hoL_x, h1.1, hcard_comm, hsc_x]; exact ⟨rfl, h1.2⟩
  · intro a b hab; rw [hsc_x]; exact hxsc a b ((hsc_x1 a b).mpr hab)
  · intro w; rw [_a8, hyo w, _a8]
  · intro a b; rw [_q, hysc a b, _q]

/-- Single `_br` step on a 2-face map `(x, y, z)` at dart `u`:
    adds one `1`-cycle to `x`, increments `oL y u` and `oL z u` by `1`, and preserves
    every other `y`/`z` cycle length as well as ALL `x`-face incidences and `SameCycle` relations! -/

private lemma lift_opA_2face_track {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem : Multiset ℕ}
    (x y z : Perm (Fin d)) (u : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = w0 ::ₘ B_rem)
    (hfz : fullCycleType z = v0 ::ₘ C_rem)
    (hyu : oL y u = w0) (hzu : oL z u = v0) :
    ∃ (x' y' z' : Perm (Fin (d + 1))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y' = (w0 + 1) ::ₘ B_rem ∧
      fullCycleType z' = (v0 + 1) ::ₘ C_rem ∧
      (∀ w : Fin d, oL x' (y' w.succ) = oL x (y w)) ∧
      (∀ a b : Fin d, x'.SameCycle (y' a.succ) (y' b.succ) ↔ x.SameCycle (y a) (y b)) ∧
      (∀ w : Fin d, y.SameCycle u w → oL y' w.succ = oL y w + 1 ∧ y'.SameCycle u.succ w.succ) ∧
      (∀ w : Fin d, ¬ y.SameCycle u w → oL y' w.succ = oL y w ∧ ¬ y'.SameCycle u.succ w.succ) ∧
      (∀ a b : Fin d, y'.SameCycle a.succ b.succ ↔ y.SameCycle a b) ∧
      (∀ w : Fin d, z.SameCycle u w → oL z' w.succ = oL z w + 1 ∧ z'.SameCycle u.succ w.succ) ∧
      (∀ w : Fin d, ¬ z.SameCycle u w → oL z' w.succ = oL z w ∧ ¬ z'.SameCycle u.succ w.succ) ∧
      (∀ a b : Fin d, z'.SameCycle a.succ b.succ ↔ z.SameCycle a b) := by
  rcases _br hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', hy_out, hy_in, hz_out, hz_in⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * _h x * t
  let y' := t * _h y
  let z' := _h z * t
  have hxpres := _bI (x := x) (y := y) u
  have hfx_eq : fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + 1) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add, Multiset.cons_add, add_comm (Multiset.replicate s 1) {1},
      Multiset.singleton_add, Multiset.replicate_succ]
  have hfy_eq : fullCycleType y' = (w0 + 1) ::ₘ B_rem := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel :
      fullCycleType y' + {w0} = ((w0 + 1) ::ₘ B_rem) + {w0})
  have hfz_eq : fullCycleType z' = (v0 + 1) ::ₘ C_rem := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel :
      fullCycleType z' + {v0} = ((v0 + 1) ::ₘ C_rem) + {v0})
  -- `SameCycle` equivalence on `Fin.succ` for `y'` and `z'`:
  have hy_sc_iff : ∀ a b : Fin d, y'.SameCycle a.succ b.succ ↔ y.SameCycle a b := by
    intro a b
    by_cases ha : y.SameCycle u a
    · constructor
      · intro h; by_cases hb : y.SameCycle u b
        · exact ha.symm.trans hb
        · exfalso; exact (hy_out b hb).2 ((hy_in a ha).2.trans h)
      · intro hab; exact (hy_in a ha).2.symm.trans (hy_in b (ha.trans hab)).2
    · constructor
      · intro h; by_cases hb : y.SameCycle u b
        · exfalso; exact (hy_out a ha).2 ((hy_in b hb).2.trans h.symm)
        · -- Neither `a` nor `b` is in `u`'s `y`-cycle, so `y'` agrees with `_h y` on their orbits!
          have hstep : ∀ w : Fin d, ¬ y.SameCycle u w → y' w.succ = (y w).succ := fun w hw => by
            have hne1 : (y w).succ ≠ u.succ := fun h =>
              hw (SameCycle.symm ⟨1, by rw [zpow_one]; exact Fin.succ_injective _ h⟩)
            have hne2 : (y w).succ ≠ 0 := Fin.succ_ne_zero _
            simp only [y', t, Perm.mul_apply, _t, swap_apply_of_ne_of_ne hne1 hne2]
          have hpow : ∀ n : ℕ, (y' ^ n) a.succ = ((y ^ n) a).succ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, ih, hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
              rw [pow_succ', Perm.mul_apply]
          obtain ⟨m, hm_eq⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := y') h
          exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Fin.succ_injective _ (by rw [← hpow m, hm_eq])⟩
      · intro hab
        have hstep : ∀ w : Fin d, ¬ y.SameCycle u w → y' w.succ = (y w).succ := fun w hw => by
          have hne1 : (y w).succ ≠ u.succ := fun h =>
            hw (SameCycle.symm ⟨1, by rw [zpow_one]; exact Fin.succ_injective _ h⟩)
          have hne2 : (y w).succ ≠ 0 := Fin.succ_ne_zero _
          simp only [y', t, Perm.mul_apply, _t, swap_apply_of_ne_of_ne hne1 hne2]
        have hpow : ∀ n : ℕ, (y' ^ n) a.succ = ((y ^ n) a).succ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, ih, hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
            rw [pow_succ', Perm.mul_apply]
        obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := y) hab)
        exact ⟨(m : ℤ), by rw [zpow_natCast, hpow m, hm_eq]⟩
  have hz_sc_iff : ∀ a b : Fin d, z'.SameCycle a.succ b.succ ↔ z.SameCycle a b := by
    intro a b
    by_cases ha : z.SameCycle u a
    · constructor
      · intro h; by_cases hb : z.SameCycle u b
        · exact ha.symm.trans hb
        · exfalso; exact (hz_out b hb).2 ((hz_in a ha).2.trans h)
      · intro hab; exact (hz_in a ha).2.symm.trans (hz_in b (ha.trans hab)).2
    · constructor
      · intro h; by_cases hb : z.SameCycle u b
        · exfalso; exact (hz_out a ha).2 ((hz_in b hb).2.trans h.symm)
        · have hstep : ∀ w : Fin d, ¬ z.SameCycle u w → z' w.succ = (z w).succ := fun w hw => by
            have hne1 : w.succ ≠ u.succ := fun h => hw (by rw [Fin.succ_injective _ h])
            have hne2 : w.succ ≠ 0 := Fin.succ_ne_zero _
            simp only [z', t, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, _t]
          have hpow : ∀ n : ℕ, (z' ^ n) a.succ = ((z ^ n) a).succ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, ih, hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
              rw [pow_succ', Perm.mul_apply]
          obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := z') h)
          exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Fin.succ_injective _ (by rw [← hpow m, hm_eq])⟩
      · intro hab
        have hstep : ∀ w : Fin d, ¬ z.SameCycle u w → z' w.succ = (z w).succ := fun w hw => by
          have hne1 : w.succ ≠ u.succ := fun h => hw (by rw [Fin.succ_injective _ h])
          have hne2 : w.succ ≠ 0 := Fin.succ_ne_zero _
          simp only [z', t, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, _t]
        have hpow : ∀ n : ℕ, (z' ^ n) a.succ = ((z ^ n) a).succ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, ih, hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
            rw [pow_succ', Perm.mul_apply]
        obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := z) hab)
        exact ⟨(m : ℤ), by rw [zpow_natCast, hpow m, hm_eq]⟩
  exact ⟨x', y', z', hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hxpres.1, hxpres.2,
    hy_in, hy_out, hy_sc_iff, hz_in, hz_out, hz_sc_iff⟩

private lemma lift_opA_2face_iter (t : ℕ) :
    ∀ {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem : Multiset ℕ}
    (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 → Transitive x y z →
    fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 →
    fullCycleType y = w0 ::ₘ B_rem →
    fullCycleType z = v0 ::ₘ C_rem →
    oL y u = w0 → oL z u = v0 →
    ∃ (x' y' z' : Perm (Fin (d + t))) (emb : Fin d → Fin (d + t)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + t) 1 ∧
      fullCycleType y' = (w0 + t) ::ₘ B_rem ∧
      fullCycleType z' = (v0 + t) ::ₘ C_rem ∧
      (∀ w : Fin d, oL x' (y' (emb w)) = oL x (y w)) ∧
      (∀ a b : Fin d, x'.SameCycle (y' (emb a)) (y' (emb b)) ↔ x.SameCycle (y a) (y b)) ∧
      (∀ w : Fin d, y.SameCycle u w → oL y' (emb w) = oL y w + t) ∧
      (∀ w : Fin d, ¬ y.SameCycle u w → oL y' (emb w) = oL y w) ∧
      (∀ a b : Fin d, y'.SameCycle (emb a) (emb b) ↔ y.SameCycle a b) ∧
      (∀ w : Fin d, z.SameCycle u w → oL z' (emb w) = oL z w + t) ∧
      (∀ w : Fin d, ¬ z.SameCycle u w → oL z' (emb w) = oL z w) ∧
      (∀ a b : Fin d, z'.SameCycle (emb a) (emb b) ↔ z.SameCycle a b) := by
  induction t with
  | zero =>
    intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
    exact ⟨x, y, z, id, hxyz, htr, by simpa using hfx, by simpa using hfy, by simpa using hfz,
      fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => by simp, fun _ _ => rfl,
      fun _ _ => Iff.rfl, fun _ _ => by simp, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  | succ t ih =>
    intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
    rcases ih x y z u hxyz htr hfx hfy hfz hyu hzu with
      ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hxo1, hxsc1, hyin1, hyout1, hysc1, hzin1, hzout1, hzsc1⟩
    rcases lift_opA_2face_track x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
      (by rw [hyin1 u (SameCycle.refl _ _), hyu])
      (by rw [hzin1 u (SameCycle.refl _ _), hzu]) with
      ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hxo2, hxsc2, hyin2, hyout2, hysc2, hzin2, hzout2, hzsc2⟩
    refine ⟨x2, y2, z2, fun w => (emb1 w).succ, hxyz2, htr2,
      by simpa [Nat.add_assoc] using hfx2, by simpa [Nat.add_assoc] using hfy2,
      by simpa [Nat.add_assoc] using hfz2,
      fun w => (hxo2 (emb1 w)).trans (hxo1 w),
      fun a b => (hxsc2 (emb1 a) (emb1 b)).trans (hxsc1 a b),
      fun w hw => by rw [(hyin2 (emb1 w) ((hysc1 u w).mpr hw)).1, hyin1 w hw]; omega,
      fun w hw => by rw [(hyout2 (emb1 w) (mt (hysc1 u w).mp hw)).1, hyout1 w hw],
      fun a b => (hysc2 (emb1 a) (emb1 b)).trans (hysc1 a b),
      fun w hw => by rw [(hzin2 (emb1 w) ((hzsc1 u w).mpr hw)).1, hzin1 w hw]; omega,
      fun w hw => by rw [(hzout2 (emb1 w) (mt (hzsc1 u w).mp hw)).1, hzout1 w hw],
      fun a b => (hzsc2 (emb1 a) (emb1 b)).trans (hzsc1 a b)⟩

/-- Explicit 2-face `(k, k)` cycle on `Fin (2 * k)` with full `y`- and `z`-orbit tracking:
    `uE i` connects `y_i` to `z_i` (on `F2`), `uO i` connects `y_{i+1}` to `z_i` (on `F1`). -/

private lemma cycle_2k_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ (x y z : Perm (Fin (2 * k))) (uE uO : Fin k → Fin (2 * k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = Multiset.replicate k 2 ∧
      fullCycleType z = Multiset.replicate k 2 ∧
      (∀ i : Fin k, oL y (uE i) = 2 ∧ oL y (uO i) = 2 ∧
        y.SameCycle (uE ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (uO i)) ∧
      (∀ i : Fin k, oL z (uE i) = 2 ∧ oL z (uO i) = 2 ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  have hk0 : 0 < k := by omega
  let stepK : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩
  let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk0⟩
  have hsp : ∀ i : Fin k, stepK (predK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]; rw [Nat.mod_add_mod]
    rw [show i.val + k - 1 + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hps : ∀ i : Fin k, predK (stepK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    rw [show (i.val + 1) % k + k - 1 = (i.val + 1) % k + (k - 1) by omega, Nat.mod_add_mod,
      show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  let Yp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => (p.1, if p.2.val = 0 then 1 else 0)
      invFun := fun p => (p.1, if p.2.val = 0 then 1 else 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> rfl
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> rfl }
  let Zp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2.val = 0 then (stepK p.1, 1) else (predK p.1, 0)
      invFun := fun p => if p.2.val = 0 then (stepK p.1, 1) else (predK p.1, 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps]
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps] }
  let Xp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2.val = 0 then (predK p.1, 0) else (stepK p.1, 1)
      invFun := fun p => if p.2.val = 0 then (stepK p.1, 0) else (predK p.1, 1)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps]
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps] }
  have hXYZp : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨i, j⟩; fin_cases j <;> simp [Xp, Yp, Zp, hsp, hps]
  have hYp_sc : ∀ p q : Fin k × Fin 2, Yp.SameCycle p q ↔ p.1 = q.1 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩; constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2), ((Yp ^ z) a).1 = a.1 := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Yp b).1 = b.1 := fun ⟨_, _⟩ => rfl
          rw [hs, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Yp⁻¹ b).1 = b.1 := fun ⟨_, _⟩ => rfl
          rw [hs, ih]
      exact (hf n (i1, j1)).symm.trans (congrArg Prod.fst hn)
    · intro h; dsimp only at h; subst h
      fin_cases j1 <;> fin_cases j2
      · exact SameCycle.refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact SameCycle.refl _ _
  have hZp_sc : ∀ p q : Fin k × Fin 2, Zp.SameCycle p q ↔
      (if p.2.val = 0 then p.1 else predK p.1) = (if q.2.val = 0 then q.1 else predK q.1) := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩
    have htag : ∀ a : Fin k × Fin 2,
        (if (Zp a).2.val = 0 then (Zp a).1 else predK (Zp a).1) =
        (if a.2.val = 0 then a.1 else predK a.1) := fun ⟨i, j⟩ => by fin_cases j <;> simp [Zp, hps]
    have htag_inv : ∀ a : Fin k × Fin 2,
        (if (Zp⁻¹ a).2.val = 0 then (Zp⁻¹ a).1 else predK (Zp⁻¹ a).1) =
        (if a.2.val = 0 then a.1 else predK a.1) := fun ⟨i, j⟩ => by fin_cases j <;> simp [Zp, hps]
    constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2),
          (if ((Zp ^ z) a).2.val = 0 then ((Zp ^ z) a).1 else predK ((Zp ^ z) a).1) =
          (if a.2.val = 0 then a.1 else predK a.1) := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, htag, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, htag_inv, ih]
      exact (hf n (i1, j1)).symm.trans (by rw [hn])
    · intro h; fin_cases j1 <;> fin_cases j2 <;> simp at h
      · subst h; exact SameCycle.refl _ _
      · exact ⟨1, by simp [Zp, h, hsp]⟩
      · exact ⟨1, by simp [Zp, h]⟩
      · have : i1 = i2 := by rw [← hsp i1, ← hsp i2, h]
        subst this; exact SameCycle.refl _ _
  have hXp_pow0 : ∀ (n : ℕ) (i : Fin k), (Xp ^ n) (i, (0 : Fin 2)) = (⟨(i.val + k * n - n) % k, Nat.mod_lt _ hk0⟩, 0) := by
    intro n; induction n with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      intro i; rw [pow_succ', Perm.mul_apply, ih i]
      show (predK ⟨(i.val + k * n - n) % k, _⟩, 0) = _
      refine Prod.ext (Fin.ext ?_) rfl; dsimp [predK]
      have h1 : (i.val + k * n - n) % k + k - 1 = (i.val + k * n - n) % k + (k - 1) := by omega
      rw [h1, Nat.mod_add_mod]; congr 1
      have : n ≤ k * n := Nat.le_mul_of_pos_left n hk0
      have : k * (n + 1) = k * n + k := Nat.mul_succ k n
      omega
  have hXp_pow1 : ∀ (n : ℕ) (i : Fin k), (Xp ^ n) (i, (1 : Fin 2)) = (⟨(i.val + n) % k, Nat.mod_lt _ hk0⟩, 1) := by
    intro n; induction n with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      intro i; rw [pow_succ', Perm.mul_apply, ih i]
      show (stepK ⟨(i.val + n) % k, _⟩, 1) = _
      refine Prod.ext (Fin.ext ?_) rfl; dsimp [stepK]; rw [Nat.mod_add_mod]; congr 1
  have hXp_sc : ∀ p q : Fin k × Fin 2, Xp.SameCycle p q ↔ p.2 = q.2 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩; constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2), ((Xp ^ z) a).2 = a.2 := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Xp b).2 = b.2 := fun ⟨_, j⟩ => by fin_cases j <;> rfl
          rw [hs, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Xp⁻¹ b).2 = b.2 := fun ⟨_, j⟩ => by fin_cases j <;> rfl
          rw [hs, ih]
      exact (hf n (i1, j1)).symm.trans (congrArg Prod.snd hn)
    · intro h; dsimp only at h; subst h; fin_cases j1
      · refine ⟨((i1.val + k - i2.val) % k : ℕ), ?_⟩
        change (Xp ^ (((i1.val + k - i2.val) % k : ℕ) : ℤ)) (i1, (0 : Fin 2)) = (i2, (0 : Fin 2))
        rw [zpow_natCast, hXp_pow0]; refine Prod.ext (Fin.ext ?_) rfl; dsimp only
        set m := (i1.val + k - i2.val) % k
        have hmk : m < k := Nat.mod_lt _ hk0
        have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m hk0
        have h1 : (i1.val + k * m - m) % k = (i1.val + (k - 1) * m) % k := by
          congr 1; have : k * m = (k - 1) * m + m := by rw [Nat.sub_mul, one_mul]; omega
          omega
        have h2 : i1.val + (k - 1) * m + m = i1.val + k * m := by
          have : (k - 1) * m + m = k * m := by rw [Nat.sub_mul, one_mul]; omega
          omega
        have hmod : (i1.val + (k - 1) * m) % k = i2.val := by
          have hsub : (i2.val + m) % k = i1.val % k := by
            dsimp [m]; rw [Nat.add_mod_mod, show i2.val + (i1.val + k - i2.val) = i1.val + k by omega, Nat.add_mod_right]
          have h3 : (i2.val + m) % k = i1.val := by rwa [Nat.mod_eq_of_lt i1.isLt] at hsub
          have h4 : ((i1.val + (k - 1) * m) + m) % k = (i2.val + m) % k := by
            rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i1.isLt, h3]
          have h5 : (i1.val + (k - 1) * m) % k = i2.val % k := by
            have := congrArg (fun t => (t + (k - m)) % k) h4
            simp only [Nat.mod_add_mod] at this
            rw [show i1.val + (k - 1) * m + m + (k - m) = i1.val + (k - 1) * m + k by omega,
              show i2.val + m + (k - m) = i2.val + k by omega, Nat.add_mod_right, Nat.add_mod_right] at this
            exact this
          rwa [Nat.mod_eq_of_lt i2.isLt] at h5
        rw [h1, hmod]
      · refine ⟨((i2.val + k - i1.val) % k : ℕ), ?_⟩
        change (Xp ^ (((i2.val + k - i1.val) % k : ℕ) : ℤ)) (i1, (1 : Fin 2)) = (i2, (1 : Fin 2))
        rw [zpow_natCast, hXp_pow1]; refine Prod.ext (Fin.ext ?_) rfl; dsimp only
        rw [Nat.add_mod_mod, show i1.val + (i2.val + k - i1.val) = i2.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  -- Transport along `φ : Fin k × Fin 2 ≃ Fin (2 * k)` via `finProdFinEquiv.trans (finCongr (mul_comm k 2))`!
  let φ : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
  let Φ : Perm (Fin k × Fin 2) ≃* Perm (Fin (2 * k)) :=
    { toEquiv := Equiv.permCongr φ
      map_mul' := fun a b => by ext w; simp [Equiv.permCongr_apply] }
  have hΦ_app : ∀ (P : Perm (Fin k × Fin 2)) (a : Fin k × Fin 2), (Φ P) (φ a) = φ (P a) := fun P a => by
    change (Equiv.permCongr φ P) (φ a) = φ (P a); simp [Equiv.permCongr_apply]
  let x := Φ Xp; let y := Φ Yp; let z := Φ Zp
  have hxyz : x * y * z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZp, map_one]
  have htr : Transitive x y z := by
    rw [_ap hxyz]
    let H := Subgroup.closure ({x, y} : Set (Perm (Fin (2 * k))))
    have hxH : x ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y ∈ H := Subgroup.subset_closure (by simp)
    have h0 : ∀ p : Fin k × Fin 2, ∃ g ∈ H, g (φ (⟨0, hk0⟩, 0)) = φ p := by
      rintro ⟨i, j⟩
      have hsc0 : Xp.SameCycle (⟨0, hk0⟩, (0 : Fin 2)) (i, 0) := (hXp_sc _ _).mpr rfl
      rcases hsc0 with ⟨n, hn⟩
      have hto0 : ∃ g ∈ H, g (φ (⟨0, hk0⟩, 0)) = φ (i, 0) :=
        ⟨x ^ n, Subgroup.zpow_mem H hxH n, by
          rw [show x ^ n = Φ (Xp ^ n) from (map_zpow Φ Xp n).symm, hΦ_app, hn]⟩
      fin_cases j
      · exact hto0
      · rcases hto0 with ⟨g, hg, hgi⟩
        exact ⟨y * g, H.mul_mem hyH hg, by
          rw [Perm.mul_apply, hgi]; exact (hΦ_app Yp (i, 0)).trans (by simp [Yp])⟩
    intro a b
    rcases h0 (φ.symm a) with ⟨ga, hga, hgea⟩
    rcases h0 (φ.symm b) with ⟨gb, hgb, hgeb⟩
    rw [Equiv.apply_symm_apply] at hgea hgeb
    exact ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), by rw [Perm.mul_apply, ← hgea, _E, hgeb]⟩
  have hsc_congr : ∀ (P : Perm (Fin k × Fin 2)) (a b : Fin k × Fin 2),
      (Φ P).SameCycle (φ a) (φ b) ↔ P.SameCycle a b := fun P a b => by
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow Φ P n, hΦ_app] at hn
      exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow Φ P n, hΦ_app, hn]
  have hoL_congr : ∀ (P : Perm (Fin k × Fin 2)) (a : Fin k × Fin 2),
      oL (Φ P) (φ a) = (Finset.univ.filter (fun b : Fin k × Fin 2 => P.SameCycle a b)).card := fun P a => by
    simp only [oL]
    refine Finset.card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
    · intro w hw; rw [_l] at hw; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
    · intro w1 _ w2 _ h; exact φ.symm.injective h
    · intro b hb; rw [Finset.mem_filter] at hb
      exact ⟨φ b, by rw [_l]; exact (hsc_congr P a b).mpr hb.2, Equiv.symm_apply_apply φ b⟩
  have hoL_y : ∀ a : Fin k × Fin 2, oL y (φ a) = 2 := fun ⟨i, j⟩ => by
    rw [hoL_congr Yp (i, j)]
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Yp.SameCycle (i, j) b) = {(i, 0), (i, 1)} := by
      ext ⟨i', j'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hYp_sc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases j'
      · change i = i' ↔ (i' = i ∧ (0 : Fin 2) = 0 ∨ i' = i ∧ (0 : Fin 2) = 1); simp [eq_comm]
      · change i = i' ↔ (i' = i ∧ (1 : Fin 2) = 0 ∨ i' = i ∧ (1 : Fin 2) = 1); simp [eq_comm]
    rw [hset, Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)]
  have hoL_z : ∀ a : Fin k × Fin 2, oL z (φ a) = 2 := fun ⟨i, j⟩ => by
    rw [hoL_congr Zp (i, j)]
    set i0 : Fin k := if j.val = 0 then i else predK i
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Zp.SameCycle (i, j) b) = {(i0, 0), (stepK i0, 1)} := by
      ext ⟨i', j'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hZp_sc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases j'
      · change i0 = i' ↔ (i' = i0 ∧ (0 : Fin 2) = 0 ∨ i' = stepK i0 ∧ (0 : Fin 2) = 1)
        simp [eq_comm]
      · change i0 = predK i' ↔ (i' = i0 ∧ (1 : Fin 2) = 0 ∨ i' = stepK i0 ∧ (1 : Fin 2) = 1)
        simp only [show ((1 : Fin 2) = 0) ↔ False by decide,
          and_false, false_or, and_true]
        exact ⟨fun h => by rw [h, hsp], fun h => by rw [h, hps]⟩
    rw [hset, Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)]
  have hoL_x : ∀ a : Fin k × Fin 2, oL x (φ a) = k := fun ⟨i, j⟩ => by
    rw [hoL_congr Xp (i, j)]
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Xp.SameCycle (i, j) b) =
        Finset.univ.image (fun i' : Fin k => (i', j)) := by
      ext ⟨i', j'⟩; simp [hXp_sc, eq_comm]
    rw [hset, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
  -- Compute fullCycleType x, y, z using `fullCycleType_eq_of_oL` / `cycleType`
  have hfy : fullCycleType y = Multiset.replicate k 2 := by
    have hall : ∀ a : Fin (2 * k), oL y a = 2 := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_y _
    have hmem : ∀ m ∈ fullCycleType y, m = 2 := fun m hm => by
      rcases _f hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := _a3 y
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]; congr 1; omega
  have hfz : fullCycleType z = Multiset.replicate k 2 := by
    have hall : ∀ a : Fin (2 * k), oL z a = 2 := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_z _
    have hmem : ∀ m ∈ fullCycleType z, m = 2 := fun m hm => by
      rcases _f hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := _a3 z
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]; congr 1; omega
  have hfx : fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate 0 1 := by
    have hall : ∀ a : Fin (2 * k), oL x a = k := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_x _
    have hmem : ∀ m ∈ fullCycleType x, m = k := fun m hm => by
      rcases _f hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := _a3 x
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hc : (fullCycleType x).card = 2 := by nlinarith only [hsum, hk]
    rw [hrep, hc]; simp
  refine ⟨x, y, z, fun i => φ (i, 0), fun i => φ (stepK i, 1), hxyz, htr, hfx, hfy, hfz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨hoL_y _, hoL_y _, (hsc_congr Yp _ _).mpr ((hYp_sc _ _).mpr rfl)⟩
  · intro i; exact ⟨hoL_z _, hoL_z _, (hsc_congr Zp _ _).mpr ((hZp_sc _ _).mpr (by simp [hps]))⟩
  · intro i
    have hy1 : y (φ (stepK i, 1)) = φ (stepK i, 0) := (hΦ_app Yp (stepK i, 1)).trans (by simp [Yp])
    have hy2 : y (φ (i, 0)) = φ (i, 1) := (hΦ_app Yp (i, 0)).trans (by simp [Yp])
    rw [hy1, hy2]
    exact ⟨hoL_x _, hoL_x _, fun h => by have := (hXp_sc _ _).mp ((hsc_congr Xp _ _).mp h); simp at this⟩
  · intro i j hij h; exact hij ((hYp_sc _ _).mp ((hsc_congr Yp _ _).mp h))
  · intro i j hij h; have := (hZp_sc _ _).mp ((hsc_congr Zp _ _).mp h); simp at this; exact hij this
  · intro i j
    have hyO : ∀ r : Fin k, y (φ (stepK r, 1)) = φ (stepK r, 0) := fun r => (hΦ_app Yp (stepK r, 1)).trans (by simp [Yp])
    have hyE : ∀ r : Fin k, y (φ (r, 0)) = φ (r, 1) := fun r => (hΦ_app Yp (r, 0)).trans (by simp [Yp])
    rw [hyO i, hyO j, hyE i, hyE j]
    exact ⟨(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl), (hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl)⟩

/-- General `2k`-cycle with arbitrary positive edge multiplicities `eE i, eO i ≥ 1` (`i : Fin k`, `k ≥ 2`):
    `fullCycleType x = [k, k, 1^(D - 2k)]`, `y_i = eE i + eO (pred i)`, `z_i = eE i + eO i`,
    with every vertex `y_i` and `z_i` having tracked darts on BOTH faces `F1` and `F2`! -/

private lemma cycle_2k_of_edges (k : ℕ) (hk : 2 ≤ k) (eE eO : Fin k → ℕ)
    (heE : ∀ i, 1 ≤ eE i) (heO : ∀ i, 1 ≤ eO i) :
    let D := ∑ i : Fin k, (eE i + eO i)
    let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let _stepK : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    ∃ (x y z : Perm (Fin D)) (uE uO : Fin k → Fin D),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D - 2 * k) 1 ∧
      fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) ∧
      fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) ∧
      (∀ i : Fin k, oL y (uE i) = eE i + eO (predK i) ∧
        oL y (uO (predK i)) = eE i + eO (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
      (∀ i : Fin k, oL z (uE i) = eE i + eO i ∧ oL z (uO i) = eE i + eO i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  intro D predK stepK
  have hk0 : 0 < k := by omega
  have hsp : ∀ i : Fin k, stepK (predK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]; rw [Nat.mod_add_mod]
    rw [show i.val + k - 1 + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hps : ∀ i : Fin k, predK (stepK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    rw [show (i.val + 1) % k + k - 1 = (i.val + 1) % k + (k - 1) by omega, Nat.mod_add_mod,
      show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  -- Induct on `n ≤ k`: after step `n`, edges `0..n-1` (both `eE` and `eO`) have been inflated!
  let a : Fin k → ℕ := fun i => eE i - 1
  let b : Fin k → ℕ := fun i => eO i - 1
  let eE_n : ℕ → Fin k → ℕ := fun n i => if i.val < n then eE i else 1
  let eO_n : ℕ → Fin k → ℕ := fun n i => if i.val < n then eO i else 1
  have hstep_ind : ∀ n : ℕ, n ≤ k →
      let Dn := ∑ i : Fin k, (eE_n n i + eO_n n i)
      ∃ (x y z : Perm (Fin Dn)) (uE uO : Fin k → Fin Dn),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (Dn - 2 * k) 1 ∧
        fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE_n n i + eO_n n (predK i)) ∧
        fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE_n n i + eO_n n i) ∧
        (∀ i : Fin k, oL y (uE i) = eE_n n i + eO_n n (predK i) ∧
          oL y (uO (predK i)) = eE_n n i + eO_n n (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
        (∀ i : Fin k, oL z (uE i) = eE_n n i + eO_n n i ∧ oL z (uO i) = eE_n n i + eO_n n i ∧ z.SameCycle (uE i) (uO i)) ∧
        (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
        (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
        (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
        (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hD0 : (∑ i : Fin k, (eE_n 0 i + eO_n 0 i)) = 2 * k := by
        simp [eE_n, eO_n, mul_comm]
      have hY0 : Multiset.ofList (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 (predK i)) = Multiset.replicate k 2 := by
        have h1 : (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 (predK i)) = List.replicate k 2 := by
          apply List.ext_getElem; simp; intro i hi _; simp [eE_n, eO_n]
        rw [h1]; rfl
      have hZ0 : Multiset.ofList (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 i) = Multiset.replicate k 2 := by
        have h1 : (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 i) = List.replicate k 2 := by
          apply List.ext_getElem; simp; intro i hi _; simp [eE_n, eO_n]
        rw [h1]; rfl
      dsimp only
      rw [hD0, hY0, hZ0, Nat.sub_self]
      rcases cycle_2k_base k hk with ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hx1, hyd, hzd, hxsc⟩
      refine ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, ?_, hz1, hx1, hyd, hzd, hxsc⟩
      intro i
      have h1 := hy1 (predK i)
      have hsp' : (⟨((predK i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := hsp i
      rw [hsp'] at h1
      exact ⟨(hy1 i).1, h1.2.1, h1.2.2⟩
    | succ n ih =>
      intro hnk
      rcases ih (by omega) with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
      let i0 : Fin k := ⟨n, by omega⟩
      let j0 : Fin k := stepK i0
      -- Helper: decompose `ofList (ofFn f)` at index `idx` into `f idx ::ₘ rest`
      have hofFn_erase : ∀ (f g : Fin k → ℕ) (idx : Fin k), (∀ r, r ≠ idx → f r = g r) →
          ∃ R : Multiset ℕ,
            Multiset.ofList (List.ofFn f) = f idx ::ₘ R ∧
            Multiset.ofList (List.ofFn g) = g idx ::ₘ R := by
        intro f g idx hother
        have hcoe : ∀ h : Fin k → ℕ, Multiset.ofList (List.ofFn h) = (Finset.univ : Finset (Fin k)).val.map h := by
          intro h; rw [List.ofFn_eq_map]; rfl
        rw [hcoe f, hcoe g]
        have huniv : (Finset.univ : Finset (Fin k)).val = idx ::ₘ (Finset.univ.erase idx).val := by
          exact (Multiset.cons_erase (Finset.mem_univ idx)).symm
        refine ⟨(Finset.univ.erase idx).val.map f, ?_, ?_⟩
        · rw [huniv, Multiset.map_cons]
        · rw [huniv, Multiset.map_cons]; congr 1
          exact Multiset.map_congr rfl (fun r hr => (hother r (Finset.mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)
      -- Step A: inflate `uE0 i0` by `tE := eE i0 - 1`
      set tE := eE i0 - 1
      let eE_mid : Fin k → ℕ := fun i => if i.val < n + 1 then eE i else 1
      have hY_mid_eq : ∀ r : Fin k, r ≠ i0 →
          eE_n n r + eO_n n (predK r) = eE_mid r + eO_n n (predK r) := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        congr 1; dsimp only [eE_n, eE_mid]
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      have hZ_mid_eq : ∀ r : Fin k, r ≠ i0 →
          eE_n n r + eO_n n r = eE_mid r + eO_n n r := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        congr 1; dsimp only [eE_n, eE_mid]
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      rcases hofFn_erase _ _ i0 hY_mid_eq with ⟨RY1, hY0_sp, hY1_sp⟩
      rcases hofFn_erase _ _ i0 hZ_mid_eq with ⟨RZ1, hZ0_sp, hZ1_sp⟩
      have hi0_eE0 : eE_n n i0 = 1 := by simp [eE_n, i0]
      have hi0_eEm : eE_mid i0 = eE i0 := by simp [eE_mid, i0]
      have hY1_val : eE_n n i0 + eO_n n (predK i0) + tE = eE_mid i0 + eO_n n (predK i0) := by
        rw [hi0_eE0, hi0_eEm]; have := heE i0; omega
      have hZ1_val : eE_n n i0 + eO_n n i0 + tE = eE_mid i0 + eO_n n i0 := by
        rw [hi0_eE0, hi0_eEm]; have := heE i0; omega
      rcases lift_opA_2face_iter tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
        (hfy0.trans hY0_sp) (hfz0.trans hZ0_sp) (hy0 i0).1 (hz0 i0).1 with
        ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hxo1, hxsc1, hyin1, hyout1, hysc1, hzin1, hzout1, hzsc1⟩
      rw [hY1_val, ← hY1_sp] at hfy1
      rw [hZ1_val, ← hZ1_sp] at hfz1
      -- Step B: inflate `emb1 (uO0 i0)` by `tO := eO i0 - 1`
      set tO := eO i0 - 1
      have hY_fin_eq : ∀ r : Fin k, r ≠ j0 →
          eE_mid r + eO_n n (predK r) = eE_n (n + 1) r + eO_n (n + 1) (predK r) := fun r hr => by
        have hpr_ne : predK r ≠ i0 := fun h => hr (by rw [← hsp r, h])
        have hne : (predK r).val ≠ n := fun h => hpr_ne (Fin.ext h)
        dsimp only [eE_mid, eE_n, eO_n]; congr 1
        by_cases hlt : (predK r).val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      have hZ_fin_eq : ∀ r : Fin k, r ≠ i0 →
          eE_mid r + eO_n n r = eE_n (n + 1) r + eO_n (n + 1) r := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        dsimp only [eE_mid, eE_n, eO_n]; congr 1
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      rcases hofFn_erase _ _ j0 hY_fin_eq with ⟨RY2, hY1_sp2, hY2_sp⟩
      rcases hofFn_erase _ _ i0 hZ_fin_eq with ⟨RZ2, hZ1_sp2, hZ2_sp⟩
      have hi0_eO0 : eO_n n i0 = 1 := by simp [eO_n, i0]
      have hi0_eOf : eO_n (n + 1) i0 = eO i0 := by simp [eO_n, i0]
      have hpr_j0 : predK j0 = i0 := hps i0
      have hY2_val : eE_mid j0 + eO_n n (predK j0) + tO = eE_n (n + 1) j0 + eO_n (n + 1) (predK j0) := by
        rw [hpr_j0, hi0_eO0, hi0_eOf]; have := heO i0; simp only [eE_mid, eE_n]; omega
      have hZ2_val : eE_mid i0 + eO_n n i0 + tO = eE_n (n + 1) i0 + eO_n (n + 1) i0 := by
        rw [hi0_eO0, hi0_eOf]; have := heO i0; simp only [eE_mid, eE_n]; omega
      have hj0_ne_i0 : j0 ≠ i0 := fun h => by
        have := congrArg Fin.val h; dsimp [j0, stepK, i0] at this
        by_cases hlt : n + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · have h1 : n + 1 = k := by omega
          rw [h1, Nat.mod_self] at this; omega
      have hy1_uO : oL y1 (emb1 (uO0 i0)) = eE_mid j0 + eO_n n (predK j0) := by
        have hnot_sc : ¬ y0.SameCycle (uE0 i0) (uO0 i0) := fun h =>
          hyd0 i0 j0 hj0_ne_i0.symm (h.trans (by rw [← hpr_j0]; exact (hy0 j0).2.2.symm))
        rw [hyout1 (uO0 i0) hnot_sc]
        have h1 := (hy0 j0).2.1; rw [hpr_j0] at h1
        rw [h1, ← hpr_j0, hY_mid_eq j0 hj0_ne_i0]
      have hz1_uO : oL z1 (emb1 (uO0 i0)) = eE_mid i0 + eO_n n i0 := by
        rw [hzin1 (uO0 i0) (hz0 i0).2.2, (hz0 i0).2.1, hZ1_val]
      rcases lift_opA_2face_iter tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
        (hfy1.trans hY1_sp2) (hfz1.trans hZ1_sp2) hy1_uO hz1_uO with
        ⟨x2, y2, z2, emb2, hxyz2, htr2, hfx2, hfy2, hfz2, hxo2, hxsc2, hyin2, hyout2, hysc2, hzin2, hzout2, hzsc2⟩
      rw [hY2_val, ← hY2_sp] at hfy2
      rw [hZ2_val, ← hZ2_sp] at hfz2
      -- Prove `Dn + tE + tO = D_{n+1}` and transport along `finCongr`!
      have hD_step : (∑ i : Fin k, (eE_n n i + eO_n n i)) + tE + tO =
          ∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i) := by
        have h1 : (∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i)) =
            (eE_n (n + 1) i0 + eO_n (n + 1) i0) + ∑ i ∈ Finset.univ.erase i0, (eE_n (n + 1) i + eO_n (n + 1) i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have h2 : (∑ i : Fin k, (eE_n n i + eO_n n i)) =
            (eE_n n i0 + eO_n n i0) + ∑ i ∈ Finset.univ.erase i0, (eE_n n i + eO_n n i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have h3 : ∑ i ∈ Finset.univ.erase i0, (eE_n (n + 1) i + eO_n (n + 1) i) =
            ∑ i ∈ Finset.univ.erase i0, (eE_n n i + eO_n n i) := by
          apply Finset.sum_congr rfl; intro i hi
          have hne : i.val ≠ n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          by_cases hlt : i.val < n
          · simp [eE_n, eO_n, hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ (i.val < n + 1) := by omega
            simp [eE_n, eO_n, hlt, hnot]
        have h4 : eE_n (n + 1) i0 = eE i0 := by simp [eE_n, i0]
        rw [h1, h2, h3, h4, hi0_eE0, hi0_eO0, hi0_eOf]
        have := heE i0; have := heO i0; omega
      have hDn_ge : 2 * k ≤ ∑ i : Fin k, (eE_n n i + eO_n n i) := by
        have h1 : ∑ i : Fin k, 2 ≤ ∑ i : Fin k, (eE_n n i + eO_n n i) := by
          apply Finset.sum_le_sum; intro i _
          have := heE i; have := heO i; dsimp [eE_n, eO_n]; split_ifs <;> omega
        simpa [mul_comm] using h1
      have hrep_eq : (∑ i : Fin k, (eE_n n i + eO_n n i)) - 2 * k + tE + tO =
          (∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i)) - 2 * k := by omega
      rw [hrep_eq] at hfx2
      let emb := fun w => emb2 (emb1 w)
      -- Verify orbit lengths of `emb (uE0 i)` and `emb (uO0 i)` before casting!
      have hy2_all : ∀ i : Fin k, oL y2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
          oL y2 (emb (uO0 (predK i))) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
          y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) := by
        intro i
        have hsc12 : y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) :=
          (hysc2 _ _).mpr ((hysc1 _ _).mpr (hy0 i).2.2)
        have hoL_E : oL y2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) := by
          have hoL1 : oL y1 (emb1 (uE0 i)) = eE_mid i + eO_n n (predK i) := by
            by_cases hi : i = i0
            · subst hi; rw [hyin1 _ (SameCycle.refl _ _), (hy0 i0).1, hY1_val]
            · rw [hyout1 _ (hyd0 i0 i (Ne.symm hi)), (hy0 i).1, hY_mid_eq i hi]
          by_cases hj : i = j0
          · subst hj
            have hsc_u : y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 j0)) :=
              (hysc1 _ _).mpr (by rw [← hpr_j0]; exact (hy0 j0).2.2.symm)
            rw [hyin2 _ hsc_u, hoL1, hY2_val]
          · have hnot_u : ¬ y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)) := fun h => by
              have h0 := (hysc1 _ _).mp h
              have h1' : y0.SameCycle (uE0 j0) (uO0 i0) := by rw [← hpr_j0]; exact (hy0 j0).2.2
              exact hyd0 j0 i (Ne.symm hj) (h1'.trans h0)
            rw [hyout2 _ hnot_u, hoL1, hY_fin_eq i hj]
        exact ⟨hoL_E, by rw [← _e hsc12, hoL_E], hsc12⟩
      have hz2_all : ∀ i : Fin k, oL z2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) i ∧
          oL z2 (emb (uO0 i)) = eE_n (n + 1) i + eO_n (n + 1) i ∧
          z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) := by
        intro i
        have hsc12 : z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) :=
          (hzsc2 _ _).mpr ((hzsc1 _ _).mpr (hz0 i).2.2)
        have hoL_E : oL z2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) i := by
          by_cases hi : i = i0
          · subst hi
            rw [hzin2 _ ((hzsc1 _ _).mpr (hz0 i0).2.2.symm), hzin1 _ (SameCycle.refl _ _), (hz0 i0).1, hZ1_val, hZ2_val]
          · have hnot1 : ¬ z0.SameCycle (uE0 i0) (uE0 i) := hzd0 i0 i (Ne.symm hi)
            have hnot2 : ¬ z1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)) := fun h =>
              hnot1 ((hz0 i0).2.2.trans ((hzsc1 _ _).mp h))
            rw [hzout2 _ hnot2, hzout1 _ hnot1, (hz0 i).1, hZ_mid_eq i hi, hZ_fin_eq i hi]
        exact ⟨hoL_E, by rw [← _e hsc12, hoL_E], hsc12⟩
      -- General cast along `hD_step`:
      have hcast : ∀ {D1 D2 : ℕ} (hD : D1 = D2) (x y z : Perm (Fin D1)) (uE uO : Fin k → Fin D1),
          x * y * z = 1 → Transitive x y z →
          fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D2 - 2 * k) 1 →
          fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) (predK i)) →
          fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) i) →
          (∀ i : Fin k, oL y (uE i) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
            oL y (uO (predK i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) →
          (∀ i : Fin k, oL z (uE i) = eE_n (n + 1) i + eO_n (n + 1) i ∧
            oL z (uO i) = eE_n (n + 1) i + eO_n (n + 1) i ∧ z.SameCycle (uE i) (uO i)) →
          (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) →
          (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) →
          (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) →
          (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) →
          ∃ (x' y' z' : Perm (Fin D2)) (uE' uO' : Fin k → Fin D2),
            x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
            fullCycleType x' = k ::ₘ k ::ₘ Multiset.replicate (D2 - 2 * k) 1 ∧
            fullCycleType y' = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) (predK i)) ∧
            fullCycleType z' = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) i) ∧
            (∀ i : Fin k, oL y' (uE' i) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
              oL y' (uO' (predK i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧ y'.SameCycle (uE' i) (uO' (predK i))) ∧
            (∀ i : Fin k, oL z' (uE' i) = eE_n (n + 1) i + eO_n (n + 1) i ∧
              oL z' (uO' i) = eE_n (n + 1) i + eO_n (n + 1) i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
            (∀ i : Fin k, oL x' (y' (uO' i)) = k ∧ oL x' (y' (uE' i)) = k ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
            (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
            (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
            (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
        intro D1 D2 hD; subst hD; intro x y z uE uO h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        exact ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact hcast hD_step x2 y2 z2 (fun i => emb (uE0 i)) (fun i => emb (uO0 i))
        hxyz2 htr2 hfx2 hfy2 hfz2 hy2_all hz2_all
        (fun i => ⟨(hxo2 _).trans ((hxo1 _).trans (hx0 i).1), (hxo2 _).trans ((hxo1 _).trans (hx0 i).2.1),
          fun h => (hx0 i).2.2 ((hxsc1 _ _).mp ((hxsc2 _ _).mp h))⟩)
        (fun i j hij h => hyd0 i j hij ((hysc1 _ _).mp ((hysc2 _ _).mp h)))
        (fun i j hij h => hzd0 i j hij ((hzsc1 _ _).mp ((hzsc2 _ _).mp h)))
        (fun i j => ⟨(hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).1),
          (hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).2)⟩)
  have hfinal := hstep_ind k le_rfl
  have hDeq : (∑ i : Fin k, (eE_n k i + eO_n k i)) = D := by
    apply Finset.sum_congr rfl; intro i _; simp [eE_n, eO_n, i.isLt]
  have hYeq' : ∀ i : Fin k, eE_n k i + eO_n k (predK i) = eE i + eO (predK i) := fun i => by
    simp [eE_n, eO_n, i.isLt, (predK i).isLt]
  have hZeq' : ∀ i : Fin k, eE_n k i + eO_n k i = eE i + eO i := fun i => by
    simp [eE_n, eO_n, i.isLt]
  have hYeq : (fun i : Fin k => eE_n k i + eO_n k (predK i)) = (fun i : Fin k => eE i + eO (predK i)) :=
    funext hYeq'
  have hZeq : (fun i : Fin k => eE_n k i + eO_n k i) = (fun i : Fin k => eE i + eO i) :=
    funext hZeq'
  have hcastD : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcastD hDeq (fun D0 =>
    ∃ (x y z : Perm (Fin D0)) (uE uO : Fin k → Fin D0),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D0 - 2 * k) 1 ∧
      fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) ∧
      fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) ∧
      (∀ i : Fin k, oL y (uE i) = eE i + eO (predK i) ∧
        oL y (uO (predK i)) = eE i + eO (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
      (∀ i : Fin k, oL z (uE i) = eE i + eO i ∧ oL z (uO i) = eE i + eO i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))) (by
    rcases hfinal with ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have h4' : fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) :=
      h4.trans (congrArg (Multiset.ofList ∘ List.ofFn) hYeq)
    have h5' : fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) :=
      h5.trans (congrArg (Multiset.ofList ∘ List.ofFn) hZeq)
    exact ⟨x, y, z, uE, uO, h1, h2, h3, h4', h5', fun i => by simpa only [hYeq' i] using h6 i,
      fun i => by simpa only [hZeq' i] using h7 i, h8, h9, h10, h11⟩)

private lemma star_multiTree {L : Multiset ℕ} (hL_ne : L ≠ 0) (hL_pos : ∀ x ∈ L, 0 < x) :
    HasMultiTree L.sum L {L.sum} := by
  have hS_pos : 0 < L.sum := by
    rcases Multiset.exists_mem_of_ne_zero hL_ne with ⟨a, ha⟩
    have := Multiset.sum_erase ha; have := hL_pos a ha; omega
  apply universal_multiTree (L.card + 1)
  · simp
  · exact hL_ne
  · exact Multiset.singleton_ne_zero _
  · exact hL_pos
  · intro y hy; rw [Multiset.mem_singleton.mp hy]; exact hS_pos
  · rfl
  · simp
  · set g := (L + {L.sum}).gcd
    have hge : ∀ x ∈ L, g ≤ x := fun x hx =>
      _bT (hL_pos x hx) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
    have hmul := _a (s := L) (m := g) hge
    simp only [Multiset.card_singleton, Nat.add_sub_cancel]
    rwa [mul_comm]

private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (_hcr_ne : cr ≠ 0) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hne : (v1 ::ₘ cr) ≠ 0 := Multiset.cons_ne_zero
  have hpos : ∀ y ∈ v1 ::ₘ cr, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hcr_pos y hy'
  have hst := multiTree_symm (star_multiTree hne hpos)
  have hsum' : (v1 ::ₘ cr).sum = d := by rw [Multiset.sum_cons]; exact hsum
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) := by
    rw [← hsum']; exact hst
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases _f hv_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := _ad hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasMultiTreeEdgeAt_of_diff_one {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hdiff : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hne : w1 ≠ v1 := by clear * - hdiff; omega
  have hg1 : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd = 1 := by
    rw [hdiff]; exact _P (Multiset.mem_cons_self _ _)
  have hcard := _aC hbr2 hcr2 hbsum hcsum
  refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum ?_
  rw [hg1, one_mul]; exact hcard

private lemma hasMultiTreeEdgeAt_of_coprime {d w1 v1 a b : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (ha : a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr))
    (hb : b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr))
    (hcop : Nat.Coprime a b) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  have hda : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ∣ a := Multiset.gcd_dvd ha
  have hdb : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ∣ b := Multiset.gcd_dvd hb
  have hg1 : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd = 1 :=
    Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hda hdb)
  refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne
    (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega)
    hbsum hcsum ?_
  rw [hg1, one_mul]
  exact _aC hbr2 hcr2 hbsum hcsum

private lemma glue_2edge_driver {d p q s wg vg w1 w2 v1 v2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d)
    (hB_eq : B = wg ::ₘ (B1 + B2)) (hC_eq : C = vg ::ₘ (C1 + C2))
    (hw_eq : w1 + w2 = wg) (hv_eq : v1 + v2 = vg)
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hB_sum : B.sum = d)
    (hbal1 : w1 + B1.sum = v1 + C1.sum)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x) (hC2_ge2 : ∀ y ∈ C2, 2 ≤ y)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2)
    (ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1)
    (ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd12 : (w1 + B1.sum) + (w2 + B2.sum) = d := by
    have hBs : wg + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    clear * - hBs hw_eq; omega
  have hp_le : p ≤ w1 + B1.sum := by
    have h1 := _a hB1_ge2
    have h2 := _a hC1_ge2
    clear * - h1 h2 hcard1 hbal1 hw1 hv1; omega
  have hq_le : q ≤ w2 + B2.sum := by
    have h1 := _a hB2_ge2
    have h2 := _a hC2_ge2
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by
          -- Extract from ht2: fullCycleType y = w2 :: B2, z = v2 :: C2!
      rcases ht2 with ⟨_, y2, z2, _, _, _, _, hy2, hz2, _, _⟩
      have hsy := _a3 y2
      have hsz := _a3 z2
      rw [hy2, Multiset.sum_cons] at hsy
      rw [hz2, Multiset.sum_cons] at hsz
      clear * - hsy hsz; omega
    clear * - h1 h2 hcard2 hbal2 hw2 hv2; omega
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine _a1 hd12 ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hcard1, hcard2]
    have hs_eq : (w1 + B1.sum - p) + (w2 + B2.sum - q) = s := by
      clear * - hd12 hd_eq hp_le hq_le; omega
    rw [Multiset.cons_add, Multiset.add_cons, ← Multiset.replicate_add, hs_eq]
  · rw [hfy, hw_eq, ← hB_eq]
  · rw [hfz, hv_eq, ← hC_eq]

private lemma c4_of_sum_eq {y0 y1 z0 z1 : ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum : y0 + y1 = z0 + z1) :
    ∃ (x y z : Perm (Fin (y0 + y1))) (uE uO : Fin 2 → Fin (y0 + y1)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate (y0 + y1 - 4) 1 ∧
      fullCycleType y = y0 ::ₘ {y1} ∧
      fullCycleType z = z0 ::ₘ {z1} ∧
      oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
      oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
      ¬ y.SameCycle (uE 0) (uE 1) ∧
      oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
      oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
      ¬ z.SameCycle (uE 0) (uE 1) ∧
      (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) := by
  by_cases hle : y0 ≤ z0
  · let eE : Fin 2 → ℕ := ![y0 - 1, z1 - 1]
    let eO : Fin 2 → ℕ := ![z0 - y0 + 1, 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + 1 = y0 := by clear * - hy0; omega
      have h2 : z1 - 1 + (z0 - y0 + 1) = y1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + (z0 - y0 + 1) = z0 := by clear * - hy0 hz0 hle; omega
      have h2 : z1 - 1 + 1 = z1 := by clear * - hz1; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack
  · let eE : Fin 2 → ℕ := ![z0 - 1, y1 - 1]
    let eO : Fin 2 → ℕ := ![1, y0 - z0 + 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + (y0 - z0 + 1) = y0 := by clear * - hy0 hz0 hle; omega
      have h2 : y1 - 1 + 1 = y1 := by clear * - hy1; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + 1 = z0 := by clear * - hz0; omega
      have h2 : y1 - 1 + (y0 - z0 + 1) = z1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack

private lemma glue_c4_same_y {d p q s y0 y1 z0 z1 w1 w2 d1 d2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum0 : y0 + y1 = z0 + z1)
    (hd_eq : p + q + s = d) (hd12 : y0 + y1 + d1 + d2 = d)
    (hB_eq : B = (y0 + w1 + w2) ::ₘ y1 ::ₘ (B1 + B2))
    (hC_eq : C = z0 ::ₘ z1 ::ₘ (C1 + C2))
    (hcard1 : 2 + (B1.card + C1.card) = p) (hcard2 : 2 + (B2.card + C2.card) = q)
    (h1_le : B1.card + C1.card ≤ d1) (h2_le : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 (w2 ::ₘ B2) C2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c4_of_sum_eq hy0 hy1 hz0 hz1 hsum0 with
    ⟨x0, y0p, z0p, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0,
     _, hyO1, hysc0, _, _, _, _, _, _, _, _, _, _, _, hx0, _, hxEsc⟩
  rcases glue_multiTree_at_y_track x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
    hyO1 (hx0 1).1 ht1 with
    ⟨x1, y1p, z1p, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, hy_same, hx_other, _, _, _, _⟩
  have hE0_y : oL y1p (finSumFinEquiv (Sum.inl (uE 0))) = y0 + w1 :=
    hy_same (uE 0) hysc0.symm
  have hE0_x : oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 0)))) = 2 := by
    have hnot : ¬ x0.SameCycle (y0p (uO 1)) (y0p (uE 0)) := fun hsc =>
      (hx0 1).2.2 (hsc.trans hxEsc)
    exact (hx_other (uE 0) hnot).1.trans (hx0 0).2.1
  have hfx1' : fullCycleType x1 = p ::ₘ 2 ::ₘ Multiset.replicate ((y0 + y1 - 4) + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, hcard1, Multiset.cons_swap]
  rcases glue_multiTree_at_y_track x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 0)))
    hxyz1 htr1 hfx1' hfy1 hfz1 hE0_y hE0_x ht2 with
    ⟨x2, y2p, z2p, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  refine _a1 hd12 ⟨x2, y2p, z2p, ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2, hcard2]
    have hs_eq : (y0 + y1 - 4) + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le; omega
    rw [hs_eq]
  · rw [hfy2, hB_eq]; simp only [Multiset.singleton_add, Multiset.cons_add, add_assoc]
  · rw [hfz2, hC_eq]; simp only [Multiset.cons_add, Multiset.singleton_add]

private lemma edgeAt_of_coprime_or_empty {d1 w1 v1 a b : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1)
    (ha : a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1))
    (hb : b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1))
    (hcop : Nat.Coprime a b) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · exact hasMultiTreeEdgeAt_of_coprime hw1 hv1 hne hB0 hC0 hB1_ge2 hC1_ge2
        hBsum hCsum ha hb hcop

private lemma edgeAt_of_diff_one_or_empty {d1 w1 v1 : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hdiff : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  by_cases hB0 : B1 = 0
  · subst hB0
    have hC_ne : C1 ≠ 0 := by intro hC0; subst hC0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · by_cases hC0 : C1 = 0
    · subst hC0
      have hv_eq : v1 = d1 := by simpa using hCsum
      subst hv_eq
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
    · exact hasMultiTreeEdgeAt_of_diff_one hw1 hv1 hdiff hB0 hC0 hB1_ge2 hC1_ge2 hBsum hCsum

private lemma edgeAt_22_of_cross {B1 C1 : Multiset ℕ}
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hsum : B1.sum = C1.sum)
    (hcross : (2 ∈ B1 ∧ 3 ∈ C1) ∨ (3 ∈ B1 ∧ 2 ∈ C1)) :
    HasMultiTreeEdgeAt (2 + B1.sum) (2 ::ₘ B1) (2 ::ₘ C1) 2 2 := by
  have h1 : B1.card * 2 ≤ B1.sum := _a hB1_ge2
  have h2 : C1.card * 2 ≤ C1.sum := _a hC1_ge2
  rcases hcross with ⟨h2b, h3c⟩ | ⟨h3b, h2c⟩
  · set br := B1.erase 2
    set cr := C1.erase 3
    have hBeq : 2 ::ₘ br = B1 := Multiset.cons_erase h2b
    have hCeq : 3 ::ₘ cr = C1 := Multiset.cons_erase h3c
    have hBsum : 2 + br.sum = B1.sum := by
      simpa [Multiset.sum_cons] using congrArg Multiset.sum hBeq
    have hCsum : 3 + cr.sum = C1.sum := by
      simpa [Multiset.sum_cons] using congrArg Multiset.sum hCeq
    have hbr_ne : br ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero, add_zero] at hBsum; omega
    have hBcard : br.card + 1 = B1.card := by
      have := congrArg Multiset.card hBeq; simpa [Multiset.card_cons] using this
    have hCcard : cr.card + 1 = C1.card := by
      have := congrArg Multiset.card hCeq; simpa [Multiset.card_cons] using this
    have hmt := multiTree_edge_22_of_twos_odd (d := 2 + B1.sum) (m := 1) (b_rem := br) (c_rem := cr)
      hbr_ne
      (fun x hx => by have := hB1_ge2 x (Multiset.mem_of_mem_erase hx); omega)
      (fun y hy => by have := hC1_ge2 y (Multiset.mem_of_mem_erase hy); omega)
      (by clear * - hBsum; omega)
      (by clear * - hCsum hsum; omega)
      (by clear * - h1 h2 hsum hBcard hCcard; omega)
    simpa [Multiset.replicate_one, Multiset.singleton_add, hBeq, hCeq] using hmt
  · set br := B1.erase 3
    set cr := C1.erase 2
    have hBeq : 3 ::ₘ br = B1 := Multiset.cons_erase h3b
    have hCeq : 2 ::ₘ cr = C1 := Multiset.cons_erase h2c
    have hBsum : 3 + br.sum = B1.sum := by
      simpa [Multiset.sum_cons] using congrArg Multiset.sum hBeq
    have hCsum : 2 + cr.sum = C1.sum := by
      simpa [Multiset.sum_cons] using congrArg Multiset.sum hCeq
    have hcr_ne : cr ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero, add_zero] at hCsum; omega
    have hBcard : br.card + 1 = B1.card := by
      have := congrArg Multiset.card hBeq; simpa [Multiset.card_cons] using this
    have hCcard : cr.card + 1 = C1.card := by
      have := congrArg Multiset.card hCeq; simpa [Multiset.card_cons] using this
    have hmt := multiTree_edge_22_of_odd_twos (d := 2 + B1.sum) (m := 1) (b_rem := br) (c_rem := cr)
      hcr_ne
      (fun x hx => by have := hB1_ge2 x (Multiset.mem_of_mem_erase hx); omega)
      (fun y hy => by have := hC1_ge2 y (Multiset.mem_of_mem_erase hy); omega)
      (by clear * - hBsum; omega)
      (by clear * - hCsum hsum; omega)
      (by clear * - h1 h2 hsum hBcard hCcard; omega)
    simpa [Multiset.replicate_one, Multiset.singleton_add, hBeq, hCeq] using hmt

private lemma hasMultiTree_of_coprime {d a b : ℕ} {B1 C1 : Multiset ℕ}
    (hB_ne : B1 ≠ 0) (hC_ne : C1 ≠ 0)
    (hB_pos : ∀ x ∈ B1, 0 < x) (hC_pos : ∀ y ∈ C1, 0 < y)
    (hB_sum : B1.sum = d) (hC_sum : C1.sum = d)
    (hcard_le : B1.card + C1.card - 1 ≤ d)
    (ha : a ∈ B1 + C1) (hb : b ∈ B1 + C1) (hcop : Nat.Coprime a b) :
    HasMultiTree d B1 C1 := by
  have hg1 : (B1 + C1).gcd = 1 :=
    Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Multiset.gcd_dvd ha) (Multiset.gcd_dvd hb))
  refine universal_multiTree (B1.card + C1.card) rfl hB_ne hC_ne hB_pos hC_pos hB_sum hC_sum ?_
  rw [hg1, one_mul]; exact hcard_le

private lemma hasMultiTree_of_mem_one_left {B1 C1 : Multiset ℕ}
    (hC_ne : C1 ≠ 0) (hB_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hsum : 1 + B1.sum = C1.sum) :
    HasMultiTree C1.sum (1 ::ₘ B1) C1 := by
  have h1 : B1.card * 2 ≤ B1.sum := _a hB_ge2
  have h2 : C1.card * 2 ≤ C1.sum := _a hC_ge2
  refine hasMultiTree_of_coprime (a := 1) (b := 1) Multiset.cons_ne_zero hC_ne
    (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | h; exact Nat.one_pos; have := hB_ge2 x h; omega)
    (fun y hy => by have := hC_ge2 y hy; omega)
    (by rw [Multiset.sum_cons]; exact hsum) rfl
    (by rw [Multiset.card_cons]; clear * - h1 h2 hsum; omega)
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by decide)

private lemma hasMultiTree_of_mem_one_right {B1 C1 : Multiset ℕ}
    (hB_ne : B1 ≠ 0) (hB_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hsum : B1.sum = 1 + C1.sum) :
    HasMultiTree B1.sum B1 (1 ::ₘ C1) :=
  multiTree_symm (hasMultiTree_of_mem_one_left hB_ne hC_ge2 hB_ge2 hsum.symm)

private lemma edgeAt_of_v3_cond {d1 w1 v1 : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hcard : 1 ≤ B1.card + C1.card)
    (hBsum : w1 + B1.sum = d1) (hCsum : v1 + C1.sum = d1)
    (hcond : B1 = 0 ∨ C1 = 0 ∨ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = 1 ∨
      ∃ a b, a ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1) ∧
             b ∈ (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (B1 + C1) ∧ Nat.Coprime a b) :
    HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
  rcases hcond with rfl | rfl | h1 | ⟨a, b, ha, hb, hcop⟩
  · have hC_ne : C1 ≠ 0 := by intro h0; subst h0; simp at hcard
    have hw_eq : w1 = d1 := by simpa using hBsum
    subst hw_eq
    exact singleton_star_edgeAt hv1 hC_ne (fun y hy => by have := hC1_ge2 y hy; omega) hCsum
  · have hB_ne : B1 ≠ 0 := by intro h0; subst h0; simp at hcard
    have hv_eq : v1 = d1 := by simpa using hCsum
    subst hv_eq
    exact edgeAt_symm (singleton_star_edgeAt hw1 hB_ne (fun x hx => by have := hB1_ge2 x hx; omega) hBsum)
  · exact edgeAt_of_diff_one_or_empty hw1 hv1 h1 hB1_ge2 hC1_ge2 hcard hBsum hCsum
  · exact edgeAt_of_coprime_or_empty hw1 hv1 hne hB1_ge2 hC1_ge2 hcard hBsum hCsum ha hb hcop

private lemma v2_w3_dispatch {d p q s wg : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hwg : 4 ≤ wg)
    (hB_eq : B = wg ::ₘ (B1 + B2)) (hC_eq : C = 3 ::ₘ (C1 + C2))
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hlo : (-1 : ℤ) ≤ (C1.sum : ℤ) - (B1.sum : ℤ))
    (hhi : (C1.sum : ℤ) - (B1.sum : ℤ) ≤ (wg : ℤ) - 2)
    (htie1 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ 0 ∨ (2 ∈ B1 ∧ 3 ∈ C1) ∨ (3 ∈ B1 ∧ 2 ∈ C1))
    (htie2 : (C1.sum : ℤ) - (B1.sum : ℤ) ≠ (wg : ℤ) - 3 ∨ (2 ∈ B2 ∧ 3 ∈ C2) ∨ (3 ∈ B2 ∧ 2 ∈ C2))
    (hc1 : B1 = 0 ∨ C1 = 0 ∨ (C1.sum : ℤ) - (B1.sum : ℤ) ≤ 1 ∨
      ∃ a b, a ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)) ∧
             b ∈ ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)) ∧ Nat.Coprime a b)
    (hc2 : B2 = 0 ∨ C2 = 0 ∨ (wg : ℤ) - 4 ≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∨
      ∃ a b, a ∈ ((Int.natAbs (((wg : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)) ∧
             b ∈ ((Int.natAbs (((wg : ℤ) - 3) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)) ∧
             Nat.Coprime a b) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hsum_rel : wg + (B1.sum + B2.sum) = 3 + (C1.sum + C2.sum) := by
    have h1 : wg + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    have h2 : 3 + (C1.sum + C2.sum) = d := by
      simpa [hC_eq, Multiset.sum_cons, Multiset.sum_add] using hC_sum
    clear * - h1 h2; omega
  have hc1_pos : 1 ≤ B1.card + C1.card := by clear * - hp4 hcard1; omega
  have hc2_pos : 1 ≤ B2.card + C2.card := by clear * - hp4 hpq hcard2; omega
  set Δ : ℤ := (C1.sum : ℤ) - (B1.sum : ℤ) with hΔ_def
  by_cases hm1 : Δ = -1
  · have hbal1 : 1 + B1.sum = 2 + C1.sum := by clear * - hm1 hΔ_def; omega
    have hbal2 : (wg - 1) + B2.sum = 1 + C2.sum := by clear * - hsum_rel hbal1 hwg; omega
    have ht1 : HasMultiTreeEdgeAt (1 + B1.sum) (1 ::ₘ B1) (2 ::ₘ C1) 1 2 :=
      edgeAt_of_diff_one_or_empty (by decide) (by decide) (by decide) hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm
    have ht2 : HasMultiTreeEdgeAt ((wg - 1) + B2.sum) ((wg - 1) ::ₘ B2) (1 ::ₘ C2) (wg - 1) 1 := by
      refine edgeAt_of_v3_cond (by clear * - hwg; omega) (by decide) (by clear * - hwg; omega)
        hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
      have habs2 : Int.natAbs (((wg - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =
          Int.natAbs (((wg : ℤ) - 3) - Δ) := by clear * - hm1 hwg; omega
      rw [habs2]
      rcases hc2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h (by clear * - hm1 hwg; omega)
      · exact Or.inr (Or.inr (Or.inr h))
    exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hwg; omega) (by decide)
      hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
      (by decide) (by decide) (by clear * - hwg; omega) (by decide) ht1 ht2
  · by_cases h0 : Δ = 0
    · rcases htie1 with hne | hcr
      · exact absurd h0 hne
      · have hbal1 : 2 + B1.sum = 2 + C1.sum := by clear * - h0 hΔ_def; omega
        have hbal2 : (wg - 2) + B2.sum = 1 + C2.sum := by clear * - hsum_rel hbal1 hwg; omega
        have ht1 : HasMultiTreeEdgeAt (2 + B1.sum) (2 ::ₘ B1) (2 ::ₘ C1) 2 2 :=
          edgeAt_22_of_cross hB1_ge2 hC1_ge2 (by clear * - h0 hΔ_def; omega) hcr
        have ht2 : HasMultiTreeEdgeAt ((wg - 2) + B2.sum) ((wg - 2) ::ₘ B2) (1 ::ₘ C2) (wg - 2) 1 := by
          refine edgeAt_of_v3_cond (by clear * - hwg; omega) (by decide) (by clear * - hwg; omega)
            hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
          have habs2 : Int.natAbs (((wg - 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =
              Int.natAbs (((wg : ℤ) - 3) - Δ) := by clear * - h0 hwg; omega
          rw [habs2]
          rcases hc2 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl (by clear * - h h0 hwg; omega)))
          · exact Or.inr (Or.inr (Or.inr h))
        exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hwg; omega) (by decide)
          hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
          (by decide) (by decide) (by clear * - hwg; omega) (by decide) ht1 ht2
    · by_cases hwm2 : Δ = (wg : ℤ) - 2
      · have hbal1 : (wg - 1) + B1.sum = 1 + C1.sum := by clear * - hwm2 hΔ_def hwg; omega
        have hbal2 : 1 + B2.sum = 2 + C2.sum := by clear * - hsum_rel hbal1 hwg; omega
        have ht1 : HasMultiTreeEdgeAt ((wg - 1) + B1.sum) ((wg - 1) ::ₘ B1) (1 ::ₘ C1) (wg - 1) 1 := by
          refine edgeAt_of_v3_cond (by clear * - hwg; omega) (by decide) (by clear * - hwg; omega)
            hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
          have habs1 : Int.natAbs (((wg - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.natAbs Δ := by
            clear * - hwm2 hwg; omega
          rw [habs1]
          rcases hc1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h (by clear * - hwm2 hwg; omega)
          · exact Or.inr (Or.inr (Or.inr h))
        have ht2 : HasMultiTreeEdgeAt (1 + B2.sum) (1 ::ₘ B2) (2 ::ₘ C2) 1 2 :=
          edgeAt_of_diff_one_or_empty (by decide) (by decide) (by decide) hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm
        exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hwg; omega) (by decide)
          hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
          (by clear * - hwg; omega) (by decide) (by decide) (by decide) ht1 ht2
      · by_cases hwm3 : Δ = (wg : ℤ) - 3
        · rcases htie2 with hne | hcr
          · exact absurd hwm3 hne
          · have hbal1 : (wg - 2) + B1.sum = 1 + C1.sum := by clear * - hwm3 hΔ_def hwg; omega
            have hbal2 : 2 + B2.sum = 2 + C2.sum := by clear * - hsum_rel hbal1 hwg; omega
            have ht1 : HasMultiTreeEdgeAt ((wg - 2) + B1.sum) ((wg - 2) ::ₘ B1) (1 ::ₘ C1) (wg - 2) 1 := by
              refine edgeAt_of_v3_cond (by clear * - hwg; omega) (by decide) (by clear * - hwg; omega)
                hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
              have habs1 : Int.natAbs (((wg - 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.natAbs Δ := by
                clear * - hwm3 hwg; omega
              rw [habs1]
              rcases hc1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl (by clear * - h hwm3 hwg; omega)))
              · exact Or.inr (Or.inr (Or.inr h))
            have ht2 : HasMultiTreeEdgeAt (2 + B2.sum) (2 ::ₘ B2) (2 ::ₘ C2) 2 2 :=
              edgeAt_22_of_cross hB2_ge2 hC2_ge2 (by clear * - hbal2; omega) hcr
            exact glue_2edge_driver hd_eq hB_eq hC_eq (by clear * - hwg; omega) (by decide)
              hcard1 hcard2 hB_sum hbal1 hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2
              (by clear * - hwg; omega) (by decide) (by decide) (by decide) ht1 ht2
        · -- Interior: 1 ≤ Δ ≤ wg - 4 (so wg ≥ 5)
          have hΔ1 : 1 ≤ Δ := by clear * - hlo hm1 h0; omega
          have hΔhi : Δ ≤ (wg : ℤ) - 4 := by clear * - hhi hwm2 hwm3; omega
          set w1 : ℕ := Δ.toNat + 1
          set w2 : ℕ := wg - w1
          have hw_eq : w1 + w2 = wg := by dsimp only [w1, w2]; clear * - hΔ1 hΔhi hwg; omega
          have hbal1 : w1 + B1.sum = 1 + C1.sum := by dsimp only [w1]; clear * - hΔ1 hΔ_def; omega
          have hbal2 : w2 + B2.sum = 2 + C2.sum := by clear * - hsum_rel hw_eq hbal1; omega
          have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (1 ::ₘ C1) w1 1 := by
            refine edgeAt_of_v3_cond (by dsimp only [w1]; omega) (by decide) (by dsimp only [w1]; clear * - hΔ1; omega)
              hB1_ge2 hC1_ge2 hc1_pos rfl hbal1.symm ?_
            have habs1 : Int.natAbs ((w1 : ℤ) - ((1 : ℕ) : ℤ)) = Int.natAbs Δ := by
              dsimp only [w1]; clear * - hΔ1; omega
            rw [habs1]
            rcases hc1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ1; omega)))
            · exact Or.inr (Or.inr (Or.inr h))
          have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (2 ::ₘ C2) w2 2 := by
            refine edgeAt_of_v3_cond (by dsimp only [w1, w2]; clear * - hΔ1 hΔhi hwg; omega) (by decide)
              (by dsimp only [w1, w2]; clear * - hΔ1 hΔhi hwg; omega)
              hB2_ge2 hC2_ge2 hc2_pos rfl hbal2.symm ?_
            have habs2 : Int.natAbs ((w2 : ℤ) - ((2 : ℕ) : ℤ)) = Int.natAbs (((wg : ℤ) - 3) - Δ) := by
              dsimp only [w1, w2]; clear * - hΔ1 hΔhi hwg; omega
            rw [habs2]
            rcases hc2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (by clear * - h hΔ1 hΔhi hwg; omega)))
            · exact Or.inr (Or.inr (Or.inr h))
          exact glue_2edge_driver hd_eq hB_eq hC_eq hw_eq (by decide) hcard1 hcard2 hB_sum hbal1
            hB1_ge2 hC1_ge2 hB2_ge2 hC2_ge2 (by dsimp only [w1]; omega) (by decide)
            (by dsimp only [w1, w2]; clear * - hΔ1 hΔhi hwg; omega) (by decide) ht1 ht2

private lemma glue_c4_4trees_4_2s {d p q s m : ℕ} {B C : Multiset ℕ}
    (hpqs : p + q + s = d) (hm3 : 3 ≤ m)
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hp_mod : p % 5 = 2) (hpq_eq : p + q = 5 * m - 1)
    (hB_eq : B = 4 ::ₘ Multiset.replicate (3 * m - 2) 2)
    (hC_eq : C = Multiset.replicate (2 * m) 3)
    (hd_eq : d = 6 * m) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a : ℕ := (p - 7) / 5
  set b : ℕ := (q - 7) / 5
  have hp_val : p = 7 + 5 * a := by clear * - hp7 hp_mod; omega
  have hq_val : q = 7 + 5 * b := by clear * - hp7 hpq hp_mod hpq_eq hm3 hp_val; omega
  have hab_m : a + b + 3 = m := by clear * - hp_val hq_val hpq_eq; omega
  rcases c4_of_sum_eq (y0 := 2) (y1 := 2) (z0 := 2) (z1 := 2) (by decide) (by decide) (by decide) (by decide) rfl with
    ⟨x0, y0p, z0p, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0,
     hyE0, hyO1, hysc0, _, _, _, _, hzE0, hzO0, hzsc0, hzE1, _, _, hzd01, hx0, hxOsc, hxEsc⟩
  have hmt1 : HasMultiTree (6 * a + 4) (Multiset.replicate (3 * a + 2) 2)
      (1 ::ₘ Multiset.replicate (2 * a + 1) 3) := by
    have h1 := hasMultiTree_of_mem_one_right (B1 := Multiset.replicate (3 * a + 2) 2)
      (C1 := Multiset.replicate (2 * a + 1) 3)
      (by simp) (fun x hx => by rw [Multiset.mem_replicate] at hx; clear * - hx; omega)
      (fun y hy => by rw [Multiset.mem_replicate] at hy; clear * - hy; omega)
      (by simp [Multiset.sum_replicate]; clear * -; omega)
    exact multiTree_cast (by simp [Multiset.sum_replicate]; clear * -; omega) h1
  have hmt2 : HasMultiTree (6 * b + 4) (Multiset.replicate (3 * b + 2) 2)
      (1 ::ₘ Multiset.replicate (2 * b + 1) 3) := by
    have h1 := hasMultiTree_of_mem_one_right (B1 := Multiset.replicate (3 * b + 2) 2)
      (C1 := Multiset.replicate (2 * b + 1) 3)
      (by simp) (fun x hx => by rw [Multiset.mem_replicate] at hx; clear * - hx; omega)
      (fun y hy => by rw [Multiset.mem_replicate] at hy; clear * - hy; omega)
      (by simp [Multiset.sum_replicate]; clear * -; omega)
    exact multiTree_cast (by simp [Multiset.sum_replicate]; clear * -; omega) h1
  have hmt3 : HasMultiTree 3 (1 ::ₘ ({2} : Multiset ℕ)) ({3} : Multiset ℕ) := by
    have h1 := hasMultiTree_of_mem_one_left (B1 := ({2} : Multiset ℕ)) (C1 := ({3} : Multiset ℕ))
      (by simp) (fun x hx => by simp at hx; clear * - hx; omega)
      (fun y hy => by simp at hy; clear * - hy; omega) (by simp)
    exact multiTree_cast (by simp) h1
  have hfx0_sw : fullCycleType x0 = 2 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by simpa using hfx0
  rcases glue_multiTree_at_z_track x0 y0p z0p (uO 0) hxyz0 htr0 hfx0_sw hfy0 hfz0 hzO0 (hx0 0).1 hmt1 with
    ⟨x1, y1p, z1p, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, hz_oth1, _, hx_oth1, hx_same1, hx_pres1, hy_eq1, hy_sc1⟩
  have hcard1 : (Multiset.replicate (3 * a + 2) 2).card + (Multiset.replicate (2 * a + 1) 3).card = 5 * a + 3 := by
    simp; clear * -; omega
  have hfx1' : fullCycleType x1 = (5 * a + 5) ::ₘ 2 ::ₘ Multiset.replicate (a + 1) 1 := by
    rw [hfx1, hcard1, Multiset.cons_swap]
    have h1 : 2 + (5 * a + 3) = 5 * a + 5 := by clear * -; omega
    have h2 : 0 + (6 * a + 4 - (5 * a + 3)) = a + 1 := by clear * -; omega
    rw [h1, h2]
  have hfz1' : fullCycleType z1p = 2 ::ₘ (3 ::ₘ Multiset.replicate (2 * a + 1) 3) := by
    rw [hfz1]; simp only [Multiset.singleton_add, Multiset.cons_swap]
  let e1 : Fin (2 + 2 + (6 * a + 4)) := finSumFinEquiv (Sum.inl (uE 1))
  let o1 : Fin (2 + 2 + (6 * a + 4)) := finSumFinEquiv (Sum.inl (uO 1))
  let e0 : Fin (2 + 2 + (6 * a + 4)) := finSumFinEquiv (Sum.inl (uE 0))
  have hze1 : oL z1p e1 = 2 := by
    have hnot : ¬ z0p.SameCycle (uO 0) (uE 1) := fun h => hzd01 (hzsc0.trans h)
    exact (hz_oth1 (uE 1) hnot).trans hzE1
  have hxe1 : oL x1 (y1p e1) = 2 := by
    have hnot : ¬ x0.SameCycle (y0p (uO 0)) (y0p (uE 1)) := fun h =>
      (hx0 1).2.2 ((hxOsc.symm).trans h)
    exact (hx_oth1 (uE 1) hnot).1.trans (hx0 1).2.1
  rcases glue_multiTree_at_z_track x1 y1p z1p e1 hxyz1 htr1 hfx1' hfy1 hfz1' hze1 hxe1 hmt2 with
    ⟨x2, y2p, z2p, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, hx_oth2, hx_same2, _, hy_eq2, hy_sc2⟩
  have hcard2 : (Multiset.replicate (3 * b + 2) 2).card + (Multiset.replicate (2 * b + 1) 3).card = 5 * b + 3 := by
    simp; clear * -; omega
  have hfx2' : fullCycleType x2 = (5 * b + 5) ::ₘ (5 * a + 5) ::ₘ Multiset.replicate (a + b + 2) 1 := by
    rw [hfx2, hcard2, Multiset.cons_swap]
    have h1 : 2 + (5 * b + 3) = 5 * b + 5 := by clear * -; omega
    have h2 : a + 1 + (6 * b + 4 - (5 * b + 3)) = a + b + 2 := by clear * -; omega
    rw [h1, h2]
  have hfy2' : fullCycleType y2p = 2 ::ₘ (2 ::ₘ (Multiset.replicate (3 * a + 2) 2 + Multiset.replicate (3 * b + 2) 2)) := by
    rw [hfy2]; simp only [Multiset.cons_add, Multiset.singleton_add]
  let o1_2 : Fin (2 + 2 + (6 * a + 4) + (6 * b + 4)) := finSumFinEquiv (Sum.inl o1)
  let e0_2 : Fin (2 + 2 + (6 * a + 4) + (6 * b + 4)) := finSumFinEquiv (Sum.inl e0)
  have hyo1_2 : oL y2p o1_2 = 2 := (hy_eq2 o1).trans ((hy_eq1 (uO 1)).trans hyO1)
  have hysc_2 : y2p.SameCycle o1_2 e0_2 := (hy_sc2 o1 e0).mpr ((hy_sc1 (uO 1) (uE 0)).mpr hysc0.symm)
  have hnot1 : ¬ x1.SameCycle (y1p e1) (y1p o1) := by
    have hsc_o1 : x1.SameCycle (y1p (finSumFinEquiv (Sum.inl (uO 0)))) (y1p o1) :=
      (hx_same1 (uO 1) hxOsc).2
    have hnot_e1 : ¬ x1.SameCycle (y1p (finSumFinEquiv (Sum.inl (uO 0)))) (y1p e1) :=
      (hx_oth1 (uE 1) (fun h => (hx0 1).2.2 (hxOsc.symm.trans h))).2
    exact fun h => hnot_e1 (hsc_o1.trans h.symm)
  have hxo1_2 : oL x2 (y2p o1_2) = 5 * a + 5 := by
    have h1 := (hx_same1 (uO 1) hxOsc).1
    rw [hcard1, show 2 + (5 * a + 3) = 5 * a + 5 by clear * -; omega] at h1
    exact (hx_oth2 o1 hnot1).1.trans h1
  have hsc_e0 : x1.SameCycle (y1p e1) (y1p e0) := hx_pres1 (uE 1) (uE 0) hxEsc.symm
  have hxe0_2 : oL x2 (y2p e0_2) = 5 * b + 5 := by
    have h1 := (hx_same2 e0 hsc_e0).1
    rw [hcard2, show 2 + (5 * b + 3) = 5 * b + 5 by clear * -; omega] at h1; exact h1
  have hnot2 : ¬ x2.SameCycle (y2p o1_2) (y2p e0_2) := fun h =>
    (hx_oth2 o1 hnot1).2 ((hx_same2 e0 hsc_e0).2.trans h.symm)
  rcases glue_multiTree_at_y_track x2 y2p z2p o1_2 hxyz2 htr2 hfx2' hfy2' hfz2 hyo1_2 hxo1_2 hmt3 with
    ⟨x3, y3p, z3p, hfx3, hfy3, hfz3, hxyz3, htr3, _, _, _, hy_same3, hx_oth3, _, _, _, _⟩
  have hcard3 : ({2} : Multiset ℕ).card + ({3} : Multiset ℕ).card = 2 := by decide
  have hfx3' : fullCycleType x3 = (5 * a + 7) ::ₘ (5 * b + 5) ::ₘ Multiset.replicate (a + b + 3) 1 := by
    rw [hfx3, hcard3, Multiset.cons_swap]
  have hye0_3 : oL y3p (finSumFinEquiv (Sum.inl e0_2)) = 3 := hy_same3 e0_2 hysc_2
  have hxe0_3 : oL x3 (y3p (finSumFinEquiv (Sum.inl e0_2))) = 5 * b + 5 :=
    (hx_oth3 e0_2 hnot2).1.trans hxe0_2
  rcases glue_multiTree_at_y_track x3 y3p z3p (finSumFinEquiv (Sum.inl e0_2))
      hxyz3 htr3 hfx3' hfy3 hfz3 hye0_3 hxe0_3 hmt3 with
    ⟨x4, y4p, z4p, hfx4, hfy4, hfz4, hxyz4, htr4, _, _, _, _, _, _, _, _, _⟩
  have hd_eq4 : 2 + 2 + (6 * a + 4) + (6 * b + 4) + 3 + 3 = d := by
    clear * - hd_eq hab_m; omega
  refine _a1 hd_eq4 ⟨x4, y4p, z4p, ?_, ?_, ?_, hxyz4, htr4⟩
  · rw [hfx4, hcard3]
    have h1 : 5 * a + 7 = p := by clear * - hp_val; omega
    have h2 : 5 * b + 5 + 2 = q := by clear * - hq_val; omega
    have h3 : a + b + 3 + (3 - 2) = s := by clear * - hpqs hpq_eq hd_eq hab_m; omega
    rw [h1, h2, h3]
  · rw [hfy4, hB_eq]
    have hr : 3 * m - 2 = 1 + (3 * a + 2) + (3 * b + 2) + 1 + 1 := by clear * - hab_m; omega
    rw [hr]
    simp only [show 2 + 1 + 1 = 4 by decide, Multiset.cons_add, Multiset.singleton_add,
      Multiset.replicate_add, Multiset.replicate_one]
  · rw [hfz4, hC_eq]
    have hr : 2 * m = 1 + 1 + (2 * a + 1) + (2 * b + 1) + 1 + 1 := by clear * - hab_m; omega
    rw [hr]
    simp only [show 2 + 1 = 3 by decide, Multiset.cons_add, Multiset.singleton_add,
      Multiset.replicate_add, Multiset.replicate_one]

private lemma w4_c4_same_y_11 {d p q s y1 z0 z1 : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1) (hsum0 : 2 + y1 = z0 + z1)
    (hpqs : p + q + s = d) (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hB_eq : B = 4 ::ₘ y1 ::ₘ (B1 + B2)) (hC_eq : C = z0 ::ₘ z1 ::ₘ (C1 + C2))
    (hcard1 : 2 + (B1.card + C1.card) = p) (hcard2 : 2 + (B2.card + C2.card) = q)
    (hbal1 : 1 + B1.sum = C1.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx))))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx))))
  have hC1_ge2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy))))
  have hC2_ge2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
  have hbal2 : 1 + B2.sum = C2.sum := by
    have hb : 4 + (y1 + (B1.sum + B2.sum)) = d := by
      have h := congrArg Multiset.sum hB_eq; simpa [hB_sum, Multiset.sum_cons, Multiset.sum_add] using h.symm
    have hc : z0 + (z1 + (C1.sum + C2.sum)) = d := by
      have h := congrArg Multiset.sum hC_eq; simpa [hC_sum, Multiset.sum_cons, Multiset.sum_add] using h.symm
    clear * - hb hc hsum0 hbal1; omega
  have hC1_ne : C1 ≠ 0 := by intro h0; subst h0; simp at hbal1
  have hC2_ne : C2 ≠ 0 := by intro h0; subst h0; simp at hbal2
  have hd12 : 2 + y1 + C1.sum + C2.sum = d := by
    have hc : z0 + (z1 + (C1.sum + C2.sum)) = d := by
      have h := congrArg Multiset.sum hC_eq; simpa [hC_sum, Multiset.sum_cons, Multiset.sum_add] using h.symm
    clear * - hc hsum0; omega
  have h1_le : B1.card + C1.card ≤ C1.sum := by
    have h1 := _a hB1_ge2
    have h2 := _a hC1_ge2
    clear * - h1 h2 hbal1; omega
  have h2_le : B2.card + C2.card ≤ C2.sum := by
    have h1 := _a hB2_ge2
    have h2 := _a hC2_ge2
    clear * - h1 h2 hbal2; omega
  exact glue_c4_same_y (y0 := 2) (y1 := y1) (z0 := z0) (z1 := z1) (w1 := 1) (w2 := 1)
    (d1 := C1.sum) (d2 := C2.sum) (by decide) hy1 hz0 hz1 hsum0 hpqs hd12 hB_eq hC_eq
    hcard1 hcard2 h1_le h2_le
    (hasMultiTree_of_mem_one_left hC1_ne hB1_ge2 hC1_ge2 hbal1)
    (hasMultiTree_of_mem_one_left hC2_ne hB2_ge2 hC2_ge2 hbal2)

/-- Helper: `_c5 Lb (k0 + 1) - ch_H3__x Lb k0 ≤ Lb_max` and `_c5 Lc jc - ch_H3__x Lc (jc - 1) ≤ 3`
    for sorted lists bounded above. -/

private lemma minSum_succ_sub_maxSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k M : ℕ} (hk : k + 1 ≤ L.length) (hM : ∀ x ∈ L, x ≤ M) :
    (_c5 L (k + 1) : ℤ) - (ch_H3__x L k : ℤ) ≤ M := by
  have hle : _c5 L k ≤ ch_H3__x L k := minSum_le_maxSum hsort (by omega)
  have h1 : _c5 L (k + 1) = _c5 L k + L[k]'(by omega) := by
    simp only [_c5, List.take_add_one, List.getElem?_eq_getElem (by omega : k < L.length),
      Option.toList_some, List.sum_append, List.sum_singleton]
  have hLk : L[k]'(by omega) ≤ M := hM _ (List.getElem_mem (by omega))
  clear * - hle h1 hLk; omega

/-- Helper: if `_c5 L (k + 1) - ch_H3__x L k = M` where `∀ x ∈ L, x ≤ M` (`k + 1 ≤ L.length`),
    then `L[k] = M` AND `_c5 L k = ch_H3__x L k`! -/

private lemma minSum_succ_sub_maxSum_eq {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k M : ℕ} (hk : k + 1 ≤ L.length) (hM : ∀ x ∈ L, x ≤ M)
    (heq : (_c5 L (k + 1) : ℤ) - (ch_H3__x L k : ℤ) = M) :
    L[k]'(by omega) = M ∧ _c5 L k = ch_H3__x L k := by
  have hle : _c5 L k ≤ ch_H3__x L k := minSum_le_maxSum hsort (by omega)
  have h1 : _c5 L (k + 1) = _c5 L k + L[k]'(by omega) := by
    simp only [_c5, List.take_add_one, List.getElem?_eq_getElem (by omega : k < L.length),
      Option.toList_some, List.sum_append, List.sum_singleton]
  have hLk : L[k]'(by omega) ≤ M := hM _ (List.getElem_mem (by omega))
  exact ⟨by clear * - hle h1 hLk heq; omega, by clear * - hle h1 hLk heq; omega⟩

/-- Helper: if a sorted list `L` has `_c5 L k = ch_H3__x L k` with `1 ≤ k` and `k < L.length`,
    then ALL elements of `L` are equal to `L[0]` (and `L[k]`)! -/

private lemma sorted_all_eq_of_minSum_eq_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < L.length) (heq : _c5 L k = ch_H3__x L k) :
    ∀ x ∈ L, x = L[k]'hk_lt := by
  have hmono : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i]'hi ≤ L[j]'hj := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  have h_le_last : ∀ i (hi : i < L.length), L[i]'hi ≤ L[L.length - 1]'(by omega) :=
    fun i hi => hmono i (L.length - 1) hi (by omega) (by omega)
  have h0_le : ∀ i (hi : i < L.length), L[0]'(by omega) ≤ L[i]'hi :=
    fun i hi => hmono 0 i (by omega) hi (Nat.zero_le _)
  -- Proof that L[0] = L[L.length - 1]: if L[0] < L[L.length - 1], then _c5 L k < ch_H3__x L k!
  have h0_eq_last : L[0]'(by omega) = L[L.length - 1]'(by omega) := by
    have hmin_eq : _c5 L k = ∑ i : Fin k, L[i.val]'(by omega) := by
      dsimp only [_c5]
      have hof : List.ofFn (fun i : Fin k => L[i.val]'(by omega)) = L.take k := by
        apply List.ext_getElem
        · simp [List.length_take, Nat.min_eq_left (by omega : k ≤ L.length)]
        · intro idx h1 h2; simp [List.getElem_take]
      exact (congrArg List.sum hof.symm).trans List.sum_ofFn
    have hmax_eq : ch_H3__x L k = ∑ i : Fin k, L[L.length - k + i.val]'(by omega) := by
      dsimp only [ch_H3__x]
      have hof : List.ofFn (fun i : Fin k => L[L.length - k + i.val]'(by omega)) = L.drop (L.length - k) := by
        apply List.ext_getElem
        · simp [List.length_drop]; omega
        · intro idx h1 h2; simp [List.getElem_drop]
      exact (congrArg List.sum hof.symm).trans List.sum_ofFn
    have hall_i : ∀ i : Fin k, L[i.val]'(by omega) = L[L.length - k + i.val]'(by omega) := by
      have hsum : ∑ i ∈ (Finset.univ : Finset (Fin k)), L[i.val]'(by omega) =
          ∑ i ∈ (Finset.univ : Finset (Fin k)), L[L.length - k + i.val]'(by omega) := by
        rw [← hmin_eq, ← hmax_eq, heq]
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), L[i.val]'(by omega) ≤ L[L.length - k + i.val]'(by omega) :=
        fun i _ => hmono i.val (L.length - k + i.val) (by omega) (by omega) (by omega)
      exact fun i => (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
    have hlast_eq : L[k - 1]'(by omega) = L[L.length - 1]'(by omega) := by
      have h := hall_i ⟨k - 1, by omega⟩
      have hidx : L.length - k + (k - 1) = L.length - 1 := by omega
      simpa [hidx] using h
    by_cases hkm : k - 1 ≤ L.length - k
    · have h0 := hall_i ⟨0, by omega⟩
      have h1 := hmono 0 (k - 1) (by omega) (by omega) (Nat.zero_le _)
      have h2 := hmono (k - 1) (L.length - k) (by omega) (by omega) hkm
      simp only [add_zero] at h0
      clear * - h0 h1 h2 hlast_eq; omega
    · have hconst : ∀ j (hj : j ≤ k - 1), L[j]'(by omega) = L[0]'(by omega) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have h1 := hmono j (j + 1) (by omega) (by omega) (by omega)
          have h2 := hmono (j + 1) (L.length - k + j) (by omega) (by omega) (by omega)
          have h3 := hall_i ⟨j, by omega⟩
          simp only at h3
          clear * - hprev h1 h2 h3; omega
      rw [← hlast_eq, hconst (k - 1) le_rfl]
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
  have h1 := h0_le idx hidx
  have h2 := h_le_last idx hidx
  have h3 := h0_le k hk_lt
  have h4 := h_le_last k hk_lt
  clear * - h1 h2 h3 h4 h0_eq_last; omega

private lemma w4_two_cross_bounds {d p q : ℕ} {B C : Multiset ℕ} {Lb Lc : List ℕ} {x1 y1 x2 y2 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (_hLb_sort : Lb.Pairwise (· ≤ ·)) (_hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = 4 ::ₘ x1 ::ₘ x2 ::ₘ (Lb : Multiset ℕ))
    (hC_eq : C = 3 ::ₘ y1 ::ₘ y2 ::ₘ (Lc : Multiset ℕ))
    (hd1 : (y1 : ℤ) - (x1 : ℤ) = 1 ∨ (y1 : ℤ) - (x1 : ℤ) = -1)
    (hd2 : (y2 : ℤ) - (x2 : ℤ) = 1 ∨ (y2 : ℤ) - (x2 : ℤ) = -1) :
    p - 3 ≤ Lb.length + Lc.length ∧
    (-1 : ℤ) ≤ ((y1 : ℤ) - (x1 : ℤ)) + (ch_H3__x Lc ((p - 3) - ((p - 3) - Lc.length)) : ℤ) -
      (_c5 Lb ((p - 3) - Lc.length) : ℤ) ∧
    ((y1 : ℤ) - (x1 : ℤ)) + (_c5 Lc ((p - 3) - min Lb.length (p - 3)) : ℤ) -
      (ch_H3__x Lb (min Lb.length (p - 3)) : ℤ) ≤ 2 := by
  have hlen : Lb.length + Lc.length = (p - 3) + (q - 3) := by
    have hBc : B.card = Lb.length + 1 + 1 + 1 := by
      have h := congrArg Multiset.card hB_eq; simpa [Multiset.card_cons] using h
    have hCc : C.card = Lc.length + 1 + 1 + 1 := by
      have h := congrArg Multiset.card hC_eq; simpa [Multiset.card_cons] using h
    clear * - hBc hCc hBC_pq hp4 hpq; omega
  have hsum : 4 + x1 + x2 + Lb.sum = 3 + y1 + y2 + Lc.sum := by
    have hBs : 4 + (x1 + (x2 + Lb.sum)) = d := by
      have h := congrArg Multiset.sum hB_eq; simpa [hB_sum, Multiset.sum_cons] using h.symm
    have hCs : 3 + (y1 + (y2 + Lc.sum)) = d := by
      have h := congrArg Multiset.sum hC_eq; simpa [hC_sum, Multiset.sum_cons] using h.symm
    clear * - hBs hCs; omega
  refine ⟨by clear * - hlen; omega, ?_, ?_⟩
  · by_cases hf : p - 3 ≤ Lc.length
    · have hsub : (p - 3) - ((p - 3) - Lc.length) = p - 3 := by omega
      have h0 : (p - 3) - Lc.length = 0 := by omega
      rw [hsub, h0]; simp only [_c5, List.take_zero, List.sum_nil]
      have hge := ch_H3__L hLc_ge2 (k := p - 3) hf
      clear * - hd1 hge hp4; omega
    · have hsub : (p - 3) - ((p - 3) - Lc.length) = Lc.length := by omega
      rw [hsub]; simp only [ch_H3__x, Nat.sub_self, List.drop_zero]
      have hc := ch_H3__D Lb (k := (p - 3) - Lc.length) (by clear * - hlen hf hp4 hpq; omega)
      have hrem : Lb.length - ((p - 3) - Lc.length) = q - 3 := by clear * - hlen hf hp4 hpq; omega
      rw [hrem] at hc
      have hge := ch_H3__L hLb_ge2 (k := q - 3) (by clear * - hlen hf hp4 hpq; omega)
      clear * - hc hsum hge hd1 hd2 hp4 hpq; omega
  · by_cases hf : Lb.length ≤ p - 3
    · have hm : min Lb.length (p - 3) = Lb.length := Nat.min_eq_left hf
      rw [hm]; simp only [ch_H3__x, Nat.sub_self, List.drop_zero]
      have hc := ch_H3__D Lc (k := (p - 3) - Lb.length) (by clear * - hlen hf hp4 hpq; omega)
      have hrem : Lc.length - ((p - 3) - Lb.length) = q - 3 := by clear * - hlen hf hp4 hpq; omega
      rw [hrem] at hc
      have hge := ch_H3__L hLc_ge2 (k := q - 3) (by clear * - hlen hf hp4 hpq; omega)
      clear * - hc hsum hge hd1 hd2 hp4 hpq; omega
    · have hm : min Lb.length (p - 3) = p - 3 := Nat.min_eq_right (by omega)
      have h0 : (p - 3) - (p - 3) = 0 := Nat.sub_self _
      rw [hm, h0]; simp only [_c5, List.take_zero, List.sum_nil]
      have hge := ch_H3__L hLb_ge2 (k := p - 3) (by omega)
      clear * - hd1 hge hp4; omega

private lemma w4_two_cross_finish {d p q s x1 y1 x2 y2 : ℕ} {B C B1f B2f C1f C2f : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hp1 : (x1 = 2 ∧ y1 = 3) ∨ (x1 = 3 ∧ y1 = 2))
    (hp2 : (x2 = 2 ∧ y2 = 3) ∨ (x2 = 3 ∧ y2 = 2))
    (hBs : B = 4 ::ₘ x1 ::ₘ x2 ::ₘ (B1f + B2f))
    (hCs : C = 3 ::ₘ y1 ::ₘ y2 ::ₘ (C1f + C2f))
    (hfc : B1f.card + C1f.card = p - 3)
    (hlo : (-1 : ℤ) ≤ ((y1 : ℤ) - (x1 : ℤ)) + (C1f.sum : ℤ) - (B1f.sum : ℤ))
    (hhi : ((y1 : ℤ) - (x1 : ℤ)) + (C1f.sum : ℤ) - (B1f.sum : ℤ) ≤ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let B1 := x1 ::ₘ B1f; let B2 := x2 ::ₘ B2f
  let C1 := y1 ::ₘ C1f; let C2 := y2 ::ₘ C2f
  have hB_sp : B = 4 ::ₘ (B1 + B2) := by
    rw [hBs]; dsimp only [B1, B2]; simp only [← Multiset.singleton_add]; abel
  have hC_sp : C = 3 ::ₘ (C1 + C2) := by
    rw [hCs]; dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
  have hcard1 : B1.card + C1.card + 1 = p := by
    dsimp only [B1, C1]; simp only [Multiset.card_cons]; clear * - hfc hp4; omega
  have hcard2 : B2.card + C2.card + 1 = q := by
    have hBc : B.card = B1.card + B2.card + 1 := by
      have h := congrArg Multiset.card hB_sp; simpa [Multiset.card_cons, Multiset.card_add] using h
    have hCc : C.card = C1.card + C2.card + 1 := by
      have h := congrArg Multiset.card hC_sp; simpa [Multiset.card_cons, Multiset.card_add] using h
    clear * - hBc hCc hBC_pq hcard1; omega
  have hΔ : (C1.sum : ℤ) - (B1.sum : ℤ) = ((y1 : ℤ) - (x1 : ℤ)) + (C1f.sum : ℤ) - (B1f.sum : ℤ) := by
    dsimp only [B1, C1]; simp only [Multiset.sum_cons]; push_cast; ring
  refine v2_w3_dispatch hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp hC_sp
    hcard1 hcard2 (by rw [hΔ]; exact hlo) (by rw [hΔ]; exact hhi) ?_ ?_ ?_ ?_
  · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)
    · exact Or.inr (Or.inr ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)
  · rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)
    · exact Or.inr (Or.inr ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨2, 3, ?_, ?_, by decide⟩))
    · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  · refine Or.inr (Or.inr (Or.inr ⟨2, 3, ?_, ?_, by decide⟩))
    · rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    · rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))

private lemma w4_two_cross_mix {d p q s b4 b3 b2 c3 c2 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (hC_ge2 : ∀ y ∈ C, 2 ≤ y) (hC_le3 : ∀ y ∈ C, y ≤ 3)
    (hB_eq : B = Multiset.replicate b4 4 + Multiset.replicate b3 3 + Multiset.replicate b2 2)
    (hC_eq : C = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hb4 : 1 ≤ b4) (hb3_1 : 1 ≤ b3) (hb2_1 : 1 ≤ b2) (hc3_2 : 2 ≤ c3) (hc2_1 : 1 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let Bfree := Multiset.replicate (b4 - 1) 4 + Multiset.replicate (b3 - 1) 3 + Multiset.replicate (b2 - 1) 2
  let Cfree := Multiset.replicate (c3 - 2) 3 + Multiset.replicate (c2 - 1) 2
  let Lb := Bfree.sort (· ≤ ·); let Lc := Cfree.sort (· ≤ ·)
  have hLb_ms : (Lb : Multiset ℕ) = Bfree := Multiset.sort_eq _ _
  have hLc_ms : (Lc : Multiset ℕ) = Cfree := Multiset.sort_eq _ _
  have hB_sp : B = 4 ::ₘ 2 ::ₘ 3 ::ₘ (Lb : Multiset ℕ) := by
    rw [hB_eq, hLb_ms]; dsimp only [Bfree]
    have h4 : b4 = 1 + (b4 - 1) := by clear * - hb4; omega
    have h3 : b3 = 1 + (b3 - 1) := by clear * - hb3_1; omega
    have h2 : b2 = 1 + (b2 - 1) := by clear * - hb2_1; omega
    conv_lhs => rw [h4, h3, h2]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = 3 ::ₘ 3 ::ₘ 2 ::ₘ (Lc : Multiset ℕ) := by
    rw [hC_eq, hLc_ms]; dsimp only [Cfree]
    have h3 : c3 = 1 + 1 + (c3 - 2) := by clear * - hc3_2; omega
    have h2 : c2 = 1 + (c2 - 1) := by clear * - hc2_1; omega
    conv_lhs => rw [h3, h2]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 4 := fun x hx => by
    have hm : x ∈ B := by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
    exact ⟨hB_ge2 x hm, hB_le4 x hm⟩
  have hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3 := fun y hy => by
    have hm : y ∈ C := by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
    exact ⟨hC_ge2 y hm, hC_le3 y hm⟩
  have hGb : ch_H3__ac 2 Lb := ch_H3__J (lo := 2) (hi := 4)
    (fun x hx => (hLb_bd x hx).1) (fun x hx => (hLb_bd x hx).2)
  have hGc : ch_H3__ac 1 Lc := ch_H3__J (lo := 2) (hi := 3)
    (fun y hy => (hLc_bd y hy).1) (fun y hy => (hLc_bd y hy).2)
  have hbd := w4_two_cross_bounds hp4 hpq hB_sum hC_sum hBC_pq
    (fun x hx => (hLb_bd x hx).1) (fun y hy => (hLc_bd y hy).1)
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) hB_sp hC_sp (Or.inl rfl) (Or.inr rfl)
  rcases ch_H3__a3 Lb Lc (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
      hGb hGc (f_free := p - 3) (dres := 1) (A := -1) (B := 2)
      (by decide) (by decide) (by decide) hbd.1 hbd.2.1 hbd.2.2 with
    ⟨B1f, B2f, C1f, C2f, hBe, hCe, hfc, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_hi, hL_gt, hU_lt⟩
  · exact w4_two_cross_finish hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by rw [hB_sp, ← hBe]) (by rw [hC_sp, ← hCe]) hfc hlo hhi
  · set jc := (p - 3) - k0 with hjc_def
    have hk0_le : k0 ≤ Lb.length := by clear * - hk0_hi; omega
    have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hjc_def; omega
    have hjc_pos : 1 ≤ jc := by clear * - hk0_hi hjc_def; omega
    by_cases hL4 : 1 + (_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) ≤ 4
    · have hsb := ch_H3__bI Lb k0 hk0_le
      have hsc := _ar Lc jc hjc_le
      have hB_sw : B = 4 ::ₘ 3 ::ₘ 2 ::ₘ (((Lb.drop (Lb.length - k0) : List ℕ) : Multiset ℕ) + ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ)) := by
        rw [hB_sp, ← hsb.1, Multiset.cons_swap 2 3]
      have hC_sw : C = 3 ::ₘ 2 ::ₘ 3 ::ₘ (((Lc.take jc : List ℕ) : Multiset ℕ) + ((Lc.drop jc : List ℕ) : Multiset ℕ)) := by
        rw [hC_sp, ← hsc.1, Multiset.cons_swap 3 2]
      exact w4_two_cross_finish hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
        (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hB_sw hC_sw
        (by rw [hsb.2.1, hsc.2.1]; clear * - hjc_def hk0_hi; omega)
        (by rw [hsb.2.2, hsc.2.2]; clear * - hL_gt; omega)
        (by rw [hsb.2.2, hsc.2.2]; clear * - hL4; omega)
    · have hb_step := minSum_succ_sub_maxSum_le (L := Lb) (Multiset.pairwise_sort _ _) (k := k0) (M := 4)
        (by clear * - hk0_hi; omega) (fun x hx => (hLb_bd x hx).2)
      have hc_step := minSum_succ_sub_maxSum_le (L := Lc) (Multiset.pairwise_sort _ _) (k := jc - 1) (M := 3)
        (by clear * - hjc_pos hjc_le; omega) (fun y hy => (hLc_bd y hy).2)
      have hjc_s : (p - 3) - (k0 + 1) = jc - 1 := by clear * - hjc_def hk0_hi; omega
      rw [hjc_s] at hU_lt
      have hL5 : (_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) = 4 := by
        have h1 : (jc - 1) + 1 = jc := by clear * - hjc_pos; omega
        rw [h1] at hc_step
        clear * - hL4 hU_lt hb_step hc_step; omega
      have hsb := ch_H3__bI Lb k0 hk0_le
      have hsc := _ar Lc jc hjc_le
      let B1 : Multiset ℕ := 2 ::ₘ 3 ::ₘ ((Lb.drop (Lb.length - k0) : List ℕ) : Multiset ℕ)
      let B2 : Multiset ℕ := ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ)
      let C1 : Multiset ℕ := ((Lc.take jc : List ℕ) : Multiset ℕ)
      let C2 : Multiset ℕ := 3 ::ₘ 2 ::ₘ ((Lc.drop jc : List ℕ) : Multiset ℕ)
      have hB_sp' : B = 4 ::ₘ (B1 + B2) := by
        rw [hB_sp, ← hsb.1]; dsimp only [B1, B2]; simp only [Multiset.cons_add]
      have hC_sp' : C = 3 ::ₘ (C1 + C2) := by
        rw [hC_sp, ← hsc.1]; dsimp only [C1, C2]; simp only [Multiset.add_cons]
      have hcard1 : B1.card + C1.card + 1 = p := by
        dsimp only [B1, C1]; rw [Multiset.card_cons, Multiset.card_cons, hsb.2.1, hsc.2.1]
        clear * - hjc_def hk0_hi hp4; omega
      have hcard2 : B2.card + C2.card + 1 = q := by
        have hBc : B.card = B1.card + B2.card + 1 := by
          have h := congrArg Multiset.card hB_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
        have hCc : C.card = C1.card + C2.card + 1 := by
          have h := congrArg Multiset.card hC_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
        clear * - hBc hCc hBC_pq hcard1; omega
      have hΔm1 : (C1.sum : ℤ) - (B1.sum : ℤ) = -1 := by
        dsimp only [B1, C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hsb.2.2, hsc.2.2]
        clear * - hL5; omega
      exact v2_w3_dispatch (wg := 4) (B1 := B1) (B2 := B2) (C1 := C1) (C2 := C2)
        hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp' hC_sp'
        hcard1 hcard2 (by rw [hΔm1]) (by rw [hΔm1]; decide)
        (Or.inl (by rw [hΔm1]; decide)) (Or.inl (by rw [hΔm1]; decide))
        (Or.inr (Or.inr (Or.inl (by rw [hΔm1]; decide))))
        (Or.inr (Or.inr (Or.inr ⟨2, 3,
          Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))),
          Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))),
          by decide⟩)))

private lemma w4_two_cross_23_23 {d p q s b4 b3 b2 c3 c2 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (hC_ge2 : ∀ y ∈ C, 2 ≤ y) (hC_le3 : ∀ y ∈ C, y ≤ 3)
    (hB_eq : B = Multiset.replicate b4 4 + Multiset.replicate b3 3 + Multiset.replicate b2 2)
    (hC_eq : C = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hBcard : B.card = b4 + b3 + b2) (hCcard : C.card = c3 + c2)
    (hdB : 4 * b4 + 3 * b3 + 2 * b2 = d) (hdC : 3 * c3 + 2 * c2 = d)
    (hb4 : 1 ≤ b4) (hb2_2 : 2 ≤ b2) (hc3_3 : 3 ≤ c3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let Bfree := Multiset.replicate (b4 - 1) 4 + Multiset.replicate b3 3 + Multiset.replicate (b2 - 2) 2
  let Cfree := Multiset.replicate (c3 - 3) 3 + Multiset.replicate c2 2
  let Lb := Bfree.sort (· ≤ ·); let Lc := Cfree.sort (· ≤ ·)
  have hLb_ms : (Lb : Multiset ℕ) = Bfree := Multiset.sort_eq _ _
  have hLc_ms : (Lc : Multiset ℕ) = Cfree := Multiset.sort_eq _ _
  have hB_sp : B = 4 ::ₘ 2 ::ₘ 2 ::ₘ (Lb : Multiset ℕ) := by
    rw [hB_eq, hLb_ms]; dsimp only [Bfree]
    have h4 : b4 = 1 + (b4 - 1) := by clear * - hb4; omega
    have h2 : b2 = 1 + 1 + (b2 - 2) := by clear * - hb2_2; omega
    conv_lhs => rw [h4, h2]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ) := by
    rw [hC_eq, hLc_ms]; dsimp only [Cfree]
    have h3 : c3 = 1 + 1 + 1 + (c3 - 3) := by clear * - hc3_3; omega
    conv_lhs => rw [h3]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 4 := fun x hx => by
    have hm : x ∈ B := by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
    exact ⟨hB_ge2 x hm, hB_le4 x hm⟩
  have hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3 := fun y hy => by
    have hm : y ∈ C := by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
    exact ⟨hC_ge2 y hm, hC_le3 y hm⟩
  have hGb : ch_H3__ac 2 Lb := ch_H3__J (lo := 2) (hi := 4)
    (fun x hx => (hLb_bd x hx).1) (fun x hx => (hLb_bd x hx).2)
  have hGc : ch_H3__ac 1 Lc := ch_H3__J (lo := 2) (hi := 3)
    (fun y hy => (hLc_bd y hy).1) (fun y hy => (hLc_bd y hy).2)
  have hbd := w4_two_cross_bounds hp4 hpq hB_sum hC_sum hBC_pq
    (fun x hx => (hLb_bd x hx).1) (fun y hy => (hLc_bd y hy).1)
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) hB_sp hC_sp (Or.inl rfl) (Or.inl rfl)
  rcases ch_H3__a3 Lb Lc (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
      hGb hGc (f_free := p - 3) (dres := 1) (A := -1) (B := 2)
      (by decide) (by decide) (by decide) hbd.1 hbd.2.1 hbd.2.2 with
    ⟨B1f, B2f, C1f, C2f, hBe, hCe, hfc, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_hi, hL_gt, hU_lt⟩
  · exact w4_two_cross_finish hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by rw [hB_sp, ← hBe]) (by rw [hC_sp, ← hCe]) hfc hlo hhi
  · set jc := (p - 3) - k0 with hjc_def
    have hk0_le : k0 + 1 ≤ Lb.length := by clear * - hk0_hi; omega
    have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hjc_def; omega
    have hjc_pos : 1 ≤ jc := by clear * - hk0_hi hjc_def; omega
    have hjc_s : (p - 3) - (k0 + 1) = jc - 1 := by clear * - hjc_def hk0_hi; omega
    rw [hjc_s] at hU_lt
    have hb_step := minSum_succ_sub_maxSum_le (L := Lb) (Multiset.pairwise_sort _ _) (k := k0) (M := 4)
      hk0_le (fun x hx => (hLb_bd x hx).2)
    have hc_step := minSum_succ_sub_maxSum_le (L := Lc) (Multiset.pairwise_sort _ _) (k := jc - 1) (M := 3)
      (by clear * - hjc_pos hjc_le; omega) (fun y hy => (hLc_bd y hy).2)
    have hLc_pos : 0 < Lc.length := by clear * - hjc_pos hjc_le; omega
    have hgc_c := ch_H3__aX (L := Lc) (Multiset.pairwise_sort _ _) (k := jc - 1)
      (by clear * - hjc_pos hjc_le; omega)
    have hU_ge_c : (-3 : ℤ) ≤ 1 + (ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0 + 1) : ℤ) + (Lc[0]'hLc_pos : ℤ) - 2 := by
      have h1 : (jc - 1) + 1 = jc := by clear * - hjc_pos; omega
      rw [h1] at hgc_c
      clear * - hL_gt hb_step hgc_c; omega
    have hsc_m1 := ch_H3__bI Lc (jc - 1) (by clear * - hjc_pos hjc_le; omega)
    have hLc0_mem : Lc[0]'hLc_pos ∈ (Lc.take (Lc.length - (jc - 1)) : List ℕ) := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by rw [List.length_take]; clear * - hjc_pos hjc_le; omega, by simp [List.getElem_take]⟩
    by_cases hpull : 1 + (ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0 + 1) : ℤ) + 2 + (Lc[0]'hLc_pos : ℤ) ≤ 2
    · have hsb := _ar Lb (k0 + 1) hk0_le
      let C2f_rem := ((Lc.take (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ).erase (Lc[0]'hLc_pos)
      have hC_er : (Lc[0]'hLc_pos) ::ₘ C2f_rem = ((Lc.take (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ) :=
        Multiset.cons_erase (Multiset.mem_coe.mpr hLc0_mem)
      let B1 := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
      let B2 := 2 ::ₘ 2 ::ₘ ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)
      let C1 := 3 ::ₘ (Lc[0]'hLc_pos) ::ₘ ((Lc.drop (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ)
      let C2 := 3 ::ₘ C2f_rem
      have hB_sp' : B = 4 ::ₘ (B1 + B2) := by
        rw [hB_sp, ← hsb.1]; dsimp only [B1, B2]; simp only [Multiset.add_cons]
      have hC_sp' : C = 3 ::ₘ (C1 + C2) := by
        rw [hC_sp, ← hsc_m1.1, ← hC_er]; dsimp only [C1, C2]
        simp only [← Multiset.singleton_add]; abel
      have hcard1 : B1.card + C1.card + 1 = p := by
        dsimp only [B1, C1]; rw [Multiset.card_cons, Multiset.card_cons, hsb.2.1, hsc_m1.2.1]
        clear * - hjc_def hk0_hi hp4 hjc_pos; omega
      have hcard2 : B2.card + C2.card + 1 = q := by
        have hBc : B.card = B1.card + B2.card + 1 := by
          have h := congrArg Multiset.card hB_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
        have hCc : C.card = C1.card + C2.card + 1 := by
          have h := congrArg Multiset.card hC_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
        clear * - hBc hCc hBC_pq hcard1; omega
      have hΔ' : (C1.sum : ℤ) - (B1.sum : ℤ) =
          1 + (ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0 + 1) : ℤ) + 2 + (Lc[0]'hLc_pos : ℤ) := by
        dsimp only [B1, C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hsb.2.2, hsc_m1.2.2]
        push_cast; ring
      exact v2_w3_dispatch hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp' hC_sp'
        hcard1 hcard2 (by rw [hΔ']; clear * - hU_ge_c; omega) (by rw [hΔ']; exact hpull)
        (Or.inl (by rw [hΔ']; clear * - hU_ge_c; omega))
        (Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))
        (by by_cases h2 : (C1.sum : ℤ) - (B1.sum : ℤ) = 2
            · refine Or.inr (Or.inr (Or.inr ⟨2, 3, ?_, ?_, by decide⟩))
              · rw [h2]; exact Multiset.mem_cons_self 2 _
              · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
            · exact Or.inr (Or.inr (Or.inl (by rw [hΔ'] at h2 ⊢; clear * - hpull h2; omega))))
        (Or.inr (Or.inr (Or.inl (by rw [hΔ']; clear * - hU_ge_c; omega))))
    · have hLc0_3 : Lc[0]'hLc_pos = 3 := by
        have hle := (hLc_bd _ (List.getElem_mem hLc_pos)).2
        clear * - hpull hU_lt hle; omega
      have hU_m2 : 1 + (ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0 + 1) : ℤ) = -2 := by
        clear * - hpull hU_lt hLc0_3; omega
      have hsb := _ar Lb (k0 + 1) hk0_le
      by_cases hgt2 : ∃ x ∈ Lb.take (k0 + 1), 3 ≤ x
      · rcases hgt2 with ⟨x0, hx0_mem, hx0_ge3⟩
        have hx0_le4 : x0 ≤ 4 := (hLb_bd x0 (List.mem_of_mem_take hx0_mem)).2
        let B1f' := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ).erase x0
        have hB1_er : x0 ::ₘ B1f' = ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ) :=
          Multiset.cons_erase (Multiset.mem_coe.mpr hx0_mem)
        let B1 := 2 ::ₘ 2 ::ₘ B1f'
        let B2 := x0 ::ₘ ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)
        let C1 := 3 ::ₘ ((Lc.drop (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ)
        let C2 := 3 ::ₘ ((Lc.take (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ)
        have hB_sp' : B = 4 ::ₘ (B1 + B2) := by
          rw [hB_sp, ← hsb.1, ← hB1_er]; dsimp only [B1, B2]
          simp only [← Multiset.singleton_add]; abel
        have hC_sp' : C = 3 ::ₘ (C1 + C2) := by
          rw [hC_sp, ← hsc_m1.1]; dsimp only [C1, C2]
          simp only [← Multiset.singleton_add]; abel
        have hcard1 : B1.card + C1.card + 1 = p := by
          have h1 : B1f'.card + 1 = k0 + 1 := by
            have := congrArg Multiset.card hB1_er
            rw [Multiset.card_cons, hsb.2.1] at this; exact this
          dsimp only [B1, C1]; rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons, hsc_m1.2.1]
          clear * - h1 hjc_def hk0_hi hp4 hjc_pos; omega
        have hcard2 : B2.card + C2.card + 1 = q := by
          have hBc : B.card = B1.card + B2.card + 1 := by
            have h := congrArg Multiset.card hB_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
          have hCc : C.card = C1.card + C2.card + 1 := by
            have h := congrArg Multiset.card hC_sp'; simpa [Multiset.card_cons, Multiset.card_add] using h
          clear * - hBc hCc hBC_pq hcard1; omega
        have hΔ_new : (C1.sum : ℤ) - (B1.sum : ℤ) = (x0 : ℤ) - 4 := by
          have hs1 : x0 + B1f'.sum = _c5 Lb (k0 + 1) := by
            have := congrArg Multiset.sum hB1_er; rw [Multiset.sum_cons, hsb.2.2] at this; exact this
          dsimp only [B1, C1]; rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, hsc_m1.2.2]
          clear * - hs1 hU_m2; omega
        exact v2_w3_dispatch hpqs hp4 hpq hB_sum hC_sum hB_ge2 hC_ge2 (by decide) hB_sp' hC_sp'
          hcard1 hcard2 (by rw [hΔ_new]; clear * - hx0_ge3; omega) (by rw [hΔ_new]; clear * - hx0_le4; omega)
          (Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))
          (Or.inl (by rw [hΔ_new]; clear * - hx0_le4; omega))
          (Or.inr (Or.inr (Or.inl (by rw [hΔ_new]; clear * - hx0_le4; omega))))
          (by by_cases hx3 : x0 = 3
              · refine Or.inr (Or.inr (Or.inr ⟨2, 3, ?_, ?_, by decide⟩))
                · rw [hΔ_new, hx3]; exact Multiset.mem_cons_self 2 _
                · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
              · exact Or.inr (Or.inr (Or.inl (by rw [hΔ_new]; clear * - hx0_ge3 hx0_le4 hx3; omega))))
      · have htake2 : ∀ x ∈ Lb.take (k0 + 1), x = 2 := fun x hx => by
          have hge := (hLb_bd x (List.mem_of_mem_take hx)).1
          have hnot : ¬ 3 ≤ x := fun h => hgt2 ⟨x, hx, h⟩
          clear * - hge hnot; omega
        have hmin_k1 : _c5 Lb (k0 + 1) = 2 * (k0 + 1) := by
          have hlen_t : (Lb.take (k0 + 1)).length = k0 + 1 := by
            rw [List.length_take]; exact Nat.min_eq_left hk0_le
          have heq_rep : Lb.take (k0 + 1) = List.replicate (k0 + 1) 2 := by
            rw [List.eq_replicate_iff]; exact ⟨hlen_t, htake2⟩
          dsimp only [_c5]; rw [heq_rep, List.sum_replicate, smul_eq_mul]; clear * -; omega
        have hk0_pos : 1 ≤ k0 := by
          by_contra h0
          have hk00 : k0 = 0 := by clear * - h0; omega
          rw [hmin_k1, hk00] at hU_m2
          clear * - hU_m2; omega
        have hmax_k0_ge : 2 * k0 ≤ ch_H3__x Lb k0 := ch_H3__L (fun x hx => (hLb_bd x hx).1) (by clear * - hk0_le; omega)
        have h1 : (jc - 1) + 1 = jc := by clear * - hjc_pos; omega
        rw [h1] at hc_step
        have hmax_k0_eq : ch_H3__x Lb k0 = 2 * k0 := by
          clear * - hL_gt hU_m2 hmin_k1 hmax_k0_ge hc_step; omega
        have hmin_k0_eq : _c5 Lb k0 = 2 * k0 := by
          have hle := minSum_le_maxSum (L := Lb) (Multiset.pairwise_sort _ _) (k := k0) (by clear * - hk0_le; omega)
          have hge := minSum_ge_two_mul (fun x hx => (hLb_bd x hx).1) (k := k0) (by clear * - hk0_le; omega)
          clear * - hle hge hmax_k0_eq; omega
        have hLb_all2 : ∀ x ∈ Lb, x = 2 := by
          have hall := sorted_all_eq_of_minSum_eq_maxSum (L := Lb) (Multiset.pairwise_sort _ _) hk0_pos (by clear * - hk0_le; omega) (by clear * - hmin_k0_eq hmax_k0_eq; omega)
          have hLbk : Lb[k0]'(by clear * - hk0_le; omega) = 2 := htake2 _ (by
            rw [List.mem_iff_getElem]; exact ⟨k0, by rw [List.length_take]; clear * - hk0_le; omega, by simp [List.getElem_take]⟩)
          intro x hx; rw [hall x hx, hLbk]
        have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
          rcases List.mem_iff_getElem.mp hy with ⟨idx, hidx, rfl⟩
          have hge : Lc[0]'hLc_pos ≤ Lc[idx]'hidx := by
            rcases (Nat.zero_le idx).eq_or_lt with h0 | hlt
            · subst h0; exact le_rfl
            · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) 0 idx hLc_pos hidx hlt
          have hle := (hLc_bd _ (List.getElem_mem hidx)).2
          clear * - hge hle hLc0_3; omega
        have hb4_1 : b4 = 1 := by
          by_contra hne
          have h4 : 4 ∈ Lb := by
            rw [← Multiset.mem_coe, hLb_ms]; dsimp only [Bfree]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hb4 hne; omega, rfl⟩))))
          have h := hLb_all2 4 h4; clear * - h; omega
        have hb3_0 : b3 = 0 := by
          by_contra hne
          have h3 : 3 ∈ Lb := by
            rw [← Multiset.mem_coe, hLb_ms]; dsimp only [Bfree]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hne, rfl⟩))))
          have h := hLb_all2 3 h3; clear * - h; omega
        have hc2_0 : c2 = 0 := by
          by_contra hne
          have h2 : 2 ∈ Lc := by
            rw [← Multiset.mem_coe, hLc_ms]; dsimp only [Cfree]
            exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hne, rfl⟩))
          have h := hLc_all3 2 h2; clear * - h; omega
        set m := c3 / 2 with hm_def
        have hc3_2m : c3 = 2 * m := by clear * - hdB hdC hb4_1 hb3_0 hc2_0 hm_def; omega
        have hb2_3m : b2 = 3 * m - 2 := by clear * - hdB hdC hb4_1 hb3_0 hc2_0 hc3_2m; omega
        have hd_6m : d = 6 * m := by clear * - hdC hc2_0 hc3_2m; omega
        have hpq_5m : p + q = 5 * m - 1 := by clear * - hBC_pq hBcard hCcard hb4_1 hb3_0 hc2_0 hc3_3 hc3_2m hb2_3m; omega
        have hL3 : (_c5 Lc jc : ℤ) = 3 * (jc : ℤ) := by
          have hrep : Lc.take jc = List.replicate jc 3 := by
            rw [List.eq_replicate_iff]
            exact ⟨by rw [List.length_take]; exact Nat.min_eq_left hjc_le, fun y hy => hLc_all3 y (List.mem_of_mem_take hy)⟩
          dsimp only [_c5]; rw [hrep, List.sum_replicate, smul_eq_mul]; push_cast; ring
        have hL_eq3 : 1 + 3 * (jc : ℤ) - 2 * (k0 : ℤ) = 3 := by
          clear * - hL_gt hU_m2 hmin_k1 hmax_k0_eq hc_step hL3; omega
        have hk0_lt_p : k0 < p - 3 := lt_of_lt_of_le hk0_hi (min_le_right _ _)
        have hp_mod5 : p % 5 = 2 := by clear * - hL_eq3 hjc_def hk0_lt_p hp4; omega
        have hp7 : 7 ≤ p := by clear * - hL_eq3 hjc_def hk0_pos hk0_lt_p hp4; omega
        have hm3 : 3 ≤ m := by clear * - hp7 hpq hpq_5m; omega
        exact glue_c4_4trees_4_2s hpqs hm3 hp7 hpq hp_mod5 hpq_5m
          (by rw [hB_eq, hb4_1, hb3_0, hb2_3m]; simp)
          (by rw [hC_eq, hc2_0, hc3_2m]; simp) hd_6m

private lemma w4_two_cross_32_32 {d p q s b4 b3 b2 c3 c2 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (hC_ge2 : ∀ y ∈ C, 2 ≤ y) (hC_le3 : ∀ y ∈ C, y ≤ 3)
    (hB_eq : B = Multiset.replicate b4 4 + Multiset.replicate b3 3 + Multiset.replicate b2 2)
    (hC_eq : C = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hb4 : 1 ≤ b4) (hb3_2 : 2 ≤ b3) (hc3 : 1 ≤ c3) (hc2_2 : 2 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let Bfree := Multiset.replicate (b4 - 1) 4 + Multiset.replicate (b3 - 2) 3 + Multiset.replicate b2 2
  let Cfree := Multiset.replicate (c3 - 1) 3 + Multiset.replicate (c2 - 2) 2
  let Lb := Bfree.sort (· ≤ ·); let Lc := Cfree.sort (· ≤ ·)
  have hLb_ms : (Lb : Multiset ℕ) = Bfree := Multiset.sort_eq _ _
  have hLc_ms : (Lc : Multiset ℕ) = Cfree := Multiset.sort_eq _ _
  have hB_sp : B = 4 ::ₘ 3 ::ₘ 3 ::ₘ (Lb : Multiset ℕ) := by
    rw [hB_eq, hLb_ms]; dsimp only [Bfree]
    have h4 : b4 = 1 + (b4 - 1) := by clear * - hb4; omega
    have h3 : b3 = 1 + 1 + (b3 - 2) := by clear * - hb3_2; omega
    conv_lhs => rw [h4, h3]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hC_sp : C = 3 ::ₘ 2 ::ₘ 2 ::ₘ (Lc : Multiset ℕ) := by
    rw [hC_eq, hLc_ms]; dsimp only [Cfree]
    have h3 : c3 = 1 + (c3 - 1) := by clear * - hc3; omega
    have h2 : c2 = 1 + 1 + (c2 - 2) := by clear * - hc2_2; omega
    conv_lhs => rw [h3, h2]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 4 := fun x hx => by
    have hm : x ∈ B := by rw [hB_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
    exact ⟨hB_ge2 x hm, hB_le4 x hm⟩
  have hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3 := fun y hy => by
    have hm : y ∈ C := by rw [hC_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
    exact ⟨hC_ge2 y hm, hC_le3 y hm⟩
  have hGb : ch_H3__ac 2 Lb := ch_H3__J (lo := 2) (hi := 4)
    (fun x hx => (hLb_bd x hx).1) (fun x hx => (hLb_bd x hx).2)
  have hGc : ch_H3__ac 1 Lc := ch_H3__J (lo := 2) (hi := 3)
    (fun y hy => (hLc_bd y hy).1) (fun y hy => (hLc_bd y hy).2)
  have hbd := w4_two_cross_bounds hp4 hpq hB_sum hC_sum hBC_pq
    (fun x hx => (hLb_bd x hx).1) (fun y hy => (hLc_bd y hy).1)
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) hB_sp hC_sp (Or.inr rfl) (Or.inr rfl)
  rcases ch_H3__a3 Lb Lc (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
      hGb hGc (f_free := p - 3) (dres := -1) (A := -1) (B := 2)
      (by decide) (by decide) (by decide) hbd.1 hbd.2.1 hbd.2.2 with
    ⟨B1f, B2f, C1f, C2f, hBe, hCe, hfc, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_hi, hL_gt, hU_lt⟩
  · exact w4_two_cross_finish hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hC_ge2
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by rw [hB_sp, ← hBe]) (by rw [hC_sp, ← hCe]) hfc hlo hhi
  · set jc := (p - 3) - k0 with hjc_def
    have hk0_le : k0 + 1 ≤ Lb.length := by clear * - hk0_hi; omega
    have hjc_le : jc ≤ Lc.length := by clear * - hk0_lo hjc_def; omega
    have hjc_pos : 1 ≤ jc := by clear * - hk0_hi hjc_def; omega
    have hjc_s : (p - 3) - (k0 + 1) = jc - 1 := by clear * - hjc_def hk0_hi; omega
    rw [hjc_s] at hU_lt
    by_cases hL3 : (-1 : ℤ) + (_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) = 3
    · have hsb := ch_H3__bI Lb k0 (by clear * - hk0_le; omega)
      have hsc := _ar Lc jc hjc_le
      let B1 := 3 ::ₘ ((Lb.drop (Lb.length - k0) : List ℕ) : Multiset ℕ)
      let B2 := ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ)
      let C1 := ((Lc.take jc : List ℕ) : Multiset ℕ)
      let C2 := 2 ::ₘ ((Lc.drop jc : List ℕ) : Multiset ℕ)
      have hB_c4 : B = 4 ::ₘ 3 ::ₘ (B1 + B2) := by
        rw [hB_sp, ← hsb.1]; dsimp only [B1, B2]; simp only [Multiset.cons_add]
      have hC_c4 : C = 2 ::ₘ 3 ::ₘ (C1 + C2) := by
        rw [hC_sp, ← hsc.1]; dsimp only [C1, C2]; simp only [Multiset.add_cons]
        rw [Multiset.cons_swap 3 2]
      have hcard1 : 2 + (B1.card + C1.card) = p := by
        dsimp only [B1, C1]; rw [Multiset.card_cons, hsb.2.1, hsc.2.1]
        clear * - hjc_def hk0_hi hp4; omega
      have hcard2 : 2 + (B2.card + C2.card) = q := by
        have hBc : B.card = B1.card + B2.card + 1 + 1 := by
          have h := congrArg Multiset.card hB_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
        have hCc : C.card = C1.card + C2.card + 1 + 1 := by
          have h := congrArg Multiset.card hC_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
        clear * - hBc hCc hBC_pq hcard1; omega
      exact w4_c4_same_y_11 (y1 := 3) (z0 := 2) (z1 := 3) (by decide) (by decide) (by decide) rfl
        hpqs hB_sum hC_sum hB_ge2 hC_ge2 hB_c4 hC_c4 hcard1 hcard2
        (by dsimp only [B1, C1]; rw [Multiset.sum_cons, hsb.2.2, hsc.2.2]; clear * - hL3; omega)
    · by_cases hUm2 : (-1 : ℤ) + (ch_H3__x Lc (jc - 1) : ℤ) - (_c5 Lb (k0 + 1) : ℤ) = -2
      · have hsb := _ar Lb (k0 + 1) hk0_le
        have hsc := ch_H3__bI Lc (jc - 1) (by clear * - hjc_pos hjc_le; omega)
        let B1 := ((Lb.take (k0 + 1) : List ℕ) : Multiset ℕ)
        let B2 := 3 ::ₘ ((Lb.drop (k0 + 1) : List ℕ) : Multiset ℕ)
        let C1 := 2 ::ₘ ((Lc.drop (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ)
        let C2 := ((Lc.take (Lc.length - (jc - 1)) : List ℕ) : Multiset ℕ)
        have hB_c4 : B = 4 ::ₘ 3 ::ₘ (B1 + B2) := by
          rw [hB_sp, ← hsb.1]; dsimp only [B1, B2]; simp only [Multiset.add_cons]
        have hC_c4 : C = 2 ::ₘ 3 ::ₘ (C1 + C2) := by
          rw [hC_sp, ← hsc.1]; dsimp only [C1, C2]; simp only [← Multiset.singleton_add]; abel
        have hcard1 : 2 + (B1.card + C1.card) = p := by
          dsimp only [B1, C1]; rw [Multiset.card_cons, hsb.2.1, hsc.2.1]
          clear * - hjc_def hk0_hi hp4 hjc_pos; omega
        have hcard2 : 2 + (B2.card + C2.card) = q := by
          have hBc : B.card = B1.card + B2.card + 1 + 1 := by
            have h := congrArg Multiset.card hB_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
          have hCc : C.card = C1.card + C2.card + 1 + 1 := by
            have h := congrArg Multiset.card hC_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
          clear * - hBc hCc hBC_pq hcard1; omega
        exact w4_c4_same_y_11 (y1 := 3) (z0 := 2) (z1 := 3) (by decide) (by decide) (by decide) rfl
          hpqs hB_sum hC_sum hB_ge2 hC_ge2 hB_c4 hC_c4 hcard1 hcard2
          (by dsimp only [B1, C1]; rw [Multiset.sum_cons, hsb.2.2, hsc.2.2]; clear * - hUm2; omega)
      · have hb_step := minSum_succ_sub_maxSum_le (L := Lb) (Multiset.pairwise_sort _ _) (k := k0) (M := 4)
          hk0_le (fun x hx => (hLb_bd x hx).2)
        have hc_step := minSum_succ_sub_maxSum_le (L := Lc) (Multiset.pairwise_sort _ _) (k := jc - 1) (M := 3)
          (by clear * - hjc_pos hjc_le; omega) (fun y hy => (hLc_bd y hy).2)
        have h1 : (jc - 1) + 1 = jc := by clear * - hjc_pos; omega
        rw [h1] at hc_step
        have hL4 : (-1 : ℤ) + (_c5 Lc jc : ℤ) - (ch_H3__x Lb k0 : ℤ) = 4 := by
          clear * - hL_gt hL3 hU_lt hUm2 hb_step hc_step; omega
        have hb_eq4 : (_c5 Lb (k0 + 1) : ℤ) - (ch_H3__x Lb k0 : ℤ) = 4 := by
          clear * - hL_gt hL3 hU_lt hUm2 hb_step hc_step; omega
        have hc_eq3 : (_c5 Lc jc : ℤ) - (ch_H3__x Lc (jc - 1) : ℤ) = 3 := by
          clear * - hL_gt hL3 hU_lt hUm2 hb_step hc_step; omega
        have hLbk4 : Lb[k0]'(by clear * - hk0_le; omega) = 4 :=
          (minSum_succ_sub_maxSum_eq (L := Lb) (Multiset.pairwise_sort _ _) hk0_le (fun x hx => (hLb_bd x hx).2) hb_eq4).1
        have hLcj3 : Lc[jc - 1]'(by clear * - hjc_pos hjc_le; omega) = 3 :=
          (minSum_succ_sub_maxSum_eq (L := Lc) (Multiset.pairwise_sort _ _) (by clear * - hjc_pos hjc_le; omega)
            (fun y hy => (hLc_bd y hy).2) (by rw [h1]; exact hc_eq3)).1
        have hsb := ch_H3__bI Lb k0 (by clear * - hk0_le; omega)
        have hsc := _ar Lc jc hjc_le
        have h4_in_B2f : 4 ∈ ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ) := by
          have hlen_rem : 0 < (Lb.take (Lb.length - k0)).length := by rw [List.length_take]; clear * - hk0_le; omega
          by_cases hk00 : k0 = 0
          · rw [Multiset.mem_coe, List.mem_iff_getElem]
            exact ⟨0, hlen_rem, by simp [List.getElem_take, ← hk00, hLbk4]⟩
          · have hm_eq := (minSum_succ_sub_maxSum_eq (L := Lb) (Multiset.pairwise_sort _ _) hk0_le (fun x hx => (hLb_bd x hx).2) hb_eq4).2
            have hall4 := sorted_all_eq_of_minSum_eq_maxSum (L := Lb) (Multiset.pairwise_sort _ _)
              (by clear * - hk00; omega) (by clear * - hk0_le; omega) hm_eq
            have h0_mem : (Lb.take (Lb.length - k0))[0]'hlen_rem ∈ Lb :=
              List.mem_of_mem_take (List.getElem_mem hlen_rem)
            have h0_eq : (Lb.take (Lb.length - k0))[0]'hlen_rem = 4 := by
              rw [hall4 _ h0_mem, hLbk4]
            rw [← h0_eq]; exact Multiset.mem_coe.mpr (List.getElem_mem hlen_rem)
        have h3_in_C1f : 3 ∈ ((Lc.take jc : List ℕ) : Multiset ℕ) := by
          rw [Multiset.mem_coe, List.mem_iff_getElem]
          exact ⟨jc - 1, by rw [List.length_take]; clear * - hjc_pos hjc_le; omega, by simp [List.getElem_take, hLcj3]⟩
        let B2f' := ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ).erase 4
        let C1f' := ((Lc.take jc : List ℕ) : Multiset ℕ).erase 3
        have hB2_er : 4 ::ₘ B2f' = ((Lb.take (Lb.length - k0) : List ℕ) : Multiset ℕ) := Multiset.cons_erase h4_in_B2f
        have hC1_er : 3 ::ₘ C1f' = ((Lc.take jc : List ℕ) : Multiset ℕ) := Multiset.cons_erase h3_in_C1f
        let B1 := 3 ::ₘ ((Lb.drop (Lb.length - k0) : List ℕ) : Multiset ℕ)
        let B2 := 3 ::ₘ B2f'
        let C1 := 2 ::ₘ C1f'
        let C2 := 2 ::ₘ ((Lc.drop jc : List ℕ) : Multiset ℕ)
        have hB_c4 : B = 4 ::ₘ 4 ::ₘ (B1 + B2) := by
          rw [hB_sp, ← hsb.1, ← hB2_er]; dsimp only [B1, B2]
          simp only [Multiset.cons_add, Multiset.add_cons]
          rw [Multiset.cons_swap 3 4, Multiset.cons_swap 3 4]
        have hC_c4 : C = 3 ::ₘ 3 ::ₘ (C1 + C2) := by
          rw [hC_sp, ← hsc.1, ← hC1_er]; dsimp only [C1, C2]
          simp only [Multiset.cons_add, Multiset.add_cons]
          rw [Multiset.cons_swap 2 3, Multiset.cons_swap 2 3]
        have hcard1 : 2 + (B1.card + C1.card) = p := by
          have hc1 : C1f'.card + 1 = jc := by
            have := congrArg Multiset.card hC1_er; rw [Multiset.card_cons, hsc.2.1] at this; exact this
          dsimp only [B1, C1]; rw [Multiset.card_cons, Multiset.card_cons, hsb.2.1]
          clear * - hc1 hjc_def hk0_hi hp4; omega
        have hcard2 : 2 + (B2.card + C2.card) = q := by
          have hBc : B.card = B1.card + B2.card + 1 + 1 := by
            have h := congrArg Multiset.card hB_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
          have hCc : C.card = C1.card + C2.card + 1 + 1 := by
            have h := congrArg Multiset.card hC_c4; simpa [Multiset.card_cons, Multiset.card_add] using h
          clear * - hBc hCc hBC_pq hcard1; omega
        have hbal1 : 1 + B1.sum = C1.sum := by
          have hs1 : 3 + C1f'.sum = _c5 Lc jc := by
            have := congrArg Multiset.sum hC1_er; rw [Multiset.sum_cons, hsc.2.2] at this; exact this
          dsimp only [B1, C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hsb.2.2]
          clear * - hs1 hL4; omega
        exact w4_c4_same_y_11 (y1 := 4) (z0 := 3) (z1 := 3) (by decide) (by decide) (by decide) rfl
          hpqs hB_sum hC_sum hB_ge2 hC_ge2 hB_c4 hC_c4 hcard1 hcard2 hbal1

private lemma h3_v3_w4_two_cross {d p q s b4 b3 b2 c3 c2 : ℕ} {B C : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpqs : p + q + s = d)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q)
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hB_le4 : ∀ x ∈ B, x ≤ 4)
    (hC_ge2 : ∀ y ∈ C, 2 ≤ y) (hC_le3 : ∀ y ∈ C, y ≤ 3)
    (hB_eq : B = Multiset.replicate b4 4 + Multiset.replicate b3 3 + Multiset.replicate b2 2)
    (hC_eq : C = Multiset.replicate c3 3 + Multiset.replicate c2 2)
    (hBcard : B.card = b4 + b3 + b2) (hCcard : C.card = c3 + c2)
    (hdB : 4 * b4 + 3 * b3 + 2 * b2 = d) (hdC : 3 * c3 + 2 * c2 = d)
    (hb4 : 1 ≤ b4) (hc3 : 1 ≤ c3)
    (h2cross : 2 ≤ min b2 (c3 - 1) + min b3 c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hmix : 1 ≤ min b2 (c3 - 1) ∧ 1 ≤ min b3 c2
  · exact w4_two_cross_mix hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hB_le4 hC_ge2 hC_le3
      hB_eq hC_eq hb4 (by clear * - hmix; omega) (by clear * - hmix; omega)
      (by clear * - hmix; omega) (by clear * - hmix; omega)
  · by_cases h23 : 2 ≤ min b2 (c3 - 1)
    · exact w4_two_cross_23_23 hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hB_le4 hC_ge2 hC_le3
        hB_eq hC_eq hBcard hCcard hdB hdC hb4 (by clear * - h23; omega) (by clear * - h23; omega)
    · exact w4_two_cross_32_32 hp4 hpq hpqs hB_sum hC_sum hBC_pq hB_ge2 hB_le4 hC_ge2 hC_le3
        hB_eq hC_eq hb4 (by clear * - h2cross hmix h23; omega) hc3 (by clear * - h2cross hmix h23; omega)

private lemma proof_H1 : root_H1 := by
  intro d p q s B C hp4 hpq hpqs hBsum hCsum hBC_pq hB2 hC2 hwB hBmax hvC hCmax h2c
  set b4 := B.count 4; set b3 := B.count 3; set b2 := B.count 2
  set c3 := C.count 3; set c2 := C.count 2
  have hB_eq : B = Multiset.replicate b4 4 + Multiset.replicate b3 3 + Multiset.replicate b2 2 :=
    _bJ hB2 hBmax
  have hC_eq : C = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
    rw [add_comm]; exact _b2 hC2 hCmax
  have hBcs := _bo hB2 hBmax
  have hBcard : B.card = b4 + b3 + b2 := by have h := hBcs.1; clear * - h; omega
  have hdB : 4 * b4 + 3 * b3 + 2 * b2 = d := by
    have h := hBcs.2; rw [hBsum] at h; clear * - h; omega
  have hCcs := _am (fun y hy => by have := hC2 y hy; omega) hCmax
  have hC1_0 : C.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hC2 1 h; omega)
  have hCcard : C.card = c3 + c2 := by rw [hC1_0] at hCcs; clear * - hCcs; omega
  have hdC : 3 * c3 + 2 * c2 = d := by
    have h := hCcs.2; rw [hC1_0, hCsum] at h; clear * - h; omega
  exact h3_v3_w4_two_cross hp4 hpq hpqs hBsum hCsum hBC_pq hB2 hBmax hC2 hCmax
    hB_eq hC_eq hBcard hCcard hdB hdC (Multiset.count_pos.mpr hwB) (Multiset.count_pos.mpr hvC) h2c

private lemma root_main :
    root_H1 → root_H2 → root_H3 → root_H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 d p q s w B C _hd10 hp4 hpq hs2 hpqs hB hC hB4 hC4 hBC_pq
    hB6 hC6 _hs8 hsb hB2 hC2 hwB hwmax hvC hvmax hw4 _hm1 h2in
  rcases eq_or_lt_of_le hw4 with rfl | hw5
  · by_cases h2c : 2 ≤ min (B.count 2) (C.count 3 - 1) + min (B.count 3) (C.count 2)
    · exact h1 d p q s B C hp4 hpq hpqs hB.2.1 hC.2.1 hBC_pq hB2 hC2 hwB hwmax hvC hvmax h2c
    · exact h2 d p q s B C hp4 hpq hs2 hpqs hB hC hB4 hC4 hBC_pq hB6 hC6 hsb
        hB2 hC2 hwB hwmax hvC hvmax h2in (by omega)
  · by_cases hc2 : C.count 2 ≤ 2
    · exact h3 d p q s w B C hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvmax hw5 h2in hc2
    · exact h4 d p q s w B C hp4 hpq hpqs hB hC hB4 hC4 hBC_pq hB2 hC2 hwB hwmax hvC hvmax hw5 (by omega)

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  root_main proof_H1 proof_H2 proof_H3 proof_H4

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1.solution_impl
