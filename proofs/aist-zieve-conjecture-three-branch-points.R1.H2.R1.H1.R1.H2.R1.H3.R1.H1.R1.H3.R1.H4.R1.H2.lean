import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

-- Direct proof of H4.R1.H2 (CROSS_2M: all 4 subcases combined)
-- Credit: @pokemonlover1234
--
-- Combines v < w, v = w A1, v = w min <= v - 2, and v = w {v-1, v} into a single proof of H4.R1.H2.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open Multiset (add_cons card_add card_cons card_eq_one card_eq_zero card_erase_of_mem card_pos card_replicate card_singleton card_zero coe_add cons_add cons_erase cons_inj_right cons_le_cons cons_ne_zero cons_swap count_add count_cons_self count_eq_zero count_replicate_self eq_replicate erase_cons_head exists_mem_of_ne_zero gcd_dvd induction_on le_add_left le_add_right le_cons_self le_sum_of_mem length_sort map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_singleton_self ofList pair_comm pairwise_sort replicate_add single_le_sum singleton_add singleton_ne_zero sort_eq sum_add sum_coe sum_cons sum_replicate sum_singleton sum_zero zero_le)
open List (ext_getElem getElem_drop getElem_mem getElem_take length_drop length_take mem_iff_getElem ofFn sum_nil take_append_drop)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private def root_H1 : Prop :=
  ∀ (d p q s w v a1 a2 c1 c2 : ℕ) (B C LbM LcM : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    B.erase w = a1 ::ₘ a2 ::ₘ LbM → C.erase v = c1 ::ₘ c2 ::ₘ LcM →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2)) →
    ¬ ((∃ b0, ∀ x ∈ B.erase w, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) →
    ((∃ x ∈ B.erase w, x ≤ w - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    v ∈ B → (∀ x ∈ B, x ≤ v) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ¬ ((∃ b0, ∀ x ∈ B.erase v, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) →
    ((∃ x ∈ B.erase v, x ≤ v - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2)) →
    (∀ b_min ∈ B.erase v, (∀ x ∈ B.erase v, b_min ≤ x) →
      ∀ c_min ∈ C.erase v, (∀ y ∈ C.erase v, c_min ≤ y) →
        ∃ a1 a2 c1 c2 : ℕ,
          a1 ::ₘ a2 ::ₘ 0 ≤ (B.erase v).erase b_min ∧
          c1 ::ₘ c2 ::ₘ 0 ≤ (C.erase v).erase c_min ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s v a1 a2 c1 c2 : ℕ) (B C LbM LcM : Multiset ℕ),
    4 ≤ v → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    v ∈ B → (∀ x ∈ B, x ≤ v) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    B.erase v = a1 ::ₘ a2 ::ₘ LbM → C.erase v = c1 ::ₘ c2 ::ₘ LcM →
    (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) →
    (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2)) →
    ¬ ((∃ b0, ∀ x ∈ B.erase v, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) →
    ¬ (∀ b_min ∈ B.erase v, (∀ x ∈ B.erase v, b_min ≤ x) →
      ∀ c_min ∈ C.erase v, (∀ y ∈ C.erase v, c_min ≤ y) →
        ∃ b1 b2 d1 d2 : ℕ,
          b1 ::ₘ b2 ::ₘ 0 ≤ (B.erase v).erase b_min ∧
          d1 ::ₘ d2 ::ₘ 0 ≤ (C.erase v).erase c_min ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b1 ∧ g ∣ d1)) ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b2 ∧ g ∣ d2))) →
    ((∃ x ∈ LbM, x ≤ v - 2) ∨ (∃ y ∈ LcM, y ≤ v - 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H4 : Prop :=
  ∀ (d p q s v a1 a2 c1 c2 : ℕ) (B C LbM LcM : Multiset ℕ),
    4 ≤ v → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    v ∈ B → (∀ x ∈ B, x ≤ v) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    B.erase v = a1 ::ₘ a2 ::ₘ LbM → C.erase v = c1 ::ₘ c2 ::ₘ LcM →
    (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) →
    (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2)) →
    ¬ ((∃ b0, ∀ x ∈ B.erase v, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) →
    ((∃ x ∈ B.erase v, x ≤ v - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2)) →
    ¬ (∀ b_min ∈ B.erase v, (∀ x ∈ B.erase v, b_min ≤ x) →
      ∀ c_min ∈ C.erase v, (∀ y ∈ C.erase v, c_min ≤ y) →
        ∃ b1 b2 d1 d2 : ℕ,
          b1 ::ₘ b2 ::ₘ 0 ≤ (B.erase v).erase b_min ∧
          d1 ::ₘ d2 ::ₘ 0 ≤ (C.erase v).erase c_min ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b1 ∧ g ∣ d1)) ∧
          (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b2 ∧ g ∣ d2))) →
    (∀ x ∈ LbM, v - 1 ≤ x) → (∀ y ∈ LcM, v - 1 ≤ y) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma _b2 {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bV {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _aX {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _aW {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _i {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _a8 {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _aC {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _i hxb;have h2:c.card * x≤ d:=hcsum ▸ _i hxc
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

private lemma _a {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _W (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _aK (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_W,_W,cons_swap]

private lemma _cm {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _bP {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _bm {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private lemma _m {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private def _b3 (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _e (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _f (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _j {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _aI {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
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

private lemma _br {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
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
   have h1:=_aI (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_e,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_aI (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [List.sum_append] at htd;rw [_e] at hsum;rw [_f];omega

private lemma _bc {n k : ℕ} (hk:k≤ n) :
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

private lemma _bb {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_bc (by omega:n - k≤ n)] at h
 omega

private lemma _bY {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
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
     have:=_bb (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_bb hk,hcard]))

private lemma _aA {L:List ℕ} (S:Finset (Fin L.length)) :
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

private lemma _a0 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_b3 G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_e L k≤ B) (hmax_ge:A≤ _f L k)
   (hstep:A≤ _e L k∨_f L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _aA (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_bc hk],by rw [hsum,_aI hk];exact hlo,
     by rw [hsum,_aI hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _aA (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_bb hk],by rw [hsum,_br hk];exact hmax_ge,
     by rw [hsum,_br hk];exact hhi⟩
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
           intro heq;rw [heq,_br hk] at hge;exact hge hmax_ge
         rcases _bY hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases hwalk (k * L.length) S0 (_bc hk) (by rw [_aI hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _aA (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _bU (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _e L k+_f L (L.length - k)=L.sum:=by
 rw [_e,_f,show L.length - (L.length - k)=k by omega,
   ← List.sum_append,List.take_append_drop]

private lemma _aE {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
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
   exact _j hsort (by omega) (by omega))

private lemma _cu {lo hi : ℕ} (hlohi:lo≤ hi)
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

private lemma _bI {M A:Multiset ℕ} {k : ℕ}
   (hA_le:A≤ M) (hA_card:A.card=k) (hk_pos:1≤ k) :
   _e (M.sort (· ≤ ·)) k≤ A.sum:=by
 rcases Multiset.le_iff_exists_add.mp hA_le with ⟨B,hM_eq⟩
 set SL:=M.sort (· ≤ ·)
 have hSL_len:SL.length=M.card:=length_sort _
 have hSL_sort:SL.Pairwise (· ≤ ·):=pairwise_sort _ _
 have hk_le:k≤ SL.length:=by
   rw [hSL_len,hM_eq,card_add,hA_card];omega
 have hkm1:k - 1 < SL.length:=by omega
 set t:=SL[k - 1]'hkm1
 have htake_le : ∀ x ∈ SL.take k,x≤ t:=by
   intro x hx;rcases List.getElem_of_mem hx with ⟨i,hi,rfl⟩;rw [getElem_take]
   exact _j hSL_sort (by simp at hi;omega) hkm1
 have hdrop_ge : ∀ x ∈ SL.drop k,t≤ x:=by
   intro x hx;rcases List.getElem_of_mem hx with ⟨j,hj,rfl⟩;rw [List.getElem_drop]
   exact _j hSL_sort (by omega) (by simp at hj;omega)
 have htk_len:(SL.take k).length=k:=by simp [hk_le]
 have htk_eq:((SL.take k:Multiset ℕ).map (fun x => t - x)).sum+(SL.take k).sum=k * t:=by
   have haux : ∀ l:List ℕ,(∀ x ∈ l,x≤ t) →
       (l.map (fun x => t - x)).sum+l.sum=l.length * t:=by
     intro l hl;induction l with
     | nil => simp
     | cons a r ih =>
       have ha:=hl a (by simp)
       have ihr:=ih (fun x hx => hl x (by simp [hx]))
       simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
   have h1:=haux (SL.take k) htake_le;rw [htk_len] at h1;simpa [Multiset.map_coe,sum_coe] using h1
 have hdr_zero:((SL.drop k:Multiset ℕ).map (fun x => t - x)).sum=0:=by
   rw [Multiset.map_coe,sum_coe]
   have haux : ∀ l:List ℕ,(∀ x ∈ l,t≤ x)→ (l.map (fun x => t - x)).sum=0:=by
     intro l hl;induction l with
     | nil => simp
     | cons a r ih =>
       have ha:=hl a (by simp)
       simp only [List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le ha,zero_add]
       exact ih (fun x hx => hl x (by simp [hx]))
   exact haux (SL.drop k) hdrop_ge
 have hall_map:((SL.take k:Multiset ℕ).map (fun x => t - x)).sum =
     (A.map (fun x => t - x)).sum+(B.map (fun x => t - x)).sum:=by
   have h1:(SL:Multiset ℕ)=(SL.take k:Multiset ℕ)+(SL.drop k:Multiset ℕ):=by
     rw [coe_add,List.take_append_drop]
   have h2:=congrArg (fun m => (m.map (fun x => t - x)).sum) h1
   rw [M.sort_eq (· ≤ ·),hM_eq,Multiset.map_add,sum_add,
     Multiset.map_add,sum_add,hdr_zero,add_zero] at h2
   exact h2.symm
 have hA_ge:A.card * t≤ (A.map (fun x => t - x)).sum+A.sum:=by
   clear hA_le hA_card hM_eq htk_eq hdr_zero hall_map
   induction A using Multiset.induction with
   | empty => simp
   | cons a s ih =>
     simp only [map_cons,sum_cons,card_cons,Nat.succ_mul];omega
 rw [hA_card] at hA_ge;simp only [_e];omega

private lemma _bH {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _bp {A B:List ℕ} (hlen:A.length=B.length)
   (hsum:A.sum=B.sum) (hle : ∀ t (ht:t < A.length),A[t]'ht≤ B[t]'(hlen ▸ ht)) :
   ∀ t (ht:t < A.length),A[t]'ht=B[t]'(hlen ▸ ht):=by
 induction A generalizing B with
 | nil => intro t ht;simp at ht
 | cons a as ih =>
   cases B with
   | nil => simp at hlen
   | cons b bs =>
     have hlen':as.length=bs.length:=by simpa using hlen
     have hab:a≤ b:=hle 0 (by simp)
     have hle' : ∀ t (ht:t < as.length),as[t]'ht≤ bs[t]'(hlen' ▸ ht) :=
       fun t ht => hle (t+1) (by simp;omega)
     have hsum_le:as.sum≤ bs.sum:=_bH hlen' hle';simp only [List.sum_cons] at hsum
     have ha_eq:a=b:=by omega
     have hsum':as.sum=bs.sum:=by omega
     intro t ht
     cases t with
     | zero => exact ha_eq
     | succ t' => exact ih hlen' hsum' hle' t' (by simpa using ht)

private lemma _bj (L:List ℕ) (k : ℕ) (hk:k≤ L.length) :
   ((L.take k:List ℕ):Multiset ℕ)+((L.drop k:List ℕ):Multiset ℕ)=(L:Multiset ℕ) ∧
   ((L.take k:List ℕ):Multiset ℕ).card=k ∧
   ((L.take k:List ℕ):Multiset ℕ).sum=_e L k:=by
 refine ⟨by rw [coe_add,List.take_append_drop],?_,?_⟩
 · simp [List.length_take,Nat.min_eq_left hk]
 · simp [_e]

private lemma _aV {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,x=c) :
   L.sum=L.length * c:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
   simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul];have ha:=h a (List.mem_cons.mpr (Or.inl rfl));have ht:=ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)));omega

private lemma _aS {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _e L k=k * c:=by
 rw [_e,_aV (fun x hx => h x (List.mem_of_mem_take hx)),
   List.length_take_of_le hk]

private lemma _aR {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _f L k=k * c:=by
 rw [_f,_aV (fun x hx => h x (List.mem_of_mem_drop hx)),
   List.length_drop,show L.length - (L.length - k)=k by omega]

private lemma _bd {L:List ℕ} {k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hk1:1≤ k) (hk_lt:k < L.length)
   (heq:_e L k=_f L k) :
   ∀ x ∈ L,x=L[0]'(by omega):=by
 have hstep : ∀ i (hi:i < k),L[i]'(by omega)=L[L.length - k+i]'(by omega):=by
   have hle : ∀ i (hi:i < k),L[i]'(by omega)≤ L[L.length - k+i]'(by omega):=fun i hi =>
     List.pairwise_iff_getElem.mp hsort i (L.length - k+i) (by omega) (by omega) (by omega)
   have hlen1:(L.take k).length=k:=List.length_take_of_le (le_of_lt hk_lt)
   have hlen2:(L.drop (L.length - k)).length=k:=by rw [List.length_drop];omega
   have hEq:=_bp (A:=L.take k) (B:=L.drop (L.length - k))
     (by omega) heq (fun j hj => by rw [getElem_take,List.getElem_drop];exact hle j (by omega))
   intro i hi
   have:=hEq i (by omega)
   rwa [getElem_take,List.getElem_drop] at this

 have hall : ∀ j (hj:j < L.length),L[j]'hj=L[0]'(by omega):=by
   intro j
   induction j using Nat.strong_induction_on with
   | h j ih =>
     intro hj
     by_cases hj0:j=0
     · subst hj0;rfl
     · by_cases hjk:j < L.length - k
       ·
         have h1:L[0]'(by omega)≤ L[j]'hj:=List.pairwise_iff_getElem.mp hsort 0 j (by omega) hj (by omega)
         have h2:L[j]'hj≤ L[L.length - k]'(by omega) :=
           List.pairwise_iff_getElem.mp hsort j (L.length - k) hj (by omega) hjk
         have h3:L[0]'(by omega)=L[L.length - k]'(by omega):=by simpa using hstep 0 (by omega)
         omega
       ·
         have hi_lt:j - (L.length - k) < k:=by omega
         have hi_eq:=hstep (j - (L.length - k)) hi_lt
         have hidx:L.length - k+(j - (L.length - k))=j:=by omega
         have hji:j - (L.length - k) < j:=by omega
         have hprev:=ih (j - (L.length - k)) hji (by omega)
         simpa [hidx] using hi_eq.symm.trans hprev
 intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hall i hi

private lemma _a1 (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_f (M.sort (· ≤ ·)) k ∧
     M2.sum=_e (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,coe_add,List.take_append_drop,hcoe]
 · simp [List.length_drop];omega
 · simp [_f]
 · simp [_e,hlen]
 · simp [hlen]

private lemma _O (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_e (M.sort (· ≤ ·)) k ∧
     M2.sum=_f (M.sort (· ≤ ·)) (M.card - k) ∧
     (M1:Multiset ℕ)=((M.sort (· ≤ ·)).take k:List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.take k:List ℕ):Multiset ℕ),
   ((L.drop k:List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [coe_add,List.take_append_drop,hcoe]
 · simp [List.length_take];omega
 · simp [_e]
 · simp only [_f,hlen];rw [show M.card - (M.card - k)=k by omega];simp
 · rfl

private lemma _w {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _e L (k+1)≤ L[0]'(by omega)+_f L k:=by
 have h1:_e L (k+1)=L[0]'(by omega)+(L.tail.take k).sum:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp [_e,List.take_succ_cons,List.sum_cons]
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
     rw [getElem_take,List.getElem_tail]
   have hget2:(L.drop (L.length - k))[i]'(by omega)=L[L.length - k+i]'hlt2:=by
     rw [List.getElem_drop]
   rw [hget1,hget2]
   have hle_idx:i+1≤ L.length - k+i:=by omega
   rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
   · simp only [heq];exact le_rfl
   · exact List.pairwise_iff_getElem.mp hsort (i+1) (L.length - k+i) hlt1 hlt2 hlt_idx
 unfold _f;omega

private lemma _ar {M S:Multiset ℕ} {k : ℕ}
   (hle:S≤ M) (hcard:S.card=k) :
   _e (M.sort (· ≤ ·)) k≤ S.sum:=by
 by_cases hk0:k=0
 · subst hk0;simp [_e]
 · exact _bI hle hcard (by omega)

private lemma _bK {M S:Multiset ℕ} {k : ℕ}
   (hle:S≤ M) (hcard:S.card=k) :
   S.sum≤ _f (M.sort (· ≤ ·)) k:=by
 have hk_le:k≤ M.card:=hcard ▸ Multiset.card_le_card hle
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 have hMR:S+(M - S)=M:=by rw [add_comm];exact Multiset.sub_add_cancel hle
 have hR_card:(M - S).card=M.card - k:=by
   have:=congrArg Multiset.card hMR;rw [card_add,hcard] at this;omega
 have hmin_R:_e L (M.card - k)≤ (M - S).sum :=
   _ar (Multiset.sub_le_self M S) hR_card
 have hcomp:=_bU L (k:=M.card - k) (by omega)
 rw [hlen,show M.card - (M.card - k)=k by omega] at hcomp
 have hLs:L.sum=M.sum:=by rw [← sum_coe,hcoe]
 have hMs:S.sum+(M - S).sum=M.sum:=by
   have:=congrArg Multiset.sum hMR;rwa [sum_add] at this
 omega

private lemma _b {m:Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,k≤ x) :
   k * m.card≤ m.sum:=by
 simpa [mul_comm] using _i h

private noncomputable def _X {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_X p a).card

private lemma _q {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _X p a↔p.SameCycle a x:=by
 classical
 simp [_X]

private lemma _cl {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _X p a :=
 _q.mpr (SameCycle.refl p a)

private lemma _c0 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_X p a=_X p b:=by
 ext x
 simp only [_q];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bq {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_X p a) (_X p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_q.mp ha).trans (_q.mp hb).symm)

private lemma _bv {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_X p a={a}:=by
 ext x
 simp only [_q,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _av {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_X p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_q,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cr {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_cl p a⟩

private lemma _ah {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _av hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bv h]

private lemma _aZ {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_av h]

private lemma _o {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_c0 h]

private lemma _an {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_X p⁻¹ a=_X p a:=by
   ext x
   simp only [_q]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aD {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _z {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _Y {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _M {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _t {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _A {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_Y p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_Y p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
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
       exact _M h1
   exact _M (by rw [hstep a n hr,hn])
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
       exact (_M h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_z p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _M (by rw [hstep b n hr,hn])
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

private lemma _aY {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_M rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _M hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _M (by rw [hpow n,hn])

private lemma _p {α : Type*} [Fintype α] [DecidableEq α]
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
   (_A p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_A p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _a6 {α : Type*} [Fintype α] [DecidableEq α]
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
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aY p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _be {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_X (swap a b * p) a=_X p a ∪ _X p b:=by
   ext x
   simp only [_q,mem_union];exact _A p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bq hab)]

private lemma _aF {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_X (p * swap a b) a=_X p a ∪ _X p b:=by
   ext x
   simp only [_q,mem_union];exact _p p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bq hab)]

private lemma _bM {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_X (swap a b * p) x=_X p x:=by
   ext y
   simp only [_q];exact _aY p ha hb
 simp [oL,horb]

private lemma _b5 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_X (p * swap a b) x=_X p x:=by
   ext y
   simp only [_q];exact _a6 p ha hb
 simp [oL,horb]

private def _x {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _a7 {m : ℕ} (p:Perm (Fin m)):_x p 0=0:=rfl

private lemma _J {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _x p i.succ=(p i).succ:=rfl

private lemma _co {m : ℕ}:_x (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _c4 {m : ℕ} (p q:Perm (Fin m)):_x (p * q)=_x p * _x q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cv {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _x (p ^ k)=(_x p) ^ k:=by
 induction k with
 | zero => exact _co
 | succ k ih => rw [pow_succ,pow_succ,_c4,ih]

private lemma _P {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_x p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cv,_J] at hk;exact _M (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _M (by rw [← _cv,_J,hk])

private lemma _E {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_x p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_a7 p);exact Fin.succ_ne_zero i this.symm

private lemma _bE {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_x p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_x p)⁻¹ = _x p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_a7]
   · rw [Perm.inv_eq_iff_eq];simp [_J]
 have hpow : ∀ n : ℤ,(_x p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _J,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_J,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _ag {m : ℕ} (p:Perm (Fin m)):oL (_x p) 0=1 :=
 (_ah (_x p) 0).mpr (_a7 p)

private lemma _T {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_x p) i.succ=oL p i:=by
 have hbij:_X (_x p) i.succ=(_X p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_q,_E]
   · simp only [_q,mem_image,_P,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _cn {m : ℕ} (p:Perm (Fin m)) :
   (_x p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_x p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_a7]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_J]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _H {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_x p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_x p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_J]
 have hqu:q u.succ=0:=by simp [q,t,_a7]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_J]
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

private lemma _ao {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _x p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _x p)⁻¹ = _x p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _t,hinv_eq,_H,_t]

private def _d {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _Z {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_d]

private lemma _ad {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_d]

private lemma _bN {d₁ d₂ : ℕ} :
   _d (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _bn {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _d (p₁ * q₁) (p₂ * q₂)=_d p₁ p₂ * _d q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _ay {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_d p₁ p₂)⁻¹ = _d p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bn,mul_inv_cancel,mul_inv_cancel,_bN])).symm

private lemma _bg {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_Z,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ay,_Z,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bW {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_ad,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ay,_ad,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _b8 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bg] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bg p₁ p₂ k a⟩

private lemma _b9 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bW] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bW p₁ p₂ k a⟩

private lemma _n {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_bg] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _L {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_X (_d p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_X p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image,_b8];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_q,mem_image];constructor
     · intro hsc;exact absurd hsc (_n p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _a5 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_X (_d p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_X p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_n p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_q,mem_image,_b9];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bF {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _s {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _ck {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _r {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aM {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _al {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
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
 have horb_q:_X q a=_X p a ∪ _X p b:=by
   ext x
   simp only [_q,mem_union];exact _A p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_A p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _av hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bq hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_A p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_A p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_A p hab (p x)).mp h with h1 | h2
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_ah p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aZ hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aD q;have hple:=_aD p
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

private lemma _U {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bF];exact _al p hab

private lemma _b4 {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_ah p u).mpr hpu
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
   have horb:_X p u=Finset.univ:=by
     ext x
     simp only [_q,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _ae {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_x p)=fullCycleType p+{1}:=by
 have hle:=_aD p;simp only [fullCycleType,_cn]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _F {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cr p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_ah,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_b2];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_ah p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aZ hu_ne];exact ho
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
       rw [_aZ hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _k {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _F];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _c8 {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_F p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_F,_F,_F]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_d p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_L]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a5]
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

private lemma _bf {d₁ d₂ : ℕ}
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
     simp only [Perm.mul_apply,_Z]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_ad y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_Z]
   | inr b =>
     simp only [Perm.mul_apply,_ad]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_Z y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_ad]
 calc (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂
     = _d x₁ x₂ * (swap j₁ j₂ * _d y₁ y₂) * swap i₁ i₂ * _d z₁ z₂ := by group
   _=_d x₁ x₂ * (_d y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _d z₁ z₂ := by rw [hcomm]
   _=_d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by group
   _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bn,_bn]
   _=1:=by rw [hxyz₁,hxyz₂,_bN]

private lemma _b1 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_d x₁ x₂ * swap j₁ j₂) (_d y₁ y₂ * swap i₁ i₂) (_d z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_bf hxyz₁ hxyz₂ u₁ u₂;rw [_r hxyz'];set y':=_d y₁ y₂ * swap i₁ i₂;set z':=_d z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_d y₁ y₂).SameCycle i₁ a
     · have hb1:(_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_p (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_p (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_d y₁ y₂).SameCycle i₂ a
       · have hb2:(_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_p (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_p (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_a6 (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_r hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_b8 y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_Z z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_z] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_r hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_b9 y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_ad z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_z] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_ad]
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

private lemma _cw {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_x x * ty;let y':=_x y;let z':=t * _x z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _x y=_x y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a7,_J]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a7,_J]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_J,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_x x * (ty * _x y) * (t * _x z):=by simp [x',y',z',mul_assoc]
     _=_x x * (_x y * t) * (t * _x z):=by rw [hty_conj]
     _=_x x * _x y * (t * t) * _x z:=by group
     _=_x x * _x y * _x z:=by simp [t]
     _=_x (x * y * z):=by rw [← _c4,← _c4]
     _=1:=by rw [hxyz,_co]
 have htr':Transitive x' y' z':=by
   rw [_r hmul];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_a7]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_J,_a7,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_J,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_Y g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_x x).SameCycle (y u).succ 0:=_E x (y u);have hnz : ¬ (_x z).SameCycle u.succ 0:=_E z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_U (_x x) hnx;rw [_ae,_T,_ag] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_ae y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_al (_x z) hnz;rw [_ae,_T,_ag] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_A (_x z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_ag y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _o hz_sc0,_be (_x z) hnz,_T,_ag]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_x z).SameCycle u.succ e.succ:=fun h =>
     hne ((_P z u e).mp h)
   have h2 : ¬ (_x z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _E z e h.symm
   refine ⟨by rw [_bM (_x z) h1 h2,_T],fun hsc => ?_⟩
   rcases (_A (_x z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_x z).SameCycle u.succ e.succ:=(_P z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_A (_x z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_be (_x z) hnz,_T,_ag,
     _o hse]
 · intro e;exact ⟨_T y e,fun f => _P y e f⟩

private lemma _cq {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _x x * t;let y':=t * _x y;let z':=_x z * t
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
   calc x' * y' * z'=t * _x x * (t * t) * _x y * _x z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_x x * _x y * _x z) * t:=by simp [t,mul_assoc]
     _=t * _x (x * y * z) * t:=by rw [← _c4,← _c4]
     _=1:=by rw [hxyz,_co,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_r hmul];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_a7]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_J,_a7,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_J,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_a7,_J]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_J]⟩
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
       rw [← h',_Y g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_x y).SameCycle u.succ 0:=_E y u;have hnz : ¬ (_x z).SameCycle u.succ 0:=_E z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _x x * t⁻¹ by rw [← htinv],_bF,_ae]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_al (_x y) hny;rw [_ae,_T,_ag] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_U (_x z) hnz;rw [_ae,_T,_ag] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_x y).SameCycle u.succ e.succ:=fun h =>
     hne ((_P y u e).mp h)
   have h2 : ¬ (_x y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _E y e h.symm
   refine ⟨by rw [_bM (_x y) h1 h2,_T],fun hsc => ?_⟩
   rcases (_A (_x y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_x y).SameCycle u.succ e.succ:=(_P y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_A (_x y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_be (_x y) hny,_T,_ag,
     _o hse]
 · intro e hne
   have h1 : ¬ (_x z).SameCycle u.succ e.succ:=fun h =>
     hne ((_P z u e).mp h)
   have h2 : ¬ (_x z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _E z e h.symm
   refine ⟨by rw [_b5 (_x z) h1 h2,_T],fun hsc => ?_⟩
   rcases (_p (_x z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_x z).SameCycle u.succ e.succ:=(_P z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_p (_x z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_aF (_x z) hnz,_T,_ag,
     _o hse]

private def _h (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a4 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_h d b c):_h d' b c:=by
 subst h;exact ht

private lemma _Q {d : ℕ} {b c:Multiset ℕ}
   (ht:_h d b c):_h d c b:=by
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
   simp only [oL];congr 1;ext v;simp only [_q];exact _t x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_s,hfx,add_comm]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _cd:_h 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_bv (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _ce (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _cq hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _x x * t;let y':=t * _x y;let z':=_x z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_x x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _x x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _x x * t⁻¹) ^ n=t * (_x x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _x x * t⁻¹) ^ n=t * (_x x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_X x' g').card=(_X (_x x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_q] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_q] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_q,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_T,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _x x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_J]
     rw [h1,h2,_bE];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_a7]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_a7]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ao y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ao y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_H z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_H z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _V {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_h d b ((y0 - m)::ₘc)) :
   _h (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _k hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _o hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _o hu_face,hgoL]
 rcases _cw hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_x x * swap (y u).succ (0:Fin (d+1));let y1:=_x y;let z1:=swap u.succ (0:Fin (d+1)) * _x z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_H x (y u) g (y u)).mpr hu_face;rw [_o hsc_gu];have hns : ¬ (_x x).SameCycle (y u).succ 0:=_E x (y u);have ho:=_aF (_x x) hns;rw [_T,_ag,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_H x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_a7]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a7] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bE y e w).mpr hw1,
       by simpa [y1,_J] using (_H x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a7] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ao z u e w).mpr hw1,
       by simpa [y1,_J] using (_H x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _ce (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a4 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _cg {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_h d b c) :
   _h (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_Y,hkl]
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_Y,hkz]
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
   rw [_r hXYZ'];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_q] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_q,hsc_congr];exact _q.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_X Yp (e,k)=_X y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_q,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_X Zp (e,k)=_X z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_q,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_q,hXp_sc0] at h;exact _q.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_q,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_q.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_q.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_ah Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _k h with ⟨u,hu⟩;exact (_cr _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _k hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _cr p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_F]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _F]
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
         rcases _k h with ⟨u,hu⟩;exact (_cr _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _k h with ⟨u,hu⟩;exact (_cr _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_F,count_add,mul_add,_F]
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aD x;omega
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

private lemma _aJ {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _aC (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_a8 (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_a8 (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_cm hyc_in hy2_er))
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
       apply _i;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _i;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
       have hz2:z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3':c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4':c.erase y2=yc::ₘc_rem:=by rw [h3',erase_cons_head]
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
   _h d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _h d b c:=by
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
         subst hd1;exact _cd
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
             _i (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_Q hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_i (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_V (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_Q (_a4 (d':=d) (by omega) hatt)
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
             _i (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_i (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_V (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a4 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _h d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _aW hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
                 _i (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_i (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_V (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a4 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _aX hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _aC (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _h d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_Q hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_V (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_Q (_a4 (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_a8 (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _i (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_i (s:=c_er.erase z) (m:=g1)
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
                   rw [← hcer_sum];exact _i (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_a8 (by simp) (fun z hz => by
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
               have hsub_s:=_Q hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_V (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_Q (_a4 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _Q (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _aX hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _aX hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _aW hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _aW hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _aJ hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _aC hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_V (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a4 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aJ hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _aC hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_V (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_Q (_a4 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_a8 hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bV hg_pos hgb;have hdc:=_bV hg_pos hgc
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
     have hpos':0 < (b'+c').gcd:=_a8 (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_cg hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a4 (Nat.div_mul_cancel hdg) hinf

private def _g (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _ap {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_g d b c w v):_g d' b c w v:=by
 subst h;exact ht

private lemma _bi {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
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
 · rw [_s,hfx,add_comm c.card b.card]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · rw [_an,hzu]
 · rw [_an,hyu]

private lemma _c2 {d₁ d₂ : ℕ}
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
         simp only [τ,swap_mul_self,mul_one,← _bn]
     _=1:=by rw [hxyz₁,hxyz₂,_bN]
 rw [_aM hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_d y₁ y₂).SameCycle e₁ e₂ := _n y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_p (_d y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_p (_d y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _Z y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_p (_d y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _ad y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_Z]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ay,_Z,_Y]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_Z]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ay]
           rw [hinv,Perm.mul_apply,_Z,_Y,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aM hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_ad]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ay,_ad,_Y]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_ad]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ay]
           rw [hinv,Perm.mul_apply,_ad,_Y,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aM hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_Y,hgbe]

private lemma _c5 {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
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
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_d x₁ x₂;let y':=_d y₁ y₂ * τ;let z' := τ * _d z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bn]
     _=1:=by rw [hxyz₁,hxyz₂,_bN]
 have htr':Transitive x' y' z' :=
   _c2 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_I,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_U (_d y₁ y₂) (_n y₁ y₂ u₁ u₂);rw [_L,_a5,hyu₁,hyu₂,_I,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_W,
             cons_add,add_cons,_W]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_al (_d z₁ z₂) (_n z₁ z₂ u₁ u₂);rw [_L,_a5,hzu₁,hzu₂,_I,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_W,
             cons_add,add_cons,_W]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _aO {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_h (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _g d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _k (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _o hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _o hxu₁,hgoL,hcard_sub]
 rcases _cw hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_x x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_x x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_x x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_aK _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_x y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_W]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _x z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _x z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _x z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_aK _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _ap hdim
 refine ⟨_x x₀ * swap (y₀ u₁).succ 0,_x y₀,swap u₁.succ 0 * _x z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _c7 {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_h (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _g d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _bi (_aO hw2 hd1 (by omega) (_Q hmt))

private lemma _aa {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aD p;omega

private lemma _cj {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _x x * t;let y':=t * _x y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_J]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_x x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _x x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_x x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_q] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_q] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_T]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _P x (y a) (y b)

private lemma _ci {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_g d (w::ₘbr) (v::ₘcr) w v) :
   _g (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _cq hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _x x * t;let y':=t * _x y;let z':=_x z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_aa x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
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

private lemma _bL (t : ℕ) :
   ∀ {d w v : ℕ} {br cr:Multiset ℕ},
   _g d (w::ₘbr) (v::ₘcr) w v →
   _g (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_ci (ih ht);simpa [Nat.add_assoc] using h1

private lemma _bQ {d w v : ℕ} {br cr:Multiset ℕ}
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
     _a8 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:br.card+cr.card+1≤ d - (w - 1):=by
     have:1 * (br.card+cr.card)≤ ((v - w)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hw1 hbsum;omega
   have hmt:_h (d - w) br ((v - w)::ₘcr):=by
     apply _y (br.card+cr.card+1)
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
     _aO (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_bL (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _ap h1 hsh
 · have hmin:min w v=v:=Nat.min_eq_right (le_of_lt hgt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=w - v:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((w - v)::ₘ(br+cr)).gcd :=
     _a8 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:cr.card+br.card+1≤ d - (v - 1):=by
     have:1 * (br.card+cr.card)≤ ((w - v)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hv1 hcsum;omega
   have hmt:_h (d - v) ((w - v)::ₘbr) cr:=by
     apply _y (br.card+cr.card+1)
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
     _c7 (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_bL (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _ap h1 hsh

private lemma _bG (t : ℕ) (ht:1≤ t):_h t {t} {t}:=by
 apply _y 2
 · simp
 · exact singleton_ne_zero _
 · exact singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _bP ht (gcd_dvd (by simp))
   omega

private lemma _bz {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _h d br cr:=by
 apply _y (br.card+cr.card)
 · rfl
 · exact hbr_ne
 · exact hcr_ne
 · intro x hx;have:=hge2 x (mem_add.mpr (Or.inl hx));omega
 · intro y hy;have:=hge2 y (mem_add.mpr (Or.inr hy));omega
 · exact hbsum
 · exact hcsum
 · set g:=(br+cr).gcd
   by_cases hg1:g≤ 1
   · have hsum2:=_i (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add,hbsum,hcsum] at hsum2;have hsub:br.card+cr.card - 1≤ br.card+cr.card:=Nat.sub_le _ _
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
     have hsum2g:=_i (s:=br+cr) (m:=2 * g) h2g;rw [card_add,sum_add,hbsum,hcsum] at hsum2g
     have hmul:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
     have hsub:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
       Nat.mul_le_mul_left g (Nat.sub_le _ _)
     omega

private lemma _as {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_h dL brL (t::ₘcrL))
   (hR:_h dR (t::ₘbrR) crR) :
   _g (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_aa x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_g (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _aO (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_ah y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_ah z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_ah x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _c8 x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _k ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _o hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _o hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_d x₁ x₂ * swap j₁ j₂;let Y:=_d y₁ y₂ * swap i₁ i₂;let Z:=_d z₁ z₂;have hXYZ:X * Y * Z=1:=_bf hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_b1 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _n x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_U (_d x₁ x₂) hnot_x;rw [_I,_L,_a5,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_aa x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_aa x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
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
   have h:=_U (_d y₁ y₂) hnot_y;rw [_I,_L,_a5,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_d z₁ z₂ from rfl,_I,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_d y₁ y₂ * swap i₁ i₂ from rfl,_aF (_d y₁ y₂) hnot_y,
     _L,_a5,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_d z₁ z₂ from rfl,_L,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _aj {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_h d br cr) :
   _g (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_as ht1 hd1 hmt (_bG t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_ap hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _bA {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_h d br cr) :
   _g (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _bi (_aj ht1 hd1 ht_mem (_Q hmt))

private lemma _bk {b0 A r1 r2 t_max y : ℕ} {C2:Multiset ℕ}
   (hb0_2:2≤ b0) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ z ∈ C2,2≤ z)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hy_mem:y ∈ C2) (hy_mod:y % b0≠ 0) (ht_le:b0 - y % b0≤ t_max) :
   _g (A * b0+(b0 - y % b0)+1)
     (((b0 - y % b0)+1)::ₘMultiset.replicate A b0)
     (((b0 - y % b0)+1)::ₘC2) ((b0 - y % b0)+1) ((b0 - y % b0)+1):=by
 set r:=y % b0;set t:=b0 - r
 have hr_lt:r < b0:=Nat.mod_lt y (by omega)
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y+t):=by
   have h1:y=b0 * (y / b0)+r:=(Nat.div_add_mod y b0).symm;refine ⟨y / b0+1,?_⟩
   conv_lhs => rw [h1]
   rw [mul_add,mul_one];dsimp [t];omega
 set x:=(y+t) / b0;have hxb0:x * b0=y+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=by
   have hle:b0≤ y+t:=by have:=Nat.mod_le y b0;omega
   exact Nat.div_pos hle (by omega)
 have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by
   have:=Multiset.card_erase_add_one hy_mem;omega)
 have hCrem_sum:(C2.erase y).sum+y=A * b0:=by
   have:=Multiset.sum_erase hy_mem;omega
 have hCrem_gt:t < (C2.erase y).sum:=by
   rcases exists_mem_of_ne_zero hCrem_ne with ⟨y',hy'⟩;have hy'_gt:t_max < y':=hgt_all y' (mem_of_mem_erase hy');have hy'_le:y'≤ (C2.erase y).sum:=le_sum_of_mem hy';omega
 have hx_lt_A:x < A:=by
   have:x * b0 < A * b0:=by omega
   exact Nat.lt_of_mul_lt_mul_right this
 have hL:_h (x * b0) (Multiset.replicate x b0) (t::ₘ{y}):=by
   apply _y (x+2)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_singleton.mp ha'];have:=hC2_bd y hy_mem;omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘ{y})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy:gL ∣ y:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_singleton_self _))))
     have hne_b0:gL≠ b0:=fun h => by
       rw [h] at hgy;exact hy_mod (Nat.mod_eq_zero_of_dvd hgy)
     have h2gL:2 * gL≤ b0:=by
       rcases hgb0 with ⟨q,hq⟩
       have hq0:q≠ 0:=by intro h;subst h;omega
       have hq1:q≠ 1:=by intro h;subst h;rw [mul_one] at hq;exact hne_b0 hq.symm
       have hq2:2≤ q:=by omega
       nlinarith only [hq,hq2]
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘ{y}).card - 1=x+1:=by simp
     rw [hcard_L];nlinarith only [h2gL,hx1]
 have hR:_h ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) (C2.erase y):=by
   apply _y ((A - x)+1+(C2.erase y).card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact hCrem_ne
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (mem_of_mem_erase ha);omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2.erase y).gcd
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+(C2.erase y).card - 1 =
         (A - x)+(C2.erase y).card:=by simp only [card_cons,card_replicate];omega
     rw [hcard_R]
     by_cases hg1:gR≤ 1
     · have h2c:=_i (s:=C2.erase y) (m:=2)
         (fun a ha => hC2_bd a (mem_of_mem_erase ha))
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       nlinarith only [hg1,h2c,hsum_R,hb0_2,ht1]
     · have hg2:2≤ gR:=by omega
       have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
         (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
       have hgt:gR ∣ t:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hgy:gR ∣ y:=by
         have hd1:gR ∣ (x * b0):=dvd_mul_of_dvd_right hgb0 x;rw [hxb0] at hd1;exact (Nat.dvd_add_left hgt).mp hd1
       have hgdvd_all : ∀ a ∈ Multiset.replicate A b0+C2,gR ∣ a:=fun a ha => by
         rcases mem_add.mp ha with hb | hc
         · rw [mem_replicate] at hb;rw [hb.2];exact hgb0
         · by_cases hay:a=y
           · rw [hay];exact hgy
           · exact gcd_dvd (mem_add.mpr (Or.inr ((mem_erase_of_ne hay).mpr hc)))
       have hnot_mem:gR ∉ Multiset.replicate A b0+C2 :=
         hnodiv gR hg2 (hgdvd_all r1 hr1) (hgdvd_all r2 hr2)
       have h2g_b0:2 * gR≤ b0:=by
         rcases hgb0 with ⟨q,hq⟩
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by
           intro h;subst h;rw [mul_one] at hq
           exact hnot_mem (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,hq.symm⟩)))
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       have h2g_cr : ∀ a ∈ C2.erase y,2 * gR≤ a:=fun a ha => by
         have hga:=hgdvd_all a (mem_add.mpr (Or.inr (mem_of_mem_erase ha)));rcases hga with ⟨q,hq⟩;have ha2:=hC2_bd a (mem_of_mem_erase ha)
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by
           intro h;subst h;rw [mul_one] at hq;exact hnot_mem (mem_add.mpr (Or.inr (hq ▸ mem_of_mem_erase ha)))
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       have hsum_cr:=_i h2g_cr
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       have hmul_b:(A - x) * (2 * gR)≤ (A - x) * b0:=Nat.mul_le_mul_left _ h2g_b0;nlinarith only [hsum_cr,hsum_R,hmul_b,ht1]
 have hsp:=_as ht1 (by nlinarith only [hx1,hb0_2]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_ap hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hce_C:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy_mem]
 rw [hrep_B,hce_C] at hsp';exact hsp'

private lemma _bl {b0 A t_max y0 : ℕ} {C2:Multiset ℕ}
   (hb0_ge3:3≤ b0) (ht_le_tmax:b0 - 2≤ t_max)
   (hC2_bd : ∀ z ∈ C2,2≤ z) (hsum:C2.sum=A * b0)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1)
   (hy0_mem:y0 ∈ C2) (hy0_mod1:y0 % b0=1) :
   _g (A * b0+(b0 - 2)+1)
     (((b0 - 2)+1)::ₘMultiset.replicate A b0)
     (((b0 - 2)+1)::ₘC2) ((b0 - 2)+1) ((b0 - 2)+1):=by
 set ones:=C2.filter (fun y => y % b0=1)
 have hones_card:3≤ ones.card:=by
   have hsum_mod:C2.sum % b0=ones.card % b0:=by
     have : ∀ s:Multiset ℕ,(∀ y ∈ s,y % b0=0∨y % b0=1) →
         s.sum % b0=(s.filter (fun y => y % b0=1)).card % b0:=by
       intro s;induction s using induction_on with
       | empty => intro _;simp
       | cons a s ih =>
         intro hall;have ha:=hall a (mem_cons_self _ _);have hs:=ih (fun y hy => hall y (mem_cons_of_mem hy));rcases ha with ha0 | ha1
         · rw [sum_cons,Nat.add_mod,ha0,zero_add,Nat.mod_mod,hs,
             Multiset.filter_cons_of_neg s (by omega)]
         · rw [sum_cons,Nat.add_mod,ha1,hs,
             Multiset.filter_cons_of_pos (p:=fun y => y % b0=1) s ha1,card_cons]
           conv_rhs => rw [Nat.add_mod,Nat.mod_eq_of_lt (by clear * - hb0_ge3;omega:1 < b0),add_comm]
     exact this C2 hall_mod1
   rw [hsum,Nat.mul_mod_left] at hsum_mod;have hdvd:b0 ∣ ones.card:=Nat.dvd_of_mod_eq_zero hsum_mod.symm
   have hpos:0 < ones.card:=card_pos.mpr (_a
     (Multiset.mem_filter.mpr ⟨hy0_mem,hy0_mod1⟩))
   exact le_trans hb0_ge3 (Nat.le_of_dvd hpos hdvd)
 have hones_ne1:ones≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hones_ne1 with ⟨y1,hy1_o⟩;have hy1_mem:y1 ∈ C2:=(Multiset.mem_filter.mp hy1_o).1;have hy1_m:y1 % b0=1:=(Multiset.mem_filter.mp hy1_o).2
 have hones_ne2:ones.erase y1≠ 0:=card_pos.mp (by
   have:=Multiset.card_erase_add_one hy1_o;omega)
 rcases exists_mem_of_ne_zero hones_ne2 with ⟨y2,hy2_o1⟩;have hy2_o:y2 ∈ ones:=mem_of_mem_erase hy2_o1;have hy2_m:y2 % b0=1:=(Multiset.mem_filter.mp hy2_o).2
 have hones_ne3:(ones.erase y1).erase y2≠ 0:=card_pos.mp (by
   have h1:=Multiset.card_erase_add_one hy1_o
   have h2:=Multiset.card_erase_add_one hy2_o1;omega)
 rcases exists_mem_of_ne_zero hones_ne3 with ⟨y3,hy3_o2⟩;have hy3_m:y3 % b0=1:=(Multiset.mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hy3_o2))).2
 have hle_C2:y1::ₘy2::ₘ{y3}≤ C2:=by
   have h1:y1::ₘy2::ₘ{y3}≤ ones:=by
     have h3:{y3}≤ (ones.erase y1).erase y2:=Multiset.singleton_le.mpr hy3_o2;have h2:=Multiset.cons_le_cons y2 h3;rw [cons_erase hy2_o1] at h2;have h1':=Multiset.cons_le_cons y1 h2
     rwa [cons_erase hy1_o] at h1'
   exact le_trans h1 (Multiset.filter_le _ _)
 rcases Multiset.le_iff_exists_add.mp hle_C2 with ⟨C2_rest,hC2_sp⟩;set C2_rem:=y3::ₘC2_rest
 have hC2_eq:y1::ₘy2::ₘC2_rem=C2:=by
   rw [hC2_sp];simp only [C2_rem,← singleton_add];abel
 set t:=b0 - 2
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y1+y2+t):=by
   have h1:y1=b0 * (y1 / b0)+1:=by rw [← hy1_m];exact (Nat.div_add_mod y1 b0).symm
   have h2:y2=b0 * (y2 / b0)+1:=by rw [← hy2_m];exact (Nat.div_add_mod y2 b0).symm
   refine ⟨y1 / b0+y2 / b0+1,?_⟩
   conv_lhs => rw [h1,h2]
   rw [mul_add,mul_add,mul_one];dsimp [t];omega
 set x:=(y1+y2+t) / b0;have hxb0:x * b0=y1+y2+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=Nat.div_pos (by have:=hC2_bd y1 hy1_mem;omega) (by omega)
 have hCrem_sum:C2_rem.sum+y1+y2=A * b0:=by
   have:=congrArg Multiset.sum hC2_eq;simp only [sum_cons] at this;omega
 have hy3_gt:t < C2_rem.sum:=by
   have hy3_in:y3 ∈ C2:=hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _));have h1:=hgt_all y3 hy3_in;have h2:y3≤ C2_rem.sum:=le_sum_of_mem (mem_cons_self _ _);omega
 have hx_lt_A:x < A:=Nat.lt_of_mul_lt_mul_right (by omega:x * b0 < A * b0)
 have hL:_h (x * b0) (Multiset.replicate x b0) (t::ₘy1::ₘ{y2}):=by
   apply _y (x+3)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha1
     · omega
     · rcases mem_cons.mp ha1 with ha_eq | ha2
       · rw [ha_eq];have:=hC2_bd y1 hy1_mem;omega
       · rw [mem_singleton.mp ha2];have:=hC2_bd y2 (hC2_eq ▸ mem_cons_of_mem (mem_cons_self _ _));omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘy1::ₘ{y2})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy1:gL ∣ y1:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
     have hgL1:gL=1:=by
       have h1:gL ∣ (y1 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy1;rw [hy1_m] at h1;exact Nat.eq_one_of_dvd_one h1
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘy1::ₘ{y2}).card - 1=x+2:=by simp
     rw [hgL1,one_mul,hcard_L];nlinarith only [hb0_ge3,hx1]
 have hR:_h ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) C2_rem:=by
   apply _y ((A - x)+1+C2_rem.card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha));omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2_rem).gcd
     have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
       (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
     have hgy3:gR ∣ y3:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hgR1:gR=1:=by
       have h1:gR ∣ (y3 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy3;rw [hy3_m] at h1;exact Nat.eq_one_of_dvd_one h1
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+C2_rem.card - 1=(A - x)+C2_rem.card:=by
       simp only [card_cons,card_replicate];omega
     rw [hgR1,one_mul,hcard_R]
     have h2c:=_i (s:=C2_rem) (m:=2)
       (fun a ha => hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha)))
     have hsum_R:C2_rem.sum=(A - x) * b0+t:=by
       have h1:x * b0+(A - x) * b0=A * b0:=by
         rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
       omega
     nlinarith only [h2c,hsum_R,hb0_ge3,ht1]
 have hsp:=_as ht1 (by nlinarith only [hx1,hb0_ge3]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_ap hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hC_eq':(y1::ₘ{y2})+C2_rem=C2:=by
   rw [← hC2_eq];simp only [← singleton_add];abel
 rw [hrep_B,hC_eq'] at hsp';exact hsp'

private lemma _aB {w v b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hb0_2:2≤ b0) (hb0_w:b0≤ w) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _g (A * b0+t+1) ((t+1)::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v
   · simp only [t_max,heq,↓reduceIte];omega
   · simp only [t_max,heq,↓reduceIte];omega
 have hB2_ne:Multiset.replicate A b0≠ 0:=card_pos.mp (by simp;omega)
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hge2_all : ∀ x ∈ Multiset.replicate A b0+C2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hb | hc
   · rw [mem_replicate] at hb;omega
   · exact (hC2_bd x hc).1
 by_cases hcase1 : ∃ c ∈ C2,c≤ t_max
 · rcases hcase1 with ⟨c,hc_mem,hc_le⟩;have hc2:2≤ c:=(hC2_bd c hc_mem).1
   have hmt:_h (A * b0) (Multiset.replicate A b0) C2 :=
     _bz hB2_ne hC2_ne hr1 hr2 hge2_all
       (by simp [sum_replicate,smul_eq_mul]) hsum hnodiv
   exact ⟨c,by omega,by omega,by omega,
     _aj (by omega) (by nlinarith only [hA2,hb0_2]) hc_mem hmt⟩
 push Not at hcase1
 have hex_ndvd : ∃ y0 ∈ C2,¬ (b0 ∣ y0):=by
   by_contra hall
   push Not at hall
   have hb0_dvd : ∀ x ∈ Multiset.replicate A b0+C2,b0 ∣ x:=fun x hx => by
     rcases mem_add.mp hx with hb | hc
     · rw [mem_replicate] at hb;rw [hb.2]
     · exact hall x hc
   exact hnodiv b0 hb0_2 (hb0_dvd r1 hr1) (hb0_dvd r2 hr2)
     (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
 by_cases hcase2 : ∃ y ∈ C2,y % b0≠ 0∧b0 - y % b0≤ t_max
 · rcases hcase2 with ⟨y,hy_mem,hy_mod,ht_le⟩
   have hr_lt:y % b0 < b0:=Nat.mod_lt y (by omega)
   exact ⟨b0 - y % b0,by omega,by omega,by omega,
     _bk hb0_2 hA2 hC2_card (fun z hz => (hC2_bd z hz).1)
       hsum hr1 hr2 hnodiv hcase1 hy_mem hy_mod ht_le⟩
 push Not at hcase2
 have hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1:=by
   intro y hy
   by_cases h0:y % b0=0
   · exact Or.inl h0
   · right;have hgt:t_max < b0 - y % b0:=hcase2 y hy h0
     by_cases hwv_eq:w=v
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt
       by_cases hb0_eq:b0=w
       · have hy_lt:y < b0:=by
           have hle:=(hC2_bd y hy).2;have hne:y≠ b0:=fun h => h0 (by rw [h,Nat.mod_self])
           omega
         have hmod_eq:y % b0=y:=Nat.mod_eq_of_lt hy_lt
         have hy2:y=2:=by have:=(hC2_bd y hy).1;omega
         have hb0_4:b0=4:=by
           have h1:=hcase1 y hy;simp only [t_max,hwv_eq,↓reduceIte] at h1;omega
         exfalso
         have h2dvd_all : ∀ z ∈ Multiset.replicate A b0+C2,2 ∣ z:=fun z hz => by
           rcases mem_add.mp hz with hb | hc
           · rw [mem_replicate] at hb;rw [hb.2,hb0_4];decide
           · have hz2:=(hC2_bd z hc).1;have hzw:=(hC2_bd z hc).2
             by_cases hz3:z=3
             · exfalso
               have h3:=hcase2 z hc (by rw [hz3,hb0_4];decide)
               simp only [t_max,hwv_eq,↓reduceIte,hz3,hb0_4] at h3;omega
             · have:z=2∨z=4:=by omega
               rcases this with rfl | rfl <;> decide
         exact hnodiv 2 le_rfl (h2dvd_all r1 hr1) (h2dvd_all r2 hr2)
           (mem_add.mpr (Or.inr (hy2 ▸ hy)))
       · omega
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 rcases hex_ndvd with ⟨y0,hy0_mem,hy0_ndvd⟩
 have hy0_mod1:y0 % b0=1:=by
   rcases hall_mod1 y0 hy0_mem with h0 | h1
   · exact absurd (Nat.dvd_of_mod_eq_zero h0) hy0_ndvd
   · exact h1
 have hb0_ge3:3≤ b0:=by
   by_contra hlt
   have hb0_2eq:b0=2:=by omega
   have hgt:=hcase2 y0 hy0_mem (by omega)
   rw [hy0_mod1,hb0_2eq] at hgt
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 have ht_le_tmax:b0 - 2≤ t_max:=by
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte]
     have hb0_ne:b0≠ w:=fun h => by
       have hle:=(hC2_bd y0 hy0_mem).2
       have hlt:y0 < b0:=by
         have hne:y0≠ b0:=fun he => by rw [he,Nat.mod_self] at hy0_mod1;omega
         omega
       rw [Nat.mod_eq_of_lt hlt] at hy0_mod1;have:=(hC2_bd y0 hy0_mem).1;omega
     omega
   · simp only [t_max,hwv_eq,↓reduceIte];omega
 exact ⟨b0 - 2,by omega,by omega,by omega,
   _bl hb0_ge3 ht_le_tmax (fun z hz => (hC2_bd z hz).1)
     hsum hcase1 hall_mod1 hy0_mem hy0_mod1⟩

private lemma _aT {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_h d₂ B_t (v_t::ₘC_t)) :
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
 rcases _k hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _o hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _o hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_r hxyz₁'];rw [_r hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_r hxyz₂'];rw [_r hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_d x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_d z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_d y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_bf hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_b1 hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_r hxyz];rw [_r halg'] at htr'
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
   have h:=_U (_d x₁⁻¹ x₂⁻¹) hnot_x
   rw [_I,_L,_a5,_s,_s,
     _an,_an,hfx₁,hfx₂,hfT_eq,_o hsc_x_z1,hxyu₀,
     _o hsc_x_z2,hxyu₂] at h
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
 have hy_eq:y=_d y₁ y₂ := by simp [y,Y',_ay]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_I,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_U (_d z₁⁻¹ z₂⁻¹) hnot_z
   rw [_I,_L,_a5,_s,_s,
     _an,_an,hfz₁,hfz₂,hzu₀,hzu₂] at h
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
     (_d p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Z,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ay,_Z,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_d p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Z,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ay,_Z,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_Z]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_p (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_p (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_a6 (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_a6 (_d z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_an,_b5 (_d z₁⁻¹ z₂⁻¹) hw1 hw2,
     _L,_an]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_p (_d z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_an,← _o hsc,
     _aF (_d z₁⁻¹ z₂⁻¹) hnot_z,_L,_a5,
     _an,_an,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _n x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_an,_b5 (_d x₁⁻¹ x₂⁻¹) hw1 hw2,
       _L,_an]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_an,← _o hjw,
       _aF (_d x₁⁻¹ x₂⁻¹) hnot_x,_L,_a5,
       _an,_an,_o hsc_x_z1,hxyu₀,_o hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_p (_d x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _n x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_a6 (_d x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_L]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _au {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_h d₂ (w_t::ₘB_t) C_t) :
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
   rw [_r hxyz₁'];rw [_r hxyz₁] at htr₁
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
   rw [_an,hz1_eq w]
   exact (_o (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _aT x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_s,hfx₁]) (by rw [_s,hfz₁])
   (by rw [_s,hfy₁]) (by rw [_an,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_Q ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_r hxyz];rw [_r hXYZ] at htrX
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
   rw [_an];exact (_o (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_t]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_s,hfx,hcard_comm]
 · rw [_s,hfz]
 · rw [_s,hfy]
 · intro a b hab;rw [_t];exact hzsc a b ((_t _ _ _).mpr hab)
 · intro a b h1 h3;rw [_t];exact hzdisj a b (mt (_t _ _ _).mp h1) (mt (_t _ _ _).mp h3)
 · intro w hw;rw [_an,hzo_out w (mt (_t _ _ _).mp hw),_an]
 · intro w hw;rw [_an,hzo_in w ((_t _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_an,hyo w,_an]
 · intro a b;rw [_t,hysc a b,_t]

private lemma _c6 {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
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
 rcases _cq hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _x x * t;let y':=t * _x y;let z':=_x z * t;have hxpres:=_cj (x:=x) (y:=y) u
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
           have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_J,swap_apply_of_ne_of_ne hne1 hne2]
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
         have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_J,swap_apply_of_ne_of_ne hne1 hne2]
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
           have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_J]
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
         have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_J]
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

private lemma _bu (t : ℕ) :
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
   rcases _c6 x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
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

private lemma _ct (k : ℕ) (hk:2≤ k) :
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
   rw [_aM hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_Y,hgeb]⟩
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
   · intro w hw;rw [_q] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_q];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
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
     rcases _k hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aa y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _k hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aa z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _k hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_aa x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _cf (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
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
     dsimp only;rw [hD0,hY0,hZ0,Nat.sub_self];rcases _ct k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,hyd,hzd,hxsc⟩;refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,?_,hz1,hx1,hyd,hzd,hxsc⟩;intro i;have h1:=hy1 (predK i)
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
     rcases _bu tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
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
     rcases _bu tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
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
       exact ⟨hoL_E,by rw [← _o hsc12,hoL_E],hsc12⟩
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
       exact ⟨hoL_E,by rw [← _o hsc12,hoL_E],hsc12⟩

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

private lemma _cs {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _h L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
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
     _bP (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_i (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _cb (Y Z:List ℕ) (hk:2≤ Y.length) (hlen:Z.length=Y.length)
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
     have h1:(∑ j:Fin k,Y[j.val])=Y.sum:=by conv_rhs => rw [this,List.sum_ofFn]
     exact_mod_cast h1
   have hZ_fn:(∑ j:Fin k,(Z[j.val]'(by omega) : ℤ))=(Z.sum : ℤ):=by
     have:Z=ofFn (fun j:Fin k => Z[j.val]'(by omega)):=by
       apply ext_getElem;simp [k,hlen];intro i hi _;simp
     have h1:(∑ j:Fin k,Z[j.val]'(by omega))=Z.sum:=by conv_rhs => rw [this,List.sum_ofFn]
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
   rw [hsum];conv_rhs => rw [this,List.sum_ofFn]
 have hY_ms:ofList (ofFn fun i:Fin k => eE i+eO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩) =
     (Y:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k];intro i hi _;simpa using hY_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hZ_ms:ofList (ofFn fun i:Fin k => eE i+eO i)=(Z:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k,hlen];intro i hi _;simpa using hZ_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hres:=_cf k hk eE eO heE heO;dsimp only at hres;rw [hY_ms,hZ_ms] at hres;have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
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

private def _v (d p q s : ℕ) (B C:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=B∧fullCycleType z=C ∧
   x * y * z=1∧Transitive x y z

private lemma _bh {d d' p q s : ℕ} (h:d=d') {B C:Multiset ℕ}
   (hr:_v d p q s B C):_v d' p q s B C :=
 _ck h hr

private lemma _bw {d p q s : ℕ} {B C:Multiset ℕ}
   (hr:_v d q p s B C):_v d p q s B C:=by
 rcases hr with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩

private lemma _a2 {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (hcr_pos : ∀ y ∈ cr,0 < y) (hsum:v1+cr.sum=d) :
   _g d {d} (v1::ₘcr) d v1:=by
 have hL_ne:(v1::ₘcr)≠ 0:=cons_ne_zero
 have hL_pos : ∀ y ∈ v1::ₘcr,0 < y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hmem
   · clear * - hv1;omega
   · exact hcr_pos y hmem
 have hmt0:_h (v1::ₘcr).sum (v1::ₘcr) {(v1::ₘcr).sum} :=
   _cs hL_ne hL_pos
 have hsum':(v1::ₘcr).sum=d:=by rw [sum_cons];exact hsum
 have hmt:_h d {d} (v1::ₘcr) :=
   _Q (_a4 hsum' (by simpa [hsum'] using hmt0))
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩
 have hv1_mem:v1 ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _k hv1_mem with ⟨u,hzu⟩;have hyu:oL y u=d:=_b4 hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _a9 {d w1 v1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hne:w1≠ v1)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:v1+cr.sum=d)
   (hgn:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd ∉ br+cr) :
   _g d (w1::ₘbr) (v1::ₘcr) w1 v1:=by
 apply _bQ hw1 hv1 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum;set g:=((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt
     have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _b (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _b (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 have hbd:br.sum+cr.sum+1≤ 2 * (d - min w1 v1):=by
   clear * - hne hbsum hcsum;omega
 clear * - htot hbd;omega

private lemma _by {d : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hgn:(br+cr).gcd ∉ br+cr) :
   _h d br cr:=by
 apply _y (br.card+cr.card) rfl hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum;set g:=(br+cr).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd hx;have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt
     have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _b (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _b (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have htot:2 * (g * (br.card+cr.card))≤ 2 * d:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc hbsum hcsum;omega
 have hle:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
   Nat.mul_le_mul_left g (Nat.sub_le _ 1)
 clear * - htot hle;omega

private lemma _aH {d w1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hlt : ∀ x ∈ br+cr,w1 < x)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d) :
   _h d (w1::ₘbr) cr:=by
 have hbr_pos : ∀ x ∈ w1::ₘbr,0 < x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h
   · clear * - hw1;omega
   · have:=hlt x (mem_add.mpr (Or.inl h));clear * - this hw1;omega
 have hcr_pos : ∀ y ∈ cr,0 < y:=fun y hy => by
   have:=hlt y (mem_add.mpr (Or.inr hy));clear * - this hw1;omega
 apply _y ((w1::ₘbr).card+cr.card) rfl cons_ne_zero
   hcr_ne hbr_pos hcr_pos (by rw [sum_cons];exact hbsum) hcsum
 set g:=((w1::ₘbr)+cr).gcd
 have hgw1:g≤ w1:=_bP (by clear * - hw1;omega)
   (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx;have hgt:w1 < x:=hlt x hx
   have hdvd:g ∣ x:=by
     apply gcd_dvd;rcases mem_add.mp hx with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
     · exact mem_add.mpr (Or.inr h)
   rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt2
     have hk01:k=0∨k=1:=by clear * - hlt2;omega
     rcases hk01 with rfl | rfl
     · clear * - hgt hw1;omega
     · simp at hgt;clear * - hgt hgw1;omega
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _b (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _b (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have hcard:(w1::ₘbr).card+cr.card - 1=br.card+cr.card:=by
   rw [card_cons];omega
 rw [hcard]
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 clear * - htot hbsum hcsum hw1;omega

private lemma _cx {y1 y2 z1 z2 : ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum:y1+y2=z1+z2) :
   ∃ (x y z:Perm (Fin (y1+y2))) (u1 u2:Fin (y1+y2)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=2::ₘ2::ₘMultiset.replicate (y1+y2 - 4) 1 ∧
     fullCycleType y=y1::ₘ{y2} ∧
     fullCycleType z=z1::ₘ{z2} ∧
     oL y u1=y1∧oL y u2=y2 ∧ ¬ y.SameCycle u1 u2 ∧
     oL z u2=z2 ∧
     oL x (y u1)=2∧oL x (y u2)=2 ∧ ¬ x.SameCycle (y u1) (y u2):=by
 let Y:List ℕ := [y1,y2];let Z:List ℕ := [z1,z2];let r0 : ℤ := max 0 ((y1 : ℤ) - (z1 : ℤ));have hr0:0≤ r0:=le_max_left _ _
 have hY2 : ∀ a ∈ Y,2≤ a:=by
   intro a ha;simp [Y] at ha;rcases ha with rfl | rfl <;> assumption
 have hZ2 : ∀ a ∈ Z,2≤ a:=by
   intro a ha;simp [Z] at ha;rcases ha with rfl | rfl <;> assumption
 have hYsum:Y.sum=y1+y2:=by simp [Y]
 have hZsum:Z.sum=z1+z2:=by simp [Z]
 have hpref : ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,
       if j.val < i.val then (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by have:=i.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ r0+Qcur∧r0+Qprev≤ (Y[i.val] : ℤ) - 2:=by
   intro ⟨iv,hiv⟩;have hYlen:Y.length=2:=rfl
   have hiv2:iv=0∨iv=1:=by clear * - hiv hYlen;omega
   rcases hiv2 with rfl | rfl
   · have hQp:(∑ j:Fin Y.length,if j.val < 0 then
         (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0)=0:=by
       apply Finset.sum_eq_zero;intro j _;simp
     dsimp only;rw [hQp,zero_add,add_zero];have hY0:Y[0]=y1:=rfl;have hZ0:Z[0]=z1:=rfl;rw [hY0,hZ0];dsimp only [r0];clear * - hy1 hy2 hz1 hz2 hsum;omega
   · have hQp:(∑ j:Fin Y.length,if j.val < 1 then
         (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0) =
         (z1 : ℤ) - (y1 : ℤ):=by
       rw [Finset.sum_eq_single (⟨0,by simp [Y]⟩:Fin Y.length)]
       · simp [Y,Z]
       · intro j _ hj;have hne0:j.val≠ 0:=fun h0 => hj (Fin.ext h0)
         simp [show ¬ j.val < 1 by clear * - hne0;omega]
       · simp
     dsimp only;rw [hQp];have hY1:Y[1]=y2:=rfl;have hZ1:Z[1]=z2:=rfl;rw [hY1,hZ1];dsimp only [r0];clear * - hy1 hy2 hz1 hz2 hsum;omega
 rcases _cb Y Z (by simp [Y]) rfl hY2 hZ2 (by rw [hYsum,hZsum,hsum]) r0 hr0 hpref with
   ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy_tr,hz_tr,hx_tr,hyd,_,_⟩
 have hcast_eq:Y.sum=y1+y2:=hYsum
 let i0:Fin Y.length:=⟨0,by simp [Y]⟩
 let i1:Fin Y.length:=⟨1,by simp [Y]⟩
 have h01:(⟨(i0.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by simp [Y])⟩:Fin Y.length)=i1:=by
   ext;rfl
 have hy0:=hy_tr i0;rw [h01] at hy0;have hy1_tr:=hy_tr i1;have hz1_tr:=hz_tr i1;have hx1_tr:=hx_tr i1
 have hne01:i0≠ i1:=by intro h;have:=congrArg Fin.val h;simp [i0,i1] at this
 have hyd01:=hyd i0 i1 hne01;have hny : ¬ y.SameCycle (uO i1) (uE i1):=fun h => hyd01 (hy0.2.2.trans h)
 have hres : ∀ {D : ℕ} (hD:Y.sum=D),
     ∃ (x0 y0 z0:Perm (Fin D)) (u1 u2:Fin D),
       x0 * y0 * z0=1∧Transitive x0 y0 z0 ∧
       fullCycleType x0=2::ₘ2::ₘMultiset.replicate (D - 4) 1 ∧
       fullCycleType y0=y1::ₘ{y2} ∧
       fullCycleType z0=z1::ₘ{z2} ∧
       oL y0 u1=y1∧oL y0 u2=y2 ∧ ¬ y0.SameCycle u1 u2 ∧
       oL z0 u2=z2 ∧
       oL x0 (y0 u1)=2∧oL x0 (y0 u2)=2 ∧ ¬ x0.SameCycle (y0 u1) (y0 u2):=by
   intro D hD;subst hD
   refine ⟨x,y,z,uO i1,uE i1,hxyz,htr,?_,?_,?_,
     hy0.2.1,hy1_tr.1,hny,hz1_tr.1,hx1_tr.1,hx1_tr.2.1,hx1_tr.2.2⟩
   · simpa [Y] using hfx
   · rw [hfy];simp [Y,_bm]
   · rw [hfz];simp [Z,_bm]
 exact hres hcast_eq

private lemma _cc {d p q s y1 y2 z1 z2 d1 d2 w1 w2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum0:y1+y2=z1+z2)
   (hB_eq:B=(y1+w1)::ₘ(y2+w2)::ₘ(B1+B2))
   (hC_eq:C=z1::ₘz2::ₘ(C1+C2))
   (hd_eq:y1+y2+d1+d2=d)
   (hpq_s:p+q+s=d)
   (hcard1:B1.card+C1.card+2=p) (hcard2:B2.card+C2.card+2=q)
   (hd1_ge:B1.card+C1.card≤ d1) (hd2_ge:B2.card+C2.card≤ d2)
   (ht1:_h d1 (w1::ₘB1) C1)
   (ht2:_h d2 (w2::ₘB2) C2) :
   _v d p q s B C:=by
 rcases _cx hy1 hy2 hz1 hz2 hsum0 with
   ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hyu1,hyu2,hny12,_,hxu1,hxu2,hnx12⟩
 rcases _au x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
   ⟨x1,y1',z1',hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hy_not,_,hx_not,_,_,_,_⟩
 let u2':Fin (y1+y2+d1):=finSumFinEquiv (Sum.inl u2)
 have hyu2':oL y1' u2'=y2:=by rw [hy_not u2 hny12,hyu2]
 have hxu2':oL x1 (y1' u2')=2:=by rw [(hx_not u2 hnx12).1,hxu2]
 have hfx1':fullCycleType x1=(2+(B1.card+C1.card))::ₘ2 ::ₘ
     Multiset.replicate (y1+y2 - 4+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,cons_swap]
 have hfy1':fullCycleType y1'=y2::ₘ((y1+w1)::ₘB1):=by
   rw [hfy1];simp only [← singleton_add];abel
 rcases _au x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1' hfz1 hyu2' hxu2' ht2 with
   ⟨x2,y2',z2',hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 apply _bh hd_eq;refine ⟨x2,y2',z2',?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have h1:2+(B1.card+C1.card)=p:=by clear * - hcard1;omega
   have h2:2+(B2.card+C2.card)=q:=by clear * - hcard2;omega
   have hs:y1+y2 - 4+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge;omega
   rw [h1,h2,hs]
 · rw [hfy2,hB_eq];simp only [← singleton_add];abel
 · rw [hfz2,hC_eq];simp only [← singleton_add];abel

private lemma _cp {d p q s y1 y2 z1 z2 d1 d2 w1 v2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum0:y1+y2=z1+z2)
   (hB_eq:B=(y1+w1)::ₘy2::ₘ(B1+B2))
   (hC_eq:C=z1::ₘ(z2+v2)::ₘ(C1+C2))
   (hd_eq:y1+y2+d1+d2=d)
   (hpq_s:p+q+s=d)
   (hcard1:B1.card+C1.card+2=p) (hcard2:B2.card+C2.card+2=q)
   (hd1_ge:B1.card+C1.card≤ d1) (hd2_ge:B2.card+C2.card≤ d2)
   (ht1:_h d1 (w1::ₘB1) C1)
   (ht2:_h d2 B2 (v2::ₘC2)) :
   _v d p q s B C:=by
 rcases _cx hy1 hy2 hz1 hz2 hsum0 with
   ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hyu1,_,_,hzu2,hxu1,hxu2,hnx12⟩
 rcases _au x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
   ⟨x1,y1',z1',hfx1,hfy1,hfz1,hxyz1,htr1,_,_,_,_,hx_not,_,_,hz_pres,_⟩
 let u2':Fin (y1+y2+d1):=finSumFinEquiv (Sum.inl u2)
 have hzu2':oL z1' u2'=z2:=by rw [hz_pres u2,hzu2]
 have hxu2':oL x1 (y1' u2')=2:=by rw [(hx_not u2 hnx12).1,hxu2]
 have hfx1':fullCycleType x1=(2+(B1.card+C1.card))::ₘ2 ::ₘ
     Multiset.replicate (y1+y2 - 4+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,cons_swap]
 have hfz1':fullCycleType z1'=z2::ₘ(z1::ₘC1):=by
   rw [hfz1];simp only [← singleton_add];abel
 rcases _aT x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1 hfz1' hzu2' hxu2' ht2 with
   ⟨x2,y2',z2',hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 apply _bh hd_eq;refine ⟨x2,y2',z2',?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have h1:2+(B1.card+C1.card)=p:=by clear * - hcard1;omega
   have h2:2+(B2.card+C2.card)=q:=by clear * - hcard2;omega
   have hs:y1+y2 - 4+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge;omega
   rw [h1,h2,hs]
 · rw [hfy2,hB_eq];simp only [← singleton_add];abel
 · rw [hfz2,hC_eq];simp only [← singleton_add];abel

private lemma _ba {d p q s d1 d2 w1 w2 v1 v2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hB_eq:B=(w1+w2)::ₘ(B1+B2))
   (hC_eq:C=(v1+v2)::ₘ(C1+C2))
   (hd_eq:d1+d2=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hd1_ge:B1.card+C1.card+1≤ d1) (hd2_ge:B2.card+C2.card+1≤ d2)
   (ht1:_g d1 (w1::ₘB1) (v1::ₘC1) w1 v1)
   (ht2:_g d2 (w2::ₘB2) (v2::ₘC2) w2 v2) :
   _v d p q s B C:=by
 rcases _c5 ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _bh hd_eq
 refine ⟨x,y,z,?_,by rw [hfy,hB_eq],by rw [hfz,hC_eq],hxyz,htr⟩
 rw [hfx];set f1:=B1.card+C1.card+1;set f2:=B2.card+C2.card+1
 have hrep:Multiset.replicate (d1 - f1) 1+Multiset.replicate (d2 - f2) 1 =
     Multiset.replicate s 1:=by
   rw [← replicate_add]
   have hsum_s:(d1 - f1)+(d2 - f2)=s:=by
     rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> (clear * - hd_eq hpq_s h1 h2 hd1_ge hd2_ge;omega)
   rw [hsum_s]
 have hsimp:(f1::ₘMultiset.replicate (d1 - f1) 1)+(f2::ₘMultiset.replicate (d2 - f2) 1) =
     f1::ₘf2::ₘMultiset.replicate s 1:=by
   rw [← hrep];simp only [← singleton_add];abel
 rw [hsimp];rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw [h1,h2]
 · rw [h1,h2,cons_swap]

private lemma _aQ {d1 w1 v1 : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1)
   (hB2 : ∀ x ∈ B1,2≤ x) (hC2 : ∀ y ∈ C1,2≤ y)
   (hbsum:w1+B1.sum=d1) (hcsum:v1+C1.sum=d1) :
   B1.card+C1.card+1≤ d1:=by
 have hsb:2 * B1.card≤ B1.sum:=_b hB2;have hsc:2 * C1.card≤ C1.sum:=_b hC2;clear * - hw1 hv1 hsb hsc hbsum hcsum;omega

private lemma _bZ {lo hi : ℕ} (hlohi:lo≤ hi) (P Q : ℕ → Prop)
   (hP_hi:P hi) (hQ_lo:Q lo)
   (hnojump : ∀ k,lo≤ k→ k < hi→ ¬ P k→ Q (k+1)) :
   ∃ k,lo≤ k∧k≤ hi∧P k∧Q k:=by
 rcases _cu hlohi P P P Q Q Q ⟨hP_hi,hP_hi,hP_hi⟩ ⟨hQ_lo,hQ_lo,hQ_lo⟩
   (fun k hlo hlt => ⟨fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩,
     fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩,
     fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩⟩) with
   ⟨k,h1,h2,hP,_,_,hQ,_,_⟩
 exact ⟨k,h1,h2,hP,hQ⟩

private lemma _aq {L:List ℕ} {lo hi : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hbd : ∀ x ∈ L,lo≤ x∧x≤ hi) :
   _b3 (hi - lo) L:=by
 intro i hi_lt;have h1:=hbd L[i] (getElem_mem _);have h2:=hbd L[i+1] (getElem_mem _);have hle:=_j hsort (Nat.le_succ i) hi_lt;clear * - h1 h2 hle;omega

private lemma _ak {L:List ℕ} {G k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hgap:_b3 G L) (hk:k≤ L.length)
   (hlt:_e L k < _f L k) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k ∧
     _e L k+1≤ s1.sum∧s1.sum≤ _e L k+G:=by
 have hG1:1≤ G:=by
   by_contra h0
   have hG0:G=0:=by clear * - h0;omega
   have hconst : ∀ i (hi:i < L.length),L[i]=L[0]'(by clear * - hi;omega):=by
     intro i hi
     induction i with
     | zero => rfl
     | succ j ih =>
       have h1:=hgap j hi;have h2:=_j hsort (Nat.le_succ j) hi;simp only [Nat.succ_eq_add_one] at h2 ⊢
       have h3:=ih (by clear * - hi;omega)
       clear * - h1 h2 h3 hG0;omega
   have hall : ∀ x ∈ L,x=L[0]'(by
       have hpos:0 < L.length:=by
         by_contra hlen0
         have hk0:k=0:=by clear * - hk hlen0;omega
         subst hk0;simp [_e,_f] at hlt
       exact hpos):=by
     intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hconst i hi
   have h1:=_aS hall hk;have h2:=_aR hall hk;clear * - h1 h2 hlt;omega
 exact _a0 hsort hgap hk (by clear * - hG1;omega)
   (by clear * - hG1;omega) (by clear * - hlt;omega) (Or.inr (Or.inr (by clear * - hG1;omega)))

private lemma _b6 {L:List ℕ} {G k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hgap:_b3 G L) (hk:k≤ L.length)
   (hlt:_e L k < _f L k) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k ∧
     _f L k - G≤ s1.sum∧s1.sum+1≤ _f L k:=by
 have hG1:1≤ G:=by
   by_contra h0
   have hG0:G=0:=by clear * - h0;omega
   have hconst : ∀ i (hi:i < L.length),L[i]=L[0]'(by clear * - hi;omega):=by
     intro i hi
     induction i with
     | zero => rfl
     | succ j ih =>
       have h1:=hgap j hi;have h2:=_j hsort (Nat.le_succ j) hi;simp only [Nat.succ_eq_add_one] at h2 ⊢
       have h3:=ih (by clear * - hi;omega)
       clear * - h1 h2 h3 hG0;omega
   have hall : ∀ x ∈ L,x=L[0]'(by
       have hpos:0 < L.length:=by
         by_contra hlen0
         have hk0:k=0:=by clear * - hk hlen0;omega
         subst hk0;simp [_e,_f] at hlt
       exact hpos):=by
     intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hconst i hi
   have h1:=_aS hall hk;have h2:=_aR hall hk;clear * - h1 h2 hlt;omega
 have hstep:_f L k - G≤ _e L k∨_f L k≤ _f L k - 1 ∨
     G≤ (_f L k - 1) - (_f L k - G)+1:=by
   by_cases hG:G≤ _f L k
   · exact Or.inr (Or.inr (by clear * - hG hG1;omega))
   · exact Or.inl (by clear * - hG;omega)
 rcases _a0 hsort hgap hk (by clear * - hG1 hlt;omega)
   (by clear * - hlt;omega) (by clear * - hG1 hlt;omega) hstep with
   ⟨s1,s2,hsp,hc,hlo,hhi⟩
 exact ⟨s1,s2,hsp,hc,hlo,by clear * - hhi hlt;omega⟩

private def _u (gw gv : ℕ) (Δ : ℤ):Prop :=
 -((gv : ℤ) - 2)≤ Δ ∧ Δ ≤ (gw : ℤ) - 2 ∧ Δ ≠ 0 ∧ Δ ≠ (gw : ℤ) - (gv : ℤ)

private lemma _ai {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k∧s1.sum=_e L k:=by
 have h:=_bj L k hk;exact ⟨(L.take k:List ℕ),(L.drop k:List ℕ),h.1.symm,h.2.1,h.2.2⟩

private lemma _ax {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k∧s1.sum=_f L k:=by
 have h:=_bj L (L.length - k) (Nat.sub_le _ _)
 refine ⟨(L.drop (L.length - k):List ℕ),(L.take (L.length - k):List ℕ),
   by rw [add_comm,h.1],?_,rfl⟩
 have hlen:(L.drop (L.length - k)).length=k:=by simp;clear * - hk;omega
 simpa using hlen

private lemma _c9 {gw gv k r sb0 sc0 : ℕ} {Lb Lc:List ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw)
   (hLb_s:Lb.Pairwise (· ≤ ·)) (hLc_s:Lc.Pairwise (· ≤ ·))
   (hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw) (hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv)
   (hk:k≤ Lb.length) (hr:r≤ Lc.length)
   (hL_le:(sc0+_e Lc r : ℤ) - (sb0+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (sc0+_f Lc r : ℤ) - (sb0+_e Lb k : ℤ)) :
   (∃ B1 B2 C1 C2:Multiset ℕ,
     (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
     B1.card=k∧C1.card=r ∧
     _u gw gv ((sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ))) ∨
   (gv < gw∧(_e Lc r=_f Lc r∨_e Lb k=_f Lb k) ∧
     ∃ B1 B2 C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1.card=k∧C1.card=r ∧
       (sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
   (_e Lc r=_f Lc r ∧
     (sc0+_f Lc r : ℤ) - (sb0+_e Lb k : ℤ)=0 ∧
     (_e Lb k=_f Lb k ∨
       (sc0+_e Lc r : ℤ) - (sb0+_f Lb k : ℤ)≤ -((gv : ℤ) - 1))):=by
 set b_lo:=_e Lb k;set b_hi:=_f Lb k;set c_lo:=_e Lc r;set c_hi:=_f Lc r;have hb_le:b_lo≤ b_hi:=_aE hLb_s hk;have hc_le:c_lo≤ c_hi:=_aE hLc_s hr;have hgapB:_b3 (gw - 3) Lb:=_aq hLb_s hLb_bd;have hgapC:_b3 (gv - 3) Lc:=_aq hLc_s hLc_bd

 rcases _ai hk with ⟨Bmin,BminR,hBmin_sp,hBmin_c,hBmin_s⟩;rcases _ax hk with ⟨Bmax,BmaxR,hBmax_sp,hBmax_c,hBmax_s⟩;rcases _ai hr with ⟨Cmin,CminR,hCmin_sp,hCmin_c,hCmin_s⟩;rcases _ax hr with ⟨Cmax,CmaxR,hCmax_sp,hCmax_c,hCmax_s⟩
 by_cases hL_ok:_u gw gv ((sc0+c_lo : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmin,CminR,hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,
     by rwa [hBmax_s,hCmin_s]⟩
 by_cases hU_ok:_u gw gv ((sc0+c_hi : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmax,CmaxR,hBmin_sp,hCmax_sp,hBmin_c,hCmax_c,
     by rwa [hBmin_s,hCmax_s]⟩
 by_cases hMm_ok:_u gw gv ((sc0+c_lo : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmin,CminR,hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,
     by rwa [hBmin_s,hCmin_s]⟩
 by_cases hMx_ok:_u gw gv ((sc0+c_hi : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmax,CmaxR,hBmax_sp,hCmax_sp,hBmax_c,hCmax_c,
     by rwa [hBmax_s,hCmax_s]⟩

 have hCsweep_neg : ∀ (sB : ℕ) (B1 B2:Multiset ℕ),
     (Lb:Multiset ℕ)=B1+B2→ B1.card=k→ B1.sum=sB →
     (sc0+c_lo : ℤ) - (sb0+sB : ℤ)≤ -1 →
     -((gv : ℤ) - 2)≤ (sc0+c_hi : ℤ) - (sb0+sB : ℤ) →
     ∃ B1' B2' C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1'+B2'∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1'.card=k∧C1.card=r ∧
       _u gw gv ((sc0+C1.sum : ℤ) - (sb0+B1'.sum : ℤ)):=by
   intro sB B1 B2 hsp hc hs hlo_neg hhi_neg
   have hge1:sc0+1≤ sb0+sB:=by clear * - hlo_neg;omega
   let Bw : ℕ := sb0+sB - sc0 - 1;let Aw : ℕ := sb0+sB - sc0 - (gv - 2)
   have hAB:Aw≤ Bw:=by clear * - hgv4;omega
   have hmin_le:c_lo≤ Bw:=by clear * - hlo_neg;omega
   have hmax_ge:Aw≤ c_hi:=by clear * - hhi_neg hgv4;omega
   have hstep:Aw≤ c_lo∨c_hi≤ Bw∨gv - 3≤ Bw - Aw+1:=by
     by_cases hbig:gv - 2≤ sb0+sB - sc0
     · exact Or.inr (Or.inr (by clear * - hbig hgv4 hge1;omega))
     · exact Or.inl (by clear * - hbig;omega)
   rcases _a0 hLc_s hgapC hr hAB hmin_le hmax_ge hstep with
     ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
   refine ⟨B1,B2,C1,C2,hsp,hCsp,hc,hCc,?_⟩;rw [hs]
   refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hClo hChi hgv4 hgvw hge1;omega)

 by_cases hMmin_neg:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)≤ -1
 · exact Or.inl (hCsweep_neg b_lo Bmin BminR hBmin_sp hBmin_c hBmin_s hMmin_neg hU_ge)
 have hMmin_nn:0≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by clear * - hMmin_neg;omega

 by_cases hL_neg:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -1
 · by_cases hMmax_ge : -((gv : ℤ) - 2)≤ (sc0+c_hi : ℤ) - (sb0+b_hi : ℤ)
   · exact Or.inl (hCsweep_neg b_hi Bmax BmaxR hBmax_sp hBmax_c hBmax_s hL_neg hMmax_ge)
   have hMmax_lt:(sc0+c_hi : ℤ) - (sb0+b_hi : ℤ)≤ -((gv : ℤ) - 1):=by
     clear * - hMmax_ge;omega
   have hb_lt:b_lo < b_hi:=by clear * - hMmin_nn hL_neg;omega

   by_cases hc_lt:c_lo < c_hi
   ·
     have hMmin_cases:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=0 ∨
         (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
         (gw : ℤ) - 1≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
       unfold _u at hMm_ok
       clear * - hMm_ok hMmin_nn hgv4 hgvw;omega
     rcases hMmin_cases with hMm0 | ⟨hgv_lt,hMmdiff⟩ | hMmbig
     ·
       rcases _ak hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
       by_cases hC1_ne:(sc0+C1.sum : ℤ) - (sb0+b_lo : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨Bmin,BminR,C1,C2,hBmin_sp,hCsp,hBmin_c,hCc,?_⟩;rw [hBmin_s]
         refine ⟨?_,?_,?_,hC1_ne⟩ <;> (clear * - hMm0 hClo hChi hgv4 hgvw;omega)
       have hC1_eq:(sc0+C1.sum : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hC1_ne;omega
       rcases _ak hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hB1_ok:B1.sum≤ b_lo+(gv - 2)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hMm0 hBlo hB1_ok hgv4 hgvw;omega)
       ·
         refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hMm0 hC1_eq hClo hChi hBlo hBhi hB1_ok hgv4 hgvw;omega)
     ·
       rcases _ak hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨Bmin,BminR,C1,C2,hBmin_sp,hCsp,hBmin_c,hCc,?_⟩;rw [hBmin_s]
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hgv_lt hMmdiff hClo hChi hgv4 hgvw;omega)
     ·
       have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hMmbig hgv4 hgvw;omega
       let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
       have hAB:Aw≤ Bw:=by clear * - hgv4 hgvw;omega
       have hmin_le:b_lo≤ Bw:=by clear * - hMmbig hgv4 hgvw;omega
       have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv4 hgvw;omega
       have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
         by_cases hbig:gw - 2≤ sc0+c_lo - sb0
         · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw;omega))
         · exact Or.inl (by clear * - hbig;omega)
       rcases _a0 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
         ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         rcases _ak hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - heq_diff hClo hChi hgv4 hgvw;omega)
   ·
     have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
     have hU_cases:(sc0+c_hi : ℤ) - (sb0+b_lo : ℤ)=0 ∨
         (gv < gw∧(sc0+c_hi : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
         (gw : ℤ) - 1≤ (sc0+c_hi : ℤ) - (sb0+b_lo : ℤ):=by
       unfold _u at hU_ok
       clear * - hU_ok hMmin_nn hc_eq hgv4 hgvw;omega
     rcases hU_cases with hU0 | ⟨hgv_lt,hUdiff⟩ | hUbig
     · exact Or.inr (Or.inr ⟨hc_eq,hU0,Or.inr (by clear * - hMmax_lt hc_eq;omega)⟩)
     · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmin,BminR,Cmax,CmaxR,
         hBmin_sp,hCmax_sp,hBmin_c,hCmax_c,by rw [hBmin_s,hCmax_s];exact hUdiff⟩)
     ·
       have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hUbig hc_eq hgv4 hgvw;omega
       let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
       have hAB:Aw≤ Bw:=by clear * - hgv4 hgvw;omega
       have hmin_le:b_lo≤ Bw:=by clear * - hUbig hc_eq hgv4 hgvw;omega
       have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv4 hgvw;omega
       have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
         by_cases hbig:gw - 2≤ sc0+c_lo - sb0
         · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw;omega))
         · exact Or.inl (by clear * - hbig;omega)
       rcases _a0 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
         ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         have hgv_lt:gv < gw:=by clear * - heq_diff hBhi hge_w hgv4 hgvw;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
 ·
   have hL_cases:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=0 ∨
       (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ)):=by
     unfold _u at hL_ok
     clear * - hL_ok hL_neg hL_le hgv4 hgvw;omega
   rcases hL_cases with hL0 | ⟨hgv_lt,hLdiff⟩
   · by_cases hc_lt:c_lo < c_hi
     · rcases _ak hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
       by_cases hC1_ne:(sc0+C1.sum : ℤ) - (sb0+b_hi : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨Bmax,BmaxR,C1,C2,hBmax_sp,hCsp,hBmax_c,hCc,?_⟩;rw [hBmax_s]
         refine ⟨?_,?_,?_,hC1_ne⟩ <;> (clear * - hL0 hClo hChi hgv4 hgvw;omega)
       have hC1_eq:(sc0+C1.sum : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hC1_ne;omega
       by_cases hb_lt:b_lo < b_hi
       · rcases _b6 hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
         by_cases hB1_ne:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
         · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
           refine ⟨?_,?_,?_,hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw;omega)
         have hB1_eq:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hB1_ne;omega

         refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;>
           (clear * - hL0 hC1_eq hB1_eq hClo hChi hBlo hBhi hgv4 hgvw;omega)
       · have hb_eq:b_lo=b_hi:=by clear * - hb_le hb_lt;omega
         have hgv_lt:gv < gw:=by clear * - hL0 hC1_eq hClo;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inr hb_eq,Bmax,BmaxR,C1,C2,
           hBmax_sp,hCsp,hBmax_c,hCc,by rw [hBmax_s];exact hC1_eq⟩)
     · have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
       by_cases hb_lt:b_lo < b_hi
       · rcases _b6 hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
         by_cases hB1_ne:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
         · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
           refine ⟨?_,?_,?_,hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw;omega)
         have hB1_eq:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hB1_ne;omega
         have hgv_lt:gv < gw:=by clear * - hL0 hB1_eq hBhi;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact hB1_eq⟩)
       · have hb_eq:b_lo=b_hi:=by clear * - hb_le hb_lt;omega
         exact Or.inr (Or.inr ⟨hc_eq,by clear * - hL0 hc_eq hb_eq;omega,Or.inl hb_eq⟩)
   ·
     by_cases hc_lt:c_lo < c_hi
     · rcases _ak hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨Bmax,BmaxR,C1,C2,hBmax_sp,hCsp,hBmax_c,hCc,?_⟩;rw [hBmax_s]
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hgv_lt hLdiff hClo hChi hgv4 hgvw;omega)
     · have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
       exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmax,BmaxR,Cmin,CminR,
         hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rw [hBmax_s,hCmin_s];exact hLdiff⟩)

private lemma _az {d p q s gw gv t : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hgv_lt:gv < gw) (ht1:1≤ t) (ht_le:t+2≤ gv)
   (hB_eq:B=gw::ₘ(B1+B2)) (hC_eq:C=gv::ₘ(C1+C2))
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hC1_ne:C1≠ 0)
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hC1_sum:C1.sum=B1.sum+(gw - gv))
   (hT1_ok:B1=0∨((gw - gv)::ₘ(B1+C1)).gcd ∉ B1+C1)
   (ht2:_g (B2.sum+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1)) :
   _v d p q s B C:=by
 have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
 have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB1_2 x hx;clear * - this;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC1_2 y hy;clear * - this;omega
 have hBs:gw+B1.sum+B2.sum=d:=by
   have:=congrArg Multiset.sum hB_eq;rw [hB_sum,sum_cons,sum_add] at this;clear * - this;omega
 have hCs:gv+C1.sum+C2.sum=d:=by
   have:=congrArg Multiset.sum hC_eq;rw [hC_sum,sum_cons,sum_add] at this;clear * - this;omega
 have hB2C2_eq:B2.sum=C2.sum:=by clear * - hBs hCs hC1_sum hgv_lt;omega
 set w1:=gw - (t+1);set v1:=gv - (t+1)
 have hw1_ge:1≤ w1:=by clear * - hgv_lt ht_le;omega
 have hv1_ge:1≤ v1:=by clear * - ht_le;omega
 have hne1:w1≠ v1:=by clear * - hgv_lt ht_le;omega
 have hbal1:w1+B1.sum=v1+C1.sum:=by clear * - hC1_sum hgv_lt ht_le;omega
 have habs1:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=gw - gv:=by clear * - hgv_lt ht_le;omega
 have hT1:_g (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
   rcases hT1_ok with rfl | hgn1
   · simp only [sum_zero,add_zero] at hbal1 ⊢;exact _a2 hv1_ge hC1_pos hbal1.symm
   · by_cases hB1_0:B1=0
     · subst hB1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _a2 hv1_ge hC1_pos hbal1.symm
     · exact _a9 hw1_ge hv1_ge hne1 hB1_0 hC1_ne hB1_pos hC1_pos
         rfl hbal1.symm (by rwa [habs1])
 have hgw_eq:w1+(t+1)=gw:=by clear * - hgv_lt ht_le;omega
 have hgv_eq:v1+(t+1)=gv:=by clear * - ht_le;omega
 have hd2_sum:(t+1)+B2.sum=B2.sum+t+1:=by omega
 have hd2_csum:(t+1)+C2.sum=B2.sum+t+1:=by clear * - hB2C2_eq;omega
 exact _ba (by rw [hgw_eq];exact hB_eq) (by rw [hgv_eq];exact hC_eq)
   (by clear * - hBs hgw_eq;omega) hpq_s hcards
   (_aQ hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
   (_aQ (by omega) (by omega) hB2_2 hC2_2 hd2_sum hd2_csum) hT1 ht2

private lemma _ab {d w1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d)
   (hgn:(w1::ₘ(br+cr)).gcd ∉ br+cr) :
   _h d (w1::ₘbr) cr:=by
 have hw_pos : ∀ x ∈ w1::ₘbr,0 < x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h
   · clear * - hw1;omega
   · exact hbr_pos x h
 apply _y ((w1::ₘbr).card+cr.card) rfl cons_ne_zero
   hcr_ne hw_pos hcr_pos (by rw [sum_cons];exact hbsum) hcsum
 rw [cons_add];set g:=(w1::ₘ(br+cr)).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt;have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _b (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _b (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have hcard:(w1::ₘbr).card+cr.card - 1=br.card+cr.card:=by
   rw [card_cons];clear * -;omega
 rw [hcard]
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 clear * - htot hbsum hcsum hw1;omega

private def _G (M:Multiset ℕ) (a b : ℕ):Prop :=
 ∀ g ∈ M,¬ (g ∣ a∧g ∣ b)

private lemma _D {M S:Multiset ℕ} {a b : ℕ}
   (ha:a ∈ S) (hb:b ∈ S) (hle:S≤ M) (hnd:_G M a b) (k : ℕ) :
   (k::ₘS).gcd ∉ S:=by
 intro hmem;have hgM:(k::ₘS).gcd ∈ M:=mem_of_le hle hmem;have hga:(k::ₘS).gcd ∣ a:=gcd_dvd (mem_cons_of_mem ha);have hgb:(k::ₘS).gcd ∣ b:=gcd_dvd (mem_cons_of_mem hb);exact hnd _ hgM ⟨hga,hgb⟩

private lemma _at {d w1 a b : ℕ} {M br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d)
   (ha:a ∈ br+cr) (hb:b ∈ br+cr) (hle:br+cr≤ M) (hnd:_G M a b) :
   _h d (w1::ₘbr) cr :=
 _ab hw1 hcr_ne hbr_pos hcr_pos hbsum hcsum
   (_D ha hb hle hnd w1)

private lemma _l {d p q s gw gv : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw)
   (hB_eq:B=gw::ₘ(B1+B2)) (hC_eq:C=gv::ₘ(C1+C2))
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hDelta:_u gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)))
   (hT1_ok:B1=0∨C1=0 ∨
     ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)).gcd ∉ B1+C1)
   (hT2_ok:B2=0∨C2=0 ∨
     ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)).gcd ∉
       B2+C2) :
   _v d p q s B C:=by
 have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
 have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB1_2 x hx;clear * - this;omega
 have hB2_pos : ∀ x ∈ B2,0 < x:=fun x hx => by have:=hB2_2 x hx;clear * - this;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC1_2 y hy;clear * - this;omega
 have hC2_pos : ∀ y ∈ C2,0 < y:=fun y hy => by have:=hC2_2 y hy;clear * - this;omega
 have hBs:gw+B1.sum+B2.sum=d:=by
   have:=congrArg Multiset.sum hB_eq;rw [hB_sum,sum_cons,sum_add] at this;clear * - this;omega
 have hCs:gv+C1.sum+C2.sum=d:=by
   have:=congrArg Multiset.sum hC_eq;rw [hC_sum,sum_cons,sum_add] at this;clear * - this;omega
 rcases hDelta with ⟨hDlo,hDhi,hD0,hDdiff⟩;let w1 : ℕ := if B1.sum < C1.sum then 1+(C1.sum - B1.sum) else 1;let v1 : ℕ := if B1.sum < C1.sum then 1 else 1+(B1.sum - C1.sum);let w2 : ℕ := gw - w1;let v2 : ℕ := gv - v1
 have hw1_ge:1≤ w1:=by dsimp [w1];split_ifs <;> omega
 have hv1_ge:1≤ v1:=by dsimp [v1];split_ifs <;> omega
 have hw1_lt:w1 < gw:=by dsimp [w1];split_ifs with hlt <;> (clear * - hDhi hgv3 hgvw hlt;omega)
 have hv1_lt:v1 < gv:=by dsimp [v1];split_ifs with hlt <;> (clear * - hDlo hgv3 hgvw hlt;omega)
 have hw2_ge:1≤ w2:=by clear * - hw1_lt;omega
 have hv2_ge:1≤ v2:=by clear * - hv1_lt;omega
 have hgw_eq:w1+w2=gw:=by clear * - hw1_lt;dsimp [w2];omega
 have hgv_eq:v1+v2=gv:=by clear * - hv1_lt;dsimp [v2];omega
 have hbal1:w1+B1.sum=v1+C1.sum:=by dsimp [w1,v1];split_ifs <;> omega
 have hbal2:w2+B2.sum=v2+C2.sum:=by clear * - hbal1 hBs hCs hgw_eq hgv_eq;omega
 have hne1:w1≠ v1:=by dsimp [w1,v1];split_ifs with hlt <;> (clear * - hD0 hlt;omega)
 have hne2:w2≠ v2:=by
   have:(w2 : ℤ) - (v2 : ℤ)=((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
     clear * - hbal1 hgw_eq hgv_eq;omega
   clear * - this hDdiff;omega
 have habs1:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
   have:(w1 : ℤ) - (v1 : ℤ)=(C1.sum : ℤ) - (B1.sum : ℤ):=by clear * - hbal1;omega
   rw [this]
 have habs2:Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) =
     Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))):=by
   have:(w2 : ℤ) - (v2 : ℤ)=((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
     clear * - hbal1 hgw_eq hgv_eq;omega
   rw [this]
 have ht1:_g (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
   by_cases hB1_0:B1=0
   · subst hB1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _a2 hv1_ge hC1_pos hbal1.symm
   · by_cases hC1_0:C1=0
     · subst hC1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _ap hbal1.symm (_bi (_a2 hw1_ge hB1_pos hbal1))
     · rcases hT1_ok with h0 | h0 | hgn1
       · exact absurd h0 hB1_0
       · exact absurd h0 hC1_0
       · exact _a9 hw1_ge hv1_ge hne1 hB1_0 hC1_0 hB1_pos hC1_pos
           rfl hbal1.symm (by rwa [habs1])
 have ht2:_g (w2+B2.sum) (w2::ₘB2) (v2::ₘC2) w2 v2:=by
   by_cases hB2_0:B2=0
   · subst hB2_0;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _a2 hv2_ge hC2_pos hbal2.symm
   · by_cases hC2_0:C2=0
     · subst hC2_0;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _ap hbal2.symm (_bi (_a2 hw2_ge hB2_pos hbal2))
     · rcases hT2_ok with h0 | h0 | hgn2
       · exact absurd h0 hB2_0
       · exact absurd h0 hC2_0
       · exact _a9 hw2_ge hv2_ge hne2 hB2_0 hC2_0 hB2_pos hC2_pos
           rfl hbal2.symm (by rwa [habs2])
 exact _ba (by rw [hgw_eq];exact hB_eq) (by rw [hgv_eq];exact hC_eq)
   (by clear * - hBs hgw_eq;omega) hpq_s hcards
   (_aQ hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
   (_aQ hw2_ge hv2_ge hB2_2 hC2_2 rfl hbal2.symm) ht1 ht2

private lemma _bS {gw gv k r sb0 sc0 : ℕ} {Lb Lc:List ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw)
   (hLb_s:Lb.Pairwise (· ≤ ·)) (hLc_s:Lc.Pairwise (· ≤ ·))
   (hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw) (hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv)
   (hk:k≤ Lb.length) (hr:r≤ Lc.length)
   (hL_le:(sc0+_e Lc r : ℤ) - (sb0+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (sc0+_f Lc r : ℤ) - (sb0+_e Lb k : ℤ)) :
   (∃ B1 B2 C1 C2:Multiset ℕ,
     (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
     B1.card=k∧C1.card=r ∧
     _u gw gv ((sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ))) ∨
   (gv < gw∧(_e Lc r=_f Lc r∨_e Lb k=_f Lb k) ∧
     ∃ B1 B2 C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1.card=k∧C1.card=r ∧
       (sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
   (_e Lc r=_f Lc r ∧
     (sc0+_f Lc r : ℤ) - (sb0+_e Lb k : ℤ)=0 ∧
     (_e Lb k=_f Lb k ∨
       (sc0+_e Lc r : ℤ) - (sb0+_f Lb k : ℤ)≤ -((gv : ℤ) - 1))):=by
 by_cases hgv4:4≤ gv
 · exact _c9 hgv4 hgvw hLb_s hLc_s hLb_bd hLc_bd hk hr hL_le hU_ge
 have hgv_eq3:gv=3:=by clear * - hgv3 hgv4;omega
 have hall3 : ∀ y ∈ Lc,y=3:=fun y hy => by have:=hLc_bd y hy;clear * - this hgv_eq3;omega
 have hc_eq:_e Lc r=_f Lc r:=by
   rw [_aS hall3 hr,_aR hall3 hr]
 set b_lo:=_e Lb k;set b_hi:=_f Lb k;set c_lo:=_e Lc r;have hb_le:b_lo≤ b_hi:=_aE hLb_s hk;have hgapB:_b3 (gw - 3) Lb:=_aq hLb_s hLb_bd;rcases _ai hk with ⟨Bmin,BminR,hBmin_sp,hBmin_c,hBmin_s⟩;rcases _ax hk with ⟨Bmax,BmaxR,hBmax_sp,hBmax_c,hBmax_s⟩;rcases _ai hr with ⟨Cmin,CminR,hCmin_sp,hCmin_c,hCmin_s⟩
 by_cases hL_ok:_u gw gv ((sc0+c_lo : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmin,CminR,hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rwa [hBmax_s,hCmin_s]⟩
 by_cases hU_ok:_u gw gv ((sc0+c_lo : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmin,CminR,hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,by rwa [hBmin_s,hCmin_s]⟩
 have hU_ge' : -((gv : ℤ) - 2)≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
   rw [show c_lo=_f Lc r from hc_eq];exact hU_ge
 have hU_cases:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=0 ∨
     (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
     (gw : ℤ) - 1≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
   unfold _u at hU_ok;clear * - hU_ok hU_ge' hgv3 hgvw;omega
 rcases hU_cases with hU0 | ⟨hgv_lt,hUdiff⟩ | hUbig
 · have hL_or:b_lo=b_hi∨(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -((gv : ℤ) - 1):=by
     by_cases heq:b_lo=b_hi
     · exact Or.inl heq
     · right;unfold _u at hL_ok;clear * - hL_ok hU0 hb_le heq hgv_eq3 hgvw;omega
   exact Or.inr (Or.inr ⟨hc_eq,by rw [← hc_eq];exact hU0,hL_or⟩)
 · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmin,BminR,Cmin,CminR,
     hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,by rw [hBmin_s,hCmin_s];exact hUdiff⟩)
 · by_cases hL_neg:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -1
   · have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hUbig hgv3 hgvw;omega
     let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
     have hAB:Aw≤ Bw:=by clear * - hgv3 hgvw;omega
     have hmin_le:b_lo≤ Bw:=by clear * - hUbig hgv3 hgvw;omega
     have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv3 hgvw;omega
     have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
       by_cases hbig:gw - 2≤ sc0+c_lo - sb0
       · exact Or.inr (Or.inr (by clear * - hbig hgv3 hgvw;omega))
       · exact Or.inl (by clear * - hbig;omega)
     rcases _a0 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
       ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
     by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
     · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩
       rw [hCmin_s];refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv3 hgvw hge_w;omega)
     · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hne_diff;omega
       have hgv_lt:gv < gw:=by clear * - heq_diff hBhi hge_w hgv3 hgvw;omega
       exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
         hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
   · have hL_cases:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=0 ∨
         (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ)):=by
       unfold _u at hL_ok;clear * - hL_ok hL_neg hL_le hgv3 hgvw;omega
     rcases hL_cases with hL0 | ⟨hgv_lt,hLdiff⟩
     · have hb_lt:b_lo < b_hi:=by clear * - hUbig hL0 hgv3 hgvw;omega
       rcases _b6 hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩
         rw [hCmin_s];refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hL0 hBlo hBhi hgv3 hgvw;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         have hgv_lt:gv < gw:=by clear * - hL0 heq_diff hBhi;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
     · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmax,BmaxR,Cmin,CminR,
         hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rw [hBmax_s,hCmin_s];exact hLdiff⟩)

private lemma _c1 {d p q s gw gv f1 a2 b2 : ℕ}
   {B C Bp Cp p2B p2C C_free:Multiset ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_ge3 : ∀ x ∈ B,3≤ x) (hC_ge3 : ∀ y ∈ C,3≤ y)
   (hC_bd : ∀ y ∈ C_free,3≤ y∧y≤ gv)
   (hf1:f1=p∨f1=q) (hf1_ge:4≤ f1)
   (hp2B_le:p2B≤ Bp) (hC_sp:Cp=p2C+C_free)
   (ha2:a2 ∈ p2B+p2C) (hb2:b2 ∈ p2B+p2C) (hnd2:_G (Bp+Cp) a2 b2)
   (hf1_le:f1 - 1≤ C_free.card)
   (hok:_u gw gv (_e (C_free.sort (· ≤ ·)) (f1 - 1)) ∨
     _u gw gv (_f (C_free.sort (· ≤ ·)) (f1 - 1)) ∨
     (_e (C_free.sort (· ≤ ·)) (f1 - 1)=gw - gv ∧
       _e (C_free.sort (· ≤ ·)) (f1 - 1) < _f (C_free.sort (· ≤ ·)) (f1 - 1))) :
   _v d p q s B C:=by
 set Lc:=C_free.sort (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=C_free:=sort_eq C_free (· ≤ ·)
 have hLc_len:Lc.length=C_free.card:=length_sort (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort C_free (· ≤ ·)
 have hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [← hLc_coe];exact mem_coe.mpr hy)
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by have:=hB_ge3 x hx;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by have:=hC_ge3 y hy;clear * - this;omega
 have hsplit : ∃ C1 C2_f:Multiset ℕ,C_free=C1+C2_f∧C1.card=f1 - 1 ∧
     _u gw gv (C1.sum : ℤ):=by
   rcases hok with h1 | h2 | ⟨heq,hlt⟩
   · rcases _ai (L:=Lc) (k:=f1 - 1) (by rw [hLc_len];exact hf1_le) with
       ⟨C1,C2_f,hsp,hc,hs⟩
     exact ⟨C1,C2_f,by rw [← hLc_coe,hsp],hc,by rw [hs];exact h1⟩
   · rcases _ax (L:=Lc) (k:=f1 - 1) (by rw [hLc_len];exact hf1_le) with
       ⟨C1,C2_f,hsp,hc,hs⟩
     exact ⟨C1,C2_f,by rw [← hLc_coe,hsp],hc,by rw [hs];exact h2⟩
   · have hgapC:_b3 (gv - 3) Lc:=_aq hLc_s hLc_bd
     rcases _ak hLc_s hgapC (by rw [hLc_len];exact hf1_le) hlt with
       ⟨C1,C2_f,hsp,hc,hlo,hhi⟩
     refine ⟨C1,C2_f,by rw [← hLc_coe,hsp],hc,?_⟩
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - heq hlo hhi hgv3 hgvw;omega)
 rcases hsplit with ⟨C1,C2_f,hCf_sp,hC1_c,hvd⟩;set C2:=p2C+C2_f
 have hB_sp:B=gw::ₘ(0+Bp):=by rw [zero_add];exact hB_eq
 have hC_sp':C=gv::ₘ(C1+C2):=by
   rw [hC_eq,hC_sp,hCf_sp];dsimp [C2];abel
 have hcards:((0:Multiset ℕ).card+C1.card+1=p∧Bp.card+C2.card+1=q) ∨
     ((0:Multiset ℕ).card+C1.card+1=q∧Bp.card+C2.card+1=p):=by
   have hBc:B.card=Bp.card+1:=by rw [hB_eq,card_cons]
   have hCc:C.card=C1.card+C2.card+1:=by rw [hC_sp',card_cons,card_add]
   rcases hf1 with rfl | rfl
   · left;exact ⟨by simp [hC1_c];clear * - hf1_ge;omega,
       by clear * - hBC_pq hBc hCc hC1_c hf1_ge;omega⟩
   · right;exact ⟨by simp [hC1_c];clear * - hf1_ge;omega,
       by clear * - hBC_pq hBc hCc hC1_c hf1_ge;omega⟩
 have hp2_le:p2B+p2C≤ Bp+C2:=add_le_add hp2B_le (le_add_right p2C C2_f)
 have hBC2_le:Bp+C2≤ Bp+Cp:=by
   rw [hC_sp,hCf_sp];dsimp [C2]
   have hleC:p2C+C2_f≤ p2C+(C1+C2_f):=by
     rw [show p2C+(C1+C2_f)=(p2C+C2_f)+C1 by abel];exact le_add_right _ _
   exact add_le_add le_rfl hleC
 refine _l hgv3 hgvw hB_sp hC_sp' hB_sum hC_sum hpq_s hcards
   hB_ge2 hC_ge2 (by simpa using hvd) (Or.inl rfl) (Or.inr (Or.inr ?_))
 exact _D (mem_of_le hp2_le ha2) (mem_of_le hp2_le hb2) hBC2_le hnd2 _

private lemma _aL {gw gv r1 r2 : ℕ} {B_tie C_tie:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hB_ne:B_tie≠ 0) (hC_ne:C_tie≠ 0)
   (hB_bd : ∀ x ∈ B_tie,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ C_tie,3≤ y∧y≤ gv)
   (hsum_eq:B_tie.sum=C_tie.sum)
   (hr1:r1 ∈ B_tie+C_tie) (hr2:r2 ∈ B_tie+C_tie)
   (hnd:_G (B_tie+C_tie) r1 r2)
   (hcond:(∃ t ∈ B_tie+C_tie,t≤ gv - 2) ∨
     (∃ c0,∀ y ∈ C_tie,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B_tie,x=b0)) :
   ∃ t,1≤ t∧t+2≤ gv ∧
     _g (B_tie.sum+t+1) ((t+1)::ₘB_tie) ((t+1)::ₘC_tie) (t+1) (t+1):=by
 have hB_pos : ∀ x ∈ B_tie,0 < x:=fun x hx => by have:=(hB_bd x hx).1;clear * - this;omega
 have hC_pos : ∀ y ∈ C_tie,0 < y:=fun y hy => by have:=(hC_bd y hy).1;clear * - this;omega
 have hsum_pos:1≤ B_tie.sum:=by
   rcases exists_mem_of_ne_zero hB_ne with ⟨x,hx⟩;have hx3:=(hB_bd x hx).1;have hle:=single_le_sum (fun _ _ => Nat.zero_le _) x hx;clear * - hx3 hle;omega
 have hstar_of_le : ∀ t ∈ B_tie+C_tie,t≤ gv - 2 →
     ∃ t',1≤ t'∧t'+2≤ gv ∧
       _g (B_tie.sum+t'+1) ((t'+1)::ₘB_tie) ((t'+1)::ₘC_tie) (t'+1) (t'+1):=by
   intro t ht_mem ht_le
   have ht3:3≤ t:=by
     rcases mem_add.mp ht_mem with h | h
     · exact (hB_bd t h).1
     · exact (hC_bd t h).1
   have hmt:_h B_tie.sum B_tie C_tie :=
     _by hB_ne hC_ne hB_pos hC_pos rfl hsum_eq.symm (by
       intro hg_mem;exact hnd _ hg_mem ⟨gcd_dvd hr1,gcd_dvd hr2⟩)
   refine ⟨t,by clear * - ht3;omega,by clear * - ht_le ht3;omega,?_⟩
   rcases mem_add.mp ht_mem with hB_t | hC_t
   · exact _bA (by clear * - ht3;omega) hsum_pos hB_t hmt
   · exact _aj (by clear * - ht3;omega) hsum_pos hC_t hmt
 rcases hcond with ⟨t,ht_mem,ht_le⟩ | ⟨c0,hC_const⟩ | ⟨b0,hb0_le,hB_const⟩
 · exact hstar_of_le t ht_mem ht_le
 · have hC_rep:C_tie=Multiset.replicate C_tie.card c0:=_m hC_const;rcases exists_mem_of_ne_zero hC_ne with ⟨y0,hy0⟩;have hc0_eq:y0=c0:=hC_const y0 hy0
   have hc0_bd:3≤ c0∧c0≤ gv:=by rw [← hc0_eq];exact hC_bd y0 hy0
   have hC_sum:B_tie.sum=C_tie.card * c0:=by
     rw [hsum_eq];nth_rw 1 [hC_rep];rw [sum_replicate,smul_eq_mul]
   by_cases hC2:2≤ C_tie.card
   · have hB2:2≤ B_tie.card:=by
       by_contra hlt
       have hB1:B_tie.card=1:=by
         have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hB1 with ⟨b,hB_sing⟩
       have hb_eq:b=C_tie.card * c0:=by rw [← sum_singleton b,← hB_sing];exact hC_sum
       have hc0_dvd : ∀ u ∈ B_tie+C_tie,c0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_sing,mem_singleton] at h;rw [h,hb_eq];exact dvd_mul_left c0 _
         · rw [hC_const u h]
       exact hnd c0 (mem_add.mpr (Or.inr (hc0_eq ▸ hy0))) ⟨hc0_dvd r1 hr1,hc0_dvd r2 hr2⟩
     have htt_sym:=_aB (w:=gv) (v:=gw) (b0:=c0) (A:=C_tie.card)
       (r1:=r1) (r2:=r2) (C2:=B_tie)
       hgv3 (by clear * - hgv_lt;omega) (by clear * - hgv3 hgv_lt;omega)
       (by clear * - hc0_bd;omega) hc0_bd.2 hC2 hB2
       (fun x hx => ⟨by have:=(hB_bd x hx).1;clear * - this;omega,(hB_bd x hx).2⟩)
       hC_sum
       (by rw [← hC_rep,add_comm];exact hr1) (by rw [← hC_rep,add_comm];exact hr2)
       (fun g _ hgr1 hgr2 hg_mem => by
         rw [← hC_rep,add_comm] at hg_mem;exact hnd g hg_mem ⟨hgr1,hgr2⟩)
     rcases htt_sym with ⟨t,ht1,ht_le,_,htt⟩
     refine ⟨t,ht1,by clear * - ht_le hgv3;omega,?_⟩
     exact _ap (by rw [hC_sum]) (_bi (by rw [← hC_rep] at htt;exact htt))
   · have hC1:C_tie.card=1:=by
       have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hC2 hpos;omega
     have hBs:B_tie.sum=c0:=by rw [hC_sum,hC1,one_mul]
     have hB2:2≤ B_tie.card:=by
       by_contra hlt
       have hB1:B_tie.card=1:=by
         have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hB1 with ⟨b,hB_sing⟩
       have hb_eq:b=c0:=by rw [← sum_singleton b,← hB_sing];exact hBs
       have hc0_dvd : ∀ u ∈ B_tie+C_tie,c0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_sing,mem_singleton] at h;rw [h,hb_eq]
         · rw [hC_const u h]
       exact hnd c0 (mem_add.mpr (Or.inr (hc0_eq ▸ hy0))) ⟨hc0_dvd r1 hr1,hc0_dvd r2 hr2⟩
     rcases exists_mem_of_ne_zero hB_ne with ⟨x,hx⟩
     have hx_er_ne:B_tie.erase x≠ 0:=fun h0 => by
       have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx] at this;simp at this;clear * - this hB2;omega
     rcases exists_mem_of_ne_zero hx_er_ne with ⟨x',hx'⟩;have h3':=(hB_bd x' (mem_of_mem_erase hx')).1
     have hadd:x+x'≤ B_tie.sum:=by
       have hcons:B_tie=x::ₘB_tie.erase x:=(cons_erase hx).symm;have hs1:=congrArg Multiset.sum hcons;rw [sum_cons] at hs1;have hs2:=single_le_sum (fun _ _ => Nat.zero_le _) x' hx';clear * - hs1 hs2;omega
     exact hstar_of_le x (mem_add.mpr (Or.inl hx)) (by clear * - hadd h3' hBs hc0_bd;omega)
 · have hB_rep:B_tie=Multiset.replicate B_tie.card b0:=_m hB_const;rcases exists_mem_of_ne_zero hB_ne with ⟨x0,hx0⟩;have hb0_eq:x0=b0:=hB_const x0 hx0
   have hb0_3:3≤ b0:=by rw [← hb0_eq];exact (hB_bd x0 hx0).1
   have hB_sum:C_tie.sum=B_tie.card * b0:=by
     rw [← hsum_eq];nth_rw 1 [hB_rep];rw [sum_replicate,smul_eq_mul]
   by_cases hB2:2≤ B_tie.card
   · have hC2:2≤ C_tie.card:=by
       by_contra hlt
       have hC1:C_tie.card=1:=by
         have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hC1 with ⟨c,hC_sing⟩
       have hc_eq:c=B_tie.card * b0:=by rw [← sum_singleton c,← hC_sing];exact hB_sum
       have hb0_dvd : ∀ u ∈ B_tie+C_tie,b0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_const u h]
         · rw [hC_sing,mem_singleton] at h;rw [h,hc_eq];exact dvd_mul_left b0 _
       exact hnd b0 (mem_add.mpr (Or.inl (hb0_eq ▸ hx0))) ⟨hb0_dvd r1 hr1,hb0_dvd r2 hr2⟩
     have htt:=_aB (w:=gv) (v:=gw) (b0:=b0) (A:=B_tie.card)
       (r1:=r1) (r2:=r2) (C2:=C_tie)
       hgv3 (by clear * - hgv_lt;omega) (by clear * - hgv3 hgv_lt;omega)
       (by clear * - hb0_3;omega) hb0_le hB2 hC2
       (fun y hy => ⟨by have:=(hC_bd y hy).1;clear * - this;omega,
         le_trans (hC_bd y hy).2 (by clear * - hgv_lt;omega)⟩)
       hB_sum
       (by rw [← hB_rep];exact hr1) (by rw [← hB_rep];exact hr2)
       (fun g _ hgr1 hgr2 hg_mem => by rw [← hB_rep] at hg_mem;exact hnd g hg_mem ⟨hgr1,hgr2⟩)
     rcases htt with ⟨t,ht1,ht_le,_,htt'⟩
     refine ⟨t,ht1,by clear * - ht_le hgv3;omega,?_⟩
     exact _ap (by rw [hsum_eq,hB_sum]) (by rw [← hB_rep] at htt';exact htt')
   · have hB1:B_tie.card=1:=by
       have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hB2 hpos;omega
     have hCs:C_tie.sum=b0:=by rw [hB_sum,hB1,one_mul]
     have hC2:2≤ C_tie.card:=by
       by_contra hlt
       have hC1:C_tie.card=1:=by
         have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hC1 with ⟨c,hC_sing⟩
       have hc_eq:c=b0:=by rw [← sum_singleton c,← hC_sing];exact hCs
       have hb0_dvd : ∀ u ∈ B_tie+C_tie,b0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_const u h]
         · rw [hC_sing,mem_singleton] at h;rw [h,hc_eq]
       exact hnd b0 (mem_add.mpr (Or.inl (hb0_eq ▸ hx0))) ⟨hb0_dvd r1 hr1,hb0_dvd r2 hr2⟩
     rcases exists_mem_of_ne_zero hC_ne with ⟨y,hy⟩
     have hy_er_ne:C_tie.erase y≠ 0:=fun h0 => by
       have:=congrArg Multiset.card h0;rw [card_erase_of_mem hy] at this;simp at this;clear * - this hC2;omega
     rcases exists_mem_of_ne_zero hy_er_ne with ⟨y',hy'⟩;have h3':=(hC_bd y' (mem_of_mem_erase hy')).1
     have hadd:y+y'≤ C_tie.sum:=by
       have hcons:C_tie=y::ₘC_tie.erase y:=(cons_erase hy).symm;have hs1:=congrArg Multiset.sum hcons;rw [sum_cons] at hs1;have hs2:=single_le_sum (fun _ _ => Nat.zero_le _) y' hy';clear * - hs1 hs2;omega
     exact hstar_of_le y (mem_add.mpr (Or.inr hy)) (by clear * - hadd h3' hCs hb0_le;omega)

private lemma _bB {d p q s gw gv : ℕ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv4:4≤ gv) (hgw_eq:gw=gv+1)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hbal:C1.sum=B1.sum+(gw - gv))
   (hC1_2:2≤ C1.card) (hC1_all : ∀ y ∈ C1,y=gv)
   (hB2_ge : ∀ x ∈ B2,gv - 1≤ x)
   (hC2_ge : ∀ y ∈ C2,gv - 1≤ y)
   (hC2_v1:gv - 1 ∈ C2) (hC2_v:gv ∈ C2)
   (hB2_not_const_le : ¬ ∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2)) :
   _v d p q s B C:=by
 have hgv_lt:gv < gw:=by clear * - hgw_eq;omega
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv4 hgw_eq;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv4;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 have hB_sp0:B=gw::ₘ(B1+B2):=by rw [hB_eq,hBp_sp]
 have hC_sp0:C=gv::ₘ(C1+C2):=by rw [hC_eq,hCp_sp]
 have hB1_bd : ∀ x ∈ B1,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))
 have hB2_bd : ∀ x ∈ B2,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
 have hC1_rep:C1=Multiset.replicate C1.card gv:=_m hC1_all
 have hC1_gv:gv ∈ C1:=by rw [hC1_rep];exact mem_replicate.mpr ⟨by clear * - hC1_2;omega,rfl⟩
 have hC1_gv2:gv ∈ C1.erase gv:=by
   have hpos:0 < (C1.erase gv).card:=by
     rw [card_erase_of_mem hC1_gv,Nat.pred_eq_sub_one];clear * - hC1_2;omega
   rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩;rw [hC1_all y (mem_of_mem_erase hy)] at hy;exact hy
 have hB1_not_all : ∃ x1 ∈ B1,x1≠ gv:=by
   by_contra hall;push Not at hall
   have hB1_mul:B1.sum=B1.card * gv:=by
     nth_rw 1 [_m hall];rw [sum_replicate,smul_eq_mul]
   have hC1_mul:C1.sum=C1.card * gv:=by
     nth_rw 1 [hC1_rep];rw [sum_replicate,smul_eq_mul]
   have h1:gv ∣ 1:=by
     have hd1:gv ∣ C1.sum:=⟨C1.card,by rw [hC1_mul,Nat.mul_comm]⟩
     have hd2:gv ∣ B1.sum:=⟨B1.card,by rw [hB1_mul,Nat.mul_comm]⟩
     have:=Nat.dvd_sub hd1 hd2
     rwa [show C1.sum - B1.sum=1 by clear * - hbal hgw_eq;omega] at this
   have:=Nat.le_of_dvd Nat.one_pos h1;clear * - this hgv4;omega
 have hB2_has_big : ∃ x2 ∈ B2,x2=gv∨x2=gv+1:=by
   by_contra hnone;push Not at hnone
   apply hB2_not_const_le;refine ⟨gv - 1,by clear * - hgv4;omega,fun x hx => ?_⟩
   have h1:=hB2_ge x hx;have h2:=(hB2_bd x hx).2;have h3:=hnone x hx;clear * - h1 h2 h3 hgw_eq hgv4;omega
 by_cases hB1_sm : ∃ x1 ∈ B1,x1≤ gv - 1
 · rcases hB1_sm with ⟨x1,hx1_mem,hx1_le⟩;have hx1_bd:=hB1_bd x1 hx1_mem;rcases hB2_has_big with ⟨x2,hx2_mem,hx2_gv | hx2_gv1⟩
   · set B1':=gv::ₘB1.erase x1;set B2':=x1::ₘB2.erase gv;set C1':=(gv - 1)::ₘC1.erase gv;set C2':=gv::ₘC2.erase (gv - 1);have hx2_in:gv ∈ B2:=hx2_gv ▸ hx2_mem
     have hB_sp':B=gw::ₘ(B1'+B2'):=by
       have h1:B1=x1::ₘB1.erase x1:=(cons_erase hx1_mem).symm;have h2:B2=gv::ₘB2.erase gv:=(cons_erase hx2_in).symm;rw [hB_sp0];nth_rw 1 [h1,h2];dsimp [B1',B2'];simp only [← singleton_add];abel
     have hC_sp':C=gv::ₘ(C1'+C2'):=by
       have h1:C1=gv::ₘC1.erase gv:=(cons_erase hC1_gv).symm;have h2:C2=(gv - 1)::ₘC2.erase (gv - 1):=(cons_erase hC2_v1).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
     have hB1'_s:B1'.sum+x1=B1.sum+gv:=by
       have hs1:=congrArg Multiset.sum (cons_erase hx1_mem).symm;simp only [B1',sum_cons] at hs1 ⊢;clear * - hs1;omega
     have hC1'_s:C1'.sum+1=C1.sum:=by
       have hs1:=congrArg Multiset.sum (cons_erase hC1_gv).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1 hgv4;omega
     have hvd:_u gw gv ((C1'.sum : ℤ) - (B1'.sum : ℤ)):=by
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hC1'_s hbal hx1_bd hx1_le hgv4 hgw_eq;omega)
     have hcards':(B1'.card+C1'.card+1=p∧B2'.card+C2'.card+1=q) ∨
         (B1'.card+C1'.card+1=q∧B2'.card+C2'.card+1=p):=by
       have h1:B1'.card=B1.card:=by
         simp only [B1',card_cons,card_erase_of_mem hx1_mem,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx1_mem);clear * - this;omega
       have h2:B2'.card=B2.card:=by
         simp only [B2',card_cons,card_erase_of_mem hx2_in,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx2_in);clear * - this;omega
       have h3:C1'.card=C1.card:=by
         simp only [C1',card_cons,card_erase_of_mem hC1_gv,Nat.pred_eq_sub_one];clear * - hC1_2;omega
       have h4:C2'.card=C2.card:=by
         simp only [C2',card_cons,card_erase_of_mem hC2_v1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hC2_v1);clear * - this;omega
       rwa [h1,h2,h3,h4]
     have hT1_ok:B1'=0∨C1'=0 ∨
         ((Int.natAbs ((C1'.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1')).gcd ∉ B1'+C1':=by
       right;right;intro hmem;set g:=((Int.natAbs ((C1'.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1')).gcd
       have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_self (gv - 1) _))))
       have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_of_mem hC1_gv2))))
       have h1d:=Nat.dvd_sub hgv_d hgv1
       rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
       have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
       · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
         clear * - hg1 this;omega
       · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
         clear * - hg1 this;omega
     have hT2_ok:B2'=0∨C2'=0 ∨
         ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2')).gcd ∉
           B2'+C2':=by
       right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2')).gcd
       have hd_eq:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ)))=gv+1 - x1:=by
         clear * - hB1'_s hC1'_s hbal hx1_le hgv4 hgw_eq;omega
       have hgd:g ∣ gv+1 - x1:=by rw [← hd_eq];exact gcd_dvd (mem_cons_self _ _)
       have hgx1:g ∣ x1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
         (mem_cons_self x1 _))))
       have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_self gv _))))
       have hgv1:g ∣ gv+1:=by
         have:=Nat.dvd_add hgd hgx1;rwa [show gv+1 - x1+x1=gv+1 by clear * - hx1_le hgv4;omega] at this
       have h1d:=Nat.dvd_sub hgv1 hgv_d
       rw [show gv+1 - gv=1 by clear * -;omega] at h1d
       have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
       · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
         clear * - hg1 this;omega
       · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
         clear * - hg1 this;omega
     exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
       hB_sp' hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
   · set B1':=(gv+1)::ₘB1.erase x1;set B2':=x1::ₘB2.erase (gv+1);have hx2_in:gv+1 ∈ B2:=hx2_gv1 ▸ hx2_mem
     have hB_sp':B=gw::ₘ(B1'+B2'):=by
       have h1:B1=x1::ₘB1.erase x1:=(cons_erase hx1_mem).symm;have h2:B2=(gv+1)::ₘB2.erase (gv+1):=(cons_erase hx2_in).symm;rw [hB_sp0];nth_rw 1 [h1,h2];dsimp [B1',B2'];simp only [← singleton_add];abel
     have hB1'_s:B1'.sum+x1=B1.sum+(gv+1):=by
       have hs1:=congrArg Multiset.sum (cons_erase hx1_mem).symm;simp only [B1',sum_cons] at hs1 ⊢;clear * - hs1;omega
     have hvd:_u gw gv ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hbal hx1_bd hx1_le hgv4 hgw_eq;omega)
     have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
         (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
       have h1:B1'.card=B1.card:=by
         simp only [B1',card_cons,card_erase_of_mem hx1_mem,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx1_mem);clear * - this;omega
       have h2:B2'.card=B2.card:=by
         simp only [B2',card_cons,card_erase_of_mem hx2_in,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx2_in);clear * - this;omega
       rwa [h1,h2]
     have hT1_ok:B1'=0∨C1=0 ∨
         ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
       right;right;intro hmem;set g:=((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd
       have hgv1:g ∣ gv+1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
         (mem_cons_self (gv+1) _))))
       have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC1_gv)));have h1d:=Nat.dvd_sub hgv1 hgv_d
       rw [show gv+1 - gv=1 by clear * -;omega] at h1d
       have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
       · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
         clear * - hg1 this;omega
       · have:=hC_ge2 g (by rw [hC_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
         clear * - hg1 this;omega
     have hT2_ok:B2'=0∨C2=0 ∨
         ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
           B2'+C2:=by
       right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd;have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC2_v1)));have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC2_v)));have h1d:=Nat.dvd_sub hgv_d hgv1
       rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
       have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
       · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
         clear * - hg1 this;omega
       · have:=hC_ge2 g (by rw [hC_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
         clear * - hg1 this;omega
     exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
       hB_sp' hC_sp0 hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

 push Not at hB1_sm;rcases hB1_not_all with ⟨x1,hx1_mem,hx1_ne⟩
 have hx1_eq:x1=gv+1:=by
   have h1:=hB1_sm x1 hx1_mem;have h2:=(hB1_bd x1 hx1_mem).2;clear * - h1 h2 hx1_ne hgw_eq hgv4;omega
 have hB1_gv1:gv+1 ∈ B1:=hx1_eq ▸ hx1_mem
 have hB2_gv_m1:gv - 1 ∈ B2:=by
   rcases hgap2 with ⟨x,hx_Bp,hx_le⟩ | ⟨y,hy_Cp,hy_le⟩
   · rw [hBp_sp] at hx_Bp;rcases mem_add.mp hx_Bp with h1 | h2
     · have:=hB1_sm x h1;clear * - this hx_le hgw_eq hgv4;omega
     · have:=hB2_ge x h2
       have hEq:x=gv - 1:=by clear * - this hx_le hgw_eq hgv4;omega
       exact hEq ▸ h2
   · rw [hCp_sp] at hy_Cp;rcases mem_add.mp hy_Cp with h1 | h2
     · have:=hC1_all y h1;clear * - this hy_le hgv4;omega
     · have:=hC2_ge y h2;clear * - this hy_le hgv4;omega
 by_cases hgv5:5≤ gv
 ·
   set B1':=(gv - 1)::ₘB1.erase (gv+1);set B2':=(gv+1)::ₘB2.erase (gv - 1)
   have hB_sp':B=gw::ₘ(B1'+B2'):=by
     have h1:B1=(gv+1)::ₘB1.erase (gv+1):=(cons_erase hB1_gv1).symm;have h2:B2=(gv - 1)::ₘB2.erase (gv - 1):=(cons_erase hB2_gv_m1).symm;rw [hB_sp0];nth_rw 1 [h1,h2];dsimp [B1',B2'];simp only [← singleton_add];abel
   have hB1'_s:B1'.sum+2=B1.sum:=by
     have hs1:=congrArg Multiset.sum (cons_erase hB1_gv1).symm;simp only [B1',sum_cons] at hs1 ⊢;clear * - hs1 hgv4;omega
   have hvd:_u gw gv ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hbal hgv5 hgw_eq;omega)
   have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
       (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
     have h1:B1'.card=B1.card:=by
       simp only [B1',card_cons,card_erase_of_mem hB1_gv1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hB1_gv1);clear * - this;omega
     have h2:B2'.card=B2.card:=by
       simp only [B2',card_cons,card_erase_of_mem hB2_gv_m1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hB2_gv_m1);clear * - this;omega
     rwa [h1,h2]
   have hT1_ok:B1'=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
     right;right;intro hmem;set g:=((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd
     have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
       (mem_cons_self (gv - 1) _))))
     have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC1_gv)));have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
   have hT2_ok:B2'=0∨C2=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
         B2'+C2:=by
     right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd;have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC2_v1)));have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hC2_v)));have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp' hC_sp0 hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 ·
   have hgv_eq4:gv=4:=by clear * - hgv4 hgv5;omega
   set B1':=(gv - 1)::ₘB1.erase (gv+1);set B2':=(gv+1)::ₘB2.erase (gv - 1);set C1':=(gv - 1)::ₘC1.erase gv;set C2':=gv::ₘC2.erase (gv - 1)
   have hB_sp':B=gw::ₘ(B1'+B2'):=by
     have h1:B1=(gv+1)::ₘB1.erase (gv+1):=(cons_erase hB1_gv1).symm;have h2:B2=(gv - 1)::ₘB2.erase (gv - 1):=(cons_erase hB2_gv_m1).symm;rw [hB_sp0];nth_rw 1 [h1,h2];dsimp [B1',B2'];simp only [← singleton_add];abel
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h1:C1=gv::ₘC1.erase gv:=(cons_erase hC1_gv).symm;have h2:C2=(gv - 1)::ₘC2.erase (gv - 1):=(cons_erase hC2_v1).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hB1'_s:B1'.sum+2=B1.sum:=by
     have hs1:=congrArg Multiset.sum (cons_erase hB1_gv1).symm;simp only [B1',sum_cons] at hs1 ⊢;clear * - hs1 hgv4;omega
   have hC1'_s:C1'.sum+1=C1.sum:=by
     have hs1:=congrArg Multiset.sum (cons_erase hC1_gv).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1 hgv4;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - (B1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hC1'_s hbal hgv_eq4 hgw_eq;omega)
   have hcards':(B1'.card+C1'.card+1=p∧B2'.card+C2'.card+1=q) ∨
       (B1'.card+C1'.card+1=q∧B2'.card+C2'.card+1=p):=by
     have h1:B1'.card=B1.card:=by
       simp only [B1',card_cons,card_erase_of_mem hB1_gv1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hB1_gv1);clear * - this;omega
     have h2:B2'.card=B2.card:=by
       simp only [B2',card_cons,card_erase_of_mem hB2_gv_m1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hB2_gv_m1);clear * - this;omega
     have h3:C1'.card=C1.card:=by
       simp only [C1',card_cons,card_erase_of_mem hC1_gv,Nat.pred_eq_sub_one];clear * - hC1_2;omega
     have h4:C2'.card=C2.card:=by
       simp only [C2',card_cons,card_erase_of_mem hC2_v1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hC2_v1);clear * - this;omega
     rwa [h1,h2,h3,h4]
   have hT1_ok:B1'=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1')).gcd ∉ B1'+C1':=by
     right;right;intro hmem;set g:=((Int.natAbs ((C1'.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1')).gcd
     have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_self (gv - 1) _))))
     have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_of_mem hC1_gv2))))
     have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
   have hT2_ok:B2'=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2')).gcd ∉
         B2'+C2':=by
     right;right;intro hmem
     have hd1:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ)))=1:=by
       clear * - hB1'_s hC1'_s hbal hgv_eq4 hgw_eq;omega
     have h1d:((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2')).gcd ∣ 1:=by
       rw [hd1];exact gcd_dvd (mem_cons_self 1 _)
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 _ (by rw [hB_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 _ (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp' hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

private lemma _bJ {d p q s gw gv a1 c1 : ℕ}
   {B C Bp Cp B1 B2 C1_free C2:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=(c1::ₘC1_free)+C2)
   (hcards:(B1.card+(c1::ₘC1_free).card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+(c1::ₘC1_free).card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (ha1:a1 ∈ B1) (hnd1:_G (Bp+Cp) a1 c1)
   (hbal:(c1::ₘC1_free).sum=B1.sum+(gw - gv))
   (hC1f_ne:C1_free≠ 0)
   (hB2_ge : ∀ x ∈ B2,gv - 1≤ x)
   (hC2_ge : ∀ y ∈ C2,gv - 1≤ y)
   (hC2_v1:gv - 1 ∈ C2) (hC2_v:gv ∈ C2)
   (hB2_not_const_le : ¬ ∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2)) :
   _v d p q s B C:=by
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv4 hgv_lt;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv4;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 have hB_sp0:B=gw::ₘ(B1+B2):=by rw [hB_eq,hBp_sp]
 have hC_sp0:C=gv::ₘ((c1::ₘC1_free)+C2):=by rw [hC_eq,hCp_sp]
 have hB1_bd : ∀ x ∈ B1,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))
 have hC1_bd : ∀ y ∈ c1::ₘC1_free,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))

 by_cases hy1_lt : ∃ y1 ∈ C1_free,y1 < gv
 · rcases hy1_lt with ⟨y1,hy1_mem,hy1_l⟩;have hy1_3:3≤ y1:=(hC1_bd y1 (mem_cons_of_mem hy1_mem)).1;set C1':=c1::ₘgv::ₘC1_free.erase y1;set C2':=y1::ₘC2.erase gv
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h1:C1_free=y1::ₘC1_free.erase y1:=(cons_erase hy1_mem).symm;have h2:C2=gv::ₘC2.erase gv:=(cons_erase hC2_v).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+y1=(c1::ₘC1_free).sum+gv:=by
     have hs1:=congrArg Multiset.sum (cons_erase hy1_mem).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hy1_3 hy1_l hgv4 hgv_lt;omega)
   have hC1'_c:C1'.card=(c1::ₘC1_free).card:=by
     simp only [C1',card_cons,card_erase_of_mem hy1_mem,Nat.pred_eq_sub_one];have hpos:0 < C1_free.card:=card_pos.mpr (_a hy1_mem);clear * - hpos;omega
   have hC2'_c:C2'.card=C2.card:=by
     simp only [C2',card_cons,card_erase_of_mem hC2_v,Nat.pred_eq_sub_one];have hpos:0 < C2.card:=card_pos.mpr (_a hC2_v);clear * - hpos;omega
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by rwa [hC1'_c,hC2'_c]
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right
     have hle:B1+C1'≤ Bp+Cp:=by
       have hCp':Cp=C1'+C2':=by
         have:=hC_sp';rw [hC_eq] at this;exact (cons_inj_right gv).mp this
       rw [hBp_sp,hCp'];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl ha1))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd
     have hd_eq:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ)))=gv - y1:=by
       clear * - hC1'_s hbal hy1_l hgv_lt;omega
     have hgd:g ∣ gv - y1:=by rw [← hd_eq];exact gcd_dvd (mem_cons_self _ _)
     have hgy1:g ∣ y1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_self y1 _))))
     have hv1_ne:gv - 1≠ gv:=by clear * - hgv4;omega
     have hv1_in:gv - 1 ∈ C2':=mem_cons_of_mem ((mem_erase_of_ne hv1_ne).mpr hC2_v1);have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hv1_in)))
     have hgv_d:g ∣ gv:=by
       have:=Nat.dvd_add hgd hgy1;rwa [show gv - y1+y1=gv by clear * - hy1_l;omega] at this
     have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:g≤ 1:=Nat.le_of_dvd Nat.one_pos h1d
     have hg2:2≤ g:=by
       rcases mem_add.mp hmem with h | h
       · exact hB_ge2 g (by rw [hB_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       · exact hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
     clear * - hg1 hg2;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp0 hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 push Not at hy1_lt
 have hC1f_all : ∀ y ∈ C1_free,y=gv:=fun y hy => by
   have h1:=hy1_lt y hy;have h2:=(hC1_bd y (mem_cons_of_mem hy)).2;clear * - h1 h2;omega
 rcases exists_mem_of_ne_zero hC1f_ne with ⟨y0,hy0_mem⟩;have hy0_eq:y0=gv:=hC1f_all y0 hy0_mem;have hgv_C1f:gv ∈ C1_free:=hy0_eq ▸ hy0_mem

 by_cases hgv2:gv+2≤ gw
 · set C1':=c1::ₘ(gv - 1)::ₘC1_free.erase gv;set C2':=gv::ₘC2.erase (gv - 1)
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h1:C1_free=gv::ₘC1_free.erase gv:=(cons_erase hgv_C1f).symm;have h2:C2=(gv - 1)::ₘC2.erase (gv - 1):=(cons_erase hC2_v1).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+1=(c1::ₘC1_free).sum:=by
     have hs1:=congrArg Multiset.sum (cons_erase hgv_C1f).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1 hgv4;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hgv4 hgv2;omega)
   have hC1'_c:C1'.card=(c1::ₘC1_free).card:=by
     simp only [C1',card_cons,card_erase_of_mem hgv_C1f,Nat.pred_eq_sub_one];have hpos:0 < C1_free.card:=card_pos.mpr (_a hgv_C1f);clear * - hpos;omega
   have hC2'_c:C2'.card=C2.card:=by
     simp only [C2',card_cons,card_erase_of_mem hC2_v1,Nat.pred_eq_sub_one];have hpos:0 < C2.card:=card_pos.mpr (_a hC2_v1);clear * - hpos;omega
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by rwa [hC1'_c,hC2'_c]
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right
     have hle:B1+C1'≤ Bp+Cp:=by
       have hCp':Cp=C1'+C2':=by
         have:=hC_sp';rw [hC_eq] at this;exact (cons_inj_right gv).mp this
       rw [hBp_sp,hCp'];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl ha1))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right;intro hmem
     have hd1:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ)))=1:=by
       clear * - hC1'_s hbal hgv2;omega
     have h1d:((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∣ 1:=by
       rw [hd1];exact gcd_dvd (mem_cons_self 1 _)
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 _ (by rw [hB_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 _ (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp0 hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

 have hgw_eq:gw=gv+1:=by clear * - hgv_lt hgv2;omega
 have hc1_bd:3≤ c1∧c1≤ gv:=hC1_bd c1 (mem_cons_self c1 _)
 by_cases hc1_v1:c1=gv - 1
 · set C1':=gv::ₘC1_free;set C2':=c1::ₘC2.erase gv
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h2:C2=gv::ₘC2.erase gv:=(cons_erase hC2_v).symm;rw [hC_sp0];nth_rw 1 [h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum=(c1::ₘC1_free).sum+1:=by
     simp only [C1',sum_cons,hc1_v1];clear * - hgv4;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hgv4 hgw_eq;omega)
   have hC2'_c:C2'.card=C2.card:=by
     simp only [C2',card_cons,card_erase_of_mem hC2_v,Nat.pred_eq_sub_one];have hpos:0 < C2.card:=card_pos.mpr (_a hC2_v);clear * - hpos;omega
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
     have hC1'_c:C1'.card=(c1::ₘC1_free).card:=by simp [C1']
     rwa [hC1'_c,hC2'_c]
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right;intro hmem;set g:=((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd
     have hd2:Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ))=2:=by clear * - hC1'_s hbal hgw_eq hgv4;omega
     have h2d:g ∣ 2:=by rw [← hd2];exact gcd_dvd (mem_cons_self _ _)
     have hg2:=Nat.le_of_dvd (by decide) h2d
     rcases mem_add.mp hmem with h | h
     · have:=(hB1_bd g h).1;clear * - hg2 this;omega
     · simp only [C1',mem_cons] at h;rcases h with hEq | h
       · clear * - hEq hg2 hgv4;omega
       · have:=(hC1_bd g (mem_cons_of_mem h)).1;clear * - hg2 this;omega
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right;intro hmem
     have hd1:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ)))=1:=by
       clear * - hC1'_s hbal hgw_eq hgv4;omega
     have h1d:((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∣ 1:=by
       rw [hd1];exact gcd_dvd (mem_cons_self 1 _)
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 _ (by rw [hB_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 _ (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp0 hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 by_cases hc1_lt:c1≤ gv - 2
 · set C1':=(gv - 1)::ₘC1_free;set C2':=c1::ₘC2.erase (gv - 1)
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h2:C2=(gv - 1)::ₘC2.erase (gv - 1):=(cons_erase hC2_v1).symm;rw [hC_sp0];nth_rw 1 [h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+c1=(c1::ₘC1_free).sum+(gv - 1):=by
     simp only [C1',sum_cons];clear * -;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hc1_bd hc1_lt hgv4 hgw_eq;omega)
   have hC2'_c:C2'.card=C2.card:=by
     simp only [C2',card_cons,card_erase_of_mem hC2_v1,Nat.pred_eq_sub_one];have hpos:0 < C2.card:=card_pos.mpr (_a hC2_v1);clear * - hpos;omega
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
     have hC1'_c:C1'.card=(c1::ₘC1_free).card:=by simp [C1']
     rwa [hC1'_c,hC2'_c]
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right;intro hmem;set g:=((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd
     have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_self (gv - 1) _))))
     have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_of_mem hgv_C1f))))
     have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl h)))
       clear * - hg1 this;omega
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd
     have hd_eq:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ)))=gv - 1 - c1:=by
       clear * - hC1'_s hbal hc1_lt hgv4 hgw_eq;omega
     have hgd:g ∣ gv - 1 - c1:=by rw [← hd_eq];exact gcd_dvd (mem_cons_self _ _)
     have hgc1:g ∣ c1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_self c1 _))))
     have hv_ne:gv≠ gv - 1:=by clear * - hgv4;omega
     have hgv_in:gv ∈ C2':=mem_cons_of_mem ((mem_erase_of_ne hv_ne).mpr hC2_v);have hgv_d:g ∣ gv:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hgv_in)))
     have hgv1:g ∣ gv - 1:=by
       have:=Nat.dvd_add hgd hgc1;rwa [show gv - 1 - c1+c1=gv - 1 by clear * - hc1_lt hgv4;omega] at this
     have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_sp0];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp0 hC_sp' hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 have hc1_eq:c1=gv:=by clear * - hc1_bd hc1_v1 hc1_lt;omega
 have hC1_all : ∀ y ∈ c1::ₘC1_free,y=gv:=fun y hy => by
   rcases mem_cons.mp hy with rfl | h
   · exact hc1_eq
   · exact hC1f_all y h
 have hC1_2:2≤ (c1::ₘC1_free).card:=by
   rw [card_cons];have:=card_pos.mpr hC1f_ne;clear * - this;omega
 exact _bB hgv4 hgw_eq hB_eq hC_eq hB_sum hC_sum hpq_s hBp_sp hCp_sp hcards
   hB_bd hC_bd hbal hC1_2 hC1_all hB2_ge hC2_ge hC2_v1 hC2_v hB2_not_const_le hgap2

private lemma _bO {d p q s gw gv a1 c1 r1 r2 : ℕ}
   {B C Bp Cp B1 B2 C1_free C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=(c1::ₘC1_free)+C2)
   (hcards:(B1.card+(c1::ₘC1_free).card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+(c1::ₘC1_free).card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (ha1:a1 ∈ B1) (hnd1:_G (Bp+Cp) a1 c1)
   (hr1:r1 ∈ B2+C2) (hr2:r2 ∈ B2+C2) (hnd2:_G (Bp+Cp) r1 r2)
   (hbal:(c1::ₘC1_free).sum=B1.sum+(gw - gv))
   (hC1f_ne:C1_free≠ 0)
   (hB2_ne:B2≠ 0) (hC2_ne:C2≠ 0)
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2)) :
   _v d p q s B C:=by
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv3 hgv_lt;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv3;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 have hB_sp0:B=gw::ₘ(B1+B2):=by rw [hB_eq,hBp_sp]
 have hC_sp0:C=gv::ₘ((c1::ₘC1_free)+C2):=by rw [hC_eq,hCp_sp]
 have hB2_bd : ∀ x ∈ B2,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
 have hC2_bd : ∀ y ∈ C2,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))
 have hB2C2_eq:B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum hB_sp0;have hc:=congrArg Multiset.sum hC_sp0;rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal hgv_lt;omega
 have hnd2_sub:_G (B2+C2) r1 r2:=fun g hg =>
   hnd2 g (mem_of_le (by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)) hg)
 have hT1_ok:B1=0∨((gw - gv)::ₘ(B1+(c1::ₘC1_free))).gcd ∉ B1+(c1::ₘC1_free):=by
   right
   have hle:B1+(c1::ₘC1_free)≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
   exact _D (mem_add.mpr (Or.inl ha1))
     (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
 by_cases htt:(∃ t ∈ B2+C2,t≤ gv - 2)∨(∃ c0,∀ y ∈ C2,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)
 · rcases _aL hgv3 hgv_lt hB2_ne hC2_ne hB2_bd hC2_bd hB2C2_eq hr1 hr2 hnd2_sub htt with
     ⟨t,ht1,ht_le,htt_e⟩
   exact _az hgv_lt ht1 ht_le hB_sp0 hC_sp0 hB_sum hC_sum hpq_s hcards
     cons_ne_zero hB_ge2 hC_ge2 hbal hT1_ok htt_e
 push Not at htt;rcases htt with ⟨hge_all,hC2_not_const,hB2_not_const⟩
 have hB2_ge : ∀ x ∈ B2,gv - 1≤ x:=fun x hx => by
   have:=hge_all x (mem_add.mpr (Or.inl hx));clear * - this hgv3;omega
 have hC2_ge : ∀ y ∈ C2,gv - 1≤ y:=fun y hy => by
   have:=hge_all y (mem_add.mpr (Or.inr hy));clear * - this hgv3;omega
 have hC2_v1:gv - 1 ∈ C2:=by
   by_contra hnot
   rcases hC2_not_const gv with ⟨y,hy,hne⟩;have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv - 1:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv3;omega
 have hC2_v:gv ∈ C2:=by
   by_contra hnot
   rcases hC2_not_const (gv - 1) with ⟨y,hy,hne⟩;have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv3;omega
 have hgv4:4≤ gv:=by have:=(hC2_bd (gv - 1) hC2_v1).1;clear * - this hgv3;omega
 exact _bJ hgv4 hgv_lt hB_eq hC_eq hB_sum hC_sum hpq_s hBp_sp hCp_sp hcards
   hB_bd hC_bd ha1 hnd1 hbal hC1f_ne hB2_ge hC2_ge hC2_v1 hC2_v
   (fun ⟨b0,hb0,hall⟩ => by rcases hB2_not_const b0 hb0 with ⟨x,hx,hne⟩;exact hne (hall x hx)) hgap2

private lemma _bo {d p q s gw gv a1 c1 a2 c2 : ℕ}
   {B C Bp Cp B1_free B2_free C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp_sp:Bp=(a1::ₘB1_free)+(a2::ₘB2_free))
   (hCp_sp:Cp={c1}+C2)
   (hcards:((a1::ₘB1_free).card+({c1}:Multiset ℕ).card+1=p ∧
       (a2::ₘB2_free).card+C2.card+1=q) ∨
     ((a1::ₘB1_free).card+({c1}:Multiset ℕ).card+1=q ∧
       (a2::ₘB2_free).card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hc2:c2 ∈ C2) (hnd2:_G (Bp+Cp) a2 c2)
   (hbal:c1=(a1::ₘB1_free).sum+(gw - gv)) :
   _v d p q s B C:=by
 set B1:=a1::ₘB1_free;set B2:=a2::ₘB2_free;set C1:Multiset ℕ := {c1}
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv3 hgv_lt;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv3;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 have hB_sp0:B=gw::ₘ(B1+B2):=by rw [hB_eq,hBp_sp]
 have hC_sp0:C=gv::ₘ(C1+C2):=by rw [hC_eq,hCp_sp]
 have hB2_bd : ∀ x ∈ B2,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
 have hC2_bd : ∀ y ∈ C2,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))
 have hB2C2_eq:B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum hB_sp0;have hc:=congrArg Multiset.sum hC_sp0;rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [C1,sum_singleton] at hc;clear * - hb hc hbal hgv_lt;omega
 have hnd2_sub:_G (B2+C2) a2 c2:=fun g hg =>
   hnd2 g (mem_of_le (by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)) hg)
 have hT1_ok:B1=0∨((gw - gv)::ₘ(B1+C1)).gcd ∉ B1+C1:=by
   right
   have hle:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
   exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
     (mem_add.mpr (Or.inr (mem_singleton_self c1))) hle hnd1 _
 by_cases htt:(∃ t ∈ B2+C2,t≤ gv - 2)∨(∃ c0,∀ y ∈ C2,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)
 · rcases _aL hgv3 hgv_lt cons_ne_zero (_a hc2)
     hB2_bd hC2_bd hB2C2_eq (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
     (mem_add.mpr (Or.inr hc2)) hnd2_sub htt with ⟨t,ht1,ht_le,htt_e⟩
   exact _az hgv_lt ht1 ht_le hB_sp0 hC_sp0 hB_sum hC_sum hpq_s hcards
     (singleton_ne_zero c1) hB_ge2 hC_ge2 (by simp [C1];exact hbal) hT1_ok htt_e
 push Not at htt;rcases htt with ⟨hge_all,hC2_not_const,_⟩
 have hB2_ge : ∀ x ∈ B2,gv - 1≤ x:=fun x hx => by
   have:=hge_all x (mem_add.mpr (Or.inl hx));clear * - this hgv3;omega
 have hC2_ge : ∀ y ∈ C2,gv - 1≤ y:=fun y hy => by
   have:=hge_all y (mem_add.mpr (Or.inr hy));clear * - this hgv3;omega
 have hC2_v1:gv - 1 ∈ C2:=by
   by_contra hnot;rcases hC2_not_const gv with ⟨y,hy,hne⟩
   have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv - 1:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv3;omega
 have hC2_v:gv ∈ C2:=by
   by_contra hnot;rcases hC2_not_const (gv - 1) with ⟨y,hy,hne⟩
   have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv3;omega
 have hgv4:4≤ gv:=by have:=(hC2_bd (gv - 1) hC2_v1).1;clear * - this hgv3;omega
 have hC2_big:2 * gv - 1≤ C2.sum:=by
   have hv1_ne:gv - 1≠ gv:=by clear * - hgv4;omega
   have hcons:C2=gv::ₘ(gv - 1)::ₘ(C2.erase gv).erase (gv - 1):=by
     have h1:gv - 1 ∈ C2.erase gv:=(mem_erase_of_ne hv1_ne).mpr hC2_v1;rw [cons_erase h1,cons_erase hC2_v]
   have hs:=congrArg Multiset.sum hcons;simp only [sum_cons] at hs;clear * - hs hgv4;omega
 have hB1_card:2≤ B1.card:=by
   rcases hcards with ⟨h1,_⟩ | ⟨h1,_⟩ <;>
     (simp only [C1,card_singleton] at h1;clear * - h1 hp4 hpq;omega)
 have hB1f_1:1≤ B1_free.card:=by simp only [B1,card_cons] at hB1_card;clear * - hB1_card;omega
 have hB1_sum_ge:6≤ B1.sum:=by
   have hge:=_b (k:=3) (fun x hx =>
     (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).1)
   clear * - hge hB1_card;omega
 have hc1_le:c1≤ gv:=(hC_bd c1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_singleton_self c1)))).2
 have hgw_bd:gw+6≤ 2 * gv:=by clear * - hbal hB1_sum_ge hc1_le hgv_lt;omega

 have hB2f_ne:B2_free≠ 0:=by
   intro h0;have ha2_le:a2≤ gw:=(hB2_bd a2 (mem_cons_self a2 _)).2
   have hB2s:B2.sum=a2:=by simp [B2,h0]
   clear * - hB2s hB2C2_eq hC2_big ha2_le hgw_bd;omega

 set LbM:=B1_free+B2_free
 set Lb:=LbM.sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw:=fun x hx => by
   have hxM:x ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr hx
   rcases mem_add.mp hxM with h | h
   · exact hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_of_mem h)))
   · exact hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
 have hgapB:_b3 (gw - 3) Lb:=_aq hLb_s hLb_bd;set k:=B1_free.card
 have hk_le:k≤ Lb.length:=by rw [hLb_len];simp [LbM,k]
 have hmin_le_B1f:_e Lb k≤ B1_free.sum :=
   _ar (M:=LbM) (S:=B1_free) (le_add_right _ _) rfl
 have hB1f_lt_max:B1_free.sum < _f Lb k:=by
   rcases exists_mem_of_ne_zero (s:=B1_free) (by
     intro h0;dsimp [k] at hB1f_1;rw [h0,Multiset.card_zero] at hB1f_1;clear * - hB1f_1;omega) with ⟨x1,hx1⟩
   rcases exists_mem_of_ne_zero hB2f_ne with ⟨x2,hx2⟩
   have ha1_3:3≤ a1:=(hB_bd a1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_self a1 _)))).1
   have hx1_le:x1≤ gv - 4:=by
     have h1:=single_le_sum (fun _ _ => Nat.zero_le _) x1 hx1
     have hB1s:B1.sum=a1+B1_free.sum:=by simp [B1]
     clear * - h1 hB1s hbal hc1_le ha1_3 hgv_lt;omega
   have hx2_ge:gv - 1≤ x2:=hB2_ge x2 (mem_cons_of_mem hx2);set S':=x2::ₘB1_free.erase x1
   have hS'_le:S'≤ LbM:=by
     have h1:B1_free=x1::ₘB1_free.erase x1:=(cons_erase hx1).symm;have h2:B2_free=x2::ₘB2_free.erase x2:=(cons_erase hx2).symm;dsimp [LbM,S']
     conv_rhs => rw [h1,h2]
     rw [show (x1::ₘB1_free.erase x1)+(x2::ₘB2_free.erase x2) =
       (x2::ₘB1_free.erase x1)+(x1::ₘB2_free.erase x2) by simp only [← singleton_add];abel]
     exact le_add_right _ _
   have hS'_c:S'.card=k:=by
     simp only [S',card_cons,card_erase_of_mem hx1,Nat.pred_eq_sub_one,k];clear * - hB1f_1;omega
   have hS'_s:S'.sum+x1=B1_free.sum+x2:=by
     have hs1:=congrArg Multiset.sum (cons_erase hx1).symm;simp only [S',sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hle_max:S'.sum≤ _f Lb k:=_bK hS'_le hS'_c;clear * - hle_max hS'_s hx1_le hx2_ge hgv4;omega
 have hB1f_eq:a1+B1_free.sum+(gw - gv)=c1:=by
   have:B1.sum=a1+B1_free.sum:=by simp [B1]
   clear * - this hbal;omega

 let Aw : ℕ := B1_free.sum+1;let Bw : ℕ := B1_free.sum+(gw - 2)
 have hAB:Aw≤ Bw:=by clear * - hgv4 hgv_lt;omega
 have hmin_Bw:_e Lb k≤ Bw:=by clear * - hmin_le_B1f hgv4 hgv_lt;omega
 have hmax_Aw:Aw≤ _f Lb k:=by clear * - hB1f_lt_max;omega
 have hstep:Aw≤ _e Lb k∨_f Lb k≤ Bw∨gw - 3≤ Bw - Aw+1 :=
   Or.inr (Or.inr (by clear * - hgv4 hgv_lt;omega))
 rcases _a0 hLb_s hgapB hk_le hAB hmin_Bw hmax_Aw hstep with
   ⟨B1f',B2f',hLb_sp,hB1f'_c,hlo',hhi'⟩
 have hLbM_sp:LbM=B1f'+B2f':=by rw [← hLb_coe,hLb_sp]
 set B1':=a1::ₘB1f';set B2':=a2::ₘB2f'
 have hBp_sp':Bp=B1'+B2':=by
   rw [hBp_sp];dsimp [B1,B2,B1',B2']
   have:(a1::ₘB1_free)+(a2::ₘB2_free)=a1::ₘa2::ₘLbM:=by
     dsimp [LbM];simp only [← singleton_add];abel
   rw [this,hLbM_sp];simp only [← singleton_add];abel
 have hB_sp':B=gw::ₘ(B1'+B2'):=by rw [hB_eq,hBp_sp']
 have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
     (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
   have h1:B1'.card=B1.card:=by simp [B1',B1,hB1f'_c,k]
   have h2:B2'.card=B2.card:=by
     have hc1:=congrArg Multiset.card hBp_sp;have hc2:=congrArg Multiset.card hBp_sp';rw [card_add] at hc1 hc2;clear * - hc1 hc2 h1;omega
   rwa [h1,h2]
 have hB1'_s:B1'.sum=a1+B1f'.sum:=by simp [B1']
 by_cases hne0:(C1.sum : ℤ) - (B1'.sum : ℤ)≠ 0
 · have hvd:_u gw gv ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
     simp only [C1,sum_singleton] at hne0 ⊢
     refine ⟨?_,?_,hne0,?_⟩ <;> (clear * - hB1'_s hB1f_eq hlo' hhi' hgv4 hgv_lt;omega)
   have hT1'_ok:B1'=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
     right;right
     have hle:B1'+C1≤ Bp+Cp:=by rw [hBp_sp',hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
       (mem_add.mpr (Or.inr (mem_singleton_self c1))) hle hnd1 _
   have hT2'_ok:B2'=0∨C2=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
         B2'+C2:=by
     right;right
     have hle:B2'+C2≤ Bp+Cp:=by rw [hBp_sp',hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr hc2)) hle hnd2 _
   exact _l (by clear * - hgv4;omega) (by clear * - hgv_lt;omega)
     hB_sp' hC_sp0 hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1'_ok hT2'_ok
 ·
   have hB1'C1:B1'.sum=C1.sum:=by clear * - hne0;omega
   have hB1'_c2:2≤ B1'.card:=by simp [B1',hB1f'_c,k];clear * - hB1f_1;omega
   have hB1'_bd : ∀ x ∈ B1',3≤ x∧x≤ gw:=fun x hx =>
     hB_bd x (by rw [hBp_sp'];exact mem_add.mpr (Or.inl hx))
   have hC1_bd : ∀ y ∈ C1,3≤ y∧y≤ gv:=fun y hy =>
     hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))
   have hnd1_sub:_G (B1'+C1) a1 c1:=fun g hg =>
     hnd1 g (by rw [hBp_sp',hCp_sp];exact mem_of_le (add_le_add (le_add_right _ _) (le_add_right _ _)) hg)
   have ha1_le:a1≤ gv - 2:=by
     have hge:=_b (k:=3) (fun x hx => (hB1'_bd x (mem_cons_of_mem hx)).1);simp only [C1,sum_singleton] at hB1'C1;clear * - hge hB1'_s hB1'C1 hc1_le hB1f'_c hB1f_1 hgv4;omega
   rcases _aL (by clear * - hgv4;omega) hgv_lt cons_ne_zero (singleton_ne_zero c1)
     hB1'_bd hC1_bd hB1'C1 (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
     (mem_add.mpr (Or.inr (mem_singleton_self c1))) hnd1_sub
     (Or.inl ⟨a1,mem_add.mpr (Or.inl (mem_cons_self a1 _)),ha1_le⟩) with
     ⟨t,ht1,ht_le,htt_e⟩
   have hC2_sum_bal:C2.sum=B2'.sum+(gw - gv):=by
     have hb:=congrArg Multiset.sum hB_sp';have hc:=congrArg Multiset.sum hC_sp0;rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hB1'C1 hgv_lt;omega
   have hT2_ok:B2'=0∨((gw - gv)::ₘ(B2'+C2)).gcd ∉ B2'+C2:=by
     right
     have hle:B2'+C2≤ Bp+Cp:=by rw [hBp_sp',hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr hc2)) hle hnd2 _
   have hcards_sw:(B2'.card+C2.card+1=p∧B1'.card+C1.card+1=q) ∨
       (B2'.card+C2.card+1=q∧B1'.card+C1.card+1=p):=hcards'.symm.imp And.symm And.symm
   exact _az hgv_lt ht1 ht_le (by rw [hB_sp',add_comm B1' B2'])
     (by rw [hC_sp0,add_comm C1 C2]) hB_sum hC_sum hpq_s hcards_sw
     (_a hc2) hB_ge2 hC_ge2 hC2_sum_bal hT2_ok htt_e

private lemma _am {S:Multiset ℕ}
   (hS_ne:S≠ 0) (hS_pos : ∀ y ∈ S,0 < y) :
   _h S.sum {S.sum} S:=by
 have hsum_pos:0 < S.sum:=by
   rcases exists_mem_of_ne_zero hS_ne with ⟨y,hy⟩;have h1:=hS_pos y hy;have h2:=single_le_sum (fun _ _ => Nat.zero_le _) y hy;clear * - h1 h2;omega
 have h1_pos : ∀ x ∈ ({S.sum}:Multiset ℕ),0 < x:=fun x hx => by
   rw [mem_singleton] at hx;rwa [hx]
 apply _y (({S.sum}:Multiset ℕ).card+S.card) rfl
   (singleton_ne_zero _) hS_ne h1_pos hS_pos (sum_singleton _) rfl
 set g:=(({S.sum}:Multiset ℕ)+S).gcd
 have hg_le : ∀ y ∈ S,g≤ y:=fun y hy =>
   Nat.le_of_dvd (hS_pos y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
 have hmul:g * S.card≤ S.sum:=_b hg_le
 have hcard:({S.sum}:Multiset ℕ).card+S.card - 1=S.card:=by simp
 rw [hcard];exact hmul

private lemma _bR {L:List ℕ} {k : ℕ}
   (hk:k < L.length) (h3 : ∀ x ∈ L,3≤ x) :
   _e L k+3≤ _e L (k+1):=by
 unfold _e
 rw [List.take_succ_eq_append_getElem hk,List.sum_append,List.sum_singleton];have:=h3 L[k] (getElem_mem hk);clear * - this;omega

private lemma _K {L:List ℕ} {a b : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hab:a < b) (hb:b≤ L.length) (h3 : ∀ x ∈ L,3≤ x) :
   _e L a+3≤ _f L b:=by
 have h1:=_bR (k:=a) (by clear * - hab hb;omega) h3
 have h2:_e L (a+1)≤ _e L b:=by
   unfold _e
   have hsplit:L.take b=L.take (a+1) ++ (L.take b).drop (a+1):=by
     conv_lhs => rw [← List.take_append_drop (a+1) (L.take b)]
     rw [List.take_take,Nat.min_eq_left (by clear * - hab;omega)]
   rw [hsplit,List.sum_append];exact Nat.le_add_right _ _
 have h3':=_aE hsort hb;clear * - h1 h2 h3';omega

private lemma _a3 {M:Multiset ℕ} {a : ℕ} (ha:a≤ M.card) :
   _e (M.sort (· ≤ ·)) a+_f (M.sort (· ≤ ·)) (M.card - a)=M.sum:=by
 rcases _O M a ha with ⟨M1,M2,hsp,_,hs1,hs2,_⟩;have h:=congrArg Multiset.sum hsp;rw [sum_add,hs1,hs2] at h;exact h.symm

private lemma _bs {gw gv f1 a1 c1 : ℕ} {Lb:List ℕ}
   (hf1:4≤ f1) (hgvw:gv≤ gw)
   (ha1:3≤ a1) (hc1:c1≤ gv)
   (hLb_s:Lb.Pairwise (· ≤ ·)) (hLb3 : ∀ x ∈ Lb,3≤ x)
   (hle:f1 - 3≤ Lb.length) :
   (c1+_e ([]:List ℕ) 0 : ℤ) - (a1+_f Lb (f1 - 3) : ℤ)≤ (gw : ℤ) - 2:=by
 have hmax3:3≤ _f Lb (f1 - 3):=by
   have:=_K hLb_s (a:=0) (b:=f1 - 3) (by clear * - hf1;omega) hle hLb3
   simp only [_e,List.take_zero,sum_nil,zero_add] at this;exact this
 simp only [_e,List.take_zero,sum_nil];clear * - ha1 hc1 hgvw hmax3;omega

private lemma _bD {d p q gw gv a1 a2 c1 c2 : ℕ} {LbM LcM:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hgvw:gv≤ gw)
   (hB_sum:gw+a1+a2+LbM.sum=d) (hC_sum:gv+c1+c2+LcM.sum=d)
   (hcard:LbM.card+LcM.card+6=p+q) (hLb_ne:1≤ LbM.card)
   (ha1:3≤ a1) (ha2_le:a2≤ gw) (hc1_le:c1≤ gv) (hc2:3≤ c2)
   (hLb3 : ∀ x ∈ LbM,3≤ x) (hLc3 : ∀ y ∈ LcM,3≤ y) :
   let Lb:=LbM.sort (· ≤ ·)
   let Lc:=LcM.sort (· ≤ ·)
   let k_hi:=min (p - 3) Lb.length
   (c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (gw : ℤ) - 2:=by
 dsimp only
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb3' : ∀ x ∈ Lb,3≤ x:=fun x hx => hLb3 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
 have hLc3' : ∀ y ∈ Lc,3≤ y:=fun y hy => hLc3 y (by rw [← hLc_coe];exact mem_coe.mpr hy)
 by_cases hle:p - 3≤ Lb.length
 · have hkh:min (p - 3) Lb.length=p - 3:=Nat.min_eq_left hle;rw [hkh,Nat.sub_self];have h0:_e Lc 0=0:=rfl
   have hmax3:3≤ _f Lb (p - 3):=by
     have:=_K hLb_s (a:=0) (b:=p - 3) (by clear * - hp4;omega) hle hLb3'
     simp only [_e,List.take_zero,sum_nil,zero_add] at this;exact this
   rw [h0];clear * - ha1 hc1_le hgvw hmax3;omega
 · have hkh:min (p - 3) Lb.length=Lb.length:=Nat.min_eq_right (by clear * - hle;omega)
   rw [hkh];set r:=p - 3 - Lb.length
   have hmax_all:_f Lb Lb.length=LbM.sum:=by
     have:=_a3 (M:=LbM) (a:=0) (Nat.zero_le _);simp only [_e,List.take_zero,sum_nil,zero_add,Nat.sub_zero] at this
     rwa [hLb_len]
   have hr_le:r≤ LcM.card:=by clear * - hcard hLb_len hle hp4 hpq;omega
   have hr_comp:LcM.card - r=q - 3:=by clear * - hcard hLb_len hle hp4 hpq;omega
   have hLc_sum:_e Lc r+_f Lc (q - 3)=LcM.sum:=by
     have:=_a3 (M:=LcM) hr_le
     rwa [hr_comp] at this
   have hr_lt:r < q - 3:=by clear * - hLb_len hLb_ne hp4 hpq hle;omega
   have hq_le:q - 3≤ Lc.length:=by rw [hLc_len];clear * - hr_comp;omega
   have hmin_lt:_e Lc r+3≤ _f Lc (q - 3) :=
     _K hLc_s hr_lt hq_le hLc3'
   have hLb_ge3:3≤ LbM.sum:=by
     have:=_b hLb3;clear * - this hLb_ne;omega
   rw [hmax_all];clear * - hB_sum hC_sum hLc_sum hmin_lt hLb_ge3 ha1 ha2_le hc1_le hc2 hgvw;omega

private lemma _aw {d p q gw gv f1 a1 a2 c1 c2 : ℕ} {LbM LcM:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q) (hgvw:gv≤ gw)
   (hB_sum:gw+a1+a2+LbM.sum=d) (hC_sum:gv+c1+c2+LcM.sum=d)
   (hcard:LbM.card+LcM.card+6=p+q)
   (ha2:3≤ a2) (hc2_le:c2≤ gv)
   (hLb3 : ∀ x ∈ LbM,3≤ x)
   (hkl_pos:LcM.card < f1 - 3) :
   let Lb:=LbM.sort (· ≤ ·)
   let Lc:=LcM.sort (· ≤ ·)
   let k_lo:=f1 - 3 - Lc.length;
   -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb k_lo : ℤ):=by
 dsimp only
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLb3' : ∀ x ∈ Lb,3≤ x:=fun x hx => hLb3 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
 set k_lo:=f1 - 3 - Lc.length;set f2:=p+q - f1
 have hf2_ge4:4≤ f2:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hkl_le:k_lo≤ LbM.card:=by clear * - hcard hLc_len hkl_pos hf1 hp4 hpq;omega
 have hkl_comp:LbM.card - k_lo=f2 - 3:=by clear * - hcard hLc_len hkl_pos hf1 hp4 hpq;omega
 have hLb_sum:_e Lb k_lo+_f Lb (f2 - 3)=LbM.sum:=by
   have:=_a3 (M:=LbM) hkl_le;rwa [hkl_comp] at this
 have hmaxC:_f Lc Lc.length=LcM.sum:=by
   have:=_a3 (M:=LcM) (a:=0) (Nat.zero_le _);simp only [_e,List.take_zero,sum_nil,zero_add,Nat.sub_zero] at this
   rwa [hLc_len]
 have hmaxB3:3≤ _f Lb (f2 - 3):=by
   have:=_K hLb_s (a:=0) (b:=f2 - 3)
     (by clear * - hf2_ge4;omega) (by rw [hLb_len];clear * - hkl_comp;omega) hLb3'
   simp only [_e,List.take_zero,sum_nil,zero_add] at this;exact this
 rw [hmaxC];clear * - hB_sum hC_sum hLb_sum hmaxB3 ha2 hc2_le hgvw;omega

private lemma _bt {d p q gw gv a1 a2 c1 c2 : ℕ} {LbM LcM:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q)
   (hB_sum:gw+a1+a2+LbM.sum=d) (hC_sum:gv+c1+c2+LcM.sum=d)
   (hcard:LbM.card+LcM.card+6=p+q) (hLb_ne:1≤ LbM.card)
   (ha1_le:a1≤ gw) (ha2:3≤ a2) (hc1:3≤ c1) (hc2_le:c2≤ gv)
   (hLb3 : ∀ x ∈ LbM,3≤ x) (hLc3 : ∀ y ∈ LcM,3≤ y)
   (hq_le:q - 3≤ LcM.card) :
   let Lc:=LcM.sort (· ≤ ·);
   -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3) : ℤ) - (a1 : ℤ):=by
 dsimp only
 set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLc3' : ∀ y ∈ Lc,3≤ y:=fun y hy => hLc3 y (by rw [← hLc_coe];exact mem_coe.mpr hy)
 set t:=LcM.card - (q - 3);have ht_le:t≤ LcM.card:=Nat.sub_le _ _
 have ht_comp:LcM.card - t=q - 3:=by clear * - hq_le;omega
 have hLc_sum:_e Lc t+_f Lc (q - 3)=LcM.sum:=by
   have:=_a3 (M:=LcM) ht_le;rwa [ht_comp] at this
 have ht_lt:t < q - 3:=by clear * - hcard hLb_ne hp4 hpq hq_le;omega
 have hmin_lt:_e Lc t+3≤ _f Lc (q - 3) :=
   _K hLc_s ht_lt (by rw [hLc_len];exact hq_le) hLc3'
 have hLb_ge3:3≤ LbM.sum:=by
   have:=_b hLb3;clear * - this hLb_ne;omega
 clear * - hB_sum hC_sum hLc_sum hmin_lt hLb_ge3 ha1_le ha2 hc1 hc2_le;omega

private lemma _c3 {d p q s gw gv a1 a2 c1 c2 : ℕ} {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd2:_G (Bp+Cp) a2 c2)
   (hLc_ge:p - 2≤ LcM.card)
   (hqlo:c1+_f (LcM.sort (· ≤ ·)) (p - 3)+gv - 1≤ a1)
   (hstar_ge:gw - 1≤ _e ((c1::ₘLcM).sort (· ≤ ·)) (p - 1)) :
   _v d p q s B C:=by
 set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hp3_le:p - 3≤ LcM.card:=by clear * - hLc_ge hp4;omega
 rcases _a1 LcM (p - 3) hp3_le with ⟨S_top,Lc_bot,hLc_sp,hStop_c,hStop_s,_,hbot_eq⟩
 have hrem_pos:0 < LcM.card - (p - 3):=by clear * - hLc_ge hp4;omega
 have hLc_pos:0 < Lc.length:=by clear * - hLc_len hLc_ge hp4;omega
 set c_min:=Lc[0]'hLc_pos
 have hcmin_in_bot:c_min ∈ Lc_bot:=by
   rw [hbot_eq];exact mem_coe.mpr (mem_iff_getElem.mpr
     ⟨0,by simp [List.length_take];clear * - hLc_len hrem_pos hLc_pos;omega,
      by simp [getElem_take,c_min];rfl⟩)
 have hcmin_in_Cp:c_min ∈ Cp:=by
   rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by
     rw [hLc_sp];exact mem_add.mpr (Or.inr hcmin_in_bot)))
 have hcmin_bd:3≤ c_min∧c_min≤ gv:=hC_bd c_min hcmin_in_Cp;set S1:=c1::ₘS_top
 have hS1_c:S1.card=p - 2:=by simp only [S1,card_cons,hStop_c];clear * - hp4;omega
 have hS1_s:S1.sum=c1+_f Lc (p - 3):=by simp only [S1,sum_cons,hStop_s];rfl
 have hc1_3:3≤ c1:=(hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)).1
 have hS1_ge6:6≤ S1.sum:=by
   have hge:3 * S_top.card≤ S_top.sum:=_b (fun y hy =>
     (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
       (by rw [hLc_sp];exact mem_add.mpr (Or.inl hy))))).1)
   have:S1.sum=c1+S_top.sum:=by simp [S1]
   clear * - this hc1_3 hge hStop_c hp4;omega
 have ha1_le:a1≤ gw:=(hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)).2
 have hS1_add_cmin:gw - 1≤ c_min+S1.sum:=by
   have hle:c_min::ₘS1≤ c1::ₘLcM:=by
     have h1:LcM=c_min::ₘ(S_top+Lc_bot.erase c_min):=by
       rw [hLc_sp];nth_rw 1 [← cons_erase hcmin_in_bot];simp only [← singleton_add];abel
     rw [h1];dsimp [S1]
     rw [show c1::ₘc_min::ₘ(S_top+Lc_bot.erase c_min) =
       (c_min::ₘc1::ₘS_top)+Lc_bot.erase c_min by simp only [← singleton_add];abel]
     exact le_add_right _ _
   have hcard:(c_min::ₘS1).card=p - 1:=by simp only [card_cons,hS1_c];clear * - hp4;omega
   have hmin:=_ar hle hcard;rw [sum_cons] at hmin;clear * - hstar_ge hmin;omega
 set y1:=gw - S1.sum;set y2:=gv+c_min - y1;set w1:=S1.sum;set w2:=a1 - y2;set B2:=a2::ₘLbM;set C2:=c2::ₘLc_bot.erase c_min
 have hy1_bd:gv - 1≤ y1∧y1≤ c_min+1:=by
   clear * - hqlo hS1_s ha1_le hS1_add_cmin hgv4 hgvw hcmin_bd;omega
 have hy1_ge2:2≤ y1:=by clear * - hy1_bd hgv4;omega
 have hy2_ge2:2≤ y2:=by clear * - hy1_bd hgv4 hcmin_bd;omega
 have hy2_le:y2≤ gv+1:=by clear * - hy1_bd hgv4 hcmin_bd;omega
 have hsum0:y1+y2=gv+c_min:=by clear * - hy1_bd hgv4 hcmin_bd;omega
 have hy1w1:y1+w1=gw:=by clear * - hqlo hS1_s ha1_le hgv4;omega
 have hw2_ge1:1≤ w2:=by clear * - hqlo hS1_s hS1_ge6 hy2_le hgv4;omega
 have hy2w2:y2+w2=a1:=by clear * - hqlo hS1_s hS1_ge6 hy2_le hgv4;omega
 have hB_eq':B=(y1+w1)::ₘ(y2+w2)::ₘ(0+B2):=by
   rw [hy1w1,hy2w2,zero_add,hB_eq,hBp_eq]
 have hC_eq':C=gv::ₘc_min::ₘ(S1+C2):=by
   rw [hC_eq,hCp_eq,hLc_sp];have hbot_er:Lc_bot=c_min::ₘLc_bot.erase c_min:=(cons_erase hcmin_in_bot).symm
   nth_rw 1 [hbot_er];dsimp [S1,C2];simp only [← singleton_add];abel
 have hC2_sum:w2+B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum hB_eq';have hc:=congrArg Multiset.sum hC_eq';rw [hB_sum,sum_cons,sum_cons,zero_add] at hb;rw [hC_sum,sum_cons,sum_cons,sum_add] at hc;clear * - hb hc hsum0;omega
 have hd_eq:y1+y2+w1+C2.sum=d:=by
   have hc:=congrArg Multiset.sum hC_eq';rw [hC_sum,sum_cons,sum_cons,sum_add] at hc;clear * - hc hsum0;omega
 have hS1_pos : ∀ y ∈ S1,0 < y:=fun y hy => by
   have h1:=(hC_bd y (by
     have:=hC_eq';rw [hC_eq] at this;have hCp':=(cons_inj_right gv).mp this
     rw [hCp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))).1
   clear * - h1;omega
 have hB2_pos : ∀ x ∈ B2,0 < x:=fun x hx => by
   have h1:=(hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem hx)).1
   clear * - h1;omega
 have hC2_pos : ∀ y ∈ C2,0 < y:=fun y hy => by
   have h1:=(hC_bd y (by
     have:=hC_eq';rw [hC_eq] at this;have hCp':=(cons_inj_right gv).mp this
     rw [hCp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))).1
   clear * - h1;omega
 have ht1:_h w1 (w1::ₘ0) S1:=_am cons_ne_zero hS1_pos
 have ht2:_h C2.sum (w2::ₘB2) C2:=by
   have hle:B2+C2≤ Bp+Cp:=by
     have hB2_le:B2≤ Bp:=by rw [hBp_eq];exact Multiset.le_cons_self _ a1
     have hC2_le:C2≤ Cp:=by
       have:=hC_eq';rw [hC_eq] at this;have hCp':=(cons_inj_right gv).mp this;rw [hCp'];exact le_trans (le_add_left C2 S1) (Multiset.le_cons_self _ c_min)
     exact add_le_add hB2_le hC2_le
   exact _at hw2_ge1 cons_ne_zero hB2_pos hC2_pos hC2_sum rfl
     (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
     (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2
 have hcard1:(0:Multiset ℕ).card+S1.card+2=p:=by
   simp only [Multiset.card_zero,zero_add,hS1_c];clear * - hp4;omega
 have hcard2:B2.card+C2.card+2=q:=by
   have hBc:=congrArg Multiset.card hB_eq';have hCc:=congrArg Multiset.card hC_eq';simp only [card_cons,zero_add,card_add] at hBc hCc
   have hcard1':S1.card+2=p:=by simpa using hcard1
   clear * - hBC_pq hBc hCc hcard1';omega
 have hd1_ge:(0:Multiset ℕ).card+S1.card≤ w1:=by
   have hge:=_b (k:=3) (fun y hy =>
     (hC_bd y (by
       have:=hC_eq';rw [hC_eq] at this;have hCp':=(cons_inj_right gv).mp this
       rw [hCp'];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))).1)
   simp only [Multiset.card_zero,zero_add];clear * - hge;omega
 have hd2_ge:B2.card+C2.card≤ C2.sum:=by
   have hgb:=_b (k:=3) (fun x hx =>
     (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem hx)).1)
   have hgc:=_b (k:=3) (fun y hy =>
     (hC_bd y (by
       have:=hC_eq';rw [hC_eq] at this;have hCp':=(cons_inj_right gv).mp this
       rw [hCp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))).1)
   clear * - hgb hgc hC2_sum;omega
 exact _cc hy1_ge2 hy2_ge2 (by clear * - hgv4;omega) (by clear * - hcmin_bd;omega)
   hsum0 hB_eq' hC_eq' hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge ht1 ht2

private lemma _aP {d p q s gw gv a1 a2 c1 c2 : ℕ} {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd2:_G (Bp+Cp) a2 c2)
   (hLc_ge:p - 2≤ LcM.card)
   (hqlo:c1+_f (LcM.sort (· ≤ ·)) (p - 3)+gv - 1≤ a1) :
   _v d p q s B C:=by
 set C_star:=c1::ₘLcM
 set LcS:=C_star.sort (· ≤ ·)
 have hLcS_s:LcS.Pairwise (· ≤ ·):=pairwise_sort C_star (· ≤ ·)
 have hLcS_len:LcS.length=C_star.card:=length_sort (· ≤ ·)
 have hp1_le:p - 1≤ C_star.card:=by simp only [C_star,card_cons];clear * - hLc_ge hp4;omega
 have hB_ge3 : ∀ x ∈ B,3≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv4 hgvw;omega
   · exact (hB_bd x h).1
 have hC_ge3 : ∀ y ∈ C,3≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv4;omega
   · exact (hC_bd y h).1
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by have:=hB_ge3 x hx;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by have:=hC_ge3 y hy;clear * - this;omega
 by_cases hge_w:gw - 1≤ _e LcS (p - 1)
 · exact _c3 hgv4 hgvw hp4 hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
     hBC_pq hB_bd hC_bd hnd2 hLc_ge hqlo hge_w
 have hmin_ge9:9≤ _e LcS (p - 1):=by
   rcases _O C_star (p - 1) hp1_le with ⟨C1,C2_tmp,hsp,hC1_c,hC1_s,_,_⟩
   have hge:3 * C1.card≤ C1.sum:=_b (fun y hy =>
     (hC_bd y (by
       rw [hCp_eq]
       have h1:c1::ₘc2::ₘLcM=C_star+{c2}:=by
         dsimp [C_star];simp only [← singleton_add];abel
       rw [h1,hsp]
       exact mem_of_le (by rw [add_assoc];exact le_add_right _ _) hy)).1)
   have hC1_s':C1.sum=_e LcS (p - 1):=hC1_s;clear * - hge hC1_c hC1_s' hp4;omega
 have hCp_sp:Cp=({c2}:Multiset ℕ)+C_star:=by
   rw [hCp_eq];dsimp [C_star];simp only [← singleton_add];abel
 have hp2B_le:({a2}:Multiset ℕ)≤ Bp:=by
   rw [hBp_eq];exact Multiset.singleton_le.mpr (mem_cons_of_mem (mem_cons_self a2 _))
 have hCs_bd : ∀ y ∈ C_star,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))
 by_cases hne_wv:_e LcS (p - 1)≠ gw - gv∨_e LcS (p - 1) < _f LcS (p - 1)
 · refine _c1 (p2B:={a2}) (p2C:={c2}) (C_free:=C_star) (f1:=p)
     (a2:=a2) (b2:=c2) (by clear * - hgv4;omega) hgvw hB_eq hC_eq hB_sum hC_sum hpq_s
     hBC_pq hB_ge3 hC_ge3 hCs_bd (Or.inl rfl) hp4 hp2B_le hCp_sp
     (mem_add.mpr (Or.inl (mem_singleton_self a2)))
     (mem_add.mpr (Or.inr (mem_singleton_self c2))) hnd2 hp1_le ?_
   change _u gw gv (_e LcS (p - 1))∨_u gw gv (_f LcS (p - 1)) ∨
     (_e LcS (p - 1)=gw - gv∧_e LcS (p - 1) < _f LcS (p - 1))
   rcases hne_wv with hne | hlt
   · left;refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hge_w hmin_ge9 hne hgv4 hgvw;omega)
   · by_cases heq:_e LcS (p - 1)=gw - gv
     · exact Or.inr (Or.inr ⟨heq,hlt⟩)
     · left;refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hge_w hmin_ge9 heq hgv4 hgvw;omega)
 push Not at hne_wv;rcases hne_wv with ⟨heq_wv,_⟩
 have hgv_lt:gv < gw:=by clear * - heq_wv hmin_ge9 hgvw;omega
 rcases _O C_star (p - 1) hp1_le with ⟨C1,C2_f,hCs_sp,hC1_c,hC1_s,_,_⟩;set C2:=c2::ₘC2_f
 have hC1_sum:C1.sum=gw - gv:=by
   have hC1_s':C1.sum=_e LcS (p - 1):=hC1_s;clear * - hC1_s' heq_wv;omega
 have hB_sp0:B=gw::ₘ(0+Bp):=by rw [zero_add];exact hB_eq
 have hC_sp0:C=gv::ₘ(C1+C2):=by
   rw [hC_eq,hCp_sp,hCs_sp];dsimp [C2];simp only [← singleton_add];abel
 have hcards:((0:Multiset ℕ).card+C1.card+1=p∧Bp.card+C2.card+1=q) ∨
     ((0:Multiset ℕ).card+C1.card+1=q∧Bp.card+C2.card+1=p):=by
   have hBc:=congrArg Multiset.card hB_eq;rw [card_cons] at hBc;have hCc:=congrArg Multiset.card hC_sp0;rw [card_cons,card_add] at hCc
   left;exact ⟨by simp [hC1_c];clear * - hp4;omega,by clear * - hBC_pq hBc hCc hC1_c hp4;omega⟩
 have hBp_ne:Bp≠ 0:=by rw [hBp_eq];exact cons_ne_zero
 have hC2_bd : ∀ y ∈ C2,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by have:=hC_sp0;rw [hC_eq] at this;rw [(cons_inj_right gv).mp this]
               exact mem_add.mpr (Or.inr hy))
 have hBpC2_eq:Bp.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum hB_eq;rw [hB_sum,sum_cons] at hb;have hc:=congrArg Multiset.sum hC_sp0;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hC1_sum hgv_lt;omega
 have hnd2_sub:_G (Bp+C2) a2 c2:=fun g hg =>
   hnd2 g (mem_of_le (by
     have:=hC_sp0;rw [hC_eq] at this;rw [(cons_inj_right gv).mp this]
     exact add_le_add le_rfl (le_add_left C2 C1)) hg)
 by_cases htt:(∃ t ∈ Bp+C2,t≤ gv - 2)∨(∃ c0,∀ y ∈ C2,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ Bp,x=b0)
 · rcases _aL (by clear * - hgv4;omega) hgv_lt hBp_ne cons_ne_zero
     hB_bd hC2_bd hBpC2_eq (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))))
     (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hnd2_sub htt with
     ⟨t,ht1,ht_le,htt_e⟩
   exact _az hgv_lt ht1 ht_le hB_sp0 hC_sp0 hB_sum hC_sum hpq_s hcards
     (by intro h0;simp [h0] at hC1_c;clear * - hC1_c hp4;omega)
     hB_ge2 hC_ge2 (by simp [hC1_sum]) (Or.inl rfl) htt_e
 push Not at htt;rcases htt with ⟨hge_all,hC2_nc,_⟩
 have hC2_ge : ∀ y ∈ C2,gv - 1≤ y:=fun y hy => by
   have:=hge_all y (mem_add.mpr (Or.inr hy));clear * - this hgv4;omega
 have hC2_v1:gv - 1 ∈ C2:=by
   by_contra hnot;rcases hC2_nc gv with ⟨y,hy,hne⟩
   have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv - 1:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv4;omega
 have hC2_v:gv ∈ C2:=by
   by_contra hnot;rcases hC2_nc (gv - 1) with ⟨y,hy,hne⟩
   have h1:=hC2_ge y hy;have h2:=(hC2_bd y hy).2;have hne1:y≠ gv:=fun hEq => hnot (hEq ▸ hy);clear * - h1 h2 hne hne1 hgv4;omega
 have hC1_ne:C1≠ 0:=by intro h0;simp [h0] at hC1_c;clear * - hC1_c hp4;omega
 rcases exists_mem_of_ne_zero hC1_ne with ⟨y1,hy1_mem⟩
 have hy1_bd:3≤ y1∧y1≤ gv:=hCs_bd y1 (by rw [hCs_sp];exact mem_add.mpr (Or.inl hy1_mem))
 by_cases hy1_v:y1=gv
 · set C1':=(gv - 1)::ₘC1.erase y1;set C2':=y1::ₘC2.erase (gv - 1)
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h1:C1=y1::ₘC1.erase y1:=(cons_erase hy1_mem).symm;have h2:C2=(gv - 1)::ₘC2.erase (gv - 1):=(cons_erase hC2_v1).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+1=C1.sum:=by
     have hs1:=congrArg Multiset.sum (cons_erase hy1_mem).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1 hy1_v hgv4;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ)):=by
     simp only [sum_zero,Nat.cast_zero,sub_zero]
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hC1_sum hmin_ge9 hC1_s heq_wv hgv4 hgv_lt;omega)
   have hcards':((0:Multiset ℕ).card+C1'.card+1=p∧Bp.card+C2'.card+1=q) ∨
       ((0:Multiset ℕ).card+C1'.card+1=q∧Bp.card+C2'.card+1=p):=by
     have h1:C1'.card=C1.card:=by
       simp only [C1',card_cons,card_erase_of_mem hy1_mem,Nat.pred_eq_sub_one];have:=card_pos.mpr hC1_ne;clear * - this;omega
     have h2:C2'.card=C2.card:=by
       simp only [C2',card_cons,card_erase_of_mem hC2_v1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hC2_v1);clear * - this;omega
     rwa [h1,h2]
   have hT2_ok:Bp=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))))::ₘ(Bp+C2')).gcd ∉
         Bp+C2':=by
     right;right;intro hmem
     have hd1:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ)))=1:=by
       simp only [sum_zero,Nat.cast_zero,sub_zero];clear * - hC1'_s hC1_sum hgv_lt;omega
     have h1d:((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))))::ₘ(Bp+C2')).gcd ∣ 1:=by
       rw [hd1];exact gcd_dvd (mem_cons_self 1 _)
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 _ (by rw [hB_eq];exact mem_cons_of_mem h);clear * - hg1 this;omega
     · have:=hC_ge2 _ (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) hgvw hB_sp0 hC_sp'
     hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd (Or.inl rfl) hT2_ok
 · set C1':=gv::ₘC1.erase y1;set C2':=y1::ₘC2.erase gv
   have hC_sp':C=gv::ₘ(C1'+C2'):=by
     have h1:C1=y1::ₘC1.erase y1:=(cons_erase hy1_mem).symm;have h2:C2=gv::ₘC2.erase gv:=(cons_erase hC2_v).symm;rw [hC_sp0];nth_rw 1 [h1,h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+y1=C1.sum+gv:=by
     have hs1:=congrArg Multiset.sum (cons_erase hy1_mem).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hvd:_u gw gv ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ)):=by
     simp only [sum_zero,Nat.cast_zero,sub_zero]
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hC1_sum hy1_bd hy1_v hgv4 hgv_lt;omega)
   have hcards':((0:Multiset ℕ).card+C1'.card+1=p∧Bp.card+C2'.card+1=q) ∨
       ((0:Multiset ℕ).card+C1'.card+1=q∧Bp.card+C2'.card+1=p):=by
     have h1:C1'.card=C1.card:=by
       simp only [C1',card_cons,card_erase_of_mem hy1_mem,Nat.pred_eq_sub_one];have:=card_pos.mpr hC1_ne;clear * - this;omega
     have h2:C2'.card=C2.card:=by
       simp only [C2',card_cons,card_erase_of_mem hC2_v,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hC2_v);clear * - this;omega
     rwa [h1,h2]
   have hT2_ok:Bp=0∨C2'=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))))::ₘ(Bp+C2')).gcd ∉
         Bp+C2':=by
     right;right;intro hmem;set g:=((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ))))::ₘ(Bp+C2')).gcd
     have hd_eq:Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1'.sum : ℤ) - ((0:Multiset ℕ).sum : ℤ)))=gv - y1:=by
       simp only [sum_zero,Nat.cast_zero,sub_zero];clear * - hC1'_s hC1_sum hy1_bd hgv_lt;omega
     have hgd:g ∣ gv - y1:=by rw [← hd_eq];exact gcd_dvd (mem_cons_self _ _)
     have hgy1:g ∣ y1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
       (mem_cons_self y1 _))))
     have hv1_in:gv - 1 ∈ C2':=mem_cons_of_mem
       ((mem_erase_of_ne (by clear * - hgv4;omega)).mpr hC2_v1)
     have hgv1:g ∣ gv - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hv1_in)))
     have hgv_d:g ∣ gv:=by
       have:=Nat.dvd_add hgd hgy1;rwa [show gv - y1+y1=gv by clear * - hy1_bd;omega] at this
     have h1d:=Nat.dvd_sub hgv_d hgv1
     rw [show gv - (gv - 1)=1 by clear * - hgv4;omega] at h1d
     have hg1:=Nat.le_of_dvd Nat.one_pos h1d;rcases mem_add.mp hmem with h | h
     · have:=hB_ge2 g (by rw [hB_eq];exact mem_cons_of_mem h);clear * - hg1 this;omega
     · have:=hC_ge2 g (by rw [hC_sp'];exact mem_cons_of_mem (mem_add.mpr (Or.inr h)))
       clear * - hg1 this;omega
   exact _l (by clear * - hgv4;omega) hgvw hB_sp0 hC_sp'
     hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd (Or.inl rfl) hT2_ok

private lemma _aG {d p q s gw gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt_arg:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hk_le:k≤ LbM.card) (hr_le:f1 - 3 - k≤ LcM.card) (hk_f1:k≤ f1 - 3)
   (hL_le:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (a1+_e (LbM.sort (· ≤ ·)) k : ℤ)) :
   _v d p q s B C:=by
 have hgvw:gv≤ gw:=le_of_lt hgv_lt_arg
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLb_coe];exact mem_coe.mpr hx)))
 have hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLc_coe];exact mem_coe.mpr hy)))
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv3 hgvw;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv3;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 set r:=f1 - 3 - k
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hmk_cards : ∀ {B1f B2f C1f C2f:Multiset ℕ},
     LbM=B1f+B2f→ LcM=C1f+C2f→ B1f.card=k→ C1f.card=r →
     ((a1::ₘB1f).card+(c1::ₘC1f).card+1=p∧(a2::ₘB2f).card+(c2::ₘC2f).card+1=q) ∨
     ((a1::ₘB1f).card+(c1::ₘC1f).card+1=q∧(a2::ₘB2f).card+(c2::ₘC2f).card+1=p):=by
   intro B1f B2f C1f C2f hBs hCs hBc hCc
   have h1:(a1::ₘB1f).card+(c1::ₘC1f).card+1=f1:=by
     simp only [card_cons,hBc,hCc,r];clear * - hk_f1 hf1_ge4;omega
   have htot:(a1::ₘB1f).card+(c1::ₘC1f).card+1 +
       ((a2::ₘB2f).card+(c2::ₘC2f).card+1)=p+q:=by
     have hB':=congrArg Multiset.card (show B=gw::ₘ((a1::ₘB1f)+(a2::ₘB2f)) by
       rw [hB_eq,hBp_eq,hBs];simp only [← singleton_add];abel)
     have hC':=congrArg Multiset.card (show C=gv::ₘ((c1::ₘC1f)+(c2::ₘC2f)) by
       rw [hC_eq,hCp_eq,hCs];simp only [← singleton_add];abel)
     simp only [card_cons,card_add] at hB' hC' ⊢;clear * - hBC_pq hB' hC';omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 rcases _bS hgv3 hgvw hLb_s hLc_s hLb_bd hLc_bd
   (by rw [hLb_len];exact hk_le) (by rw [hLc_len];exact hr_le) hL_le hU_ge with
   ⟨B1f,B2f,C1f,C2f,hBs,hCs,hBc,hCc,hvd⟩ |
   ⟨hgv_lt,_,B1f,B2f,C1f,C2f,hBs,hCs,hBc,hCc,htwv⟩ |
   ⟨_,hU0,_⟩
 · have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];simp only [← singleton_add];abel
   have hT1_ok:B1=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)).gcd ∉ B1+C1:=by
     right;right
     have hle:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2=0∨C2=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)).gcd ∉ B2+C2:=by
     right;right
     have hle:B2+C2≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2 _
   exact _l hgv3 hgvw (by rw [hB_eq,hBp_sp]) (by rw [hC_eq,hCp_sp])
     hB_sum hC_sum hpq_s (hmk_cards hLb_sp hLc_sp hBc hCc) hB_ge2 hC_ge2
     (by simp only [sum_cons,Nat.cast_add];exact hvd) hT1_ok hT2_ok
 · have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=(c1::ₘC1f)+C2:=by rw [hCp_eq,hLc_sp];dsimp [C2];simp only [← singleton_add];abel
   have hbal:(c1::ₘC1f).sum=B1.sum+(gw - gv):=by
     simp only [B1,sum_cons];clear * - htwv hgv_lt;omega
   by_cases hC1f0:C1f=0
   · subst hC1f0
     exact _bo hgv3 hgv_lt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s
       hBp_sp hCp_sp (hmk_cards hLb_sp hLc_sp hBc hCc) hB_bd hC_bd hnd1
       (mem_cons_self c2 _) hnd2 (by simp at hbal;exact hbal)
   · exact _bO hgv3 hgv_lt hB_eq hC_eq hB_sum hC_sum hpq_s
       hBp_sp hCp_sp (hmk_cards hLb_sp hLc_sp hBc hCc) hB_bd hC_bd
       (mem_cons_self a1 _) hnd1
       (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _)))
       hnd2 hbal hC1f0 cons_ne_zero cons_ne_zero hgap2
 · rcases _ai (L:=Lb) (k:=k) (by rw [hLb_len];exact hk_le) with ⟨B1f,B2f,hBs,hBc,hB1s⟩
   rcases _ax (L:=Lc) (k:=r) (by rw [hLc_len];exact hr_le) with ⟨C1f,C2f,hCs,hCc,hC1s⟩
   have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];simp only [← singleton_add];abel
   have hbal0:C1.sum=B1.sum:=by
     simp only [B1,C1,sum_cons,hB1s,hC1s];clear * - hU0;omega
   by_cases hgv_lt:gv < gw
   ·
     have hbal2:C2.sum=B2.sum+(gw - gv):=by
       have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
       rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal0 hgv_lt;omega
     have hcards_sw:=(hmk_cards hLb_sp hLc_sp hBc hCc).symm.imp And.symm And.symm
     by_cases hC2f0:C2f=0
     · subst hC2f0
       exact _bo hgv3 hgv_lt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s
         (by rw [hBp_sp,add_comm]) (by rw [hCp_sp,add_comm];rfl) hcards_sw hB_bd hC_bd hnd2
         (mem_cons_self c1 _) hnd1
         (by simp only [C2,sum_cons,sum_zero,add_zero] at hbal2;exact hbal2)
     · exact _bO hgv3 hgv_lt hB_eq hC_eq hB_sum hC_sum hpq_s
         (by rw [hBp_sp,add_comm]) (by rw [hCp_sp,add_comm]) hcards_sw hB_bd hC_bd
         (mem_cons_self a2 _) hnd2
         (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
         (mem_add.mpr (Or.inr (mem_cons_self c1 _)))
         hnd1 hbal2 hC2f0 cons_ne_zero cons_ne_zero hgap2
   · exact absurd hgv_lt_arg hgv_lt

private lemma _bX {d p q s gw gv a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt_arg:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap_kept:(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb_ne) +
     (LcM.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc_ne) ≤
     gw+gv - 3) :
   _v d p q s B C:=by
 have hgvw:gv≤ gw:=le_of_lt hgv_lt_arg
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb_pos:0 < Lb.length:=by rw [hLb_len];exact card_pos.mpr hLb_ne
 have hLc_pos:0 < Lc.length:=by rw [hLc_len];exact card_pos.mpr hLc_ne
 have hgap_kept':Lb[0]'hLb_pos+Lc[0]'hLc_pos≤ gw+gv - 3:=hgap_kept
 have hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2):=by
   have hb_mem:Lb[0]'hLb_pos ∈ Bp:=by
     rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem
       (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)))
   have hc_mem:Lc[0]'hLc_pos ∈ Cp:=by
     rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
       (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)))
   by_cases h:Lb[0]'hLb_pos≤ gw - 2
   · exact Or.inl ⟨_,hb_mem,h⟩
   · exact Or.inr ⟨_,hc_mem,by clear * - hgap_kept' h hgv4 hgvw;omega⟩
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 have hBs:gw+a1+a2+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   rw [hB_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have hCs:gv+c1+c2+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   rw [hC_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hLb3 : ∀ x ∈ LbM,3≤ x:=fun x hx =>
   (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).1
 have hLc3 : ∀ y ∈ LcM,3≤ y:=fun y hy =>
   (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).1

 have hnojump : ∀ (f1 : ℕ),f1=p∨f1=q→ ∀ k,
     f1 - 3 - min (f1 - 3) Lc.length≤ k→ k < min (f1 - 3) Lb.length →
     ¬ ((c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2) →
     -((gv : ℤ) - 2)≤ (c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ):=by
   intro f1 _ k hlo hlt hnotP;have hk_lt_Lb:k < Lb.length:=lt_of_lt_of_le hlt (Nat.min_le_right _ _)
   have hr1_lt_Lc:f1 - 3 - (k+1) < Lc.length:=by clear * - hlo hlt;omega
   have hr_eq:f1 - 3 - k=(f1 - 3 - (k+1))+1:=by clear * - hlt;omega
   have h1:=_w hLb_s hk_lt_Lb;have h2:=_w hLc_s hr1_lt_Lc;rw [← hr_eq] at h2;clear * - h1 h2 hgap_kept' hnotP hgv4 hgvw;omega

 set k_lo:=p - 3 - min (p - 3) Lc.length;set k_hi:=min (p - 3) Lb.length
 have hlo_hi:k_lo≤ k_hi:=by
   dsimp [k_lo,k_hi];clear * - hcard_tot hLb_len hLc_len hp4 hpq;omega
 by_cases hQ_lo : -((gv : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k_lo) : ℤ) - (a1+_e Lb k_lo : ℤ)
 · have hP_hi:(c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (gw : ℤ) - 2 :=
     _bD hp4 hpq hgvw hBs hCs hcard_tot (card_pos.mpr hLb_ne)
       ha1_bd.1 ha2_bd.2 hc1_bd.2 hc2_bd.1 hLb3 hLc3
   rcases _bZ hlo_hi
     (fun k => (c1+_e Lc (p - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
     (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
     hP_hi hQ_lo (hnojump p (Or.inl rfl)) with ⟨k,hk_lo,hk_hi,hLk,hUk⟩
   exact _aG (by clear * - hgv4;omega) hgv_lt_arg hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
     hnd1 hnd2 hnot_const hgap2
     (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
     (by rw [← hLc_len];dsimp [k_lo] at hk_lo;clear * - hk_lo;omega)
     (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
 ·
   have hp3_le_Lc:p - 3≤ LcM.card:=by
     by_contra hlt
     have hkl_pos:LcM.card < p - 3:=by clear * - hlt;omega
     have hklo_eq:k_lo=p - 3 - Lc.length:=by
       dsimp [k_lo];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
     have hr_eq:p - 3 - k_lo=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
     have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (p - 3 - Lc.length) : ℤ) :=
       _aw hp4 hpq (Or.inl rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
     rw [← hklo_eq,← hr_eq] at hU;exact hQ_lo hU
   have hklo0:k_lo=0:=by
     dsimp [k_lo];rw [Nat.min_eq_left (by rw [hLc_len];exact hp3_le_Lc),Nat.sub_self]
   have hqlo:c1+_f Lc (p - 3)+gv - 1≤ a1:=by
     rw [hklo0,Nat.sub_zero] at hQ_lo;have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero] at hQ_lo;clear * - hQ_lo hgv4;omega
   by_cases hLc_eq:LcM.card=p - 3
   ·
     have hLb_eq:LbM.card=q - 3:=by clear * - hcard_tot hLc_eq hp4 hpq;omega
     set k_lo':=q - 3 - min (q - 3) Lc.length;set k_hi':=min (q - 3) Lb.length
     have hkh'_eq:k_hi'=q - 3:=by dsimp [k_hi'];rw [hLb_len,hLb_eq,Nat.min_self]
     have hlo_hi':k_lo'≤ k_hi':=by rw [hkh'_eq];exact Nat.sub_le _ _
     have hP_hi':(c1+_e Lc (q - 3 - k_hi') : ℤ) - (a1+_f Lb k_hi' : ℤ)≤ (gw : ℤ) - 2:=by
       rw [hkh'_eq,Nat.sub_self]
       have hLb3' : ∀ x ∈ Lb,3≤ x:=fun x hx => hLb3 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
       simpa [_e] using _bs (by clear * - hp4 hpq;omega) hgvw
         ha1_bd.1 hc1_bd.2 hLb_s hLb3' (by rw [hLb_len,hLb_eq])
     have hQ_lo' : -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3 - k_lo') : ℤ) - (a1+_e Lb k_lo' : ℤ):=by
       by_cases hq_le:q - 3≤ LcM.card
       · have hklo0':k_lo'=0:=by
           dsimp [k_lo'];rw [Nat.min_eq_left (by rw [hLc_len];exact hq_le),Nat.sub_self]
         rw [hklo0',Nat.sub_zero];have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero]
         exact _bt hp4 hpq hBs hCs hcard_tot (card_pos.mpr hLb_ne)
           ha1_bd.2 ha2_bd.1 hc1_bd.1 hc2_bd.2 hLb3 hLc3 hq_le
       · have hkl_pos:LcM.card < q - 3:=by clear * - hq_le;omega
         have hklo_eq:k_lo'=q - 3 - Lc.length:=by
           dsimp [k_lo'];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
         have hr_eq:q - 3 - k_lo'=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
         have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (q - 3 - Lc.length) : ℤ) :=
           _aw hp4 hpq (Or.inr rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
         rwa [← hklo_eq,← hr_eq] at hU
     rcases _bZ hlo_hi'
       (fun k => (c1+_e Lc (q - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
       (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
       hP_hi' hQ_lo' (hnojump q (Or.inr rfl)) with ⟨k,hk_lo,hk_hi,hLk,hUk⟩
     exact _aG (by clear * - hgv4;omega) hgv_lt_arg hp4 hpq (Or.inr rfl)
       hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
       hnd1 hnd2 hnot_const hgap2
       (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
       (by rw [← hLc_len];dsimp [k_lo'] at hk_lo;clear * - hk_lo;omega)
       (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
   · exact _aP hgv4 hgvw hp4 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd2 (by clear * - hp3_le_Lc hLc_eq hp4;omega) hqlo

private lemma _ch {lo hi : ℕ} (hlohi:lo≤ hi) (P Q : ℕ → Prop)
   (hP_hi:P hi) (hQ_lo:Q lo) :
   (∃ k,lo≤ k∧k≤ hi∧P k∧Q k)∨(∃ k,lo≤ k∧k < hi ∧ ¬ P k ∧ ¬ Q (k+1)):=by
 by_cases h : ∃ k,lo≤ k∧k≤ hi∧P k∧Q k
 · exact Or.inl h
 · right;by_contra hnj;push Not at hnj;exact h (_bZ hlohi P Q hP_hi hQ_lo (fun k h1 h2 hnp => hnj k h1 h2 hnp))

private lemma _aN {d extra a z : ℕ} {M X Y:Multiset ℕ}
   (hex:1≤ extra) (hY_ne:Y≠ 0)
   (hX3 : ∀ x ∈ X,3≤ x) (hY3 : ∀ y ∈ Y,3≤ y)
   (hXs:extra+X.sum=d) (hYs:Y.sum=d)
   (hXY_le:X+Y≤ M)
   (hok:X=0∨extra≤ 2 ∨
     (a ∈ X∧z ∈ Y∧_G M a z) ∨
     (a ∈ X∧_G M a z ∧ ∃ m ∈ X+Y,extra+z=m∨m+extra=z)) :
   _h d (extra::ₘX) Y:=by
 have hX_pos : ∀ x ∈ X,0 < x:=fun x hx => by have:=hX3 x hx;clear * - this;omega
 have hY_pos : ∀ y ∈ Y,0 < y:=fun y hy => by have:=hY3 y hy;clear * - this;omega
 rcases hok with rfl | hex2 | ⟨ha,hz,hnd⟩ | ⟨ha,hnd,m,hm_mem,hm_eq⟩
 · simp only [sum_zero,add_zero] at hXs;subst hXs;rw [← hYs];exact _am hY_ne hY_pos
 · refine _aH hex hY_ne (fun u hu => ?_) hXs hYs;rcases mem_add.mp hu with h | h
   · have:=hX3 u h;clear * - this hex2;omega
   · have:=hY3 u h;clear * - this hex2;omega
 · exact _at hex hY_ne hX_pos hY_pos hXs hYs
     (mem_add.mpr (Or.inl ha)) (mem_add.mpr (Or.inr hz)) hXY_le hnd
 · refine _ab hex hY_ne hX_pos hY_pos hXs hYs ?_;intro hmem;set g:=(extra::ₘ(X+Y)).gcd;have hgM:g ∈ M:=mem_of_le hXY_le hmem;have hg_ex:g ∣ extra:=gcd_dvd (mem_cons_self extra _);have hg_a:g ∣ a:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl ha)));have hg_m:g ∣ m:=gcd_dvd (mem_cons_of_mem hm_mem)
   have hg_z:g ∣ z:=by
     rcases hm_eq with hsum | hsum
     · have:=Nat.dvd_sub hg_m hg_ex
       rwa [show m - extra=z by clear * - hsum;omega] at this
     · rw [← hsum];exact Nat.dvd_add hg_m hg_ex
   exact hnd g hgM ⟨hg_a,hg_z⟩

private lemma _ac {d p q s_rem gw gv a1 c1 a2 c2 : ℕ} {s : ℤ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv4:4≤ gv) (_hgvw:gv≤ gw)
   (hs_lo : -1≤ s) (hs_hi:s≤ 1)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (ha1:a1 ∈ B1) (hc1:c1 ∈ C1) (hnd1:_G (Bp+Cp) a1 c1)
   (ha2:a2 ∈ B2) (hc2:c2 ∈ C2) (hnd2:_G (Bp+Cp) a2 c2)
   (hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ)+s)
   (hT1 : ∃ z1 ∈ C1,(z1 : ℤ)≤ (gw : ℤ)+s - 1∧C1.erase z1≠ 0 ∧
     ((gw : ℤ)+s - (z1 : ℤ)≤ 2∨c1 ∈ C1.erase z1 ∨
       ∃ m ∈ B1+C1.erase z1,(m : ℤ)=(gw : ℤ)+s))
   (hT2:(∃ y2 ∈ B2,(y2 : ℤ)≤ (gv : ℤ)+s - 1∧B2.erase y2≠ 0 ∧
       ((gv : ℤ)+s - (y2 : ℤ)≤ 2∨a2 ∈ B2.erase y2 ∨
         ∃ m ∈ B2.erase y2+C2,(m : ℤ)=(gv : ℤ)+s)) ∨
     (∃ bt ∈ B2,(gv : ℤ)+s+1≤ (bt : ℤ) ∧
       (B2.erase bt=0∨(bt : ℤ) - ((gv : ℤ)+s)≤ 2∨a2 ∈ B2.erase bt ∨
         ∃ m ∈ B2.erase bt+C2,(m : ℤ)=(gv : ℤ)+s))) :
   _v d p q s_rem B C:=by
 have hB1_3 : ∀ x ∈ B1,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).1
 have hB2_3 : ∀ x ∈ B2,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))).1
 have hC1_3 : ∀ y ∈ C1,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).1
 have hC2_3 : ∀ y ∈ C2,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).1
 have hB2C2:(B2.sum : ℤ) - (C2.sum : ℤ)=(gv : ℤ)+s:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
 rcases hT1 with ⟨z1,hz1_mem,hz1_le,hC1'_ne,hT1_ok⟩;set C1':=C1.erase z1;have hz1_3:3≤ z1:=hC1_3 z1 hz1_mem;have hC1_cons:C1=z1::ₘC1':=(cons_erase hz1_mem).symm
 have hC1'_s:C1'.sum+z1=C1.sum:=by
   have:=congrArg Multiset.sum hC1_cons;rw [sum_cons] at this;clear * - this;omega
 have hC1'_c:C1'.card+1=C1.card:=by
   have:=congrArg Multiset.card hC1_cons;rw [card_cons] at this;clear * - this;omega
 set w1 : ℕ := ((gw : ℤ)+s - (z1 : ℤ)).toNat;set y1 : ℕ := ((z1 : ℤ) - s).toNat
 have hw1_eq:(w1 : ℤ)=(gw : ℤ)+s - (z1 : ℤ):=by dsimp [w1];clear * - hz1_le;omega
 have hy1_eq:(y1 : ℤ)=(z1 : ℤ) - s:=by dsimp [y1];clear * - hz1_3 hs_hi;omega
 have hw1_ge1:1≤ w1:=by clear * - hw1_eq hz1_le;omega
 have hy1_ge2:2≤ y1:=by clear * - hy1_eq hz1_3 hs_hi;omega
 have hy1w1:y1+w1=gw:=by clear * - hw1_eq hy1_eq;omega
 have hT1_sum:w1+B1.sum=C1'.sum:=by clear * - hw1_eq hC1'_s hdiff;omega
 have hC1'_3 : ∀ y ∈ C1',3≤ y:=fun y hy => hC1_3 y (mem_of_mem_erase hy)
 have hT1_le:B1+C1'≤ Bp+Cp:=by
   rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_trans (Multiset.erase_le z1 C1) (le_add_right _ _))
 have ht1:_h C1'.sum (w1::ₘB1) C1':=by
   refine _aN (a:=a1) (z:=c1) hw1_ge1 hC1'_ne hB1_3 hC1'_3 hT1_sum rfl hT1_le ?_;rcases hT1_ok with hw2 | hc1' | ⟨m,hm_mem,hm_eq⟩
   · exact Or.inr (Or.inl (by clear * - hw1_eq hw2;omega))
   · exact Or.inr (Or.inr (Or.inl ⟨ha1,hc1',hnd1⟩))
   · by_cases hzc:z1=c1
     · exact Or.inr (Or.inr (Or.inr ⟨ha1,hnd1,m,hm_mem,Or.inl (by clear * - hw1_eq hm_eq hzc;omega)⟩))
     · exact Or.inr (Or.inr (Or.inl ⟨ha1,(mem_erase_of_ne (Ne.symm hzc)).mpr hc1,hnd1⟩))
 have hd1_ge:B1.card+C1'.card≤ C1'.sum:=by
   have hgb:3 * B1.card≤ B1.sum:=_b hB1_3;have hgc:3 * C1'.card≤ C1'.sum:=_b hC1'_3;clear * - hgb hgc hT1_sum;omega

 rcases hT2 with ⟨y2,hy2_mem,hy2_le,hB2'_ne,hT2_ok⟩ | ⟨bt,hbt_mem,hbt_ge,hT2_ok⟩
 ·
   set B2':=B2.erase y2;have hy2_3:3≤ y2:=hB2_3 y2 hy2_mem;have hB2_cons:B2=y2::ₘB2':=(cons_erase hy2_mem).symm
   have hB2'_s:B2'.sum+y2=B2.sum:=by
     have:=congrArg Multiset.sum hB2_cons;rw [sum_cons] at this;clear * - this;omega
   have hB2'_c:B2'.card+1=B2.card:=by
     have:=congrArg Multiset.card hB2_cons;rw [card_cons] at this;clear * - this;omega
   set v2 : ℕ := ((gv : ℤ)+s - (y2 : ℤ)).toNat;set z2 : ℕ := ((y2 : ℤ) - s).toNat
   have hv2_eq:(v2 : ℤ)=(gv : ℤ)+s - (y2 : ℤ):=by dsimp [v2];clear * - hy2_le;omega
   have hz2_eq:(z2 : ℤ)=(y2 : ℤ) - s:=by dsimp [z2];clear * - hy2_3 hs_hi;omega
   have hv2_ge1:1≤ v2:=by clear * - hv2_eq hy2_le;omega
   have hz2_ge2:2≤ z2:=by clear * - hz2_eq hy2_3 hs_hi;omega
   have hz2v2:z2+v2=gv:=by clear * - hv2_eq hz2_eq;omega
   have hsum0:y1+y2=z1+z2:=by clear * - hy1_eq hz2_eq;omega
   have hT2_sum:v2+C2.sum=B2'.sum:=by clear * - hv2_eq hB2'_s hB2C2;omega
   have hB2'_3 : ∀ x ∈ B2',3≤ x:=fun x hx => hB2_3 x (mem_of_mem_erase hx)
   have hT2_le:C2+B2'≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp,add_comm C2 B2'];exact add_le_add (le_trans (Multiset.erase_le y2 B2) (le_add_left _ _)) (le_add_left _ _)
   have hnd2_sym:_G (Bp+Cp) c2 a2:=fun g hg ⟨h1,h2⟩ => hnd2 g hg ⟨h2,h1⟩
   have ht2:_h B2'.sum B2' (v2::ₘC2):=by
     apply _Q;refine _aN (a:=c2) (z:=a2) hv2_ge1 hB2'_ne hC2_3 hB2'_3 hT2_sum rfl hT2_le ?_;rcases hT2_ok with hv2' | ha2' | ⟨m,hm_mem,hm_eq⟩
     · exact Or.inr (Or.inl (by clear * - hv2_eq hv2';omega))
     · exact Or.inr (Or.inr (Or.inl ⟨hc2,ha2',hnd2_sym⟩))
     · by_cases hya:y2=a2
       · exact Or.inr (Or.inr (Or.inr ⟨hc2,hnd2_sym,m,by rwa [add_comm C2 B2'],
           Or.inl (by clear * - hv2_eq hm_eq hya;omega)⟩))
       · exact Or.inr (Or.inr (Or.inl ⟨hc2,(mem_erase_of_ne (Ne.symm hya)).mpr ha2,hnd2_sym⟩))
   have hB_eq':B=(y1+w1)::ₘy2::ₘ(B1+B2'):=by
     rw [hy1w1,hB_eq,hBp_sp,hB2_cons];simp only [← singleton_add];abel
   have hC_eq':C=z1::ₘ(z2+v2)::ₘ(C1'+C2):=by
     rw [hz2v2,hC_eq,hCp_sp,hC1_cons];simp only [← singleton_add];abel
   have hd_eq:y1+y2+C1'.sum+B2'.sum=d:=by
     have hb:=congrArg Multiset.sum hB_eq';rw [hB_sum,sum_cons,sum_cons,sum_add] at hb;clear * - hb hT1_sum;omega
   have hd2_ge:B2'.card+C2.card≤ B2'.sum:=by
     have hgb:3 * B2'.card≤ B2'.sum:=_b hB2'_3;have hgc:3 * C2.card≤ C2.sum:=_b hC2_3;clear * - hgb hgc hT2_sum;omega
   rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact _cp hy1_ge2 (by clear * - hy2_3;omega) (by clear * - hz1_3;omega) hz2_ge2
       hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega)
       hd1_ge hd2_ge ht1 ht2
   · exact _bw (_cp hy1_ge2 (by clear * - hy2_3;omega) (by clear * - hz1_3;omega) hz2_ge2
       hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s;omega)
       (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega) hd1_ge hd2_ge ht1 ht2)
 ·
   set B2':=B2.erase bt;have hbt_3:3≤ bt:=hB2_3 bt hbt_mem;have hB2_cons:B2=bt::ₘB2':=(cons_erase hbt_mem).symm
   have hB2'_s:B2'.sum+bt=B2.sum:=by
     have:=congrArg Multiset.sum hB2_cons;rw [sum_cons] at this;clear * - this;omega
   have hB2'_c:B2'.card+1=B2.card:=by
     have:=congrArg Multiset.card hB2_cons;rw [card_cons] at this;clear * - this;omega
   set y2 : ℕ := ((gv : ℤ)+s).toNat;set w2 : ℕ := ((bt : ℤ) - ((gv : ℤ)+s)).toNat
   have hy2_eq:(y2 : ℤ)=(gv : ℤ)+s:=by dsimp [y2];clear * - hgv4 hs_lo;omega
   have hw2_eq:(w2 : ℤ)=(bt : ℤ) - ((gv : ℤ)+s):=by dsimp [w2];clear * - hbt_ge;omega
   have hy2_ge2:2≤ y2:=by clear * - hy2_eq hgv4 hs_lo;omega
   have hw2_ge1:1≤ w2:=by clear * - hw2_eq hbt_ge;omega
   have hy2w2:y2+w2=bt:=by clear * - hy2_eq hw2_eq;omega
   have hsum0:y1+y2=z1+gv:=by clear * - hy1_eq hy2_eq;omega
   have hT2_sum:w2+B2'.sum=C2.sum:=by clear * - hw2_eq hB2'_s hB2C2;omega
   have hB2'_3 : ∀ x ∈ B2',3≤ x:=fun x hx => hB2_3 x (mem_of_mem_erase hx)
   have hT2_le:B2'+C2≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp];exact add_le_add (le_trans (Multiset.erase_le bt B2) (le_add_left _ _)) (le_add_left _ _)
   have ht2:_h C2.sum (w2::ₘB2') C2:=by
     have hB2'_pos : ∀ x ∈ B2',0 < x:=fun x hx => by have:=hB2'_3 x hx;clear * - this;omega
     have hC2_pos : ∀ y ∈ C2,0 < y:=fun y hy => by have:=hC2_3 y hy;clear * - this;omega
     rcases hT2_ok with h0 | hw2' | ha2' | ⟨m,hm_mem,hm_eq⟩
     · rw [h0] at hT2_sum ⊢;simp only [sum_zero,add_zero] at hT2_sum;rw [hT2_sum];exact _am (_a hc2) hC2_pos
     · refine _aH hw2_ge1 (_a hc2) (fun u hu => ?_) hT2_sum rfl;rcases mem_add.mp hu with h | h
       · have:=hB2'_3 u h;clear * - this hw2_eq hw2';omega
       · have:=hC2_3 u h;clear * - this hw2_eq hw2';omega
     · exact _at hw2_ge1 (_a hc2) hB2'_pos hC2_pos hT2_sum rfl
         (mem_add.mpr (Or.inl ha2')) (mem_add.mpr (Or.inr hc2)) hT2_le hnd2
     · by_cases hba:bt=a2
       · refine _ab hw2_ge1 (_a hc2)
           hB2'_pos hC2_pos hT2_sum rfl ?_
         intro hmem;set g:=(w2::ₘ(B2'+C2)).gcd;have hgM:g ∈ Bp+Cp:=mem_of_le hT2_le hmem;have hgw2:g ∣ w2:=gcd_dvd (mem_cons_self w2 _);have hgm:g ∣ m:=gcd_dvd (mem_cons_of_mem hm_mem);have hgc2:g ∣ c2:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc2)))
         have hga2:g ∣ a2:=by
           have:=Nat.dvd_add hgm hgw2
           rwa [show m+w2=a2 by clear * - hm_eq hw2_eq hba;omega] at this
         exact hnd2 g hgM ⟨hga2,hgc2⟩
       · exact _at hw2_ge1 (_a hc2) hB2'_pos hC2_pos hT2_sum rfl
           (mem_add.mpr (Or.inl ((mem_erase_of_ne (Ne.symm hba)).mpr ha2)))
           (mem_add.mpr (Or.inr hc2)) hT2_le hnd2
   have hB_eq':B=(y1+w1)::ₘ(y2+w2)::ₘ(B1+B2'):=by
     rw [hy1w1,hy2w2,hB_eq,hBp_sp,hB2_cons];simp only [← singleton_add];abel
   have hC_eq':C=z1::ₘgv::ₘ(C1'+C2):=by
     rw [hC_eq,hCp_sp,hC1_cons];simp only [← singleton_add];abel
   have hd_eq:y1+y2+C1'.sum+C2.sum=d:=by
     have hc:=congrArg Multiset.sum hC_eq';rw [hC_sum,sum_cons,sum_cons,sum_add] at hc;clear * - hc hsum0;omega
   have hd2_ge:B2'.card+C2.card≤ C2.sum:=by
     have hgb:3 * B2'.card≤ B2'.sum:=_b hB2'_3;have hgc:3 * C2.card≤ C2.sum:=_b hC2_3;clear * - hgb hgc hT2_sum;omega
   rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact _cc hy1_ge2 hy2_ge2 (by clear * - hz1_3;omega) (by clear * - hgv4;omega)
       hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega)
       hd1_ge hd2_ge ht1 ht2
   · exact _bw (_cc hy1_ge2 hy2_ge2 (by clear * - hz1_3;omega) (by clear * - hgv4;omega)
       hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s;omega)
       (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega) hd1_ge hd2_ge ht1 ht2)

private lemma _b7 {d p q s gw gv f1 a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt_arg:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hP_hi:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) (LbM.sort (· ≤ ·)).length) : ℤ) -
     (a1+_f (LbM.sort (· ≤ ·)) (min (f1 - 3) (LbM.sort (· ≤ ·)).length) : ℤ)≤ (gw : ℤ) - 2)
   (hQ_lo : -((gv : ℤ) - 2) ≤
     (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (f1 - 3 - min (f1 - 3) (LcM.sort (· ≤ ·)).length)) : ℤ) -
     (a1+_e (LbM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) (LcM.sort (· ≤ ·)).length) : ℤ)) :
   _v d p q s B C ∨
   ∃ k,f1 - 3 - min (f1 - 3) LcM.card≤ k∧k < min (f1 - 3) LbM.card ∧
     (gw : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ) ∧
     (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
       -((gv : ℤ) - 1):=by
 have hgvw:gv≤ gw:=le_of_lt hgv_lt_arg
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 set k_lo:=f1 - 3 - min (f1 - 3) Lc.length;set k_hi:=min (f1 - 3) Lb.length
 have hlo_hi:k_lo≤ k_hi:=by
   dsimp [k_lo,k_hi];rcases hf1 with rfl | rfl <;> (clear * - hcard_tot hLb_len hLc_len hp4 hpq;omega)
 rcases _ch hlo_hi
   (fun k => (c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
   (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (f1 - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
   hP_hi hQ_lo with ⟨k,hk_lo,hk_hi,hLk,hUk⟩ | ⟨k,hk_lo,hk_lt,hnotP,hnotQ⟩
 · left
   exact _aG (by clear * - hgv4;omega) hgv_lt_arg hp4 hpq hf1
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
     hnd1 hnd2 hnot_const hgap2
     (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
     (by rw [← hLc_len];dsimp [k_lo] at hk_lo;clear * - hk_lo;omega)
     (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
 · right
   refine ⟨k,by rw [← hLc_len];exact hk_lo,by rw [← hLb_len];exact hk_lt,
     by clear * - hnotP;omega,by clear * - hnotQ;omega⟩

private lemma _R {L:List ℕ} {m : ℕ} (hm:0 < m) (hpos:0 < L.length) :
   L[0]'hpos ∈ ((L.take m:List ℕ):Multiset ℕ) :=
 mem_coe.mpr (mem_iff_getElem.mpr
   ⟨0,by rw [List.length_take];omega,by simp [getElem_take]⟩)

private lemma _b0 {d p q s_rem gw gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv2:gv+2≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gw : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
     -((gv : ℤ) - 1)) :
   _v d p q s_rem B C:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_bd:3≤ b0∧b0≤ gw:=hB_bd b0 (by
   rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos))))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by
   rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos))))
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_le;set s : ℤ := ((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) - (gw : ℤ)
 have hs_bd : -1≤ s∧s≤ 1:=by
   have hL_diff:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s];clear * - hL_ge hU_le hL_diff hb0_bd hc0_bd;omega
 have hb0_gt:(gv : ℤ)+s+1≤ (b0 : ℤ):=by
   have hL_diff:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s] at hs_bd ⊢;clear * - hL_ge hU_le hL_diff hb0_bd hc0_bd hgv2;omega
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1f,B2f,hLb_sp,hB1f_c,hB1f_s,_,hB2f_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1f,C2f,hLc_sp,hC1f_c,hC1f_s,_,hC1f_eq⟩
 have hb0_in_B2f:b0 ∈ B2f:=by rw [hB2f_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_in_C1f:c0 ∈ C1f:=by rw [hC1f_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
 have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
 have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];simp only [← singleton_add];abel
 have hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p):=by
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have h1:B1.card+C1.card+1=f1:=by
     simp only [B1,C1,card_cons,hB1f_c,hC1f_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1.card+C1.card+1+(B2.card+C2.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ)+s:=by
   have h1:B1f.sum=_f Lb k:=hB1f_s;have h2:C1f.sum=_e Lc r:=hC1f_s;simp only [B1,C1,sum_cons,h1,h2];dsimp [s];clear * -;omega
 have hc0_in_C1:c0 ∈ C1:=mem_cons_of_mem hc0_in_C1f
 have hc1_in_C1':c1 ∈ C1.erase c0:=by
   have h1:C1=c0::ₘ(c1::ₘC1f.erase c0):=by
     dsimp [C1];rw [cons_swap,cons_erase hc0_in_C1f]
   rw [h1,erase_cons_head];exact mem_cons_self c1 _
 have hb0_in_B2:b0 ∈ B2:=mem_cons_of_mem hb0_in_B2f
 have ha2_in_B2':a2 ∈ B2.erase b0:=by
   have h1:B2=b0::ₘ(a2::ₘB2f.erase b0):=by
     dsimp [B2];rw [cons_swap,cons_erase hb0_in_B2f]
   rw [h1,erase_cons_head];exact mem_cons_self a2 _
 exact _ac hgv4 (by clear * - hgv2;omega) hs_bd.1 hs_bd.2
   hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum hpq_s hcards hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff
   ⟨c0,hc0_in_C1,by clear * - hc0_bd hs_bd hgv2;omega,_a hc1_in_C1',
     Or.inr (Or.inl hc1_in_C1')⟩
   (Or.inr ⟨b0,hb0_in_B2,hb0_gt,Or.inr (Or.inr (Or.inl ha2_in_B2'))⟩)

private lemma _C {L:List ℕ} {m : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hpos:0 < L.length)
   (hhead:L[0]'hpos=m) (hle : ∀ x ∈ L,x≤ m) : ∀ x ∈ L,x=m:=by
 intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;have h1:=_j hsort (Nat.zero_le i) hi;have h2:=hle L[i] (getElem_mem hi);clear * - h1 h2 hhead;omega

private lemma _aU {L:List ℕ} {k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hk:k < L.length)
   (htight:_e L (k+1)=L[0]'(by clear * - hk;omega)+_f L k)
   (hcond:(k=0 ∧ ∀ x ∈ L,x≤ L[0]'(by clear * - hk;omega)) ∨
     (1≤ k∧L[k]'hk≤ L[0]'(by clear * - hk;omega))) :
   ∀ x ∈ L,x=L[0]'(by clear * - hk;omega):=by
 have hpos:0 < L.length:=by clear * - hk;omega
 rcases hcond with ⟨rfl,hall⟩ | ⟨hk1,hLk_le⟩
 · exact _C hsort hpos rfl hall
 · have hsucc:_e L (k+1)=_e L k+L[k]'hk:=by
     unfold _e;rw [List.take_succ_eq_append_getElem hk,List.sum_append,List.sum_singleton]
   have hle:=_aE hsort (le_of_lt hk);have h0k:=_j hsort (Nat.zero_le k) hk
   have heq:_e L k=_f L k:=by clear * - htight hsucc hLk_le h0k hle;omega
   exact _bd hsort hk1 hk heq

private def _bx (Bp Cp:Multiset ℕ):Prop :=
 ∀ b_min ∈ Bp,(∀ x ∈ Bp,b_min≤ x)→ ∀ c_min ∈ Cp,(∀ y ∈ Cp,c_min≤ y) →
   ∃ b1 b2 d1 d2,b1::ₘb2::ₘ0≤ Bp.erase b_min∧d1::ₘd2::ₘ0≤ Cp.erase c_min ∧
     _G (Bp+Cp) b1 d1∧_G (Bp+Cp) b2 d2

private lemma _N {M:Multiset ℕ} {v : ℕ} (hv3:3≤ v)
   (hge2 : ∀ u ∈ M,2≤ u):_G M (v - 1) v:=by
 intro g hgM ⟨hd1,hd2⟩;have hg2:=hge2 g hgM;have hd:=Nat.dvd_sub hd2 hd1
 rw [show v - (v - 1)=1 by clear * - hv3;omega] at hd
 have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hg2;omega

private lemma _af {M:Multiset ℕ} {v : ℕ} (_hv2:2≤ v)
   (hge2 : ∀ u ∈ M,2≤ u):_G M (v+1) v:=by
 intro g hgM ⟨hd1,hd2⟩;have hg2:=hge2 g hgM;have hd:=Nat.dvd_sub hd1 hd2
 rw [show v+1 - v=1 by omega] at hd
 have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hg2;omega

private lemma _B {M:Multiset ℕ} {x y : ℕ}
   (hy:y ∈ M):x::ₘy::ₘ0≤ x::ₘM:=by
 rw [Multiset.cons_le_cons_iff]
 exact Multiset.cons_le_of_notMem (by simp) |>.mpr ⟨hy,Multiset.zero_le _⟩

private lemma _S {M:Multiset ℕ} {a b y : ℕ}
   (hy:y ∈ M):a::ₘy::ₘ0≤ (a::ₘb::ₘM).erase b:=by
 have h:a::ₘb::ₘM=b::ₘa::ₘM:=cons_swap a b M;rw [h,erase_cons_head];exact _B hy

private lemma _bC {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=(gv+1)::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv+1) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hC_gcd:C.gcd=1)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ))
   (hU_eq:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set gw:=gv+1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in_LbM:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in_LcM:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_bd:3≤ b0∧b0≤ gv+1:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hc0_in_LcM))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · have:=(hB_bd u h).1;clear * - this;omega
   · have:=(hC_bd u h).1;clear * - this;omega
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_eq
 have hb0c0:2 * gv - 1≤ b0+c0:=by clear * - hL_eq hU_eq hstepB hstepC;omega
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
 rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
   ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
 have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
 have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf;set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
 have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
     (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
   have h1:B1U.card+C1U.card+1=f1:=by
     simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
   have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · right;exact ⟨by clear * - h1 htot;omega,h1⟩
   · left;exact ⟨by clear * - h1 htot;omega,h1⟩
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gw : ℤ)+(-1 : ℤ):=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [gw];clear * - hL_eq;omega
 have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gw : ℤ)+(-1 : ℤ):=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;dsimp [gw];clear * - hb hc hU_eq;omega
 have hcloseL:=_ac (s := -1) hgv4 (by clear * -;omega) le_rfl (by omega)
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
 have hcloseU:=_ac (s := -1) hgv4 (by clear * -;omega) le_rfl (by omega)
   hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U
 have hc1_in_C1L':c1 ∈ C1L.erase c0:=by
   have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
   rw [h1,erase_cons_head];exact mem_cons_self c1 _
 have ha2_in_B2L':a2 ∈ B2L.erase b0:=by
   have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
   rw [h1,erase_cons_head];exact mem_cons_self a2 _
 have ha1_in_B1U':a1 ∈ B1U.erase b0:=by
   have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
   rw [h1,erase_cons_head];exact mem_cons_self a1 _
 by_cases hc0_lt:c0≤ gv - 1
 · have hb0_ge:gv≤ b0:=by clear * - hb0c0 hc0_lt;omega
   left;exact hcloseL ⟨c0,mem_cons_of_mem hc0_C1L,by dsimp [gw];clear * - hc0_lt hgv4;omega,
       _a hc1_in_C1L',Or.inr (Or.inl hc1_in_C1L')⟩
     (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_ge;omega,
       Or.inr (Or.inr (Or.inl ha2_in_B2L'))⟩)
 have hc0_eq:c0=gv:=by clear * - hc0_bd hc0_lt;omega
 have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
   rw [← hLc_coe] at hy
   exact _C hLc_s hLc_pos hc0_eq
     (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
     y (mem_coe.mp hy)
 have hnot_both_gv:c1 < gv∨c2 < gv:=by
   by_contra hall;push Not at hall
   have hc1_eq:c1=gv:=by clear * - hc1_bd hall;omega
   have hc2_eq:c2=gv:=by clear * - hc2_bd hall;omega
   have hd:gv ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
     rw [hC_eq,hCp_eq] at hy;rcases mem_cons.mp hy with hy_eq | hy
     · rw [hy_eq]
     · rcases mem_cons.mp hy with hy_eq | hy
       · rw [hy_eq,hc1_eq]
       · rcases mem_cons.mp hy with hy_eq | hy
         · rw [hy_eq,hc2_eq]
         · rw [hLc_all y hy])
   rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
 by_cases hb0_ge:gv≤ b0
 · left;rcases hnot_both_gv with hc1_lt | hc2_lt
   · exact hcloseL ⟨c1,mem_cons_self c1 _,by dsimp [gw];clear * - hc1_lt;omega,
         by rw [erase_cons_head];exact _a hc0_C1L,
         Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
           by dsimp [gw];clear * - hc0_eq;omega⟩)⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_ge;omega,
         Or.inr (Or.inr (Or.inl ha2_in_B2L'))⟩)
   · exact hcloseU ⟨c2,mem_cons_self c2 _,by dsimp [gw];clear * - hc2_lt;omega,
         by rw [erase_cons_head];exact _a hc0_C2U,
         Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
           by dsimp [gw];clear * - hc0_eq;omega⟩)⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hb0_ge;omega,
         Or.inr (Or.inr (Or.inl ha1_in_B1U'))⟩)
 have hb0_eq:b0=gv - 1:=by clear * - hb0c0 hc0_eq hb0_ge;omega
 have hLb_ge : ∀ x ∈ LbM,gv - 1≤ x:=fun x hx => by
   rw [← hLb_coe] at hx;rcases mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩;have:=_j hLb_s (Nat.zero_le i) hi;clear * - this hb0_eq;omega
 have htightB:_e Lb (k+1)=b0+_f Lb k:=by
   have hLc_step:_e Lc r=c0+_f Lc (r - 1):=by
     have hall' : ∀ y ∈ Lc,y=gv:=fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)
     rw [_aS hall' hr_le_Lc,_aR hall' (by clear * - hr_ge1 hr_le_Lc;omega),hc0_eq]
     have:r=(r - 1)+1:=by clear * - hr_ge1;omega
     nth_rw 1 [this];ring
   have hL_eq':(c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ):=hL_eq;have hU_eq':(c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=hU_eq;have hb0':Lb[0]'hLb_pos=b0:=rfl;clear * - hL_eq' hU_eq' hLc_step hstepB hb0' hb0_eq hc0_eq hgv4;omega

 have hsideL:c1 < gv→ _v d p q s_rem B C∨(a2=gv - 1 ∧ ∀ x ∈ B2Lf,x=gv - 1):=fun hc1_lt => by
   have hT1L : ∃ z1 ∈ C1L,(z1 : ℤ)≤ (gw : ℤ)+(-1 : ℤ) - 1∧C1L.erase z1≠ 0 ∧
       ((gw : ℤ)+(-1 : ℤ) - (z1 : ℤ)≤ 2∨c1 ∈ C1L.erase z1 ∨ ∃ m ∈ B1L+C1L.erase z1,(m : ℤ)=(gw : ℤ)+(-1 : ℤ)) :=
     ⟨c1,mem_cons_self c1 _,by dsimp [gw];clear * - hc1_lt;omega,
       by rw [erase_cons_head];exact _a hc0_C1L,
       Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
         by dsimp [gw];clear * - hc0_eq;omega⟩)⟩
   by_cases hB2_ex : ∃ b' ∈ B2Lf,b'≠ gv - 1
   · left;rcases hB2_ex with ⟨b',hb'_mem,hb'_ne⟩
     have hb'_ge:gv - 1≤ b':=hLb_ge b' (by rw [hLb_spL];exact mem_add.mpr (Or.inr hb'_mem))
     have ha2_in':a2 ∈ B2L.erase b':=by
       have h1:B2L=b'::ₘ(a2::ₘB2Lf.erase b'):=by dsimp [B2L];rw [cons_swap,cons_erase hb'_mem]
       rw [h1,erase_cons_head];exact mem_cons_self a2 _
     exact hcloseL hT1L (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_ge hb'_ne;omega,
       Or.inr (Or.inr (Or.inl ha2_in'))⟩)
   push Not at hB2_ex
   by_cases ha2_ne:a2≠ gv - 1
   · left;refine hcloseL hT1L ?_
     by_cases hlt:a2 < gv - 1
     · left;exact ⟨a2,mem_cons_self a2 _,by clear * - hlt hgv4;omega,
         by rw [erase_cons_head];exact _a hb0_B2L,
         Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
           by clear * - hb0_eq hgv4;omega⟩)⟩
     · right;exact ⟨a2,mem_cons_self a2 _,by clear * - hlt ha2_ne hgv4;omega,
         Or.inr (Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
           by clear * - hb0_eq hgv4;omega⟩))⟩
   exact Or.inr ⟨by clear * - ha2_ne;omega,hB2_ex⟩

 have hsideU:c2 < gv→ _v d p q s_rem B C∨(a1=gv - 1 ∧ ∀ x ∈ B1Uf,x=gv - 1):=fun hc2_lt => by
   have hT1U : ∃ z1 ∈ C2U,(z1 : ℤ)≤ (gw : ℤ)+(-1 : ℤ) - 1∧C2U.erase z1≠ 0 ∧
       ((gw : ℤ)+(-1 : ℤ) - (z1 : ℤ)≤ 2∨c2 ∈ C2U.erase z1 ∨ ∃ m ∈ B2U+C2U.erase z1,(m : ℤ)=(gw : ℤ)+(-1 : ℤ)) :=
     ⟨c2,mem_cons_self c2 _,by dsimp [gw];clear * - hc2_lt;omega,
       by rw [erase_cons_head];exact _a hc0_C2U,
       Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
         by dsimp [gw];clear * - hc0_eq;omega⟩)⟩
   by_cases hB1_ex : ∃ b' ∈ B1Uf,b'≠ gv - 1
   · left;rcases hB1_ex with ⟨b',hb'_mem,hb'_ne⟩
     have hb'_ge:gv - 1≤ b':=hLb_ge b' (by rw [hLb_spU];exact mem_add.mpr (Or.inl hb'_mem))
     have ha1_in':a1 ∈ B1U.erase b':=by
       have h1:B1U=b'::ₘ(a1::ₘB1Uf.erase b'):=by dsimp [B1U];rw [cons_swap,cons_erase hb'_mem]
       rw [h1,erase_cons_head];exact mem_cons_self a1 _
     exact hcloseU hT1U (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_ge hb'_ne;omega,
       Or.inr (Or.inr (Or.inl ha1_in'))⟩)
   push Not at hB1_ex
   by_cases ha1_ne:a1≠ gv - 1
   · left;refine hcloseU hT1U ?_
     by_cases hlt:a1 < gv - 1
     · left;exact ⟨a1,mem_cons_self a1 _,by clear * - hlt hgv4;omega,
         by rw [erase_cons_head];exact _a hb0_B1U,
         Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
           by clear * - hb0_eq hgv4;omega⟩)⟩
     · right;exact ⟨a1,mem_cons_self a1 _,by clear * - hlt ha1_ne hgv4;omega,
         Or.inr (Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
           by clear * - hb0_eq hgv4;omega⟩))⟩
   exact Or.inr ⟨by clear * - ha1_ne;omega,hB1_ex⟩

 by_cases hc1_lt:c1 < gv
 · rcases hsideL hc1_lt with hR | ⟨ha2_eq,hB2_ex⟩
   · exact Or.inl hR
   by_cases hc2_lt:c2 < gv
   ·
     rcases hsideU hc2_lt with hR | ⟨ha1_eq,hB1_ex⟩
     · exact Or.inl hR
     right
     have hLb_all : ∀ x ∈ LbM,x=gv - 1:=by
       have hall : ∀ x ∈ Lb,x=b0:=by
         by_cases hk0:k=0
         · exact _aU hLb_s hk_lt_Lb htightB (Or.inl ⟨hk0,fun x hx => by
             have hx_B2:x ∈ B2Lf:=by rw [hB2Lf_eq,← hLb_len,hk0,Nat.sub_zero,List.take_length];exact mem_coe.mpr hx
             have:=hB2_ex x hx_B2;clear * - this hb0_eq;omega⟩)
         · have hLk_in:Lb[k]'hk_lt_Lb ∈ B1Uf:=by
             rw [hB1Uf_eq];exact mem_coe.mpr (mem_iff_getElem.mpr
               ⟨k,by change k < (Lb.take (k+1)).length;rw [List.length_take];clear * - hk_lt_Lb;omega,by simp only [getElem_take];rfl⟩)
           exact _aU hLb_s hk_lt_Lb htightB (Or.inr ⟨by clear * - hk0;omega,
             by have:=hB1_ex _ hLk_in;clear * - this hb0_eq;omega⟩)
       intro x hx;rw [← hLb_coe] at hx;rw [hall x (mem_coe.mp hx),hb0_eq]
     intro b_min hb hbmin c_min hc hcmin
     have hb_eq:b_min=gv - 1:=by
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · exact ha1_eq
       · rcases mem_cons.mp hb with rfl | hb
         · exact ha2_eq
         · exact hLb_all b_min hb
     have hBpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Bp.erase b_min:=by
       rw [hBp_eq,hb_eq,ha1_eq,ha2_eq,erase_cons_head];exact _B (hb0_eq ▸ hb0_in_LbM)
     have hcmin_lt:c_min < gv:=lt_of_le_of_lt (hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)) hc1_lt
     have hc_cases:c_min=c1∨c_min=c2:=by
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · exact Or.inl rfl
       · rcases mem_cons.mp hc with rfl | hc
         · exact Or.inr rfl
         · have:=hLc_all c_min hc;clear * - this hcmin_lt;omega
     rcases hc_cases with rfl | rfl
     · refine ⟨gv - 1,gv - 1,c2,gv,hBpair,?_,ha2_eq ▸ hnd2,_N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hCp_eq,erase_cons_head];exact _B (hc0_eq ▸ hc0_in_LcM)
     · refine ⟨gv - 1,gv - 1,c1,gv,hBpair,?_,ha1_eq ▸ hnd1,_N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hCp_eq];exact _S (hc0_eq ▸ hc0_in_LcM)
   ·
     have hc2_eq:c2=gv:=by clear * - hc2_bd hc2_lt;omega
     right
     have hex_ne : ∃ x ∈ a1::ₘLbM.erase b0,x≠ gv:=by
       by_contra hall;push Not at hall
       have ha1_gv:a1=gv:=hall a1 (mem_cons_self a1 _)
       have hB1f_all : ∀ x ∈ B1Lf,x=gv:=fun x hx => by
         have hmem:x ∈ LbM.erase b0:=by
           rw [hLb_spL,Multiset.erase_add_right_pos _ hb0_B2L];exact mem_add.mpr (Or.inl hx)
         exact hall x (mem_cons_of_mem hmem)
       have hB1L_all : ∀ x ∈ B1L,x=gv:=fun x hx => by
         rcases mem_cons.mp hx with rfl | hx
         · exact ha1_gv
         · exact hB1f_all x hx
       have hC1f_all : ∀ y ∈ C1Lf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inl hy))
       have hB1_mul:B1L.sum=B1L.card * gv:=by
         nth_rw 1 [_m hB1L_all];rw [sum_replicate,smul_eq_mul]
       have hC1f_mul:C1Lf.sum=C1Lf.card * gv:=by
         nth_rw 1 [_m hC1f_all];rw [sum_replicate,smul_eq_mul]
       have hsum_eq:c1+C1Lf.card * gv=B1L.card * gv+gv:=by
         have hC1s:C1L.sum=c1+C1Lf.sum:=by simp [C1L]
         clear * - hdiff_L hB1_mul hC1f_mul hC1s;omega
       have hd:gv ∣ c1:=by
         have h1:gv ∣ B1L.card * gv+gv:=⟨B1L.card+1,by ring⟩
         have h2:gv ∣ C1Lf.card * gv:=⟨C1Lf.card,Nat.mul_comm _ _⟩;have hsub:=Nat.dvd_sub h1 h2
         rwa [show B1L.card * gv+gv - C1Lf.card * gv=c1 by clear * - hsum_eq;omega] at hsub
       have:=Nat.le_of_dvd (by clear * - hc1_bd;omega) hd;clear * - this hc1_lt;omega
     intro b_min hb hbmin c_min hc hcmin
     have hc_eq:c_min=c1:=by
       have hle:=hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · rfl
       · rcases mem_cons.mp hc with rfl | hc
         · clear * - hle hc1_lt hc2_eq;omega
         · have:=hLc_all c_min hc;clear * - this hle hc1_lt;omega
     have hCpair:gv::ₘgv::ₘ0≤ Cp.erase c_min:=by
       rw [hCp_eq,hc_eq,hc2_eq,erase_cons_head];exact _B (hc0_eq ▸ hc0_in_LcM)
     have hb_le:b_min≤ gv - 1:=by
       have:=hbmin b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
       clear * - this hb0_eq;omega
     by_cases hb_lt:b_min < gv - 1
     · have hb_a1:b_min=a1:=by
         rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
         · rfl
         · rcases mem_cons.mp hb with rfl | hb
           · clear * - hb_lt ha2_eq;omega
           · have:=hLb_ge b_min hb;clear * - this hb_lt;omega
       refine ⟨gv - 1,gv - 1,gv,gv,?_,hCpair,
         _N (by clear * - hgv4;omega) hM_ge2,
         _N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hBp_eq,hb_a1,ha2_eq,erase_cons_head];exact _B (hb0_eq ▸ hb0_in_LbM)
     · have hb_eq:b_min=gv - 1:=by clear * - hb_le hb_lt;omega
       rcases hex_ne with ⟨x,hx_mem,hx_ne⟩
       have hx_Bp:x ∈ Bp:=by
         rw [hBp_eq];rcases mem_cons.mp hx_mem with hx_eq | h
         · rw [hx_eq];exact mem_cons_self a1 _
         · exact mem_cons_of_mem (mem_cons_of_mem (mem_of_mem_erase h))
       have hx_cases:x=gv - 1∨x=gv+1:=by
         have h1:=hbmin x hx_Bp;have h2:=hB_bd x hx_Bp;clear * - h1 h2 hb_eq hx_ne;omega
       have hnd_x:_G (Bp+Cp) x gv:=by
         rcases hx_cases with hx_eq | hx_eq
         · rw [hx_eq];exact _N (by clear * - hgv4;omega) hM_ge2
         · rw [hx_eq];exact _af (by clear * - hgv4;omega) hM_ge2
       have hBp_er:Bp.erase b_min=a2::ₘ(a1::ₘLbM.erase b0):=by
         have h1:Bp=b0::ₘa2::ₘa1::ₘLbM.erase b0:=by
           rw [hBp_eq];nth_rw 1 [← cons_erase hb0_in_LbM];simp only [← singleton_add];abel
         rw [h1,hb_eq,← hb0_eq,erase_cons_head]
       refine ⟨gv - 1,x,gv,gv,?_,hCpair,
         _N (by clear * - hgv4;omega) hM_ge2,hnd_x⟩
       rw [hBp_er,ha2_eq];exact _B hx_mem
 ·
   have hc1_eq:c1=gv:=by clear * - hc1_bd hc1_lt;omega
   have hc2_lt:c2 < gv:=by rcases hnot_both_gv with h | h;exact absurd h hc1_lt;exact h
   rcases hsideU hc2_lt with hR | ⟨ha1_eq,_⟩
   · exact Or.inl hR
   right
   have hex_ne : ∃ x ∈ a2::ₘLbM.erase b0,x≠ gv:=by
     by_contra hall;push Not at hall
     have ha2_gv:a2=gv:=hall a2 (mem_cons_self a2 _)
     have hB2f_all : ∀ x ∈ B2Uf,x=gv:=fun x hx => by
       have hmem:x ∈ LbM.erase b0:=by
         rw [hLb_spU,Multiset.erase_add_left_pos _ hb0_B1U];exact mem_add.mpr (Or.inr hx)
       exact hall x (mem_cons_of_mem hmem)
     have hB2U_all : ∀ x ∈ B2U,x=gv:=fun x hx => by
       rcases mem_cons.mp hx with rfl | hx
       · exact ha2_gv
       · exact hB2f_all x hx
     have hC2f_all : ∀ y ∈ C2Uf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spU];exact mem_add.mpr (Or.inr hy))
     have hB2_mul:B2U.sum=B2U.card * gv:=by
       nth_rw 1 [_m hB2U_all];rw [sum_replicate,smul_eq_mul]
     have hC2f_mul:C2Uf.sum=C2Uf.card * gv:=by
       nth_rw 1 [_m hC2f_all];rw [sum_replicate,smul_eq_mul]
     have hsum_eq:c2+C2Uf.card * gv=B2U.card * gv+gv:=by
       have hC2s:C2U.sum=c2+C2Uf.sum:=by simp [C2U]
       clear * - hdiff_U hB2_mul hC2f_mul hC2s;omega
     have hd:gv ∣ c2:=by
       have h1:gv ∣ B2U.card * gv+gv:=⟨B2U.card+1,by ring⟩
       have h2:gv ∣ C2Uf.card * gv:=⟨C2Uf.card,Nat.mul_comm _ _⟩;have hsub:=Nat.dvd_sub h1 h2
       rwa [show B2U.card * gv+gv - C2Uf.card * gv=c2 by clear * - hsum_eq;omega] at hsub
     have:=Nat.le_of_dvd (by clear * - hc2_bd;omega) hd;clear * - this hc2_lt;omega
   intro b_min hb hbmin c_min hc hcmin
   have hc_eq:c_min=c2:=by
     have hle:=hcmin c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
     rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
     · clear * - hle hc2_lt hc1_eq;omega
     · rcases mem_cons.mp hc with rfl | hc
       · rfl
       · have:=hLc_all c_min hc;clear * - this hle hc2_lt;omega
   have hCpair:gv::ₘgv::ₘ0≤ Cp.erase c_min:=by
     rw [hCp_eq,hc_eq,hc1_eq];exact _S (hc0_eq ▸ hc0_in_LcM)
   have hb_le:b_min≤ gv - 1:=by
     have:=hbmin b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
     clear * - this hb0_eq;omega
   by_cases hb_lt:b_min < gv - 1
   · have hb_a2:b_min=a2:=by
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · clear * - hb_lt ha1_eq;omega
       · rcases mem_cons.mp hb with rfl | hb
         · rfl
         · have:=hLb_ge b_min hb;clear * - this hb_lt;omega
     refine ⟨gv - 1,gv - 1,gv,gv,?_,hCpair,
       _N (by clear * - hgv4;omega) hM_ge2,
       _N (by clear * - hgv4;omega) hM_ge2⟩
     rw [hBp_eq,hb_a2,ha1_eq];exact _S (hb0_eq ▸ hb0_in_LbM)
   · have hb_eq:b_min=gv - 1:=by clear * - hb_le hb_lt;omega
     rcases hex_ne with ⟨x,hx_mem,hx_ne⟩
     have hx_Bp:x ∈ Bp:=by
       rw [hBp_eq];rcases mem_cons.mp hx_mem with hx_eq | h
       · rw [hx_eq];exact mem_cons_of_mem (mem_cons_self a2 _)
       · exact mem_cons_of_mem (mem_cons_of_mem (mem_of_mem_erase h))
     have hx_cases:x=gv - 1∨x=gv+1:=by
       have h1:=hbmin x hx_Bp;have h2:=hB_bd x hx_Bp;clear * - h1 h2 hb_eq hx_ne;omega
     have hnd_x:_G (Bp+Cp) x gv:=by
       rcases hx_cases with hx_eq | hx_eq
       · rw [hx_eq];exact _N (by clear * - hgv4;omega) hM_ge2
       · rw [hx_eq];exact _af (by clear * - hgv4;omega) hM_ge2
     have hBp_er:Bp.erase b_min=a1::ₘ(a2::ₘLbM.erase b0):=by
       have h1:Bp=b0::ₘa1::ₘa2::ₘLbM.erase b0:=by
         rw [hBp_eq];nth_rw 1 [← cons_erase hb0_in_LbM];simp only [← singleton_add];abel
       rw [h1,hb_eq,← hb0_eq,erase_cons_head]
     refine ⟨gv - 1,x,gv,gv,?_,hCpair,
       _N (by clear * - hgv4;omega) hM_ge2,hnd_x⟩
     rw [hBp_er,ha1_eq];exact _B hx_mem

private lemma _bT {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=(gv+1)::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv+1) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:((gv+1 : ℕ) : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
     -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set gw:=gv+1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in_LbM:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in_LcM:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_bd:3≤ b0∧b0≤ gv+1:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hc0_in_LcM))
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · have:=(hB_bd u h).1;clear * - this;omega
   · have:=(hC_bd u h).1;clear * - this;omega
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_le;set s : ℤ := ((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) - (gw : ℤ);set t : ℤ := -((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ)) - (gv : ℤ)
 have hst_bd : -1≤ s∧s≤ 1 ∧ -1≤ t∧t≤ 1∧(gw : ℤ)+(gv : ℤ)+s+t≤ (b0 : ℤ)+(c0 : ℤ):=by
   have hdiff_le:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s,t,gw];clear * - hL_ge hU_le hdiff_le hb0_bd hc0_bd;omega

 have ha1_top:(∀ x ∈ LbM,x=gv+1)→ (∀ y ∈ LcM,y=gv) →
     ((a2=gv+1∧c2=gv)∨(a1=gv+1∧c1=gv))→ _bx Bp Cp:=fun hLb_all hLc_all hpair => by
   intro b_min hb hbmin c_min hc hcmin
   have hB_not_all : ¬ (∀ x ∈ Bp,x=gv+1):=by
     intro hall
     have hd:(gv+1) ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
       rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
       · exact dvd_refl _
       · rw [hall x h])
     rw [hB_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
   have hC_not_all : ¬ (∀ y ∈ Cp,y=gv):=by
     intro hall
     have hd:gv ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
       rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
       · exact dvd_refl _
       · rw [hall y h])
     rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
   push Not at hB_not_all hC_not_all;rcases hB_not_all with ⟨xb,hxb,hxb_ne⟩;rcases hC_not_all with ⟨yc,hyc,hyc_ne⟩
   have hb_lt:b_min < gv+1:=lt_of_le_of_lt (hbmin xb hxb) (by have:=(hB_bd xb hxb).2;clear * - this hxb_ne;omega)
   have hc_lt:c_min < gv:=lt_of_le_of_lt (hcmin yc hyc) (by have:=(hC_bd yc hyc).2;clear * - this hyc_ne;omega)
   rcases hpair with ⟨ha2_eq,hc2_eq⟩ | ⟨ha1_eq,hc1_eq⟩
   · have hb_a1:b_min=a1:=by
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · rfl
       · rcases mem_cons.mp hb with rfl | hb
         · clear * - hb_lt ha2_eq;omega
         · have:=hLb_all b_min hb;clear * - this hb_lt;omega
     have hc_c1:c_min=c1:=by
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · rfl
       · rcases mem_cons.mp hc with rfl | hc
         · clear * - hc_lt hc2_eq;omega
         · have:=hLc_all c_min hc;clear * - this hc_lt;omega
     refine ⟨gv+1,gv+1,gv,gv,?_,?_,
       _af (by clear * - hgv4;omega) hM_ge2,
       _af (by clear * - hgv4;omega) hM_ge2⟩
     · rw [hBp_eq,hb_a1,ha2_eq,erase_cons_head];exact _B (hLb_all b0 hb0_in_LbM ▸ hb0_in_LbM)
     · rw [hCp_eq,hc_c1,hc2_eq,erase_cons_head];exact _B (hLc_all c0 hc0_in_LcM ▸ hc0_in_LcM)
   · have hb_a2:b_min=a2:=by
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · clear * - hb_lt ha1_eq;omega
       · rcases mem_cons.mp hb with rfl | hb
         · rfl
         · have:=hLb_all b_min hb;clear * - this hb_lt;omega
     have hc_c2:c_min=c2:=by
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · clear * - hc_lt hc1_eq;omega
       · rcases mem_cons.mp hc with rfl | hc
         · rfl
         · have:=hLc_all c_min hc;clear * - this hc_lt;omega
     refine ⟨gv+1,gv+1,gv,gv,?_,?_,
       _af (by clear * - hgv4;omega) hM_ge2,
       _af (by clear * - hgv4;omega) hM_ge2⟩
     · rw [hBp_eq,hb_a2,ha1_eq];exact _S (hLb_all b0 hb0_in_LbM ▸ hb0_in_LbM)
     · rw [hCp_eq,hc_c2,hc1_eq];exact _S (hLc_all c0 hc0_in_LcM ▸ hc0_in_LcM)

 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
 rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
   ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
 have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
 have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf;set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
 have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
     (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
   have h1:B1U.card+C1U.card+1=f1:=by
     simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
   have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · right;exact ⟨by clear * - h1 htot;omega,h1⟩
   · left;exact ⟨by clear * - h1 htot;omega,h1⟩
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gw : ℤ)+s:=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s];clear * -;omega
 have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gw : ℤ)+t:=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;dsimp [t,gw];clear * - hb hc;omega
 have hcloseL:=_ac hgv4 (by clear * -;omega) hst_bd.1 hst_bd.2.1
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
 have hcloseU:=_ac hgv4 (by clear * -;omega) hst_bd.2.2.1 hst_bd.2.2.2.1
   hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U
 have hc1_in_C1L':c1 ∈ C1L.erase c0:=by
   have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
   rw [h1,erase_cons_head];exact mem_cons_self c1 _
 have ha2_in_B2L':a2 ∈ B2L.erase b0:=by
   have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
   rw [h1,erase_cons_head];exact mem_cons_self a2 _
 have hc2_in_C2U':c2 ∈ C2U.erase c0:=by
   have h1:C2U=c0::ₘ(c2::ₘC2Uf.erase c0):=by dsimp [C2U];rw [cons_swap,cons_erase hc0_C2U]
   rw [h1,erase_cons_head];exact mem_cons_self c2 _
 have ha1_in_B1U':a1 ∈ B1U.erase b0:=by
   have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
   rw [h1,erase_cons_head];exact mem_cons_self a1 _
 have hs_cases:s=1∨s=0∨s = -1:=by clear * - hst_bd;omega
 rcases hs_cases with hs1 | hs0 | hsm1
 · have ht_m1:t = -1:=by clear * - hst_bd hs1 hb0_bd hc0_bd;omega
   have hb0_eq:b0=gv+1:=by clear * - hst_bd hs1 ht_m1 hb0_bd hc0_bd;omega
   have hc0_eq:c0=gv:=by clear * - hst_bd hs1 ht_m1 hb0_bd hc0_bd;omega
   have hLb_all : ∀ x ∈ LbM,x=gv+1:=fun x hx => by
     rw [← hLb_coe] at hx
     exact _C hLb_s hLb_pos hb0_eq
       (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
       x (mem_coe.mp hx)
   have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
     rw [← hLc_coe] at hy
     exact _C hLc_s hLc_pos hc0_eq
       (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
       y (mem_coe.mp hy)
   by_cases ha2_ne:a2 < gv+1
   · left;refine hcloseL ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_eq hs1;omega,
       _a hc1_in_C1L',Or.inr (Or.inl hc1_in_C1L')⟩ ?_
     left;exact ⟨a2,mem_cons_self a2 _,by clear * - ha2_ne hs1;omega,
       by rw [erase_cons_head];exact _a hb0_B2L,
       Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
         by clear * - hb0_eq hs1;omega⟩)⟩
   have ha2_eq:a2=gv+1:=by clear * - ha2_bd ha2_ne;omega
   by_cases hc2_ne:c2 < gv
   · left;refine hcloseU ?_ (Or.inr ⟨b0,mem_cons_of_mem hb0_B1U,
       by clear * - hb0_eq ht_m1;omega,Or.inr (Or.inr (Or.inl ha1_in_B1U'))⟩)
     exact ⟨c2,mem_cons_self c2 _,by clear * - hc2_ne ht_m1;omega,
       by rw [erase_cons_head];exact _a hc0_C2U,
       Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
         by clear * - hc0_eq ht_m1;omega⟩)⟩
   have hc2_eq:c2=gv:=by clear * - hc2_bd hc2_ne;omega
   exact Or.inr (ha1_top hLb_all hLc_all (Or.inl ⟨ha2_eq,hc2_eq⟩))
 · have hT1L : ∃ z1 ∈ C1L,(z1 : ℤ)≤ (gw : ℤ)+s - 1∧C1L.erase z1≠ 0 ∧
       ((gw : ℤ)+s - (z1 : ℤ)≤ 2∨c1 ∈ C1L.erase z1 ∨ ∃ m ∈ B1L+C1L.erase z1,(m : ℤ)=(gw : ℤ)+s) :=
     ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_bd hs0;omega,
       _a hc1_in_C1L',Or.inr (Or.inl hc1_in_C1L')⟩
   by_cases hb0_ne:b0≠ gv
   · left;refine hcloseL hT1L ?_
     by_cases hlt:b0 < gv
     · left;exact ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hlt hs0;omega,
         _a ha2_in_B2L',Or.inr (Or.inl ha2_in_B2L')⟩
     · right;exact ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hlt hb0_ne hs0;omega,
         Or.inr (Or.inr (Or.inl ha2_in_B2L'))⟩
   have hb0_eq:b0=gv:=by clear * - hb0_ne;omega
   have hc0_eq:c0=gv:=by clear * - hst_bd hs0 hb0_eq hc0_bd;omega
   by_cases hB2_ex : ∃ b' ∈ B2Lf,b'≠ gv
   · left;rcases hB2_ex with ⟨b',hb'_mem,hb'_ne⟩
     have hb'_ge:gv≤ b':=by
       have hmem_Lb:b' ∈ Lb:=by rw [← mem_coe,hLb_coe,hLb_spL];exact mem_add.mpr (Or.inr hb'_mem)
       rcases mem_iff_getElem.mp hmem_Lb with ⟨i,hi,rfl⟩;have:=_j hLb_s (Nat.zero_le i) hi;clear * - this hb0_eq;omega
     have ha2_in':a2 ∈ B2L.erase b':=by
       have h1:B2L=b'::ₘ(a2::ₘB2Lf.erase b'):=by dsimp [B2L];rw [cons_swap,cons_erase hb'_mem]
       rw [h1,erase_cons_head];exact mem_cons_self a2 _
     exact hcloseL hT1L (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_ge hb'_ne hs0;omega,
       Or.inr (Or.inr (Or.inl ha2_in'))⟩)
   push Not at hB2_ex
   by_cases ha2_ne:a2≠ gv
   · left;refine hcloseL hT1L ?_
     by_cases hlt:a2 < gv
     · left;exact ⟨a2,mem_cons_self a2 _,by clear * - hlt hs0;omega,
         by rw [erase_cons_head];exact _a hb0_B2L,
         Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
           by clear * - hb0_eq hs0;omega⟩)⟩
     · right;exact ⟨a2,mem_cons_self a2 _,by clear * - hlt ha2_ne hs0;omega,
         Or.inr (Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
           by clear * - hb0_eq hs0;omega⟩))⟩
   exfalso
   have ha2_eq:a2=gv:=by clear * - ha2_ne;omega
   have hB2L_all : ∀ x ∈ B2L,x=gv:=fun x hx => by
     rcases mem_cons.mp hx with rfl | h
     · exact ha2_eq
     · exact hB2_ex x h
   have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
     rw [← hLc_coe] at hy
     exact _C hLc_s hLc_pos hc0_eq
       (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
       y (mem_coe.mp hy)
   have hC2Lf_all : ∀ y ∈ C2Lf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inr hy))
   have hB2_mul:B2L.sum=B2L.card * gv:=by
     nth_rw 1 [_m hB2L_all];rw [sum_replicate,smul_eq_mul]
   have hC2f_mul:C2Lf.sum=C2Lf.card * gv:=by
     nth_rw 1 [_m hC2Lf_all];rw [sum_replicate,smul_eq_mul]
   have hB2C2:B2L.sum=C2L.sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L hs0;omega
   have hc2_dvd:gv ∣ c2:=by
     have h1:gv ∣ B2L.sum:=⟨B2L.card,by rw [hB2_mul,Nat.mul_comm]⟩
     have h2:gv ∣ C2Lf.sum+gv:=⟨C2Lf.card+1,by rw [hC2f_mul];ring⟩
     have hd:=Nat.dvd_sub h1 h2
     have hC2s:C2L.sum=c2+C2Lf.sum:=by simp [C2L]
     rwa [show B2L.sum - (C2Lf.sum+gv)=c2 by clear * - hB2C2 hC2s;omega] at hd
   have hc2_eq:c2=gv:=by
     have hle:=Nat.le_of_dvd (by clear * - hc2_bd;omega) hc2_dvd;clear * - hle hc2_bd;omega
   exact hnd2 gv (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_of_mem (ha2_eq ▸ mem_cons_self a2 _))))
     ⟨ha2_eq ▸ dvd_refl gv,hc2_eq ▸ dvd_refl gv⟩
 · have ht_cases:t=1∨t=0∨t = -1:=by clear * - hst_bd;omega
   rcases ht_cases with ht1 | ht0 | htm1
   · have hb0_eq:b0=gv+1:=by clear * - hst_bd hsm1 ht1 hb0_bd hc0_bd;omega
     have hc0_eq:c0=gv:=by clear * - hst_bd hsm1 ht1 hb0_bd hc0_bd;omega
     have hLb_all : ∀ x ∈ LbM,x=gv+1:=fun x hx => by
       rw [← hLb_coe] at hx
       exact _C hLb_s hLb_pos hb0_eq
         (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
         x (mem_coe.mp hx)
     have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
       rw [← hLc_coe] at hy
       exact _C hLc_s hLc_pos hc0_eq
         (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
         y (mem_coe.mp hy)
     by_cases ha1_ne:a1 < gv+1
     · left;refine hcloseU ⟨c0,mem_cons_of_mem hc0_C2U,by clear * - hc0_eq ht1;omega,
         _a hc2_in_C2U',Or.inr (Or.inl hc2_in_C2U')⟩ ?_
       left;exact ⟨a1,mem_cons_self a1 _,by clear * - ha1_ne ht1;omega,
         by rw [erase_cons_head];exact _a hb0_B1U,
         Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
           by clear * - hb0_eq ht1;omega⟩)⟩
     have ha1_eq:a1=gv+1:=by clear * - ha1_bd ha1_ne;omega
     by_cases hc1_ne:c1 < gv
     · left;refine hcloseL ?_ (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,
         by clear * - hb0_eq hsm1;omega,Or.inr (Or.inr (Or.inl ha2_in_B2L'))⟩)
       exact ⟨c1,mem_cons_self c1 _,by clear * - hc1_ne hsm1;omega,
         by rw [erase_cons_head];exact _a hc0_C1L,
         Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
           by clear * - hc0_eq hsm1;omega⟩)⟩
     have hc1_eq:c1=gv:=by clear * - hc1_bd hc1_ne;omega
     exact Or.inr (ha1_top hLb_all hLc_all (Or.inr ⟨ha1_eq,hc1_eq⟩))
   · have hT1U : ∃ z1 ∈ C2U,(z1 : ℤ)≤ (gw : ℤ)+t - 1∧C2U.erase z1≠ 0 ∧
         ((gw : ℤ)+t - (z1 : ℤ)≤ 2∨c2 ∈ C2U.erase z1 ∨ ∃ m ∈ B2U+C2U.erase z1,(m : ℤ)=(gw : ℤ)+t) :=
       ⟨c0,mem_cons_of_mem hc0_C2U,by clear * - hc0_bd ht0;omega,
         _a hc2_in_C2U',Or.inr (Or.inl hc2_in_C2U')⟩
     by_cases hb0_ne:b0≠ gv
     · left;refine hcloseU hT1U ?_
       by_cases hlt:b0 < gv
       · left;exact ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hlt ht0;omega,
           _a ha1_in_B1U',Or.inr (Or.inl ha1_in_B1U')⟩
       · right;exact ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hlt hb0_ne ht0;omega,
           Or.inr (Or.inr (Or.inl ha1_in_B1U'))⟩
     have hb0_eq:b0=gv:=by clear * - hb0_ne;omega
     have hc0_eq:c0=gv:=by clear * - hst_bd hsm1 ht0 hb0_eq hc0_bd;omega
     by_cases hB1_ex : ∃ b' ∈ B1Uf,b'≠ gv
     · left;rcases hB1_ex with ⟨b',hb'_mem,hb'_ne⟩
       have hb'_ge:gv≤ b':=by
         have hmem_Lb:b' ∈ Lb:=by rw [← mem_coe,hLb_coe,hLb_spU];exact mem_add.mpr (Or.inl hb'_mem)
         rcases mem_iff_getElem.mp hmem_Lb with ⟨i,hi,rfl⟩;have:=_j hLb_s (Nat.zero_le i) hi;clear * - this hb0_eq;omega
       have ha1_in':a1 ∈ B1U.erase b':=by
         have h1:B1U=b'::ₘ(a1::ₘB1Uf.erase b'):=by dsimp [B1U];rw [cons_swap,cons_erase hb'_mem]
         rw [h1,erase_cons_head];exact mem_cons_self a1 _
       exact hcloseU hT1U (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_ge hb'_ne ht0;omega,
         Or.inr (Or.inr (Or.inl ha1_in'))⟩)
     push Not at hB1_ex
     by_cases ha1_ne:a1≠ gv
     · left;refine hcloseU hT1U ?_
       by_cases hlt:a1 < gv
       · left;exact ⟨a1,mem_cons_self a1 _,by clear * - hlt ht0;omega,
           by rw [erase_cons_head];exact _a hb0_B1U,
           Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
             by clear * - hb0_eq ht0;omega⟩)⟩
       · right;exact ⟨a1,mem_cons_self a1 _,by clear * - hlt ha1_ne ht0;omega,
           Or.inr (Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
             by clear * - hb0_eq ht0;omega⟩))⟩
     exfalso
     have ha1_eq:a1=gv:=by clear * - ha1_ne;omega
     have hB1U_all : ∀ x ∈ B1U,x=gv:=fun x hx => by
       rcases mem_cons.mp hx with rfl | h
       · exact ha1_eq
       · exact hB1_ex x h
     have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
       rw [← hLc_coe] at hy
       exact _C hLc_s hLc_pos hc0_eq
         (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
         y (mem_coe.mp hy)
     have hC1Uf_all : ∀ y ∈ C1Uf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spU];exact mem_add.mpr (Or.inl hy))
     have hB1_mul:B1U.sum=B1U.card * gv:=by
       nth_rw 1 [_m hB1U_all];rw [sum_replicate,smul_eq_mul]
     have hC1f_mul:C1Uf.sum=C1Uf.card * gv:=by
       nth_rw 1 [_m hC1Uf_all];rw [sum_replicate,smul_eq_mul]
     have hB1C1:B1U.sum=C1U.sum+gv:=by
       have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s;simp only [B1U,C1U,sum_cons,h1,h2];dsimp [t] at ht0;clear * - ht0;omega
     have hc1_dvd:gv ∣ c1:=by
       have h1:gv ∣ B1U.sum:=⟨B1U.card,by rw [hB1_mul,Nat.mul_comm]⟩
       have h2:gv ∣ C1Uf.sum+gv:=⟨C1Uf.card+1,by rw [hC1f_mul];ring⟩
       have hd:=Nat.dvd_sub h1 h2
       have hC1s:C1U.sum=c1+C1Uf.sum:=by simp [C1U]
       rwa [show B1U.sum - (C1Uf.sum+gv)=c1 by clear * - hB1C1 hC1s;omega] at hd
     have hc1_eq:c1=gv:=by
       have hle:=Nat.le_of_dvd (by clear * - hc1_bd;omega) hc1_dvd;clear * - hle hc1_bd;omega
     exact hnd1 gv (mem_add.mpr (Or.inl (by rw [hBp_eq];exact ha1_eq ▸ mem_cons_self a1 _)))
       ⟨ha1_eq ▸ dvd_refl gv,hc1_eq ▸ dvd_refl gv⟩
   · exact _bC hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hC_gcd hk_lo hk_lt
       (by dsimp [s,gw,r] at hsm1;change (c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ);clear * - hsm1;omega)
       (by dsimp [t,r] at htm1;rw [← hr_sub] at htm1;change (c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1);clear * - htm1;omega)

private lemma _ca {d p q s gw gv a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2)) :
   _v d p q s B C:=by
 have hgvw:gv≤ gw:=le_of_lt hgv_lt
 by_cases hA1:_bx Bp Cp
 ·
   have hBp_ne:Bp≠ 0:=by rw [hBp_eq];exact cons_ne_zero
   have hCp_ne:Cp≠ 0:=by rw [hCp_eq];exact cons_ne_zero
   have hBp_sort_pos:0 < (Bp.sort (· ≤ ·)).length:=by
     rw [length_sort];exact card_pos.mpr hBp_ne
   have hCp_sort_pos:0 < (Cp.sort (· ≤ ·)).length:=by
     rw [length_sort];exact card_pos.mpr hCp_ne
   set b_min:=(Bp.sort (· ≤ ·))[0]'hBp_sort_pos
   set c_min:=(Cp.sort (· ≤ ·))[0]'hCp_sort_pos
   have hb_mem:b_min ∈ Bp:=by rw [← sort_eq Bp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hBp_sort_pos)
   have hc_mem:c_min ∈ Cp:=by rw [← sort_eq Cp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hCp_sort_pos)
   have hb_min : ∀ x ∈ Bp,b_min≤ x:=fun x hx => by
     rw [← sort_eq Bp (· ≤ ·)] at hx
     rcases mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩
     exact _j (pairwise_sort Bp (· ≤ ·)) (Nat.zero_le i) hi
   have hc_min : ∀ y ∈ Cp,c_min≤ y:=fun y hy => by
     rw [← sort_eq Cp (· ≤ ·)] at hy
     rcases mem_iff_getElem.mp (mem_coe.mp hy) with ⟨i,hi,rfl⟩
     exact _j (pairwise_sort Cp (· ≤ ·)) (Nat.zero_le i) hi
   rcases hA1 b_min hb_mem hb_min c_min hc_mem hc_min with ⟨b1,b2,d1,d2,hB_le,hC_le,hnd1',hnd2'⟩;rcases Multiset.le_iff_exists_add.mp hB_le with ⟨RB,hRB⟩;rcases Multiset.le_iff_exists_add.mp hC_le with ⟨RC,hRC⟩;set LbM':=b_min::ₘRB;set LcM':=c_min::ₘRC
   have hBp_eq':Bp=b1::ₘb2::ₘLbM':=by
     have h1:=(cons_erase hb_mem).symm;rw [hRB] at h1;dsimp [LbM'];rw [h1];simp only [← singleton_add];abel
   have hCp_eq':Cp=d1::ₘd2::ₘLcM':=by
     have h1:=(cons_erase hc_mem).symm;rw [hRC] at h1;dsimp [LcM'];rw [h1];simp only [← singleton_add];abel
   have hLb'_ne:LbM'≠ 0:=cons_ne_zero;have hLc'_ne:LcM'≠ 0:=cons_ne_zero
   have hgap_kept:(LbM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb'_ne) +
       (LcM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc'_ne)≤ gw+gv - 3:=by
     have hLb0_le:(LbM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb'_ne)≤ b_min:=by
       have hmem:b_min ∈ LbM'.sort (· ≤ ·):=by rw [← mem_coe,sort_eq];exact mem_cons_self _ _
       rcases mem_iff_getElem.mp hmem with ⟨i,hi,hi_eq⟩
       rw [← hi_eq];exact _j (pairwise_sort LbM' (· ≤ ·)) (Nat.zero_le i) hi
     have hLc0_le:(LcM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc'_ne)≤ c_min:=by
       have hmem:c_min ∈ LcM'.sort (· ≤ ·):=by rw [← mem_coe,sort_eq];exact mem_cons_self _ _
       rcases mem_iff_getElem.mp hmem with ⟨i,hi,hi_eq⟩
       rw [← hi_eq];exact _j (pairwise_sort LcM' (· ≤ ·)) (Nat.zero_le i) hi
     have hb_le_gw1:b_min≤ gw - 1:=by
       by_contra hgt
       have hball : ∀ x ∈ B,gw ∣ x:=fun x hx => by
         rw [hB_eq] at hx;rcases mem_cons.mp hx with hx_eq | hx
         · rw [hx_eq]
         · have h1:=hb_min x hx;have h2:=(hB_bd x hx).2
           rw [show x=gw by clear * - h1 h2 hgt;omega]
       have hd:=Multiset.dvd_gcd.mpr hball;rw [hB_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4 hgvw;omega
     have hc_le_gv1:c_min≤ gv - 1:=by
       by_contra hgt
       have hcall : ∀ y ∈ C,gv ∣ y:=fun y hy => by
         rw [hC_eq] at hy;rcases mem_cons.mp hy with hy_eq | hy
         · rw [hy_eq]
         · have h1:=hc_min y hy;have h2:=(hC_bd y hy).2
           rw [show y=gv by clear * - h1 h2 hgt;omega]
       have hd:=Multiset.dvd_gcd.mpr hcall;rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
     rcases hgap2 with ⟨x,hx,hle⟩ | ⟨y,hy,hle⟩
     · have h1:=le_trans (hb_min x hx) hle;clear * - hLb0_le hLc0_le h1 hc_le_gv1 hgv4 hgvw;omega
     · have h1:=le_trans (hc_min y hy) hle;clear * - hLb0_le hLc0_le h1 hb_le_gw1 hgv4 hgvw;omega
   exact _bX hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp_eq' hCp_eq'
     hB_sum hC_sum hpq_s hBC_pq hLb'_ne hLc'_ne hB_bd hC_bd hnd1' hnd2' hnot_const hgap_kept
 ·
   set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
   have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
   have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
   have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
   have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
   have hcard_tot:LbM.card+LcM.card+6=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
     have hCc:=congrArg Multiset.card (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
     simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   have hBs:gw+a1+a2+LbM.sum=d:=by
     have:=congrArg Multiset.sum (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
     rw [hB_sum] at this;simp only [sum_cons] at this;clear * - this;omega
   have hCs:gv+c1+c2+LcM.sum=d:=by
     have:=congrArg Multiset.sum (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
     rw [hC_sum] at this;simp only [sum_cons] at this;clear * - this;omega
   have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
   have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
   have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
   have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
   have hLb3 : ∀ x ∈ LbM,3≤ x:=fun x hx =>
     (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).1
   have hLc3 : ∀ y ∈ LcM,3≤ y:=fun y hy =>
     (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).1
   set k_lo:=p - 3 - min (p - 3) Lc.length;set k_hi:=min (p - 3) Lb.length
   by_cases hQ_lo : -((gv : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k_lo) : ℤ) - (a1+_e Lb k_lo : ℤ)
   · have hP_hi:(c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (gw : ℤ) - 2 :=
       _bD hp4 hpq hgvw hBs hCs hcard_tot (card_pos.mpr hLb_ne)
         ha1_bd.1 ha2_bd.2 hc1_bd.2 hc2_bd.1 hLb3 hLc3
     rcases _b7 hgv4 hgv_lt hp4 hpq (Or.inl rfl)
       hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
       hnd1 hnd2 hnot_const hgap2 hP_hi hQ_lo with hR | ⟨k,hk_lo,hk_lt,hL_ge,hU_le⟩
     · exact hR
     by_cases hgw2:gv+2≤ gw
     · exact _b0 hgv4 hgw2 hp4 hpq (Or.inl rfl)
         hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd
         hnd1 hnd2 hk_lo hk_lt hL_ge hU_le
     · by_cases hgw1:gw=gv+1
       · subst hgw1
         rcases _bT hgv4 hp4 hpq (Or.inl rfl)
           hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd
           hnd1 hnd2 hB_gcd hC_gcd hk_lo hk_lt hL_ge hU_le with hR | hA1'
         · exact hR
         · exact absurd hA1' hA1
       · exfalso;clear * - hgv_lt hgw2 hgw1;omega
   ·
     have hp3_le_Lc:p - 3≤ LcM.card:=by
       by_contra hlt
       have hkl_pos:LcM.card < p - 3:=by clear * - hlt;omega
       have hklo_eq:k_lo=p - 3 - Lc.length:=by
         dsimp [k_lo];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
       have hr_eq:p - 3 - k_lo=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
       have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (p - 3 - Lc.length) : ℤ) :=
         _aw hp4 hpq (Or.inl rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
       rw [← hklo_eq,← hr_eq] at hU;exact hQ_lo hU
     have hklo0:k_lo=0:=by
       dsimp [k_lo];rw [Nat.min_eq_left (by rw [hLc_len];exact hp3_le_Lc),Nat.sub_self]
     have hqlo:c1+_f Lc (p - 3)+gv - 1≤ a1:=by
       rw [hklo0,Nat.sub_zero] at hQ_lo;have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero] at hQ_lo;clear * - hQ_lo hgv4;omega
     by_cases hLc_eq:LcM.card=p - 3
     ·
       have hgw2:gv+2≤ gw:=by
         have hmax_all:_f Lc (p - 3)=LcM.sum:=by
           unfold _f;rw [hLc_len,hLc_eq,Nat.sub_self,List.drop_zero]
           rw [← sum_coe,sort_eq]
         rcases exists_mem_of_ne_zero hLc_ne with ⟨y0,hy0⟩;have hy0_3:=hLc3 y0 hy0
         have hLc_ge3:3≤ LcM.sum:=by
           have:=congrArg Multiset.sum (show LcM=y0::ₘLcM.erase y0 by exact (cons_erase hy0).symm)
           rw [sum_cons] at this;clear * - this hy0_3;omega
         clear * - hqlo hmax_all hc1_bd ha1_bd hLc_ge3;omega
       have hLb_eq:LbM.card=q - 3:=by clear * - hcard_tot hLc_eq hp4 hpq;omega
       set k_lo':=q - 3 - min (q - 3) Lc.length;set k_hi':=min (q - 3) Lb.length
       have hkh'_eq:k_hi'=q - 3:=by dsimp [k_hi'];rw [hLb_len,hLb_eq,Nat.min_self]
       have hP_hi':(c1+_e Lc (q - 3 - k_hi') : ℤ) - (a1+_f Lb k_hi' : ℤ)≤ (gw : ℤ) - 2:=by
         rw [hkh'_eq,Nat.sub_self]
         have hLb3' : ∀ x ∈ Lb,3≤ x:=fun x hx => hLb3 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
         simpa [_e] using _bs (by clear * - hp4 hpq;omega) hgvw
           ha1_bd.1 hc1_bd.2 hLb_s hLb3' (by rw [hLb_len,hLb_eq])
       have hQ_lo' : -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3 - k_lo') : ℤ) - (a1+_e Lb k_lo' : ℤ):=by
         by_cases hq_le:q - 3≤ LcM.card
         · have hklo0':k_lo'=0:=by
             dsimp [k_lo'];rw [Nat.min_eq_left (by rw [hLc_len];exact hq_le),Nat.sub_self]
           rw [hklo0',Nat.sub_zero];have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero]
           exact _bt hp4 hpq hBs hCs hcard_tot (card_pos.mpr hLb_ne)
             ha1_bd.2 ha2_bd.1 hc1_bd.1 hc2_bd.2 hLb3 hLc3 hq_le
         · have hkl_pos:LcM.card < q - 3:=by clear * - hq_le;omega
           have hklo_eq:k_lo'=q - 3 - Lc.length:=by
             dsimp [k_lo'];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
           have hr_eq:q - 3 - k_lo'=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
           have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (q - 3 - Lc.length) : ℤ) :=
             _aw hp4 hpq (Or.inr rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
           rwa [← hklo_eq,← hr_eq] at hU
       rcases _b7 hgv4 hgv_lt hp4 hpq (Or.inr rfl)
         hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
         hnd1 hnd2 hnot_const hgap2 hP_hi' hQ_lo' with hR | ⟨k,hk_lo,hk_lt,hL_ge,hU_le⟩
       · exact hR
       · exact _b0 hgv4 hgw2 hp4 hpq (Or.inr rfl)
           hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd
           hnd1 hnd2 hk_lo hk_lt hL_ge hU_le
     · exact _aP hgv4 hgvw hp4 hB_eq hC_eq hBp_eq hCp_eq
         hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd2 (by clear * - hp3_le_Lc hLc_eq;omega) hqlo

private lemma proof_H1 :
   root_H1:=by
 intro d p q s w v a1 a2 c1 c2 B C LbM LcM hv4 hlt hp4 hpq hpq_s hB_sum hC_sum
   hB_gcd hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hBp_eq hCp_eq
   hnd1 hnd2 hnot_const hgap2
 set Bp:=B.erase w;set Cp:=C.erase v;have hB_eq:B=w::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hLb_ne:LbM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hBp_eq;rw [card_cons,card_cons] at this;clear * - this hBp3;omega)
 have hLc_ne:LcM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hCp_eq;rw [card_cons,card_cons] at this;clear * - this hCp3;omega)
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ w:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩;change _v d p q s B C
 exact _ca hv4 hlt hp4 hpq hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq
   hLb_ne hLc_ne hB_bd hC_bd hnd1 hnd2 hB_gcd hC_gcd hnot_const hgap2

private lemma ch_H2__al {a b c_new : ℕ} {B1 C1_rem:Multiset ℕ}
   (ha_mem:a ∈ B1+(c_new::ₘC1_rem))
   (hnd : ∀ g ∈ B1+(c_new::ₘC1_rem),¬ (g ∣ a∧g ∣ b)) :
   ((Int.natAbs ((c_new : ℤ) - (b : ℤ)))::ₘ(B1+(c_new::ₘC1_rem))).gcd ∉
     B1+(c_new::ₘC1_rem):=by
 intro hmem;set g:=((Int.natAbs ((c_new : ℤ) - (b : ℤ)))::ₘ(B1+(c_new::ₘC1_rem))).gcd;have hg_a:g ∣ a:=gcd_dvd (mem_cons_of_mem ha_mem)
 have hg_c:g ∣ c_new:=gcd_dvd
   (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
 have hg_d:g ∣ Int.natAbs ((c_new : ℤ) - (b : ℤ)) :=
   gcd_dvd (mem_cons_self _ _)
 have hg_b:g ∣ b:=by
   by_cases hcb:b≤ c_new
   · have habs:Int.natAbs ((c_new : ℤ) - (b : ℤ))=c_new - b:=by clear * - hcb;omega
     rw [habs] at hg_d;rcases hg_c with ⟨q1,hq1⟩;rcases hg_d with ⟨q2,hq2⟩;refine ⟨q1 - q2,?_⟩;rw [Nat.mul_sub];clear * - hcb hq1 hq2;omega
   · have habs:Int.natAbs ((c_new : ℤ) - (b : ℤ))=b - c_new:=by clear * - hcb;omega
     rw [habs] at hg_d;have hadd:=Nat.dvd_add hg_c hg_d
     have:c_new+(b - c_new)=b:=by clear * - hcb;omega
     rwa [this] at hadd
 exact hnd g hmem ⟨hg_a,hg_b⟩

private lemma ch_H2__bP {d p q s w a1 c1 a2 c2 : ℕ}
   {B C Bp Cp B1f B2f C1f C2f:Multiset ℕ}
   (hw4:4≤ w) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=w::ₘBp) (hC_eq:C=w::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp_sp:Bp=(a1::ₘB1f)+(a2::ₘB2f))
   (hCp_sp:Cp=(c1::ₘC1f)+(c2::ₘC2f))
   (hcards:((a1::ₘB1f).card+(c1::ₘC1f).card+1=p ∧
       (a2::ₘB2f).card+(c2::ₘC2f).card+1=q) ∨
     ((a1::ₘB1f).card+(c1::ₘC1f).card+1=q ∧
       (a2::ₘB2f).card+(c2::ₘC2f).card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ w) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ w)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hbal:(c1::ₘC1f).sum=(a1::ₘB1f).sum)
   (hLb_ne:B1f+B2f≠ 0) (_hLc_ne:C1f+C2f≠ 0)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0))) :
   _v d p q s B C:=by
 set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hw4;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hw4;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 have hB_sp0:B=w::ₘ(B1+B2):=by rw [hB_eq,hBp_sp]
 have hC_sp0:C=w::ₘ(C1+C2):=by rw [hC_eq,hCp_sp]

 have hswapB12 : ∀ x1 ∈ B1,∀ x2 ∈ B2f,x1≠ x2→ _v d p q s B C:=by
   intro x1 hx1 x2 hx2 hne;set B1':=x2::ₘB1.erase x1;set B2':=a2::ₘx1::ₘB2f.erase x2
   have hBp':Bp=B1'+B2':=by
     have h1:B1=x1::ₘB1.erase x1:=(cons_erase hx1).symm;have h2:B2f=x2::ₘB2f.erase x2:=(cons_erase hx2).symm;rw [hBp_sp];nth_rw 1 [h1];dsimp [B2];nth_rw 1 [h2];dsimp [B1',B2'];simp only [← singleton_add];abel
   have hB1'_s:B1'.sum+x1=B1.sum+x2:=by
     have hs1:=congrArg Multiset.sum (cons_erase hx1).symm;simp only [B1',sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hx1_bd:=hB_bd x1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx1))
   have hx2_bd:=hB_bd x2 (by rw [hBp_sp];exact mem_add.mpr (Or.inr (mem_cons_of_mem hx2)))
   have hvd:_u w w ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hbal hx1_bd hx2_bd hne hw4;omega)
   have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
       (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
     have h1:B1'.card=B1.card:=by
       simp only [B1',card_cons,card_erase_of_mem hx1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx1);clear * - this;omega
     have h2:B2'.card=B2.card:=by
       simp only [B2',B2,card_cons,card_erase_of_mem hx2,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx2);clear * - this;omega
     rwa [h1,h2]
   have hT2_ok:B2'=0∨C2=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
         B2'+C2:=by
     right;right
     have hle:B2'+C2≤ Bp+Cp:=by rw [hBp',hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2 _
   have hT1_ok:B1'=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
     right;right
     have hle:B1'+C1≤ Bp+Cp:=by rw [hBp',hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     by_cases ha1_in:a1 ∈ B1'
     · exact _D (mem_add.mpr (Or.inl ha1_in))
         (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
     · have hx1_eq:x1=a1:=by
         by_contra hnea
         exact ha1_in (mem_cons_of_mem ((mem_erase_of_ne (Ne.symm hnea)).mpr (mem_cons_self a1 _)))
       have habs:Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ))=Int.natAbs ((x2 : ℤ) - (a1 : ℤ)):=by
         rw [hx1_eq] at hB1'_s;clear * - hB1'_s hbal;omega
       rw [habs,add_comm B1' C1]
       have hnd' : ∀ g ∈ C1+B1',¬ (g ∣ c1∧g ∣ a1):=fun g hg ⟨h1,h2⟩ =>
         hnd1 g (mem_of_le (by rwa [add_comm C1 B1']) hg) ⟨h2,h1⟩
       have:=ch_H2__al (a:=c1) (b:=a1) (c_new:=x2) (B1:=C1) (C1_rem:=B1.erase x1)
         (mem_add.mpr (Or.inl (mem_cons_self c1 _))) hnd'
       simpa [B1'] using this
   exact _l (by clear * - hw4;omega) le_rfl (by rw [hB_eq,hBp'])
     hC_sp0 hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

 have hswapB21 : ∀ x1 ∈ B1f,∀ x2 ∈ B2,x1≠ x2→ _v d p q s B C:=by
   intro x1 hx1 x2 hx2 hne;set B1':=a1::ₘx2::ₘB1f.erase x1;set B2':=x1::ₘB2.erase x2
   have hBp':Bp=B1'+B2':=by
     have h1:B1f=x1::ₘB1f.erase x1:=(cons_erase hx1).symm;have h2:B2=x2::ₘB2.erase x2:=(cons_erase hx2).symm;rw [hBp_sp];nth_rw 1 [h2];dsimp [B1];nth_rw 1 [h1];dsimp [B1',B2'];simp only [← singleton_add];abel
   have hB1'_s:B1'.sum+x1=B1.sum+x2:=by
     have hs1:=congrArg Multiset.sum (cons_erase hx1).symm;simp only [B1',B1,sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hx1_bd:=hB_bd x1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_of_mem hx1)))
   have hx2_bd:=hB_bd x2 (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx2))
   have hvd:_u w w ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hbal hx1_bd hx2_bd hne hw4;omega)
   have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
       (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
     have h1:B1'.card=B1.card:=by
       simp only [B1',B1,card_cons,card_erase_of_mem hx1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx1);clear * - this;omega
     have h2:B2'.card=B2.card:=by
       simp only [B2',card_cons,card_erase_of_mem hx2,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hx2);clear * - this;omega
     rwa [h1,h2]
   have hT1_ok:B1'=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
     right;right
     have hle:B1'+C1≤ Bp+Cp:=by rw [hBp',hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2'=0∨C2=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
         B2'+C2:=by
     right;right
     have hle:B2'+C2≤ Bp+Cp:=by rw [hBp',hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     by_cases ha2_in:a2 ∈ B2'
     · exact _D (mem_add.mpr (Or.inl ha2_in))
         (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2 _
     · have hx2_eq:x2=a2:=by
         by_contra hnea
         exact ha2_in (mem_cons_of_mem ((mem_erase_of_ne (Ne.symm hnea)).mpr (mem_cons_self a2 _)))
       have habs:Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))) =
           Int.natAbs ((x1 : ℤ) - (a2 : ℤ)):=by
         rw [hx2_eq] at hB1'_s;clear * - hB1'_s hbal;omega
       rw [habs,add_comm B2' C2]
       have hnd' : ∀ g ∈ C2+B2',¬ (g ∣ c2∧g ∣ a2):=fun g hg ⟨h1,h2⟩ =>
         hnd2 g (mem_of_le (by rwa [add_comm C2 B2']) hg) ⟨h2,h1⟩
       have:=ch_H2__al (a:=c2) (b:=a2) (c_new:=x1) (B1:=C2) (C1_rem:=B2.erase x2)
         (mem_add.mpr (Or.inl (mem_cons_self c2 _))) hnd'
       simpa [B2'] using this
   exact _l (by clear * - hw4;omega) le_rfl (by rw [hB_eq,hBp'])
     hC_sp0 hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

 by_cases hB12 : ∃ x1 ∈ B1,∃ x2 ∈ B2f,x1≠ x2
 · rcases hB12 with ⟨x1,hx1,x2,hx2,hne⟩;exact hswapB12 x1 hx1 x2 hx2 hne
 by_cases hB21 : ∃ x1 ∈ B1f,∃ x2 ∈ B2,x1≠ x2
 · rcases hB21 with ⟨x1,hx1,x2,hx2,hne⟩;exact hswapB21 x1 hx1 x2 hx2 hne

 by_cases hC12 : ∃ y1 ∈ C1,∃ y2 ∈ C2f,y1≠ y2
 · rcases hC12 with ⟨y1,hy1,y2,hy2,hne⟩

   set C1':=y2::ₘC1.erase y1;set C2':=c2::ₘy1::ₘC2f.erase y2
   have hCp':Cp=C1'+C2':=by
     have h1:C1=y1::ₘC1.erase y1:=(cons_erase hy1).symm;have h2:C2f=y2::ₘC2f.erase y2:=(cons_erase hy2).symm;rw [hCp_sp];nth_rw 1 [h1];dsimp [C2];nth_rw 1 [h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+y1=C1.sum+y2:=by
     have hs1:=congrArg Multiset.sum (cons_erase hy1).symm;simp only [C1',sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hy1_bd:=hC_bd y1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy1))
   have hy2_bd:=hC_bd y2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr (mem_cons_of_mem hy2)))
   have hvd:_u w w ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hy1_bd hy2_bd hne hw4;omega)
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
     have h1:C1'.card=C1.card:=by
       simp only [C1',card_cons,card_erase_of_mem hy1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hy1);clear * - this;omega
     have h2:C2'.card=C2.card:=by
       simp only [C2',C2,card_cons,card_erase_of_mem hy2,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hy2);clear * - this;omega
     rwa [h1,h2]
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right
     have hle:B2+C2'≤ Bp+Cp:=by rw [hBp_sp,hCp'];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2 _
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right
     have hle:B1+C1'≤ Bp+Cp:=by rw [hBp_sp,hCp'];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     by_cases hc1_in:c1 ∈ C1'
     · exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
         (mem_add.mpr (Or.inr hc1_in)) hle hnd1 _
     · have hy1_eq:y1=c1:=by
         by_contra hnec
         exact hc1_in (mem_cons_of_mem ((mem_erase_of_ne (Ne.symm hnec)).mpr (mem_cons_self c1 _)))
       have habs:Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ))=Int.natAbs ((y2 : ℤ) - (c1 : ℤ)):=by
         rw [hy1_eq] at hC1'_s;clear * - hC1'_s hbal;omega
       rw [habs];have hnd' : ∀ g ∈ B1+C1',¬ (g ∣ a1∧g ∣ c1):=fun g hg => hnd1 g (mem_of_le hle hg)
       have:=ch_H2__al (a:=a1) (b:=c1) (c_new:=y2) (B1:=B1) (C1_rem:=C1.erase y1)
         (mem_add.mpr (Or.inl (mem_cons_self a1 _))) hnd'
       simpa [C1'] using this
   exact _l (by clear * - hw4;omega) le_rfl hB_sp0 (by rw [hC_eq,hCp'])
     hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 by_cases hC21 : ∃ y1 ∈ C1f,∃ y2 ∈ C2,y1≠ y2
 · rcases hC21 with ⟨y1,hy1,y2,hy2,hne⟩;set C1':=c1::ₘy2::ₘC1f.erase y1;set C2':=y1::ₘC2.erase y2
   have hCp':Cp=C1'+C2':=by
     have h1:C1f=y1::ₘC1f.erase y1:=(cons_erase hy1).symm;have h2:C2=y2::ₘC2.erase y2:=(cons_erase hy2).symm;rw [hCp_sp];nth_rw 1 [h2];dsimp [C1];nth_rw 1 [h1];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+y1=C1.sum+y2:=by
     have hs1:=congrArg Multiset.sum (cons_erase hy1).symm;simp only [C1',C1,sum_cons] at hs1 ⊢;clear * - hs1;omega
   have hy1_bd:=hC_bd y1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_cons_of_mem hy1)))
   have hy2_bd:=hC_bd y2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy2))
   have hvd:_u w w ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hy1_bd hy2_bd hne hw4;omega)
   have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
       (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
     have h1:C1'.card=C1.card:=by
       simp only [C1',C1,card_cons,card_erase_of_mem hy1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hy1);clear * - this;omega
     have h2:C2'.card=C2.card:=by
       simp only [C2',card_cons,card_erase_of_mem hy2,Nat.pred_eq_sub_one];have:=card_pos.mpr (_a hy2);clear * - this;omega
     rwa [h1,h2]
   have hT1_ok:B1=0∨C1'=0 ∨
       ((Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1')).gcd ∉ B1+C1':=by
     right;right
     have hle:B1+C1'≤ Bp+Cp:=by rw [hBp_sp,hCp'];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2=0∨C2'=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2')).gcd ∉
         B2+C2':=by
     right;right
     have hle:B2+C2'≤ Bp+Cp:=by rw [hBp_sp,hCp'];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     by_cases hc2_in:c2 ∈ C2'
     · exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
         (mem_add.mpr (Or.inr hc2_in)) hle hnd2 _
     · have hy2_eq:y2=c2:=by
         by_contra hnec
         exact hc2_in (mem_cons_of_mem ((mem_erase_of_ne (Ne.symm hnec)).mpr (mem_cons_self c2 _)))
       have habs:Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1'.sum : ℤ) - (B1.sum : ℤ))) =
           Int.natAbs ((y1 : ℤ) - (c2 : ℤ)):=by
         rw [hy2_eq] at hC1'_s;clear * - hC1'_s hbal;omega
       rw [habs];have hnd' : ∀ g ∈ B2+C2',¬ (g ∣ a2∧g ∣ c2):=fun g hg => hnd2 g (mem_of_le hle hg)
       have:=ch_H2__al (a:=a2) (b:=c2) (c_new:=y1) (B1:=B2) (C1_rem:=C2.erase y2)
         (mem_add.mpr (Or.inl (mem_cons_self a2 _))) hnd'
       simpa [C2'] using this
   exact _l (by clear * - hw4;omega) le_rfl hB_sp0 (by rw [hC_eq,hCp'])
     hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd hT1_ok hT2_ok

 exfalso;push Not at hB12 hB21 hC12 hC21
 have hB2C2:B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum hB_sp0;have hc:=congrArg Multiset.sum hC_sp0;rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
 have hB_const_of : ∀ (h1:B1f≠ 0) (h2:B2f≠ 0),∃ b0,∀ x ∈ Bp,x=b0:=by
   intro h1 h2;rcases exists_mem_of_ne_zero h1 with ⟨u1,hu1⟩;rcases exists_mem_of_ne_zero h2 with ⟨u2,hu2⟩;refine ⟨u1,fun x hx => ?_⟩;rw [hBp_sp] at hx;rcases mem_add.mp hx with hx1 | hx2
   · have h12:=hB12 x hx1 u2 hu2;have h21:=hB21 u1 hu1 u2 (mem_cons_of_mem hu2);clear * - h12 h21;omega
   · exact (hB21 u1 hu1 x hx2).symm
 have hC_const_of : ∀ (h1:C1f≠ 0) (h2:C2f≠ 0),∃ c0,∀ y ∈ Cp,y=c0:=by
   intro h1 h2;rcases exists_mem_of_ne_zero h1 with ⟨v1,hv1⟩;rcases exists_mem_of_ne_zero h2 with ⟨v2,hv2⟩;refine ⟨v1,fun y hy => ?_⟩;rw [hCp_sp] at hy;rcases mem_add.mp hy with hy1 | hy2
   · have h12:=hC12 y hy1 v2 hv2;have h21:=hC21 v1 hv1 v2 (mem_cons_of_mem hv2);clear * - h12 h21;omega
   · exact (hC21 v1 hv1 y hy2).symm

 have hnot_B1f0:B1f≠ 0:=by
   intro h0
   have hB2f_ne:B2f≠ 0:=by intro h02;apply hLb_ne;simp [h0,h02]
   have hC1f_ne:C1f≠ 0:=by
     intro hC0
     rcases hcards with ⟨h1,_⟩ | ⟨h1,_⟩ <;>
       (simp only [B1,C1,h0,hC0,card_cons,card_zero] at h1;clear * - h1 hp4 hpq;omega)
   rcases exists_mem_of_ne_zero hB2f_ne with ⟨u2,hu2⟩;have hu2_eq:u2=a1:=(hB12 a1 (mem_cons_self a1 _) u2 hu2).symm;have hB2_all : ∀ x ∈ B2f,x=a1:=fun x hx => (hB12 a1 (mem_cons_self a1 _) x hx).symm
   by_cases hC2f_0:C2f=0
   ·
     rcases exists_mem_of_ne_zero hC1f_ne with ⟨v1,hv1⟩
     have hv1_lt:v1 < c2:=by
       have h1:=single_le_sum (fun _ _ => Nat.zero_le _) v1 hv1
       have hB1s:B1.sum=a1:=by simp [B1,h0]
       have hC1s:C1.sum=c1+C1f.sum:=by simp [C1]
       have hc1_3:3≤ c1:=(hC_bd c1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_cons_self c1 _)))).1
       have ha2_3:3≤ a2:=(hB_bd a2 (by rw [hBp_sp];exact mem_add.mpr (Or.inr (mem_cons_self a2 _)))).1
       have hB2f_ge:a1≤ B2f.sum:=by
         have:=single_le_sum (fun _ _ => Nat.zero_le _) u2 hu2;rwa [hu2_eq] at this
       have hB2s:B2.sum=a2+B2f.sum:=by simp [B2]
       have hC2s:C2.sum=c2:=by simp [C2,hC2f_0]
       clear * - h1 hB1s hC1s hbal hc1_3 ha2_3 hB2f_ge hB2s hC2s hB2C2;omega
     have:=hC21 v1 hv1 c2 (mem_cons_self c2 _);clear * - this hv1_lt;omega
   · rcases hC_const_of hC1f_ne hC2f_0 with ⟨c0,hCc⟩
     have hc1_eq:c1=c0:=hCc c1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_cons_self c1 _)))
     have hC1_all : ∀ y ∈ C1,y=c0:=fun y hy => hCc y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))
     have hC1_mul:C1.sum=C1.card * c0:=by
       nth_rw 1 [_m hC1_all];rw [sum_replicate,smul_eq_mul]
     have ha1_eq:a1=C1.card * c0:=by
       have hB1s:B1.sum=a1:=by simp [B1,h0]
       clear * - hB1s hbal hC1_mul;omega
     exact hnd1 c0 (mem_add.mpr (Or.inr (hc1_eq ▸ (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_cons_self c1 _))))))
       ⟨⟨C1.card,by rw [ha1_eq,Nat.mul_comm]⟩,hc1_eq ▸ dvd_refl c0⟩
 have hnot_B2f0:B2f≠ 0:=by
   intro h0
   have hC2f_ne:C2f≠ 0:=by
     intro hC0
     rcases hcards with ⟨_,h2⟩ | ⟨_,h2⟩ <;>
       (simp only [B2,C2,h0,hC0,card_cons,card_zero] at h2;clear * - h2 hp4 hpq;omega)
   rcases exists_mem_of_ne_zero hnot_B1f0 with ⟨u1,hu1⟩;have hu1_eq:u1=a2:=hB21 u1 hu1 a2 (mem_cons_self a2 _)
   by_cases hC1f_0:C1f=0
   · rcases exists_mem_of_ne_zero hC2f_ne with ⟨v2,hv2⟩
     have hv2_lt:v2 < c1:=by
       have h1:=single_le_sum (fun _ _ => Nat.zero_le _) v2 hv2
       have hB2s:B2.sum=a2:=by simp [B2,h0]
       have hC2s:C2.sum=c2+C2f.sum:=by simp [C2]
       have hc2_3:3≤ c2:=(hC_bd c2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr (mem_cons_self c2 _)))).1
       have ha1_3:3≤ a1:=(hB_bd a1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_self a1 _)))).1
       have hB1f_ge:a2≤ B1f.sum:=by
         have:=single_le_sum (fun _ _ => Nat.zero_le _) u1 hu1;rwa [hu1_eq] at this
       have hB1s:B1.sum=a1+B1f.sum:=by simp [B1]
       have hC1s:C1.sum=c1:=by simp [C1,hC1f_0]
       clear * - h1 hB2s hC2s hB2C2 hc2_3 ha1_3 hB1f_ge hB1s hC1s hbal;omega
     have:=hC12 c1 (mem_cons_self c1 _) v2 hv2;clear * - this hv2_lt;omega
   · rcases hC_const_of hC1f_0 hC2f_ne with ⟨c0,hCc⟩
     have hc2_eq:c2=c0:=hCc c2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr (mem_cons_self c2 _)))
     have hC2_all : ∀ y ∈ C2,y=c0:=fun y hy => hCc y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))
     have hC2_mul:C2.sum=C2.card * c0:=by
       nth_rw 1 [_m hC2_all];rw [sum_replicate,smul_eq_mul]
     have ha2_eq:a2=C2.card * c0:=by
       have hB2s:B2.sum=a2:=by simp [B2,h0]
       clear * - hB2s hB2C2 hC2_mul;omega
     exact hnd2 c0 (mem_add.mpr (Or.inr (hc2_eq ▸ (by rw [hCp_sp];exact mem_add.mpr (Or.inr (mem_cons_self c2 _))))))
       ⟨⟨C2.card,by rw [ha2_eq,Nat.mul_comm]⟩,hc2_eq ▸ dvd_refl c0⟩
 rcases hB_const_of hnot_B1f0 hnot_B2f0 with ⟨b0,hBc⟩
 have hnot_C1f0:C1f≠ 0:=by
   intro h0
   have ha1_eq:a1=b0:=hBc a1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_self a1 _)))
   have hB1_all : ∀ x ∈ B1,x=b0:=fun x hx => hBc x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))
   have hB1_mul:B1.sum=B1.card * b0:=by
     nth_rw 1 [_m hB1_all];rw [sum_replicate,smul_eq_mul]
   have hc1_eq:c1=B1.card * b0:=by
     have hC1s:C1.sum=c1:=by simp [C1,h0]
     clear * - hC1s hbal hB1_mul;omega
   exact hnd1 b0 (mem_add.mpr (Or.inl (ha1_eq ▸ (by rw [hBp_sp];exact mem_add.mpr (Or.inl (mem_cons_self a1 _))))))
     ⟨ha1_eq ▸ dvd_refl b0,⟨B1.card,by rw [hc1_eq,Nat.mul_comm]⟩⟩
 have hnot_C2f0:C2f≠ 0:=by
   intro h0
   have ha2_eq:a2=b0:=hBc a2 (by rw [hBp_sp];exact mem_add.mpr (Or.inr (mem_cons_self a2 _)))
   have hB2_all : ∀ x ∈ B2,x=b0:=fun x hx => hBc x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
   have hB2_mul:B2.sum=B2.card * b0:=by
     nth_rw 1 [_m hB2_all];rw [sum_replicate,smul_eq_mul]
   have hc2_eq:c2=B2.card * b0:=by
     have hC2s:C2.sum=c2:=by simp [C2,h0]
     clear * - hC2s hB2C2 hB2_mul;omega
   exact hnd2 b0 (mem_add.mpr (Or.inl (ha2_eq ▸ (by rw [hBp_sp];exact mem_add.mpr (Or.inr (mem_cons_self a2 _))))))
     ⟨ha2_eq ▸ dvd_refl b0,⟨B2.card,by rw [hc2_eq,Nat.mul_comm]⟩⟩
 exact hnot_const ⟨⟨b0,hBc⟩,hC_const_of hnot_C1f0 hnot_C2f0⟩

private lemma ch_H2__aO {d p q s gw gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hk_le:k≤ LbM.card) (hr_le:f1 - 3 - k≤ LcM.card) (hk_f1:k≤ f1 - 3)
   (hL_le:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (a1+_e (LbM.sort (· ≤ ·)) k : ℤ)) :
   _v d p q s B C:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw:=fun x hx =>
   hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLb_coe];exact mem_coe.mpr hx)))
 have hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv:=fun y hy =>
   hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
     (by rw [← hLc_coe];exact mem_coe.mpr hy)))
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | h
   · clear * - hgv3 hgvw;omega
   · have:=(hB_bd x h).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | h
   · clear * - hgv3;omega
   · have:=(hC_bd y h).1;clear * - this;omega
 set r:=f1 - 3 - k
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hmk_cards : ∀ {B1f B2f C1f C2f:Multiset ℕ},
     LbM=B1f+B2f→ LcM=C1f+C2f→ B1f.card=k→ C1f.card=r →
     ((a1::ₘB1f).card+(c1::ₘC1f).card+1=p∧(a2::ₘB2f).card+(c2::ₘC2f).card+1=q) ∨
     ((a1::ₘB1f).card+(c1::ₘC1f).card+1=q∧(a2::ₘB2f).card+(c2::ₘC2f).card+1=p):=by
   intro B1f B2f C1f C2f hBs hCs hBc hCc
   have h1:(a1::ₘB1f).card+(c1::ₘC1f).card+1=f1:=by
     simp only [card_cons,hBc,hCc,r];clear * - hk_f1 hf1_ge4;omega
   have htot:(a1::ₘB1f).card+(c1::ₘC1f).card+1 +
       ((a2::ₘB2f).card+(c2::ₘC2f).card+1)=p+q:=by
     have hB':=congrArg Multiset.card (show B=gw::ₘ((a1::ₘB1f)+(a2::ₘB2f)) by
       rw [hB_eq,hBp_eq,hBs];simp only [← singleton_add];abel)
     have hC':=congrArg Multiset.card (show C=gv::ₘ((c1::ₘC1f)+(c2::ₘC2f)) by
       rw [hC_eq,hCp_eq,hCs];simp only [← singleton_add];abel)
     simp only [card_cons,card_add] at hB' hC' ⊢;clear * - hBC_pq hB' hC';omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 rcases _bS hgv3 hgvw hLb_s hLc_s hLb_bd hLc_bd
   (by rw [hLb_len];exact hk_le) (by rw [hLc_len];exact hr_le) hL_le hU_ge with
   ⟨B1f,B2f,C1f,C2f,hBs,hCs,hBc,hCc,hvd⟩ |
   ⟨hgv_lt,_,B1f,B2f,C1f,C2f,hBs,hCs,hBc,hCc,htwv⟩ |
   ⟨_,hU0,_⟩
 · have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];simp only [← singleton_add];abel
   have hT1_ok:B1=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)).gcd ∉ B1+C1:=by
     right;right
     have hle:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c1 _))) hle hnd1 _
   have hT2_ok:B2=0∨C2=0 ∨
       ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)).gcd ∉ B2+C2:=by
     right;right
     have hle:B2+C2≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     exact _D (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _))) hle hnd2 _
   exact _l hgv3 hgvw (by rw [hB_eq,hBp_sp]) (by rw [hC_eq,hCp_sp])
     hB_sum hC_sum hpq_s (hmk_cards hLb_sp hLc_sp hBc hCc) hB_ge2 hC_ge2
     (by simp only [sum_cons,Nat.cast_add];exact hvd) hT1_ok hT2_ok
 · have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=(c1::ₘC1f)+C2:=by rw [hCp_eq,hLc_sp];dsimp [C2];simp only [← singleton_add];abel
   have hbal:(c1::ₘC1f).sum=B1.sum+(gw - gv):=by
     simp only [B1,sum_cons];clear * - htwv hgv_lt;omega
   by_cases hC1f0:C1f=0
   · subst hC1f0
     exact _bo hgv3 hgv_lt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s
       hBp_sp hCp_sp (hmk_cards hLb_sp hLc_sp hBc hCc) hB_bd hC_bd hnd1
       (mem_cons_self c2 _) hnd2 (by simp at hbal;exact hbal)
   · exact _bO hgv3 hgv_lt hB_eq hC_eq hB_sum hC_sum hpq_s
       hBp_sp hCp_sp (hmk_cards hLb_sp hLc_sp hBc hCc) hB_bd hC_bd
       (mem_cons_self a1 _) hnd1
       (mem_add.mpr (Or.inl (mem_cons_self a2 _)))
       (mem_add.mpr (Or.inr (mem_cons_self c2 _)))
       hnd2 hbal hC1f0 cons_ne_zero cons_ne_zero hgap2
 · rcases _ai (L:=Lb) (k:=k) (by rw [hLb_len];exact hk_le) with ⟨B1f,B2f,hBs,hBc,hB1s⟩
   rcases _ax (L:=Lc) (k:=r) (by rw [hLc_len];exact hr_le) with ⟨C1f,C2f,hCs,hCc,hC1s⟩
   have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBs]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCs]
   set B1:=a1::ₘB1f;set B2:=a2::ₘB2f;set C1:=c1::ₘC1f;set C2:=c2::ₘC2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];simp only [← singleton_add];abel
   have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];simp only [← singleton_add];abel
   have hbal0:C1.sum=B1.sum:=by
     simp only [B1,C1,sum_cons,hB1s,hC1s];clear * - hU0;omega
   by_cases hgv_lt:gv < gw
   ·
     have hbal2:C2.sum=B2.sum+(gw - gv):=by
       have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
       rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal0 hgv_lt;omega
     have hcards_sw:=(hmk_cards hLb_sp hLc_sp hBc hCc).symm.imp And.symm And.symm
     by_cases hC2f0:C2f=0
     · subst hC2f0
       exact _bo hgv3 hgv_lt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s
         (by rw [hBp_sp,add_comm]) (by rw [hCp_sp,add_comm];rfl) hcards_sw hB_bd hC_bd hnd2
         (mem_cons_self c1 _) hnd1
         (by simp only [C2,sum_cons,sum_zero,add_zero] at hbal2;exact hbal2)
     · exact _bO hgv3 hgv_lt hB_eq hC_eq hB_sum hC_sum hpq_s
         (by rw [hBp_sp,add_comm]) (by rw [hCp_sp,add_comm]) hcards_sw hB_bd hC_bd
         (mem_cons_self a2 _) hnd2
         (mem_add.mpr (Or.inl (mem_cons_self a1 _)))
         (mem_add.mpr (Or.inr (mem_cons_self c1 _)))
         hnd1 hbal2 hC2f0 cons_ne_zero cons_ne_zero hgap2
   · have hgw_eq:gw=gv:=by clear * - hgvw hgv_lt;omega
     subst gw
     have hgv4:4≤ gv:=by
       rcases hgap2 with ⟨x,hx,hx_le⟩ | ⟨y,hy,hy_le⟩
       · have:=(hB_bd x hx).1;clear * - this hx_le;omega
       · have:=(hC_bd y hy).1;clear * - this hy_le;omega
     exact ch_H2__bP hgv4 hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s
       hBp_sp hCp_sp (hmk_cards hLb_sp hLc_sp hBc hCc) hB_bd hC_bd hnd1 hnd2 hbal0
       (by rw [← hLb_sp];exact hLb_ne) (by rw [← hLc_sp];exact hLc_ne) hnot_const

private lemma ch_H2__bz {d p q s gw gv a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap_kept:(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb_ne) +
     (LcM.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc_ne) ≤
     gw+gv - 3) :
   _v d p q s B C:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb_pos:0 < Lb.length:=by rw [hLb_len];exact card_pos.mpr hLb_ne
 have hLc_pos:0 < Lc.length:=by rw [hLc_len];exact card_pos.mpr hLc_ne
 have hgap_kept':Lb[0]'hLb_pos+Lc[0]'hLc_pos≤ gw+gv - 3:=hgap_kept
 have hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2):=by
   have hb_mem:Lb[0]'hLb_pos ∈ Bp:=by
     rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem
       (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)))
   have hc_mem:Lc[0]'hLc_pos ∈ Cp:=by
     rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem
       (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)))
   by_cases h:Lb[0]'hLb_pos≤ gw - 2
   · exact Or.inl ⟨_,hb_mem,h⟩
   · exact Or.inr ⟨_,hc_mem,by clear * - hgap_kept' h hgv4 hgvw;omega⟩
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 have hBs:gw+a1+a2+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   rw [hB_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have hCs:gv+c1+c2+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   rw [hC_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hLb3 : ∀ x ∈ LbM,3≤ x:=fun x hx =>
   (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).1
 have hLc3 : ∀ y ∈ LcM,3≤ y:=fun y hy =>
   (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).1

 have hnojump : ∀ (f1 : ℕ),f1=p∨f1=q→ ∀ k,
     f1 - 3 - min (f1 - 3) Lc.length≤ k→ k < min (f1 - 3) Lb.length →
     ¬ ((c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2) →
     -((gv : ℤ) - 2)≤ (c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ):=by
   intro f1 _ k hlo hlt hnotP;have hk_lt_Lb:k < Lb.length:=lt_of_lt_of_le hlt (Nat.min_le_right _ _)
   have hr1_lt_Lc:f1 - 3 - (k+1) < Lc.length:=by clear * - hlo hlt;omega
   have hr_eq:f1 - 3 - k=(f1 - 3 - (k+1))+1:=by clear * - hlt;omega
   have h1:=_w hLb_s hk_lt_Lb;have h2:=_w hLc_s hr1_lt_Lc;rw [← hr_eq] at h2;clear * - h1 h2 hgap_kept' hnotP hgv4 hgvw;omega

 set k_lo:=p - 3 - min (p - 3) Lc.length;set k_hi:=min (p - 3) Lb.length
 have hlo_hi:k_lo≤ k_hi:=by
   dsimp [k_lo,k_hi];clear * - hcard_tot hLb_len hLc_len hp4 hpq;omega
 by_cases hQ_lo : -((gv : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k_lo) : ℤ) - (a1+_e Lb k_lo : ℤ)
 · have hP_hi:(c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (gw : ℤ) - 2 :=
     _bD hp4 hpq hgvw hBs hCs hcard_tot (card_pos.mpr hLb_ne)
       ha1_bd.1 ha2_bd.2 hc1_bd.2 hc2_bd.1 hLb3 hLc3
   rcases _bZ hlo_hi
     (fun k => (c1+_e Lc (p - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
     (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
     hP_hi hQ_lo (hnojump p (Or.inl rfl)) with ⟨k,hk_lo,hk_hi,hLk,hUk⟩
   exact ch_H2__aO (by clear * - hgv4;omega) hgvw hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
     hnd1 hnd2 hnot_const hgap2
     (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
     (by rw [← hLc_len];dsimp [k_lo] at hk_lo;clear * - hk_lo;omega)
     (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
 ·
   have hp3_le_Lc:p - 3≤ LcM.card:=by
     by_contra hlt
     have hkl_pos:LcM.card < p - 3:=by clear * - hlt;omega
     have hklo_eq:k_lo=p - 3 - Lc.length:=by
       dsimp [k_lo];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
     have hr_eq:p - 3 - k_lo=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
     have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (p - 3 - Lc.length) : ℤ) :=
       _aw hp4 hpq (Or.inl rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
     rw [← hklo_eq,← hr_eq] at hU;exact hQ_lo hU
   have hklo0:k_lo=0:=by
     dsimp [k_lo];rw [Nat.min_eq_left (by rw [hLc_len];exact hp3_le_Lc),Nat.sub_self]
   have hqlo:c1+_f Lc (p - 3)+gv - 1≤ a1:=by
     rw [hklo0,Nat.sub_zero] at hQ_lo;have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero] at hQ_lo;clear * - hQ_lo hgv4;omega
   by_cases hLc_eq:LcM.card=p - 3
   ·
     have hLb_eq:LbM.card=q - 3:=by clear * - hcard_tot hLc_eq hp4 hpq;omega
     set k_lo':=q - 3 - min (q - 3) Lc.length;set k_hi':=min (q - 3) Lb.length
     have hkh'_eq:k_hi'=q - 3:=by dsimp [k_hi'];rw [hLb_len,hLb_eq,Nat.min_self]
     have hlo_hi':k_lo'≤ k_hi':=by rw [hkh'_eq];exact Nat.sub_le _ _
     have hP_hi':(c1+_e Lc (q - 3 - k_hi') : ℤ) - (a1+_f Lb k_hi' : ℤ)≤ (gw : ℤ) - 2:=by
       rw [hkh'_eq,Nat.sub_self]
       have hLb3' : ∀ x ∈ Lb,3≤ x:=fun x hx => hLb3 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
       simpa [_e] using _bs (by clear * - hp4 hpq;omega) hgvw
         ha1_bd.1 hc1_bd.2 hLb_s hLb3' (by rw [hLb_len,hLb_eq])
     have hQ_lo' : -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3 - k_lo') : ℤ) - (a1+_e Lb k_lo' : ℤ):=by
       by_cases hq_le:q - 3≤ LcM.card
       · have hklo0':k_lo'=0:=by
           dsimp [k_lo'];rw [Nat.min_eq_left (by rw [hLc_len];exact hq_le),Nat.sub_self]
         rw [hklo0',Nat.sub_zero];have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero]
         exact _bt hp4 hpq hBs hCs hcard_tot (card_pos.mpr hLb_ne)
           ha1_bd.2 ha2_bd.1 hc1_bd.1 hc2_bd.2 hLb3 hLc3 hq_le
       · have hkl_pos:LcM.card < q - 3:=by clear * - hq_le;omega
         have hklo_eq:k_lo'=q - 3 - Lc.length:=by
           dsimp [k_lo'];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
         have hr_eq:q - 3 - k_lo'=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
         have hU : -((gv : ℤ) - 2)≤ (c1+_f Lc Lc.length : ℤ) - (a1+_e Lb (q - 3 - Lc.length) : ℤ) :=
           _aw hp4 hpq (Or.inr rfl) hgvw hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
         rwa [← hklo_eq,← hr_eq] at hU
     rcases _bZ hlo_hi'
       (fun k => (c1+_e Lc (q - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
       (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (q - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
       hP_hi' hQ_lo' (hnojump q (Or.inr rfl)) with ⟨k,hk_lo,hk_hi,hLk,hUk⟩
     exact ch_H2__aO (by clear * - hgv4;omega) hgvw hp4 hpq (Or.inr rfl)
       hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
       hnd1 hnd2 hnot_const hgap2
       (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
       (by rw [← hLc_len];dsimp [k_lo'] at hk_lo;clear * - hk_lo;omega)
       (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
   · exact _aP hgv4 hgvw hp4 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd2 (by clear * - hp3_le_Lc hLc_eq hp4;omega) hqlo

private lemma proof_H2 :
   root_H2:=by
 intro d p q s v B C hv4 hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
   hB4 hC4 hBC_pq hB3 hC3 hvB hvmaxB hvC hvmaxC hnot_const hgap2 hA1
 set Bp:=B.erase v;set Cp:=C.erase v;have hB_eq:B=v::ₘBp:=(cons_erase hvB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ v:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hvmaxB x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmaxC y (mem_of_mem_erase hy)⟩
 have hBp_sort_pos:0 < (Bp.sort (· ≤ ·)).length:=by rw [length_sort];clear * - hBp3;omega
 have hCp_sort_pos:0 < (Cp.sort (· ≤ ·)).length:=by rw [length_sort];clear * - hCp3;omega
 set b_min:=(Bp.sort (· ≤ ·))[0]'hBp_sort_pos
 set c_min:=(Cp.sort (· ≤ ·))[0]'hCp_sort_pos
 have hb_mem:b_min ∈ Bp:=by rw [← sort_eq Bp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hBp_sort_pos)
 have hc_mem:c_min ∈ Cp:=by rw [← sort_eq Cp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hCp_sort_pos)
 have hb_min : ∀ x ∈ Bp,b_min≤ x:=fun x hx => by
   rw [← sort_eq Bp (· ≤ ·)] at hx
   rcases List.mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩
   exact _j (pairwise_sort Bp (· ≤ ·)) (Nat.zero_le i) hi
 have hc_min : ∀ y ∈ Cp,c_min≤ y:=fun y hy => by
   rw [← sort_eq Cp (· ≤ ·)] at hy
   rcases List.mem_iff_getElem.mp (mem_coe.mp hy) with ⟨i,hi,rfl⟩
   exact _j (pairwise_sort Cp (· ≤ ·)) (Nat.zero_le i) hi
 rcases hA1 b_min hb_mem hb_min c_min hc_mem hc_min with ⟨b1,b2,d1,d2,hB_le,hC_le,hnd1',hnd2'⟩;rcases Multiset.le_iff_exists_add.mp hB_le with ⟨RB,hRB⟩;rcases Multiset.le_iff_exists_add.mp hC_le with ⟨RC,hRC⟩;set LbM':=b_min::ₘRB;set LcM':=c_min::ₘRC
 have hBp_eq':Bp=b1::ₘb2::ₘLbM':=by
   have h1:=(cons_erase hb_mem).symm;rw [hRB] at h1;dsimp [LbM'];rw [h1];simp only [← singleton_add];abel
 have hCp_eq':Cp=d1::ₘd2::ₘLcM':=by
   have h1:=(cons_erase hc_mem).symm;rw [hRC] at h1;dsimp [LcM'];rw [h1];simp only [← singleton_add];abel
 have hLb'_ne:LbM'≠ 0:=cons_ne_zero;have hLc'_ne:LcM'≠ 0:=cons_ne_zero
 have hgap_kept:(LbM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb'_ne) +
     (LcM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc'_ne)≤ v+v - 3:=by
   have hLb0_le:(LbM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLb'_ne)≤ b_min:=by
     have hmem:b_min ∈ LbM'.sort (· ≤ ·):=by rw [← mem_coe,sort_eq];exact mem_cons_self _ _
     rcases List.mem_iff_getElem.mp hmem with ⟨i,hi,hi_eq⟩
     rw [← hi_eq];exact _j (pairwise_sort LbM' (· ≤ ·)) (Nat.zero_le i) hi
   have hLc0_le:(LcM'.sort (· ≤ ·))[0]'(by rw [length_sort];exact card_pos.mpr hLc'_ne)≤ c_min:=by
     have hmem:c_min ∈ LcM'.sort (· ≤ ·):=by rw [← mem_coe,sort_eq];exact mem_cons_self _ _
     rcases List.mem_iff_getElem.mp hmem with ⟨i,hi,hi_eq⟩
     rw [← hi_eq];exact _j (pairwise_sort LcM' (· ≤ ·)) (Nat.zero_le i) hi
   have hb_le_gv1:b_min≤ v - 1:=by
     by_contra hgt
     have hball : ∀ x ∈ B,v ∣ x:=fun x hx => by
       rw [hB_eq] at hx;rcases mem_cons.mp hx with hx_eq | hx
       · rw [hx_eq]
       · have h1:=hb_min x hx;have h2:=(hB_bd x hx).2
         rw [show x=v by clear * - h1 h2 hgt;omega]
     have hd:=Multiset.dvd_gcd.mpr hball;rw [hB_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hv4;omega
   have hc_le_gv1:c_min≤ v - 1:=by
     by_contra hgt
     have hcall : ∀ y ∈ C,v ∣ y:=fun y hy => by
       rw [hC_eq] at hy;rcases mem_cons.mp hy with hy_eq | hy
       · rw [hy_eq]
       · have h1:=hc_min y hy;have h2:=(hC_bd y hy).2
         rw [show y=v by clear * - h1 h2 hgt;omega]
     have hd:=Multiset.dvd_gcd.mpr hcall;rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hv4;omega
   rcases hgap2 with ⟨x,hx,hle⟩ | ⟨y,hy,hle⟩
   · have h1:=le_trans (hb_min x hx) hle;clear * - hLb0_le hLc0_le h1 hc_le_gv1 hv4;omega
   · have h1:=le_trans (hc_min y hy) hle;clear * - hLb0_le hLc0_le h1 hb_le_gv1 hv4;omega
 change _v d p q s B C
 exact ch_H2__bz hv4 le_rfl hp4 hpq hB_eq hC_eq hBp_eq' hCp_eq'
   hB_sum hC_sum hpq_s hBC_pq hLb'_ne hLc'_ne hB_bd hC_bd hnd1' hnd2' hnot_const hgap_kept

private lemma ch_H3__cl {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_s,hx],by rw [_s,hz],
   by rw [_s,hy],?_,?_⟩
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

private lemma ch_H3__b7 {d p q s : ℕ} {B C:Multiset ℕ}
   (hr:_v d p q s C B):_v d p q s B C :=
 ch_H3__cl hr

private lemma ch_H3__aZ {d p q s_rem v : ℕ} {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hv4:4≤ v)
   (hB_eq:B=v::ₘBp) (hC_eq:C=v::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ v) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v)
   (hdiff:C1.sum=B1.sum+(v - 1))
   (hC1_2:2≤ C1.card) (hB2_2:2≤ B2.card)
   (hswap:(v ∈ B1∧v - 2 ∈ B2∧v ∈ C1)∨(v - 1 ∈ B1∧v - 2 ∈ B2∧v - 1 ∈ C1)) :
   _v d p q s_rem B C:=by
 have hB1_3 : ∀ x ∈ B1,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).1
 have hB2_3 : ∀ x ∈ B2,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))).1
 have hC1_3 : ∀ y ∈ C1,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).1
 have hC2_3 : ∀ y ∈ C2,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).1
 have hB2C2:B2.sum=C2.sum+(v - 1):=by
   have hb:=congrArg Multiset.sum (show B=v::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=v::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff hv4;omega
 have hgo : ∀ (t : ℕ),3≤ t→ t≤ v→ t ∈ B1→ v - 2 ∈ B2→ t ∈ C1 →
     (t=v∨t=v - 1)→ _v d p q s_rem B C:=by
   intro t ht3 htv htB1 hv2B2 htC1 ht_cases;set B1':=(v - 2)::ₘB1.erase t;set B2':=B2.erase (v - 2);set C1':=C1.erase t;have hB1_c:B1=t::ₘB1.erase t:=(cons_erase htB1).symm;have hB2_c:B2=(v - 2)::ₘB2':=(cons_erase hv2B2).symm;have hC1_c:C1=t::ₘC1':=(cons_erase htC1).symm
   have hB1'_s:B1'.sum+t=B1.sum+(v - 2):=by
     have:=congrArg Multiset.sum hB1_c;simp only [B1',sum_cons] at this ⊢;clear * - this;omega
   have hB2'_s:B2'.sum+(v - 2)=B2.sum:=by
     have:=congrArg Multiset.sum hB2_c;rw [sum_cons] at this;clear * - this;omega
   have hC1'_s:C1'.sum+t=C1.sum:=by
     have:=congrArg Multiset.sum hC1_c;rw [sum_cons] at this;clear * - this;omega
   have hB1'_card:B1'.card=B1.card:=by
     have:=congrArg Multiset.card hB1_c;simp only [B1',card_cons] at this ⊢;clear * - this;omega
   have hB2'_card:B2'.card+1=B2.card:=by
     have:=congrArg Multiset.card hB2_c;rw [card_cons] at this;clear * - this;omega
   have hC1'_card:C1'.card+1=C1.card:=by
     have:=congrArg Multiset.card hC1_c;rw [card_cons] at this;clear * - this;omega
   have hC1'_ne:C1'≠ 0:=by intro h0;rw [h0,card_zero] at hC1'_card;clear * - hC1'_card hC1_2;omega
   have hB2'_ne:B2'≠ 0:=by intro h0;rw [h0,card_zero] at hB2'_card;clear * - hB2'_card hB2_2;omega
   have hB1'_3 : ∀ x ∈ B1',3≤ x:=fun x hx => by
     rcases mem_cons.mp hx with rfl | h
     · exact hB2_3 (v - 2) hv2B2
     · exact hB1_3 x (mem_of_mem_erase h)
   have hB2'_3 : ∀ x ∈ B2',3≤ x:=fun x hx => hB2_3 x (mem_of_mem_erase hx);have hC1'_3 : ∀ y ∈ C1',3≤ y:=fun y hy => hC1_3 y (mem_of_mem_erase hy)
   have hT1_s:1+B1'.sum=C1'.sum:=by
     rcases ht_cases with rfl | rfl <;> (clear * - hB1'_s hC1'_s hdiff hv4;omega)
   have hT2_s:1+C2.sum=B2'.sum:=by clear * - hB2'_s hB2C2 hv4;omega
   have ht1:_h C1'.sum (1::ₘB1') C1':=by
     refine _aH le_rfl hC1'_ne (fun u hu => ?_) hT1_s rfl;rcases mem_add.mp hu with h | h
     · have:=hB1'_3 u h;clear * - this;omega
     · have:=hC1'_3 u h;clear * - this;omega
   have ht2:_h B2'.sum B2' (1::ₘC2):=by
     apply _Q;refine _aH le_rfl hB2'_ne (fun u hu => ?_) hT2_s rfl;rcases mem_add.mp hu with h | h
     · have:=hC2_3 u h;clear * - this;omega
     · have:=hB2'_3 u h;clear * - this;omega
   have hB_eq':B=((v - 1)+1)::ₘt::ₘ(B1'+B2'):=by
     rw [show (v - 1)+1=v by clear * - hv4;omega,hB_eq,hBp_sp,hB1_c,hB2_c]
     dsimp [B1'];simp only [← singleton_add];abel
   have hC_eq':C=t::ₘ((v - 1)+1)::ₘ(C1'+C2):=by
     rw [show (v - 1)+1=v by clear * - hv4;omega,hC_eq,hCp_sp,hC1_c]
     simp only [← singleton_add];abel
   have hd_eq:(v - 1)+t+C1'.sum+B2'.sum=d:=by
     have hb:=congrArg Multiset.sum hB_eq';rw [hB_sum,sum_cons,sum_cons,sum_add] at hb;clear * - hb hT1_s;omega
   have hd1_ge:B1'.card+C1'.card≤ C1'.sum:=by
     have hgb:3 * B1'.card≤ B1'.sum:=_b hB1'_3;have hgc:3 * C1'.card≤ C1'.sum:=_b hC1'_3;clear * - hgb hgc hT1_s;omega
   have hd2_ge:B2'.card+C2.card≤ B2'.sum:=by
     have hgb:3 * B2'.card≤ B2'.sum:=_b hB2'_3;have hgc:3 * C2.card≤ C2.sum:=_b hC2_3;clear * - hgb hgc hT2_s;omega
   have hsum0:(v - 1)+t=t+(v - 1):=Nat.add_comm _ _;rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact _cp (by clear * - hv4;omega) (by clear * - ht3;omega)
       (by clear * - ht3;omega) (by clear * - hv4;omega) hsum0 hB_eq' hC_eq' hd_eq hpq_s
       (by clear * - h1 hB1'_card hC1'_card;omega) (by clear * - h2 hB2'_card;omega)
       hd1_ge hd2_ge ht1 ht2
   · exact _bw (_cp (by clear * - hv4;omega) (by clear * - ht3;omega)
       (by clear * - ht3;omega) (by clear * - hv4;omega) hsum0 hB_eq' hC_eq' hd_eq
       (by clear * - hpq_s;omega) (by clear * - h1 hB1'_card hC1'_card;omega)
       (by clear * - h2 hB2'_card;omega) hd1_ge hd2_ge ht1 ht2)
 rcases hswap with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
 · exact hgo v (by clear * - hv4;omega) le_rfl h1 h2 h3 (Or.inl rfl)
 · exact hgo (v - 1) (by clear * - hv4;omega) (by clear * - hv4;omega) h1 h2 h3 (Or.inr rfl)

private lemma ch_H3__c6 {d p q s gw gv f1 a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hLb_ne:LbM≠ 0) (hLc_ne:LcM≠ 0)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hgap2:(∃ x ∈ Bp,x≤ gw - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hP_hi:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) (LbM.sort (· ≤ ·)).length) : ℤ) -
     (a1+_f (LbM.sort (· ≤ ·)) (min (f1 - 3) (LbM.sort (· ≤ ·)).length) : ℤ)≤ (gw : ℤ) - 2)
   (hQ_lo : -((gv : ℤ) - 2) ≤
     (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (f1 - 3 - min (f1 - 3) (LcM.sort (· ≤ ·)).length)) : ℤ) -
     (a1+_e (LbM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) (LcM.sort (· ≤ ·)).length) : ℤ)) :
   _v d p q s B C ∨
   ∃ k,f1 - 3 - min (f1 - 3) LcM.card≤ k∧k < min (f1 - 3) LbM.card ∧
     (gw : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ) ∧
     (c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
       -((gv : ℤ) - 1):=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=gw::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=gv::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 set k_lo:=f1 - 3 - min (f1 - 3) Lc.length;set k_hi:=min (f1 - 3) Lb.length
 have hlo_hi:k_lo≤ k_hi:=by
   dsimp [k_lo,k_hi];rcases hf1 with rfl | rfl <;> (clear * - hcard_tot hLb_len hLc_len hp4 hpq;omega)
 rcases _ch hlo_hi
   (fun k => (c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)≤ (gw : ℤ) - 2)
   (fun k => -((gv : ℤ) - 2)≤ (c1+_f Lc (f1 - 3 - k) : ℤ) - (a1+_e Lb k : ℤ))
   hP_hi hQ_lo with ⟨k,hk_lo,hk_hi,hLk,hUk⟩ | ⟨k,hk_lo,hk_lt,hnotP,hnotQ⟩
 · left
   exact ch_H2__aO (by clear * - hgv4;omega) hgvw hp4 hpq hf1
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
     hnd1 hnd2 hnot_const hgap2
     (by rw [← hLb_len];exact le_trans hk_hi (Nat.min_le_right _ _))
     (by rw [← hLc_len];dsimp [k_lo] at hk_lo;clear * - hk_lo;omega)
     (le_trans hk_hi (Nat.min_le_left _ _)) hLk hUk
 · right
   refine ⟨k,by rw [← hLc_len];exact hk_lo,by rw [← hLb_len];exact hk_lt,
     by clear * - hnotP;omega,by clear * - hnotQ;omega⟩

private lemma ch_H3__aM {M A B:Multiset ℕ} {m : ℕ}
   (hsp:M=A+B) (hB:B=((M.sort (· ≤ ·)).take m:List ℕ)) :
   A=((M.sort (· ≤ ·)).drop m:List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have h1:(L:Multiset ℕ)=((L.take m:List ℕ):Multiset ℕ)+((L.drop m:List ℕ):Multiset ℕ):=by
   rw [coe_add,take_append_drop]
 have hL:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 have h2:A+((L.take m:List ℕ):Multiset ℕ) =
     ((L.drop m:List ℕ):Multiset ℕ)+((L.take m:List ℕ):Multiset ℕ):=by
   calc A+((L.take m:List ℕ):Multiset ℕ)=M:=by rw [hsp,hB]
     _=(L:Multiset ℕ):=hL.symm
     _=((L.take m:List ℕ):Multiset ℕ)+((L.drop m:List ℕ):Multiset ℕ):=h1
     _=((L.drop m:List ℕ):Multiset ℕ)+((L.take m:List ℕ):Multiset ℕ):=add_comm _ _
 exact add_right_cancel h2

private lemma ch_H3__Q {M:Multiset ℕ} {v : ℕ} (hv4:4≤ v)
   (hge3 : ∀ u ∈ M,3≤ u):_G M (v - 2) v:=by
 intro g hgM ⟨hd1,hd2⟩;have hg3:=hge3 g hgM;have hd:=Nat.dvd_sub hd2 hd1
 rw [show v - (v - 2)=2 by clear * - hv4;omega] at hd
 have:=Nat.le_of_dvd (by decide:0 < 2) hd;clear * - this hg3;omega

private lemma ch_H3__an {M:Multiset ℕ} {a b : ℕ} (h:_G M a b):_G M b a :=
 fun g hg ⟨h1,h2⟩ => h g hg ⟨h2,h1⟩

private lemma ch_H3__aI {Bp Cp:Multiset ℕ} {a b : ℕ}
   (h:_G (Bp+Cp) a b):_G (Cp+Bp) a b:=by
 rwa [add_comm]

private lemma ch_H3__ci {Bp Cp:Multiset ℕ} (h:_bx Cp Bp):_bx Bp Cp:=by
 intro b_min hb hbmin c_min hc hcmin;rcases h c_min hc hcmin b_min hb hbmin with ⟨d1,d2,b1,b2,hd,hb',h1,h2⟩;exact ⟨b1,b2,d1,d2,hb',hd,ch_H3__an (ch_H3__aI h1),ch_H3__an (ch_H3__aI h2)⟩

private lemma ch_H3__b4 {M:Multiset ℕ} {x y : ℕ}
   (hx:x ∈ M) (hy:y ∈ M.erase x):x::ₘy::ₘ0≤ M:=by
 rw [← cons_erase hx];exact _B hy

private lemma ch_H3__ba {M:Multiset ℕ} {v r : ℕ}
   (hv4:4≤ v) (hr1:1≤ r) (hr:r≤ M.card)
   (hbd : ∀ x ∈ M,v - 1≤ x∧x≤ v)
   (hstep:_e (M.sort (· ≤ ·)) r=(v - 2)+_f (M.sort (· ≤ ·)) (r - 1)) :
   2≤ r∧v ∈ M∧(v - 1)::ₘ(v - 1)::ₘ0≤ M:=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 have hsort:L.Pairwise (· ≤ ·):=pairwise_sort M (· ≤ ·)
 have hL_bd : ∀ x ∈ L,v - 1≤ x∧x≤ v:=fun x hx => hbd x (by rw [← hcoe];exact mem_coe.mpr hx)
 have hpos:0 < L.length:=by clear * - hr1 hr hlen;omega
 have hr2:2≤ r:=by
   by_contra hlt
   have hr_eq:r=1:=by clear * - hr1 hlt;omega
   subst hr_eq;have hstep1:_e L 1=v - 2+_f L 0:=hstep
   have h1:_e L 1=L[0]'hpos:=by
     unfold _e;rw [show (1 : ℕ)=0+1 from rfl,List.take_succ_eq_append_getElem hpos];simp
   have h0:_f L 0=0:=by unfold _f;simp
   have hbd0:=hL_bd L[0] (getElem_mem hpos);clear * - hstep1 h1 h0 hbd0 hv4;omega
 have hv_mem:v ∈ M:=by
   by_contra hnv
   have hall : ∀ x ∈ L,x=v - 1:=fun x hx => by
     have hb:=hL_bd x hx
     have hne:x≠ v:=fun heq => hnv (by rw [← hcoe,← heq];exact mem_coe.mpr hx)
     clear * - hb hne;omega
   have hstep':_e L r=v - 2+_f L (r - 1):=hstep
   rw [_aS hall (by rw [hlen];exact hr),
       _aR hall (by rw [hlen];clear * - hr1 hr;omega)] at hstep'
   have hr_eq:r * (v - 1)=(r - 1) * (v - 1)+(v - 1):=by
     rw [← add_one_mul,show r - 1+1=r by clear * - hr1;omega]
   clear * - hstep' hr_eq hv4;omega
 have h0_eq:L[0]'hpos=v - 1:=by
   by_contra hne
   have h0v:L[0]'hpos=v:=by have:=hL_bd L[0] (getElem_mem hpos);clear * - this hne;omega
   have hall : ∀ x ∈ L,x=v:=_C hsort hpos h0v (fun x hx => (hL_bd x hx).2);have hstep':_e L r=v - 2+_f L (r - 1):=hstep
   rw [_aS hall (by rw [hlen];exact hr),
       _aR hall (by rw [hlen];clear * - hr1 hr;omega)] at hstep'
   have hr_eq:r * v=(r - 1) * v+v:=by
     rw [← add_one_mul,show r - 1+1=r by clear * - hr1;omega]
   clear * - hstep' hr_eq hv4;omega
 have h1_lt:1 < L.length:=by clear * - hr2 hr hlen;omega
 have h1_eq:L[1]'h1_lt=v - 1:=by
   by_contra hne
   have h1v:L[1]'h1_lt=v:=by have:=hL_bd L[1] (getElem_mem h1_lt);clear * - this hne;omega
   have htail_v : ∀ i (hi:i < L.length),1≤ i→ L[i]'hi=v:=fun i hi hi1 => by
     have h1:=_j hsort hi1 hi;have h2:=(hL_bd L[i] (getElem_mem hi)).2;clear * - h1 h2 h1v;omega
   have hdrop : ∀ x ∈ L.drop (L.length - (r - 1)),x=v:=fun x hx => by
     rcases mem_iff_getElem.mp hx with ⟨j,hj,rfl⟩;rw [getElem_drop]
     have hidx:L.length - (r - 1)+j < L.length:=by
       rw [length_drop] at hj;clear * - hj hr1 hr hlen;omega
     exact htail_v _ hidx (by clear * - hr2 hr hlen;omega)
   have hmax:_f L (r - 1)=(r - 1) * v:=by
     unfold _f
     have hlen_d:(L.drop (L.length - (r - 1))).length=r - 1:=by
       rw [length_drop];clear * - hr1 hr hlen;omega
     have:L.drop (L.length - (r - 1))=List.replicate (r - 1) v :=
       List.eq_replicate_iff.mpr ⟨hlen_d,hdrop⟩
     rw [this,List.sum_replicate,smul_eq_mul]
   have htake:(L.take r).drop 1=List.replicate (r - 1) v:=by
     apply List.eq_replicate_iff.mpr
     refine ⟨by rw [length_drop,length_take];clear * - hr1 hr hlen;omega,fun x hx => ?_⟩
     rcases mem_iff_getElem.mp hx with ⟨j,hj,rfl⟩;rw [getElem_drop,getElem_take]
     have hidx:1+j < L.length:=by
       rw [length_drop,length_take] at hj;clear * - hj hr1 hr hlen;omega
     exact htail_v _ hidx (by omega)
   have hmin:_e L r=(v - 1)+(r - 1) * v:=by
     unfold _e
     have hne_t:L.take r≠ []:=by
       intro h0;have:=congrArg List.length h0;rw [length_take,List.length_nil] at this;clear * - this hr1 hr hlen;omega
     rcases List.exists_cons_of_ne_nil hne_t with ⟨hd,tl,hcons⟩
     have hhd:hd=L[0]'hpos:=by
       have hlen_t:0 < (L.take r).length:=List.length_pos_of_ne_nil hne_t
       have h1:(L.take r)[0]'hlen_t=hd:=by simp [hcons]
       have h2:(L.take r)[0]'hlen_t=L[0]'hpos:=getElem_take;exact h1.symm.trans h2
     have htl:tl=(L.take r).drop 1:=by simp [hcons]
     rw [hcons,List.sum_cons,hhd,h0_eq,htl,htake,List.sum_replicate,smul_eq_mul]
   clear * - hstep hmin hmax hv4;omega
 have hpair:(v - 1)::ₘ(v - 1)::ₘ0≤ M:=by
   rw [← hcoe]
   have hcons:L=L[0]'hpos :: L[1]'h1_lt :: L.drop 2:=by
     match L,hpos,h1_lt with
     | a :: b :: tl,_,_ => rfl
   rw [hcons,h0_eq,h1_eq];change (v - 1)::ₘ(v - 1)::ₘ0≤ (v - 1)::ₘ(v - 1)::ₘ(L.drop 2:Multiset ℕ);rw [Multiset.cons_le_cons_iff,Multiset.cons_le_cons_iff];exact zero_le _
 exact ⟨hr2,hv_mem,hpair⟩

private lemma ch_H3__au {S:Multiset ℕ} {a : ℕ}
   (h : ∀ x ∈ S,x=a∨x=a+1) :
   S.sum=S.card * a+S.count (a+1)∧S.sum+S.count a=S.card * (a+1):=by
 induction S using Multiset.induction with
 | empty => simp
 | cons x S ih =>
   have hS : ∀ u ∈ S,u=a∨u=a+1:=fun u hu => h u (mem_cons_of_mem hu);rcases ih hS with ⟨ih1,ih2⟩;rcases h x (mem_cons_self x S) with hx | hx
   · rw [hx]
     have hne:a+1≠ a:=by omega
     simp only [sum_cons,card_cons,count_cons_self,
       Multiset.count_cons_of_ne hne]
     have h1:(S.card+1) * a=S.card * a+a:=by ring
     have h2:(S.card+1) * (a+1)=S.card * (a+1)+(a+1):=by ring
     constructor <;> (clear * - ih1 ih2 h1 h2;omega)
   · rw [hx]
     have hne:a≠ a+1:=by omega
     simp only [sum_cons,card_cons,count_cons_self,
       Multiset.count_cons_of_ne hne]
     have h1:(S.card+1) * a=S.card * a+a:=by ring
     have h2:(S.card+1) * (a+1)=S.card * (a+1)+(a+1):=by ring
     constructor <;> (clear * - ih1 ih2 h1 h2;omega)

private lemma ch_H3__w {S:Multiset ℕ} {x : ℕ}
   (h:2≤ S.count x):x::ₘx::ₘ0≤ S:=by
 rw [Multiset.le_iff_count];intro y
 by_cases hy:y=x
 · subst hy;simp;omega
 · rw [Multiset.count_cons_of_ne hy,Multiset.count_cons_of_ne hy,Multiset.count_zero];omega

private lemma ch_H3__b0 {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ))
   (hU_eq:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in_LbM:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in_LcM:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_bd:3≤ b0∧b0≤ gv:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hc0_in_LcM))
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · have:=(hB_bd u h).1;clear * - this;omega
   · have:=(hC_bd u h).1;clear * - this;omega
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_eq
 have hb0c0:2 * gv - 1≤ b0+c0:=by clear * - hL_eq hU_eq hstepB hstepC;omega
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gv : ℤ)+(0 : ℤ):=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];clear * - hL_eq;omega
 have hcloseL:=_ac (s:=0) hgv4 le_rfl (by omega) (by omega)
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
 have hc1_in_C1L':c1 ∈ C1L.erase c0:=by
   have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
   rw [h1,erase_cons_head];exact mem_cons_self c1 _
 have ha2_in_B2L':a2 ∈ B2L.erase b0:=by
   have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
   rw [h1,erase_cons_head];exact mem_cons_self a2 _
 by_cases hc0_lt:c0=gv - 1
 ·
   have hb0_eq:b0=gv:=by clear * - hb0c0 hc0_lt hb0_bd;omega
   have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
     rw [← hLb_coe] at hx
     exact _C hLb_s hLb_pos hb0_eq
       (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
       x (mem_coe.mp hx)
   have hT1L : ∃ z1 ∈ C1L,(z1 : ℤ)≤ (gv : ℤ)+(0 : ℤ) - 1∧C1L.erase z1≠ 0 ∧
       ((gv : ℤ)+(0 : ℤ) - (z1 : ℤ)≤ 2∨c1 ∈ C1L.erase z1 ∨ ∃ m ∈ B1L+C1L.erase z1,(m : ℤ)=(gv : ℤ)+(0 : ℤ)) :=
     ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_lt hgv4;omega,
       _a hc1_in_C1L',Or.inr (Or.inl hc1_in_C1L')⟩
   by_cases ha2_lt:a2 < gv
   · left;refine hcloseL hT1L (Or.inl ⟨a2,mem_cons_self a2 _,by clear * - ha2_lt;omega,
       by rw [erase_cons_head];exact _a hb0_B2L,
       Or.inr (Or.inr ⟨b0,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
         by clear * - hb0_eq;omega⟩)⟩)

   have ha2_eq:a2=gv:=by clear * - ha2_bd ha2_lt;omega
   have ha1_lt:a1 < gv:=by
     by_contra hge
     have ha1_eq:a1=gv:=by clear * - ha1_bd hge;omega
     have hd:gv ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
       rw [hB_eq,hBp_eq] at hx;rcases mem_cons.mp hx with hx_eq | hx
       · rw [hx_eq]
       · rcases mem_cons.mp hx with hx_eq | hx
         · rw [hx_eq,ha1_eq]
         · rcases mem_cons.mp hx with hx_eq | hx
           · rw [hx_eq,ha2_eq]
           · rw [hLb_all x hx])
     rw [hB_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
   have hB2C2:B2L.sum=C2L.sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L;omega
   have hB2L_all : ∀ x ∈ B2L,x=gv:=fun x hx => by
     rcases mem_cons.mp hx with rfl | hx
     · exact ha2_eq
     · exact hLb_all x (by rw [hLb_spL];exact mem_add.mpr (Or.inr hx))
   have hB2_mul:B2L.sum=B2L.card * gv:=by
     nth_rw 1 [_m hB2L_all];rw [sum_replicate,smul_eq_mul]
   have hc2_lt:c2 < gv:=by
     by_contra hge
     have hc2_eq:c2=gv:=by clear * - hc2_bd hge;omega
     exact hnd2 gv (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_of_mem (ha2_eq ▸ mem_cons_self a2 _))))
       ⟨ha2_eq ▸ dvd_refl gv,hc2_eq ▸ dvd_refl gv⟩
   have hLc_ge : ∀ y ∈ LcM,gv - 1≤ y:=fun y hy => by
     rw [← hLc_coe] at hy;rcases mem_iff_getElem.mp (mem_coe.mp hy) with ⟨i,hi,rfl⟩;have:=_j hLc_s (Nat.zero_le i) hi;clear * - this hc0_lt;omega
   have hC2Lf_2 : ∀ y ∈ C2Lf,y=gv - 1∨y=gv:=fun y hy => by
     have hyM:y ∈ LcM:=by rw [hLc_spL];exact mem_add.mpr (Or.inr hy)
     have h1:=hLc_ge y hyM
     have h2:=(hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hyM))).2
     clear * - h1 h2;omega
   have hC2f_sum:C2Lf.sum+C2Lf.count (gv - 1)=C2Lf.card * gv:=by
     have h1:=(ch_H3__au (a:=gv - 1) (by
       intro y hy;rw [show gv - 1+1=gv by clear * - hgv4;omega];exact hC2Lf_2 y hy)).2
     rwa [show gv - 1+1=gv by clear * - hgv4;omega] at h1

   by_cases hc2_eq:c2=gv - 1
   · right
     have hC2L_2 : ∀ y ∈ C2L,y=gv - 1∨y=gv:=fun y hy => by
       rcases mem_cons.mp hy with rfl | hy
       · exact Or.inl hc2_eq
       · exact hC2Lf_2 y hy
     have hC2L_sum:C2L.sum+C2L.count (gv - 1)=C2L.card * gv:=by
       have h1:=(ch_H3__au (a:=gv - 1) (by
         intro y hy;rw [show gv - 1+1=gv by clear * - hgv4;omega];exact hC2L_2 y hy)).2
       rwa [show gv - 1+1=gv by clear * - hgv4;omega] at h1
     have hd_C2:gv ∣ C2L.sum:=by
       have h1:gv ∣ B2L.sum:=⟨B2L.card,by rw [hB2_mul,Nat.mul_comm]⟩
       have h2:=Nat.dvd_sub h1 (dvd_refl gv)
       rwa [show B2L.sum - gv=C2L.sum by clear * - hB2C2;omega] at h2
     have hd_cnt:gv ∣ C2L.count (gv - 1):=by
       have h1:gv ∣ C2L.card * gv:=⟨C2L.card,Nat.mul_comm _ _⟩;have h2:=Nat.dvd_sub h1 hd_C2
       rwa [show C2L.card * gv - C2L.sum=C2L.count (gv - 1) by clear * - hC2L_sum;omega] at h2
     have hcnt_pos:0 < C2L.count (gv - 1):=Multiset.count_pos.mpr (hc2_eq ▸ mem_cons_self c2 _);have hcnt_ge:gv≤ C2L.count (gv - 1):=Nat.le_of_dvd hcnt_pos hd_cnt
     have hCp_cnt:3≤ Cp.count (gv - 1):=by
       rw [hCp_L,count_add];clear * - hcnt_ge hgv4;omega
     intro b_min hb hbmin c_min hc hcmin
     have hb_a1:b_min=a1:=by
       have hle:=hbmin a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · rfl
       · rcases mem_cons.mp hb with rfl | hb
         · clear * - hle ha1_lt ha2_eq;omega
         · have:=hLb_all b_min hb;clear * - this hle ha1_lt;omega
     have hBpair:gv::ₘgv::ₘ0≤ Bp.erase b_min:=by
       rw [hBp_eq,hb_a1,ha2_eq,erase_cons_head];exact _B (hb0_eq ▸ hb0_in_LbM)
     have hCpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Cp.erase c_min:=by
       apply ch_H3__w
       have hsub:Cp.count (gv - 1) - 1≤ (Cp.erase c_min).count (gv - 1):=by
         by_cases h:c_min=gv - 1
         · rw [h,Multiset.count_erase_self]
         · rw [Multiset.count_erase_of_ne (Ne.symm h)];omega
       clear * - hCp_cnt hsub;omega
     exact ⟨gv,gv,gv - 1,gv - 1,hBpair,hCpair,
       ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2),
       ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2)⟩
   ·
     left
     rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
       ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
     rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
       ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
     have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
     have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
     set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
     have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
     have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
     have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
         (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
       have h1:B1U.card+C1U.card+1=f1:=by
         simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
       have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
         have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
       rcases hf1 with rfl | rfl
       · right;exact ⟨by clear * - h1 htot;omega,h1⟩
       · left;exact ⟨by clear * - h1 htot;omega,h1⟩
     have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
       have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
       have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
       have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
       rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;clear * - hb hc hU_eq;omega
     have ha1_in_B1U':a1 ∈ B1U.erase b0:=by
       have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
       rw [h1,erase_cons_head];exact mem_cons_self a1 _
     exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega)
       hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
       (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
       (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U
       ⟨c2,mem_cons_self c2 _,by clear * - hc2_lt hc2_eq;omega,
         by rw [erase_cons_head];exact _a hc0_C2U,
         Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
           by clear * - hc0_lt hgv4;omega⟩)⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hb0_eq;omega,
         Or.inr (Or.inr (Or.inl ha1_in_B1U'))⟩)
 ·
   have hc0_eq:c0=gv:=by clear * - hb0c0 hc0_lt hc0_bd hb0_bd;omega
   have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
     rw [← hLc_coe] at hy
     exact _C hLc_s hLc_pos hc0_eq
       (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
       y (mem_coe.mp hy)
   by_cases hb0_eq:b0=gv
   ·
     exfalso
     have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hb0_eq
       (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
     have hLc_all' : ∀ y ∈ Lc,y=gv:=fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)
     have hL_eq':(c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ):=hL_eq
     rw [_aS hLc_all' hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hL_eq'
     push_cast at hL_eq'
     have hca:c1=a1:=by
       have hd:(gv : ℤ) ∣ ((c1 : ℤ) - (a1 : ℤ)):=⟨(1+(k : ℤ) - (r : ℤ)),by nlinarith only [hL_eq']⟩
       by_cases hle:a1≤ c1
       · have hd':gv ∣ (c1 - a1):=Int.ofNat_dvd.mp (by rwa [show ((c1 - a1 : ℕ) : ℤ)=(c1 : ℤ) - (a1 : ℤ) by omega])
         by_cases h0:c1 - a1=0
         · clear * - hle h0;omega
         · have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
       · have hd':gv ∣ (a1 - c1):=Int.ofNat_dvd.mp (by
           have:=dvd_neg.mpr hd;rwa [show ((a1 - c1 : ℕ) : ℤ) = -((c1 : ℤ) - (a1 : ℤ)) by omega])
         have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
     exact hnd1 a1 (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_self a1 _)))
       ⟨dvd_refl a1,hca ▸ dvd_refl a1⟩
   ·
     have hb0_m1:b0=gv - 1:=by clear * - hb0c0 hc0_eq hb0_eq hb0_bd;omega
     have hT2L : ∃ y2 ∈ B2L,(y2 : ℤ)≤ (gv : ℤ)+(0 : ℤ) - 1∧B2L.erase y2≠ 0 ∧
         ((gv : ℤ)+(0 : ℤ) - (y2 : ℤ)≤ 2∨a2 ∈ B2L.erase y2 ∨ ∃ m ∈ B2L.erase y2+C2L,(m : ℤ)=(gv : ℤ)+(0 : ℤ)) :=
       ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_m1 hgv4;omega,
         _a ha2_in_B2L',Or.inr (Or.inl ha2_in_B2L')⟩
     by_cases hc1_lt:c1 < gv
     · left;exact hcloseL ⟨c1,mem_cons_self c1 _,by clear * - hc1_lt;omega,
         by rw [erase_cons_head];exact _a hc0_C1L,
         Or.inr (Or.inr ⟨c0,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
           by clear * - hc0_eq;omega⟩)⟩ (Or.inl hT2L)

     have hc1_eq:c1=gv:=by clear * - hc1_bd hc1_lt;omega
     have ha1_lt:a1 < gv:=by
       by_contra hge
       have ha1_eq:a1=gv:=by clear * - ha1_bd hge;omega
       exact hnd1 gv (mem_add.mpr (Or.inl (by rw [hBp_eq];exact ha1_eq ▸ mem_cons_self a1 _)))
         ⟨ha1_eq ▸ dvd_refl gv,hc1_eq ▸ dvd_refl gv⟩
     have hc2_lt:c2 < gv:=by
       by_contra hge
       have hc2_eq:c2=gv:=by clear * - hc2_bd hge;omega
       have hd:gv ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
         rw [hC_eq,hCp_eq] at hy;rcases mem_cons.mp hy with hy_eq | hy
         · rw [hy_eq]
         · rcases mem_cons.mp hy with hy_eq | hy
           · rw [hy_eq,hc1_eq]
           · rcases mem_cons.mp hy with hy_eq | hy
             · rw [hy_eq,hc2_eq]
             · rw [hLc_all y hy])
       rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
     have hLb_ge : ∀ x ∈ LbM,gv - 1≤ x:=fun x hx => by
       rw [← hLb_coe] at hx;rcases mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩;have:=_j hLb_s (Nat.zero_le i) hi;clear * - this hb0_m1;omega
     have hex_b' : ∃ b' ∈ LbM.erase b0,b'=gv - 1:=by
       by_contra hall;push Not at hall
       have hB1f_all : ∀ x ∈ B1Lf,x=gv:=fun x hx => by
         have hmem:x ∈ LbM.erase b0:=by
           rw [hLb_spL,Multiset.erase_add_right_pos _ hb0_B2L];exact mem_add.mpr (Or.inl hx)
         have hne:=hall x hmem;have hge:=hLb_ge x (mem_of_mem_erase hmem)
         have hle:=(hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_of_mem_erase hmem)))).2
         clear * - hne hge hle;omega
       have hC1L_all : ∀ y ∈ C1L,y=gv:=fun y hy => by
         rcases mem_cons.mp hy with rfl | hy
         · exact hc1_eq
         · exact hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inl hy))
       have hC1_mul:C1L.sum=C1L.card * gv:=by
         nth_rw 1 [_m hC1L_all];rw [sum_replicate,smul_eq_mul]
       have hB1f_mul:B1Lf.sum=B1Lf.card * gv:=by
         nth_rw 1 [_m hB1f_all];rw [sum_replicate,smul_eq_mul]
       have hB1s:B1L.sum=a1+B1Lf.sum:=by simp [B1L]
       have h1:gv ∣ C1L.card * gv:=⟨C1L.card,Nat.mul_comm _ _⟩
       have h2:gv ∣ B1Lf.card * gv+gv:=⟨B1Lf.card+1,by ring⟩
       have hd:=Nat.dvd_sub h1 h2
       rw [show C1L.card * gv - (B1Lf.card * gv+gv)=a1 by clear * - hdiff_L hC1_mul hB1f_mul hB1s;omega] at hd
       have:=Nat.le_of_dvd (by clear * - ha1_bd;omega) hd;clear * - this ha1_lt;omega
     right;rcases hex_b' with ⟨b',hb'_mem,hb'_eq⟩
     have hLb_pair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ LbM:=by
       rw [← cons_erase hb0_in_LbM];nth_rw 1 [hb0_m1];exact _B (hb'_eq ▸ hb'_mem)
     intro b_min hb hbmin c_min hc hcmin
     have hc_eq:c_min=c2:=by
       have hle:=hcmin c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · clear * - hle hc2_lt hc1_eq;omega
       · rcases mem_cons.mp hc with rfl | hc
         · rfl
         · have:=hLc_all c_min hc;clear * - this hle hc2_lt;omega
     have hCpair:gv::ₘgv::ₘ0≤ Cp.erase c_min:=by
       rw [hCp_eq,hc_eq,hc1_eq];exact _S (hc0_eq ▸ hc0_in_LcM)
     have hsub_le:a1::ₘ(gv - 1)::ₘ(gv - 1)::ₘ0≤ Bp:=by
       rw [hBp_eq];exact cons_le_cons a1 (le_trans hLb_pair (le_cons_self _ _))
     rcases Multiset.le_iff_exists_add.mp hsub_le with ⟨R,hBp_R⟩
     by_cases hb_a1:b_min=a1
     · refine ⟨gv - 1,gv - 1,gv,gv,?_,hCpair,
         _N (by clear * - hgv4;omega) hM_ge2,
         _N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hBp_R,hb_a1];simp only [cons_add,Multiset.zero_add,erase_cons_head];exact cons_le_cons (gv - 1) (cons_le_cons (gv - 1) (zero_le _))
     · by_cases hb_m1:b_min=gv - 1
       · refine ⟨a1,gv - 1,gv,gv,?_,hCpair,hc1_eq ▸ hnd1,
           _N (by clear * - hgv4;omega) hM_ge2⟩
         rw [hBp_R,hb_m1];simp only [cons_add,Multiset.zero_add];exact _S (mem_cons_self _ _)
       · have hb_in_R:b_min ∈ R:=by
           rw [hBp_R] at hb;simp only [cons_add,Multiset.zero_add] at hb;rcases mem_cons.mp hb with h | hb
           · exact absurd h hb_a1
           · rcases mem_cons.mp hb with h | hb
             · exact absurd h hb_m1
             · rcases mem_cons.mp hb with h | hb
               · exact absurd h hb_m1
               · exact hb
         refine ⟨gv - 1,gv - 1,gv,gv,?_,hCpair,
           _N (by clear * - hgv4;omega) hM_ge2,
           _N (by clear * - hgv4;omega) hM_ge2⟩
         rw [hBp_R,Multiset.erase_add_right_pos _ hb_in_R];exact le_trans (le_cons_self _ _) (le_add_right _ _)

private lemma ch_H3__aL {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hC_gcd:C.gcd=1)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ) - 1)
   (hU_eq:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1))
   (hb0_eq:(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega)=gv - 2)
   (hc0_eq:(LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - hk_lo hk_lt this;omega)=gv) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 have hb0_in_LbM:gv - 2 ∈ LbM:=by rw [← hLb_coe,← hb0_eq];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in_LcM:gv ∈ LcM:=by rw [← hLc_coe,← hc0_eq];exact mem_coe.mpr (getElem_mem hLc_pos)
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge3 : ∀ u ∈ Bp+Cp,3≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · exact (hB_bd u h).1
   · exact (hC_bd u h).1
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by have:=hM_ge3 u hu;clear * - this;omega
 have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
   rw [← hLc_coe] at hy
   exact _C hLc_s hLc_pos hc0_eq
     (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
     y (mem_coe.mp hy)
 have hLb_ge : ∀ x ∈ LbM,gv - 2≤ x:=fun x hx => by
   rw [← hLb_coe] at hx;rcases mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩;have h1:=_j hLb_s (Nat.zero_le i) hi;have hb0':Lb[0]'hLb_pos=gv - 2:=hb0_eq;clear * - h1 hb0';omega
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
 rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
   ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
 have hB1Lf_eq:B1Lf=((Lb.drop (LbM.card - k):List ℕ):Multiset ℕ) :=
   ch_H3__aM hLb_spL hB2Lf_eq
 have hB2Uf_eq:B2Uf=((Lb.drop (k+1):List ℕ):Multiset ℕ) :=
   ch_H3__aM (by rw [hLb_spU,add_comm]) hB1Uf_eq
 have hb0_B2L:gv - 2 ∈ B2Lf:=by rw [hB2Lf_eq,← hb0_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:gv ∈ C1Lf:=by rw [hC1Lf_eq,← hc0_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 have hb0_B1U:gv - 2 ∈ B1Uf:=by rw [hB1Uf_eq,← hb0_eq];exact _R (by omega) hLb_pos
 have hc0_C2U:gv ∈ C2Uf:=by rw [hC2Uf_eq,← hc0_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf;set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
 have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
     (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
   have h1:B1U.card+C1U.card+1=f1:=by
     simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
   have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · right;exact ⟨by clear * - h1 htot;omega,h1⟩
   · left;exact ⟨by clear * - h1 htot;omega,h1⟩
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];clear * - hL_eq;omega
 have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
   have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;rw [hr_sub] at hU_eq;clear * - hb hc hU_eq;omega
 have hC1L_2:2≤ C1L.card:=by simp [C1L,hC1Lf_c];clear * - hr_ge1;omega
 have hB2L_2:2≤ B2L.card:=by
   have:=congrArg Multiset.card (show B2Lf=(gv - 2)::ₘB2Lf.erase (gv - 2) by exact (cons_erase hb0_B2L).symm)
   simp only [B2L,card_cons] at this ⊢;clear * - this;omega
 have hC2U_2:2≤ C2U.card:=by
   have:=congrArg Multiset.card (show C2Uf=gv::ₘC2Uf.erase gv by exact (cons_erase hc0_C2U).symm)
   simp only [C2U,card_cons] at this ⊢;clear * - this;omega
 have hB1U_2:2≤ B1U.card:=by simp [B1U,hB1Uf_c]

 by_cases hgv_B1L:gv ∈ B1L
 · left;exact ch_H3__aZ hgv4 hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L
     hB_bd hC_bd (by clear * - hdiff_L hgv4;omega) hC1L_2 hB2L_2
     (Or.inl ⟨hgv_B1L,mem_cons_of_mem hb0_B2L,mem_cons_of_mem hc0_C1L⟩)
 by_cases hgv_B2U:gv ∈ B2U
 · left;exact ch_H3__aZ hgv4 hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U
     hB_bd hC_bd (by clear * - hdiff_U hgv4;omega) hC2U_2 hB1U_2
     (Or.inl ⟨hgv_B2U,mem_cons_of_mem hb0_B1U,mem_cons_of_mem hc0_C2U⟩)

 have ha1_le:a1≤ gv - 1:=by
   have hne:a1≠ gv:=fun h => hgv_B1L (h ▸ mem_cons_self a1 _);clear * - ha1_bd hne;omega
 have ha2_le:a2≤ gv - 1:=by
   have hne:a2≠ gv:=fun h => hgv_B2U (h ▸ mem_cons_self a2 _);clear * - ha2_bd hne;omega
 have hLb_le : ∀ x ∈ LbM,x≤ gv - 1:=fun x hx => by
   by_contra hgt
   have hx_gv:x=gv:=by
     have:=(hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).2
     clear * - this hgt;omega
   have hlast:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega)=gv:=by
     have hx':x ∈ Lb:=by rw [← mem_coe,hLb_coe];exact hx
     rcases mem_iff_getElem.mp hx' with ⟨i,hi,hx_i⟩
     have h1:=_j hLb_s (by clear * - hi;omega:i≤ Lb.length - 1) (by clear * - hLb_pos;omega)
     have hlast_mem:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega) ∈ LbM:=by
       have h:=getElem_mem (l:=Lb) (n:=Lb.length - 1) (by clear * - hLb_pos;omega)
       exact (Multiset.mem_sort (· ≤ ·)).mp h
     have h2:=(hB_bd _ (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hlast_mem))).2
     exact le_antisymm h2 (by rw [← hx_gv,← hx_i];exact h1)
   by_cases hk1:1≤ k
   · have hmem:gv ∈ B1Lf:=by
       rw [hB1Lf_eq,← hlast]
       exact mem_coe.mpr (mem_iff_getElem.mpr
         ⟨k - 1,by rw [length_drop];clear * - hLb_len hk_lt_Lb hk1;omega,
          by rw [getElem_drop];congr 1;clear * - hLb_len hk_lt_Lb hk1;omega⟩)
     exact hgv_B1L (mem_cons_of_mem hmem)
   · by_cases hlen2:2≤ Lb.length
     · have hmem:gv ∈ B2Uf:=by
         rw [hB2Uf_eq,← hlast]
         exact mem_coe.mpr (mem_iff_getElem.mpr
           ⟨Lb.length - 2,by rw [length_drop];clear * - hlen2 hk1;omega,
            by rw [getElem_drop];congr 1;clear * - hlen2 hk1;omega⟩)
       exact hgv_B2U (mem_cons_of_mem hmem)
     · have hlen1:Lb.length=1:=by clear * - hLb_pos hlen2;omega
       have h0eq:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega)=Lb[0]'hLb_pos:=by congr 1;omega
       have hb0_eq':Lb[0]'hLb_pos=gv - 2:=hb0_eq;clear * - hlast h0eq hb0_eq' hgv4;omega
 have ha2_in_B2L':a2 ∈ B2L.erase (gv - 2):=by
   have h1:B2L=(gv - 2)::ₘ(a2::ₘB2Lf.erase (gv - 2)):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
   rw [h1,erase_cons_head];exact mem_cons_self a2 _
 have ha1_in_B1U':a1 ∈ B1U.erase (gv - 2):=by
   have h1:B1U=(gv - 2)::ₘ(a1::ₘB1Uf.erase (gv - 2)):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
   rw [h1,erase_cons_head];exact mem_cons_self a1 _
 have hcloseL:=_ac (s := -1) hgv4 le_rfl le_rfl (by omega)
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
 have hcloseU:=_ac (s := -1) hgv4 le_rfl le_rfl (by omega)
   hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U

 have hclose_c1_m1:c1 < gv→ gv - 1 ∈ B1L→ _v d p q s_rem B C:=fun hc1_lt hm1 => by
   by_cases hc1_m1:c1=gv - 1
   · exact ch_H3__aZ hgv4 hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L
       hB_bd hC_bd (by clear * - hdiff_L hgv4;omega) hC1L_2 hB2L_2
       (Or.inr ⟨hm1,mem_cons_of_mem hb0_B2L,hc1_m1 ▸ mem_cons_self c1 _⟩)
   · exact hcloseL ⟨c1,mem_cons_self c1 _,by clear * - hc1_lt hc1_m1 hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C1L,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inl hm1),by clear * - hgv4;omega⟩)⟩
       (Or.inl ⟨gv - 2,mem_cons_of_mem hb0_B2L,by clear * - hgv4;omega,
         _a ha2_in_B2L',Or.inr (Or.inl ha2_in_B2L')⟩)
 have hclose_c2_m1:c2 < gv→ gv - 1 ∈ B2U→ _v d p q s_rem B C:=fun hc2_lt hm1 => by
   by_cases hc2_m1:c2=gv - 1
   · exact ch_H3__aZ hgv4 hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U
       hB_bd hC_bd (by clear * - hdiff_U hgv4;omega) hC2U_2 hB1U_2
       (Or.inr ⟨hm1,mem_cons_of_mem hb0_B1U,hc2_m1 ▸ mem_cons_self c2 _⟩)
   · exact hcloseU ⟨c2,mem_cons_self c2 _,by clear * - hc2_lt hc2_m1 hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C2U,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inl hm1),by clear * - hgv4;omega⟩)⟩
       (Or.inl ⟨gv - 2,mem_cons_of_mem hb0_B1U,by clear * - hgv4;omega,
         _a ha1_in_B1U',Or.inr (Or.inl ha1_in_B1U')⟩)
 have hnot_both_gv:c1 < gv∨c2 < gv:=by
   by_contra hall;push Not at hall
   have hc1_eq:c1=gv:=by clear * - hc1_bd hall;omega
   have hc2_eq:c2=gv:=by clear * - hc2_bd hall;omega
   have hd:gv ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
     rw [hC_eq,hCp_eq] at hy;rcases mem_cons.mp hy with hy_eq | hy
     · rw [hy_eq]
     · rcases mem_cons.mp hy with hy_eq | hy
       · rw [hy_eq,hc1_eq]
       · rcases mem_cons.mp hy with hy_eq | hy
         · rw [hy_eq,hc2_eq]
         · rw [hLc_all y hy])
   rw [hC_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
 have hnd_Lb : ∀ x ∈ LbM,_G (Bp+Cp) x gv:=fun x hx => by
   have h1:=hLb_ge x hx;have h2:=hLb_le x hx
   have hcases:x=gv - 2∨x=gv - 1:=by clear * - h1 h2;omega
   rcases hcases with rfl | rfl
   · exact ch_H3__Q hgv4 hM_ge3
   · exact _N (by clear * - hgv4;omega) hM_ge2

 have ha1_if_Lb2:(∀ c_min ∈ Cp,(∀ y ∈ Cp,c_min≤ y)→ gv::ₘgv::ₘ0≤ Cp.erase c_min) →
     2≤ LbM.card→ _bx Bp Cp:=fun hC2 hLb2 => by
   intro b_min hb hbmin c_min hc hcmin;have hCpair:=hC2 c_min hc hcmin
   by_cases hb_lt:b_min < gv - 2
   · have hb_not_Lb:b_min ∉ LbM:=fun h => by have:=hLb_ge b_min h;clear * - this hb_lt;omega
     have hLb_sub:LbM≤ Bp.erase b_min:=by
       have h1:Bp=(a1::ₘa2::ₘ0)+LbM:=by rw [hBp_eq];simp only [← singleton_add];abel
       have hb_head:b_min ∈ a1::ₘa2::ₘ0:=by
         rw [h1] at hb;rcases mem_add.mp hb with h | h
         · exact h
         · exact absurd h hb_not_Lb
       rw [h1,Multiset.erase_add_left_pos _ hb_head];exact le_add_left _ _
     have hne_er:LbM.erase (gv - 2)≠ 0:=by
       intro h0;have:=congrArg Multiset.card (show LbM=(gv - 2)::ₘLbM.erase (gv - 2) by exact (cons_erase hb0_in_LbM).symm)
       rw [h0,card_cons,card_zero] at this;clear * - this hLb2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     exact ⟨gv - 2,x2,gv,gv,le_trans (ch_H3__b4 hb0_in_LbM hx2) hLb_sub,hCpair,
       hnd_Lb (gv - 2) hb0_in_LbM,hnd_Lb x2 (mem_of_mem_erase hx2)⟩
   · have hBp_ge : ∀ x ∈ Bp,gv - 2≤ x:=fun x hx => by
       have h1:=hbmin x hx
       have h2:=hbmin (gv - 2) (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
       clear * - h1 h2 hb_lt;omega
     have hBp_er_2:2≤ (Bp.erase b_min).card:=by
       have h1:Bp.card=LbM.card+2:=by rw [hBp_eq];simp
       have h2:=card_erase_of_mem hb;simp only [Nat.pred_eq_sub_one] at h2;clear * - h1 h2 hLb2;omega
     have hBp_er_ne:Bp.erase b_min≠ 0:=by intro h0;rw [h0,card_zero] at hBp_er_2;omega
     rcases exists_mem_of_ne_zero hBp_er_ne with ⟨x1,hx1⟩
     have hne2:(Bp.erase b_min).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (show Bp.erase b_min=x1::ₘ(Bp.erase b_min).erase x1 by exact (cons_erase hx1).symm)
       rw [h0,card_cons,card_zero] at this;clear * - this hBp_er_2;omega
     rcases exists_mem_of_ne_zero hne2 with ⟨x2,hx2⟩
     have hnd_Bp : ∀ x ∈ Bp,_G (Bp+Cp) x gv:=fun x hx => by
       have h1:=hBp_ge x hx
       have h2:x≤ gv - 1:=by
         rw [hBp_eq] at hx;rcases mem_cons.mp hx with rfl | hx
         · exact ha1_le
         · rcases mem_cons.mp hx with rfl | hx
           · exact ha2_le
           · exact hLb_le x hx
       have hcases:x=gv - 2∨x=gv - 1:=by clear * - h1 h2;omega
       rcases hcases with rfl | rfl
       · exact ch_H3__Q hgv4 hM_ge3
       · exact _N (by clear * - hgv4;omega) hM_ge2
     exact ⟨x1,x2,gv,gv,ch_H3__b4 hx1 hx2,hCpair,
       hnd_Bp x1 (mem_of_mem_erase hx1),
       hnd_Bp x2 (mem_of_mem_erase (mem_of_mem_erase hx2))⟩

 by_cases hc1_lt:c1 < gv
 · by_cases hm1:gv - 1 ∈ B1L
   · exact Or.inl (hclose_c1_m1 hc1_lt hm1)
   have ha1_le2:a1≤ gv - 2:=by
     have hne:a1≠ gv - 1:=fun h => hm1 (h ▸ mem_cons_self a1 _);clear * - ha1_le hne;omega
   by_cases hc2_lt:c2 < gv
   · by_cases hm2:gv - 1 ∈ B2U
     · exact Or.inl (hclose_c2_m1 hc2_lt hm2)
     have ha2_le2:a2≤ gv - 2:=by
       have hne:a2≠ gv - 1:=fun h => hm2 (h ▸ mem_cons_self a2 _);clear * - ha2_le hne;omega

     have hLb_all2 : ∀ x ∈ LbM,x=gv - 2:=fun x hx => by
       by_contra hne
       have hx_m1:x=gv - 1:=by have h1:=hLb_ge x hx;have h2:=hLb_le x hx;clear * - h1 h2 hne;omega
       have hlast:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega)=gv - 1:=by
         have hx':x ∈ Lb:=by rw [← mem_coe,hLb_coe];exact hx
         rcases mem_iff_getElem.mp hx' with ⟨i,hi,hx_i⟩
         have h1:=_j hLb_s (by clear * - hi;omega:i≤ Lb.length - 1) (by clear * - hLb_pos;omega)
         have hlast_mem:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega) ∈ LbM:=by
           have h:=getElem_mem (l:=Lb) (n:=Lb.length - 1) (by clear * - hLb_pos;omega)
           exact (Multiset.mem_sort (· ≤ ·)).mp h
         have h2:=hLb_le _ hlast_mem
         exact le_antisymm h2 (by rw [← hx_m1,← hx_i];exact h1)
       by_cases hk1:1≤ k
       · exact hm1 (mem_cons_of_mem (by
           rw [hB1Lf_eq,← hlast]
           exact mem_coe.mpr (mem_iff_getElem.mpr
             ⟨k - 1,by rw [length_drop];clear * - hLb_len hk_lt_Lb hk1;omega,
              by rw [getElem_drop];congr 1;clear * - hLb_len hk_lt_Lb hk1;omega⟩)))
       · by_cases hlen2:2≤ Lb.length
         · exact hm2 (mem_cons_of_mem (by
             rw [hB2Uf_eq,← hlast]
             exact mem_coe.mpr (mem_iff_getElem.mpr
               ⟨Lb.length - 2,by rw [length_drop];clear * - hlen2 hk1;omega,
                by rw [getElem_drop];congr 1;clear * - hlen2 hk1;omega⟩)))
         · have hlen1:Lb.length=1:=by clear * - hLb_pos hlen2;omega
           have h0eq:Lb[Lb.length - 1]'(by clear * - hLb_pos;omega)=Lb[0]'hLb_pos:=by congr 1;omega
           have hb0_eq':Lb[0]'hLb_pos=gv - 2:=hb0_eq;clear * - hlast h0eq hb0_eq' hgv4;omega
     by_cases hLc2:2≤ LcM.card
     · by_cases hLb2:2≤ LbM.card
       · right;refine ha1_if_Lb2 (fun c_min hc hcmin => ?_) hLb2
         have hc_lt:c_min < gv:=lt_of_le_of_lt (hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)) hc1_lt
         have hnot_Lc:c_min ∉ LcM:=fun h => by have:=hLc_all c_min h;clear * - this hc_lt;omega
         have hLc_sub:LcM≤ Cp.erase c_min:=by
           have h1:Cp=(c1::ₘc2::ₘ0)+LcM:=by rw [hCp_eq];simp only [← singleton_add];abel
           have hc_head:c_min ∈ c1::ₘc2::ₘ0:=by
             rw [h1] at hc;rcases mem_add.mp hc with h | h;exact h;exact absurd h hnot_Lc
           rw [h1,Multiset.erase_add_left_pos _ hc_head];exact le_add_left _ _
         refine le_trans (ch_H3__w ?_) hLc_sub;rw [_m hLc_all,count_replicate_self];exact hLc2
       · exfalso
         have hLb1:LbM.card=1:=by clear * - hLb_len hLb_pos hLb2;omega
         have hk0:k=0:=by clear * - hk_lt_Lb hLb_len hLb1;omega
         have hC2f_all : ∀ y ∈ C2Uf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spU];exact mem_add.mpr (Or.inr hy))
         have hB2f_0:B2Uf=0:=by
           have:=congrArg Multiset.card hLb_spU;rw [card_add,hB1Uf_c,hk0] at this
           exact card_eq_zero.mp (by clear * - this hLb1;omega)
         have hC2f_c:2≤ C2Uf.card:=by
           have hC1f_le:C1Uf.card=r - 1:=hC1Uf_c
           have hr_eq:r≤ LcM.card:=by rw [← hLc_len];exact hr_le_Lc
           have hsp:=congrArg Multiset.card hLc_spU;rw [card_add,hC1f_le] at hsp

           have hC1Lf_all : ∀ y ∈ C1Lf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inl hy))
           have hC1L_s:C1L.sum=c1+r * gv:=by
             simp only [C1L,sum_cons];nth_rw 1 [_m hC1Lf_all];rw [sum_replicate,smul_eq_mul,hC1Lf_c]
           have hB1L_s:B1L.sum=a1:=by
             have h0:B1Lf=0:=card_eq_zero.mp (by rw [hB1Lf_c,hk0])
             simp [B1L,h0]
           have hr1:r=1:=by
             by_contra hne
             have hr2:2≤ r:=by clear * - hr_ge1 hne;omega
             have:2 * gv≤ r * gv:=Nat.mul_le_mul_right gv hr2;clear * - hdiff_L hC1L_s hB1L_s this ha1_le2 hc1_bd;omega
           clear * - hsp hr1 hLc2;omega
         have hC2U_s:C2U.sum=c2+C2Uf.card * gv:=by
           simp only [C2U,sum_cons];nth_rw 1 [_m hC2f_all];rw [sum_replicate,smul_eq_mul]
         have hB2U_s:B2U.sum=a2:=by simp [B2U,hB2f_0]
         have:2 * gv≤ C2Uf.card * gv:=Nat.mul_le_mul_right gv hC2f_c;clear * - hdiff_U hC2U_s hB2U_s this ha2_le2 hc2_bd;omega
     ·
       have hLc1:LcM.card=1:=by clear * - hLc_len hLc_pos hLc2;omega
       have hr1:r=1:=by clear * - hr_ge1 hr_le_Lc hLc_len hLc1;omega
       have hLb_all2' : ∀ x ∈ Lb,x=gv - 2:=fun x hx => hLb_all2 x (by rw [← hLb_coe];exact mem_coe.mpr hx)
       have hLc_all' : ∀ y ∈ Lc,y=gv:=fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)
       have hL_eq':(c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=hL_eq
       rw [hr1,_aS hLc_all' (by rw [hLc_len,hLc1]),
           _aR hLb_all2' (by clear * - hk_lt_Lb;omega)] at hL_eq'
       have hk0:k=0:=by
         by_contra hne
         have hk1:1≤ k:=by omega
         have h1:gv - 2≤ k * (gv - 2):=by simpa only [one_mul] using Nat.mul_le_mul_right (gv - 2) hk1
         clear * - hL_eq' h1 ha1_bd hc1_lt hgv4;omega
       have ha1_eq:a1=c1+1:=by rw [hk0] at hL_eq';simp at hL_eq';clear * - hL_eq' hgv4;omega
       have hC2Uf_card:C2Uf.card=1:=by
         have hsp:=congrArg Multiset.card hLc_spU;rw [card_add,hC1Uf_c,hr1,hLc1] at hsp;clear * - hsp;omega
       have hC2f_all : ∀ y ∈ C2Uf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spU];exact mem_add.mpr (Or.inr hy))
       have hC2U_s:C2U.sum=c2+gv:=by
         simp only [C2U,sum_cons];nth_rw 1 [_m hC2f_all];rw [sum_replicate,smul_eq_mul,hC2Uf_card];ring
       have hB2f_all : ∀ x ∈ B2Uf,x=gv - 2:=fun x hx => hLb_all2 x (by rw [hLb_spU];exact mem_add.mpr (Or.inr hx))
       have hB2U_s:B2U.sum=a2+B2Uf.card * (gv - 2):=by
         simp only [B2U,sum_cons];nth_rw 1 [_m hB2f_all];rw [sum_replicate,smul_eq_mul]
       have hB2f_0:B2Uf.card=0:=by
         by_contra hne
         have hB2_ge1:1≤ B2Uf.card:=by clear * - hne;omega
         have h1:gv - 2≤ B2Uf.card * (gv - 2):=by simpa only [one_mul] using Nat.mul_le_mul_right (gv - 2) hB2_ge1
         clear * - hdiff_U hC2U_s hB2U_s h1 ha2_bd hc2_lt hgv4;omega
       have ha2_eq:a2=c2+1:=by rw [hB2f_0,zero_mul,add_zero] at hB2U_s;clear * - hdiff_U hC2U_s hB2U_s hgv4;omega
       right;intro b_min hb hbmin c_min hc hcmin
       have hB_le_c1:b_min≤ a1:=hbmin a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
       have hB_le_c2:b_min≤ a2:=hbmin a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
       have hC_le_c1:c_min≤ c1:=hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
       have hC_le_c2:c_min≤ c2:=hcmin c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
       by_cases hc12:c1≤ c2
       · have hc_eq:c_min=c1:=by
           rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
           · rfl
           · rcases mem_cons.mp hc with rfl | hc
             · clear * - hc12 hC_le_c1;omega
             · have:=hLc_all c_min hc;clear * - this hC_le_c1 hc1_lt;omega
         have hb_eq:b_min=a1:=by
           rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
           · rfl
           · rcases mem_cons.mp hb with rfl | hb
             · clear * - hc12 ha1_eq ha2_eq hB_le_c1;omega
             · have:=hLb_all2 b_min hb;clear * - this hB_le_c1 ha1_le2;omega
         refine ⟨a2,gv - 2,c2,gv,?_,?_,hnd2,ch_H3__Q hgv4 hM_ge3⟩
         · rw [hBp_eq,hb_eq,erase_cons_head];exact _B hb0_in_LbM
         · rw [hCp_eq,hc_eq,erase_cons_head];exact _B hc0_in_LcM
       · have hc_eq:c_min=c2:=by
           rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
           · clear * - hc12 hC_le_c2;omega
           · rcases mem_cons.mp hc with rfl | hc
             · rfl
             · have:=hLc_all c_min hc;clear * - this hC_le_c2 hc2_lt;omega
         have hb_eq:b_min=a2:=by
           rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
           · clear * - hc12 ha1_eq ha2_eq hB_le_c2;omega
           · rcases mem_cons.mp hb with rfl | hb
             · rfl
             · have:=hLb_all2 b_min hb;clear * - this hB_le_c2 ha2_le2;omega
         refine ⟨a1,gv - 2,c1,gv,?_,?_,hnd1,ch_H3__Q hgv4 hM_ge3⟩
         · rw [hBp_eq,hb_eq];exact _S hb0_in_LbM
         · rw [hCp_eq,hc_eq];exact _S hc0_in_LcM
   ·
     have hc2_eq:c2=gv:=by clear * - hc2_bd hc2_lt;omega
     have hC2 : ∀ c_min ∈ Cp,(∀ y ∈ Cp,c_min≤ y)→ gv::ₘgv::ₘ0≤ Cp.erase c_min:=fun c_min hc hcmin => by
       have hc_eq:c_min=c1:=by
         have hle:=hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
         rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
         · rfl
         · rcases mem_cons.mp hc with rfl | hc
           · clear * - hle hc1_lt hc2_eq;omega
           · have:=hLc_all c_min hc;clear * - this hle hc1_lt;omega
       rw [hCp_eq,hc_eq,hc2_eq,erase_cons_head];exact _B hc0_in_LcM
     by_cases hLb2:2≤ LbM.card
     · exact Or.inr (ha1_if_Lb2 hC2 hLb2)

     have hLb1:LbM.card=1:=by clear * - hLb_len hLb_pos hLb2;omega
     have hk0:k=0:=by clear * - hk_lt_Lb hLb_len hLb1;omega
     have hB2Uf_0:B2Uf=0:=by
       have hsp:=congrArg Multiset.card hLb_spU;rw [card_add,hB1Uf_c,hk0] at hsp
       exact card_eq_zero.mp (by clear * - hsp hLb1;omega)
     by_cases ha1_eq2:a1=gv - 2
     · right;intro b_min hb hbmin c_min hc hcmin;have hCpair:=hC2 c_min hc hcmin
       by_cases ha2_lt2:a2 < gv - 2
       · have hb_a2:b_min=a2:=by
           have hle:=hbmin a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
           rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
           · clear * - hle ha2_lt2 ha1_eq2;omega
           · rcases mem_cons.mp hb with rfl | hb
             · rfl
             · have:=hLb_ge b_min hb;clear * - this hle ha2_lt2;omega
         refine ⟨gv - 2,gv - 2,gv,gv,?_,hCpair,
           ch_H3__Q hgv4 hM_ge3,ch_H3__Q hgv4 hM_ge3⟩
         rw [hBp_eq,hb_a2,ha1_eq2];exact _S hb0_in_LbM
       · have hb_eq:b_min=gv - 2:=by
           have hle:=hbmin (gv - 2) (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
           rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
           · clear * - ha1_eq2;omega
           · rcases mem_cons.mp hb with rfl | hb
             · clear * - hle ha2_lt2;omega
             · have:=hLb_ge b_min hb;clear * - this hle;omega
         refine ⟨a2,gv - 2,gv,gv,?_,hCpair,hc2_eq ▸ hnd2,ch_H3__Q hgv4 hM_ge3⟩;rw [hBp_eq,hb_eq,ha1_eq2,erase_cons_head];exact _B hb0_in_LbM
     ·
       have ha1_le3:a1≤ gv - 3:=by clear * - ha1_le2 ha1_eq2;omega
       by_cases ha12:a1≤ a2
       · right;intro b_min hb hbmin c_min hc hcmin
         have hb_a1:b_min=a1:=by
           have hle:=hbmin a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
           rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
           · rfl
           · rcases mem_cons.mp hb with rfl | hb
             · clear * - hle ha12;omega
             · have:=hLb_ge b_min hb;clear * - this hle ha1_le3;omega
         refine ⟨a2,gv - 2,gv,gv,?_,hC2 c_min hc hcmin,hc2_eq ▸ hnd2,ch_H3__Q hgv4 hM_ge3⟩;rw [hBp_eq,hb_a1,erase_cons_head];exact _B hb0_in_LbM
       · exfalso
         have hC2f_all : ∀ y ∈ C2Uf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spU];exact mem_add.mpr (Or.inr hy))
         have hC2f_ge1:1≤ C2Uf.card:=by
           have:=congrArg Multiset.card (show C2Uf=gv::ₘC2Uf.erase gv by exact (cons_erase hc0_C2U).symm)
           rw [card_cons] at this;clear * - this;omega
         have hC2U_s:C2U.sum=gv+C2Uf.card * gv:=by
           simp only [C2U,hc2_eq,sum_cons];nth_rw 1 [_m hC2f_all];rw [sum_replicate,smul_eq_mul]
         have hB2U_s:B2U.sum=a2:=by simp [B2U,hB2Uf_0]
         have:gv≤ C2Uf.card * gv:=by simpa using Nat.mul_le_mul_right gv hC2f_ge1
         clear * - hdiff_U hC2U_s hB2U_s this ha12 ha1_le3 hgv4;omega
 ·
   have hc1_eq:c1=gv:=by clear * - hc1_bd hc1_lt;omega
   have hc2_lt:c2 < gv:=by rcases hnot_both_gv with h | h;exact absurd h hc1_lt;exact h
   by_cases hm2:gv - 1 ∈ B2U
   · exact Or.inl (hclose_c2_m1 hc2_lt hm2)
   have ha2_le2:a2≤ gv - 2:=by
     have hne:a2≠ gv - 1:=fun h => hm2 (h ▸ mem_cons_self a2 _);clear * - ha2_le hne;omega
   have hC2 : ∀ c_min ∈ Cp,(∀ y ∈ Cp,c_min≤ y)→ gv::ₘgv::ₘ0≤ Cp.erase c_min:=fun c_min hc hcmin => by
     have hc_eq:c_min=c2:=by
       have hle:=hcmin c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · clear * - hle hc2_lt hc1_eq;omega
       · rcases mem_cons.mp hc with rfl | hc
         · rfl
         · have:=hLc_all c_min hc;clear * - this hle hc2_lt;omega
     rw [hCp_eq,hc_eq,hc1_eq];exact _S hc0_in_LcM
   by_cases hLb2:2≤ LbM.card
   · exact Or.inr (ha1_if_Lb2 hC2 hLb2)
   have hLb1:LbM.card=1:=by clear * - hLb_len hLb_pos hLb2;omega
   have hk0:k=0:=by clear * - hk_lt_Lb hLb_len hLb1;omega
   have hB1Lf_0:B1Lf=0:=card_eq_zero.mp (by rw [hB1Lf_c,hk0])
   by_cases ha2_eq2:a2=gv - 2
   · right;intro b_min hb hbmin c_min hc hcmin;have hCpair:=hC2 c_min hc hcmin
     by_cases ha1_lt2:a1 < gv - 2
     · have hb_a1:b_min=a1:=by
         have hle:=hbmin a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
         rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
         · rfl
         · rcases mem_cons.mp hb with rfl | hb
           · clear * - hle ha1_lt2 ha2_eq2;omega
           · have:=hLb_ge b_min hb;clear * - this hle ha1_lt2;omega
       refine ⟨gv - 2,gv - 2,gv,gv,?_,hCpair,
         ch_H3__Q hgv4 hM_ge3,ch_H3__Q hgv4 hM_ge3⟩
       rw [hBp_eq,hb_a1,ha2_eq2,erase_cons_head];exact _B hb0_in_LbM
     · have hb_eq:b_min=gv - 2:=by
         have hle:=hbmin (gv - 2) (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hb0_in_LbM))
         rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
         · clear * - hle ha1_lt2;omega
         · rcases mem_cons.mp hb with rfl | hb
           · clear * - ha2_eq2;omega
           · have:=hLb_ge b_min hb;clear * - this hle;omega
       refine ⟨a1,gv - 2,gv,gv,?_,hCpair,hc1_eq ▸ hnd1,ch_H3__Q hgv4 hM_ge3⟩;rw [hBp_eq,hb_eq,ha2_eq2];exact _S hb0_in_LbM
   · have ha2_le3:a2≤ gv - 3:=by clear * - ha2_le2 ha2_eq2;omega
     by_cases ha21:a2≤ a1
     · right;intro b_min hb hbmin c_min hc hcmin
       have hb_a2:b_min=a2:=by
         have hle:=hbmin a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
         rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
         · clear * - hle ha21;omega
         · rcases mem_cons.mp hb with rfl | hb
           · rfl
           · have:=hLb_ge b_min hb;clear * - this hle ha2_le3;omega
       refine ⟨a1,gv - 2,gv,gv,?_,hC2 c_min hc hcmin,hc1_eq ▸ hnd1,ch_H3__Q hgv4 hM_ge3⟩;rw [hBp_eq,hb_a2];exact _S hb0_in_LbM
     · exfalso
       have hC1f_all : ∀ y ∈ C1Lf,y=gv:=fun y hy => hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inl hy))
       have hC1L_s:C1L.sum=gv+r * gv:=by
         simp only [C1L,hc1_eq,sum_cons];nth_rw 1 [_m hC1f_all];rw [sum_replicate,smul_eq_mul,hC1Lf_c]
       have hB1L_s:B1L.sum=a1:=by simp [B1L,hB1Lf_0]
       have:gv≤ r * gv:=by simpa using Nat.mul_le_mul_right gv hr_ge1
       clear * - hdiff_L hC1L_s hB1L_s this ha21 ha2_le3 hgv4;omega

private lemma ch_H3__aD {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ) - 1)
   (hU_eq:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1))
   (hb0_eq:(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega)=gv)
   (hc0_eq:(LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - hk_lo hk_lt this;omega)=gv - 1) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · have:=(hB_bd u h).1;clear * - this;omega
   · have:=(hC_bd u h).1;clear * - this;omega
 have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
   rw [← hLb_coe] at hx
   exact _C hLb_s hLb_pos hb0_eq
     (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
     x (mem_coe.mp hx)
 have hLc_ge : ∀ y ∈ LcM,gv - 1≤ y:=fun y hy => by
   rw [← hLc_coe] at hy;rcases mem_iff_getElem.mp (mem_coe.mp hy) with ⟨i,hi,rfl⟩;have h1:=_j hLc_s (Nat.zero_le i) hi;have hc0':Lc[0]'hLc_pos=gv - 1:=hc0_eq;clear * - h1 hc0';omega
 have hLc_bd : ∀ y ∈ LcM,gv - 1≤ y∧y≤ gv:=fun y hy =>
   ⟨hLc_ge y hy,(hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).2⟩
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
 rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
   ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
 have hb0_B2L:gv ∈ B2Lf:=by rw [hB2Lf_eq,← hb0_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:gv - 1 ∈ C1Lf:=by rw [hC1Lf_eq,← hc0_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 have hb0_B1U:gv ∈ B1Uf:=by rw [hB1Uf_eq,← hb0_eq];exact _R (by omega) hLb_pos
 have hc0_C2U:gv - 1 ∈ C2Uf:=by rw [hC2Uf_eq,← hc0_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf;set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
 have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
     (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
   have h1:B1U.card+C1U.card+1=f1:=by
     simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
   have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · right;exact ⟨by clear * - h1 htot;omega,h1⟩
   · left;exact ⟨by clear * - h1 htot;omega,h1⟩
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];clear * - hL_eq;omega
 have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
   have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;rw [hr_sub] at hU_eq;clear * - hb hc hU_eq;omega

 by_cases hc1_le2:c1≤ gv - 2
 · left;exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega)
     hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
     (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
     (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
     ⟨c1,mem_cons_self c1 _,by clear * - hc1_le2 hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C1L,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
         by clear * - hgv4;omega⟩)⟩
     (Or.inr ⟨gv,mem_cons_of_mem hb0_B2L,by omega,Or.inr (Or.inl (by omega))⟩)
 by_cases hc2_le2:c2≤ gv - 2
 · left;exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega)
     hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
     (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
     (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U
     ⟨c2,mem_cons_self c2 _,by clear * - hc2_le2 hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C2U,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
         by clear * - hgv4;omega⟩)⟩
     (Or.inr ⟨gv,mem_cons_of_mem hb0_B1U,by omega,Or.inr (Or.inl (by omega))⟩)

 have hstepC_eq:_e Lc r=(gv - 2)+_f Lc (r - 1):=by
   have hLb_all' : ∀ x ∈ Lb,x=gv:=fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)
   have hL_eq':(c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=hL_eq
   have hU_eq':(c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=by rwa [← hr_sub]
   rw [_aR hLb_all' (by clear * - hk_lt_Lb;omega)] at hL_eq'
   rw [_aS hLb_all' (by clear * - hk_lt_Lb;omega)] at hU_eq'
   push_cast at hL_eq' hU_eq'
   have hkgv:(((k : ℤ)+1) * (gv : ℤ))=(k : ℤ) * (gv : ℤ)+(gv : ℤ):=by ring
   clear * - hL_eq' hU_eq' hkgv hgv4;omega
 rcases ch_H3__ba hgv4 hr_ge1 (by rw [← hLc_len];exact hr_le_Lc) hLc_bd hstepC_eq with
   ⟨hr2,hgv_Lc,hLc_pair⟩
 have hLb_ge2:2≤ LbM.card:=by
   by_contra hlt
   have hLb1:LbM.card=1:=by clear * - hLb_len hLb_pos hlt;omega
   have hk0:k=0:=by clear * - hk_lt_Lb hLb_len hLb1;omega
   have hB1f_0:B1Lf=0:=card_eq_zero.mp (by rw [hB1Lf_c,hk0])
   have hC1L_ge:(r+1) * (gv - 1)≤ C1L.sum:=by
     have hge:=_b (k:=gv - 1) (m:=C1L) (fun y hy => by
       rcases mem_cons.mp hy with rfl | hy
       · clear * - hc1_le2 hgv4;omega
       · exact hLc_ge y (by rw [hLc_spL];exact mem_add.mpr (Or.inl hy)))
     have hcard:C1L.card=r+1:=by simp [C1L,hC1Lf_c]
     rw [hcard,Nat.mul_comm] at hge;exact hge
   have h3:3 * (gv - 1)≤ (r+1) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) (by clear * - hr2;omega)
   have hB1L_s:B1L.sum=a1:=by simp [B1L,hB1f_0]
   clear * - hdiff_L hC1L_ge h3 hB1L_s ha1_bd hgv4;omega
 right;intro b_min hb hbmin c_min hc hcmin
 have hB_not_all : ¬ (∀ x ∈ Bp,x=gv):=fun hall => by
   have hd:gv ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
     rw [hB_eq] at hx;rcases mem_cons.mp hx with hx_eq | h
     · rw [hx_eq]
     · rw [hall x h])
   rw [hB_gcd] at hd;have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hgv4;omega
 push Not at hB_not_all;rcases hB_not_all with ⟨xb,hxb,hxb_ne⟩
 have hb_lt:b_min < gv:=lt_of_le_of_lt (hbmin xb hxb) (by have:=(hB_bd xb hxb).2;clear * - this hxb_ne;omega)
 have hLb_sub:LbM≤ Bp.erase b_min:=by
   have h1:Bp=(a1::ₘa2::ₘ0)+LbM:=by rw [hBp_eq];simp only [← singleton_add];abel
   have hnot_Lb:b_min ∉ LbM:=fun h => by have:=hLb_all b_min h;clear * - this hb_lt;omega
   have hb_head:b_min ∈ a1::ₘa2::ₘ0:=by
     rw [h1] at hb;rcases mem_add.mp hb with h | h;exact h;exact absurd h hnot_Lb
   rw [h1,Multiset.erase_add_left_pos _ hb_head];exact le_add_left _ _
 have hBpair_gv:gv::ₘgv::ₘ0≤ Bp.erase b_min:=by
   refine le_trans (ch_H3__w ?_) hLb_sub;rw [_m hLb_all,count_replicate_self];exact hLb_ge2
 by_cases hc_ex:c1=gv - 1∨c2=gv - 1
 · have hCp_cnt:3≤ Cp.count (gv - 1):=by
     have h2:2≤ LcM.count (gv - 1):=by
       have:=Multiset.le_iff_count.mp hLc_pair (gv - 1);simp at this;exact this
     rw [hCp_eq];rcases hc_ex with hc_eq | hc_eq
     · rw [hc_eq,count_cons_self,Multiset.count_cons];split_ifs <;> (clear * - h2;omega)
     · rw [cons_swap,hc_eq,count_cons_self,Multiset.count_cons];split_ifs <;> (clear * - h2;omega)
   have hCpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Cp.erase c_min:=by
     apply ch_H3__w
     have hsub:Cp.count (gv - 1) - 1≤ (Cp.erase c_min).count (gv - 1):=by
       by_cases h:c_min=gv - 1
       · rw [h,Multiset.count_erase_self]
       · rw [Multiset.count_erase_of_ne (Ne.symm h)];omega
     clear * - hCp_cnt hsub;omega
   exact ⟨gv,gv,gv - 1,gv - 1,hBpair_gv,hCpair,
     ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2),
     ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2)⟩
 ·
   have hc1_eq:c1=gv:=by push Not at hc_ex;clear * - hc1_bd hc1_le2 hc_ex;omega
   have hc2_eq:c2=gv:=by push Not at hc_ex;clear * - hc2_bd hc2_le2 hc_ex;omega
   have hCp_er:(gv - 1)::ₘgv::ₘ0≤ Cp.erase c_min:=by
     have hc_eq:c_min=gv - 1:=by
       have hle:=hcmin (gv - 1) (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_of_le hLc_pair (mem_cons_self _ _))))
       have hge:gv - 1≤ c_min:=by
         rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
         · clear * - hc1_eq;omega
         · rcases mem_cons.mp hc with rfl | hc
           · clear * - hc2_eq;omega
           · exact hLc_ge c_min hc
       clear * - hle hge;omega
     have h1:(gv - 1)::ₘ(gv - 1)::ₘgv::ₘ0≤ Cp:=by
       rw [hCp_eq,hc1_eq]
       calc (gv - 1)::ₘ(gv - 1)::ₘgv::ₘ0
           = gv::ₘ((gv - 1)::ₘ(gv - 1)::ₘ0):=by simp only [← singleton_add];abel
         _≤ gv::ₘc2::ₘLcM:=cons_le_cons gv (le_trans hLc_pair (le_cons_self _ _))
     rcases Multiset.le_iff_exists_add.mp h1 with ⟨R,hR⟩;rw [hR,hc_eq];simp only [cons_add,Multiset.zero_add,erase_cons_head];exact cons_le_cons (gv - 1) (cons_le_cons gv (zero_le _))
   have hLb_ne0:LbM≠ 0:=by intro h0;rw [h0,card_zero] at hLb_ge2;omega
   have hgv_Lb:gv ∈ LbM:=by
     rcases exists_mem_of_ne_zero hLb_ne0 with ⟨x,hx⟩
     rwa [← hLb_all x hx]
   by_cases ha12:a1≤ a2
   · have hb_a1:b_min=a1:=by
       have hle:=hbmin a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · rfl
       · rcases mem_cons.mp hb with rfl | hb
         · clear * - hle ha12;omega
         · have:=hLb_all b_min hb;clear * - this hb_lt;omega
     refine ⟨a2,gv,gv,gv - 1,?_,?_,hc2_eq ▸ hnd2,ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2)⟩
     · rw [hBp_eq,hb_a1,erase_cons_head];exact _B hgv_Lb
     · rwa [cons_swap] at hCp_er
   · have hb_a2:b_min=a2:=by
       have hle:=hbmin a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · clear * - hle ha12;omega
       · rcases mem_cons.mp hb with rfl | hb
         · rfl
         · have:=hLb_all b_min hb;clear * - this hb_lt;omega
     refine ⟨a1,gv,gv,gv - 1,?_,?_,hc1_eq ▸ hnd1,ch_H3__an (_N (by clear * - hgv4;omega) hM_ge2)⟩
     · rw [hBp_eq,hb_a2];exact _S hgv_Lb
     · rwa [cons_swap] at hCp_er

private lemma ch_H3__aC {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ) - 1)
   (hU_eq:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1))
   (hb0_eq:(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega)=gv - 1)
   (hc0_eq:(LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - hk_lo hk_lt this;omega)=gv - 1)
   (hgapC : ∃ y ∈ Cp,y≤ gv - 2) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 have hb0_in_LbM:gv - 1 ∈ LbM:=by rw [← hLb_coe,← hb0_eq];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in_LcM:gv - 1 ∈ LcM:=by rw [← hLc_coe,← hc0_eq];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hM_ge2 : ∀ u ∈ Bp+Cp,2≤ u:=fun u hu => by
   rcases mem_add.mp hu with h | h
   · have:=(hB_bd u h).1;clear * - this;omega
   · have:=(hC_bd u h).1;clear * - this;omega
 have hLb_ge : ∀ x ∈ LbM,gv - 1≤ x:=fun x hx => by
   rw [← hLb_coe] at hx;rcases mem_iff_getElem.mp (mem_coe.mp hx) with ⟨i,hi,rfl⟩;have h1:=_j hLb_s (Nat.zero_le i) hi;have hb0':Lb[0]'hLb_pos=gv - 1:=hb0_eq;clear * - h1 hb0';omega
 have hLc_ge : ∀ y ∈ LcM,gv - 1≤ y:=fun y hy => by
   rw [← hLc_coe] at hy;rcases mem_iff_getElem.mp (mem_coe.mp hy) with ⟨i,hi,rfl⟩;have h1:=_j hLc_s (Nat.zero_le i) hi;have hc0':Lc[0]'hLc_pos=gv - 1:=hc0_eq;clear * - h1 hc0';omega
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_eq
 have htightB:_e Lb (k+1)=(Lb[0]'hLb_pos)+_f Lb k:=by
   have hL_eq':(c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=hL_eq;have hU_eq':(c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=hU_eq;have hb0':Lb[0]'hLb_pos=gv - 1:=hb0_eq;have hc0':Lc[0]'hLc_pos=gv - 1:=hc0_eq;clear * - hL_eq' hU_eq' hstepB hstepC hb0' hc0' hgv4;omega
 rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
 rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with
   ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
 rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with
   ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
 rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with
   ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
 have hb0_B2L:gv - 1 ∈ B2Lf:=by rw [hB2Lf_eq,← hb0_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
 have hc0_C1L:gv - 1 ∈ C1Lf:=by rw [hC1Lf_eq,← hc0_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
 have hb0_B1U:gv - 1 ∈ B1Uf:=by rw [hB1Uf_eq,← hb0_eq];exact _R (by omega) hLb_pos
 have hc0_C2U:gv - 1 ∈ C2Uf:=by rw [hC2Uf_eq,← hc0_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
 set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf;set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
 have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
 have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
   have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · left;exact ⟨h1,by clear * - h1 htot;omega⟩
   · right;exact ⟨h1,by clear * - h1 htot;omega⟩
 have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
     (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
   have h1:B1U.card+C1U.card+1=f1:=by
     simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
   have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
     have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
   rcases hf1 with rfl | rfl
   · right;exact ⟨by clear * - h1 htot;omega,h1⟩
   · left;exact ⟨by clear * - h1 htot;omega,h1⟩
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];clear * - hL_eq;omega
 have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gv : ℤ)+(-1 : ℤ):=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
   have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;clear * - hb hc hU_eq;omega
 have hcloseL:=_ac (s := -1) hgv4 le_rfl le_rfl (by omega)
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 hdiff_L
 have hcloseU:=_ac (s := -1) hgv4 le_rfl le_rfl (by omega)
   hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
   (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
   (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 hdiff_U

 have hsideL:c1≤ gv - 2→ _v d p q s_rem B C∨(a2=gv - 1 ∧ ∀ x ∈ B2Lf,x=gv - 1):=fun hc1_le => by
   have hT1L : ∃ z1 ∈ C1L,(z1 : ℤ)≤ (gv : ℤ)+(-1 : ℤ) - 1∧C1L.erase z1≠ 0 ∧
       ((gv : ℤ)+(-1 : ℤ) - (z1 : ℤ)≤ 2∨c1 ∈ C1L.erase z1 ∨ ∃ m ∈ B1L+C1L.erase z1,(m : ℤ)=(gv : ℤ)+(-1 : ℤ)) :=
     ⟨c1,mem_cons_self c1 _,by clear * - hc1_le hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C1L,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C1L)),
         by clear * - hgv4;omega⟩)⟩
   by_cases hB2_ex : ∃ b' ∈ B2Lf,b'≠ gv - 1
   · left;rcases hB2_ex with ⟨b',hb'_mem,hb'_ne⟩
     have hb'_gv:b'=gv:=by
       have h1:=hLb_ge b' (by rw [hLb_spL];exact mem_add.mpr (Or.inr hb'_mem))
       have h2:=(hB_bd b' (by rw [hBp_eq,hLb_spL];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr hb'_mem))))).2
       clear * - h1 h2 hb'_ne;omega
     exact hcloseL hT1L (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_gv;omega,Or.inr (Or.inl (by clear * - hb'_gv;omega))⟩)
   push Not at hB2_ex
   by_cases ha2_ne:a2≠ gv - 1
   · left;refine hcloseL hT1L ?_
     by_cases hlt:a2 < gv - 1
     · left;exact ⟨a2,mem_cons_self a2 _,by clear * - hlt hgv4;omega,
         by rw [erase_cons_head];exact _a hb0_B2L,
         Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B2L)),
           by clear * - hgv4;omega⟩)⟩
     · right;have ha2_gv:a2=gv:=by
         have:=(hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))).2
         clear * - this hlt ha2_ne;omega
       exact ⟨a2,mem_cons_self a2 _,by clear * - ha2_gv;omega,Or.inr (Or.inl (by clear * - ha2_gv;omega))⟩
   exact Or.inr ⟨by clear * - ha2_ne;omega,hB2_ex⟩
 have hsideU:c2≤ gv - 2→ _v d p q s_rem B C∨(a1=gv - 1 ∧ ∀ x ∈ B1Uf,x=gv - 1):=fun hc2_le => by
   have hT1U : ∃ z1 ∈ C2U,(z1 : ℤ)≤ (gv : ℤ)+(-1 : ℤ) - 1∧C2U.erase z1≠ 0 ∧
       ((gv : ℤ)+(-1 : ℤ) - (z1 : ℤ)≤ 2∨c2 ∈ C2U.erase z1 ∨ ∃ m ∈ B2U+C2U.erase z1,(m : ℤ)=(gv : ℤ)+(-1 : ℤ)) :=
     ⟨c2,mem_cons_self c2 _,by clear * - hc2_le hgv4;omega,
       by rw [erase_cons_head];exact _a hc0_C2U,
       Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inr (by rw [erase_cons_head];exact hc0_C2U)),
         by clear * - hgv4;omega⟩)⟩
   by_cases hB1_ex : ∃ b' ∈ B1Uf,b'≠ gv - 1
   · left;rcases hB1_ex with ⟨b',hb'_mem,hb'_ne⟩
     have hb'_gv:b'=gv:=by
       have h1:=hLb_ge b' (by rw [hLb_spU];exact mem_add.mpr (Or.inl hb'_mem))
       have h2:=(hB_bd b' (by rw [hBp_eq,hLb_spU];exact mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inl hb'_mem))))).2
       clear * - h1 h2 hb'_ne;omega
     exact hcloseU hT1U (Or.inr ⟨b',mem_cons_of_mem hb'_mem,by clear * - hb'_gv;omega,Or.inr (Or.inl (by clear * - hb'_gv;omega))⟩)
   push Not at hB1_ex
   by_cases ha1_ne:a1≠ gv - 1
   · left;refine hcloseU hT1U ?_
     by_cases hlt:a1 < gv - 1
     · left;exact ⟨a1,mem_cons_self a1 _,by clear * - hlt hgv4;omega,
         by rw [erase_cons_head];exact _a hb0_B1U,
         Or.inr (Or.inr ⟨gv - 1,mem_add.mpr (Or.inl (by rw [erase_cons_head];exact hb0_B1U)),
           by clear * - hgv4;omega⟩)⟩
     · right;have ha1_gv:a1=gv:=by
         have:=(hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)).2
         clear * - this hlt ha1_ne;omega
       exact ⟨a1,mem_cons_self a1 _,by clear * - ha1_gv;omega,Or.inr (Or.inl (by clear * - ha1_gv;omega))⟩
   exact Or.inr ⟨by clear * - ha1_ne;omega,hB1_ex⟩
 have hgap12:c1≤ gv - 2∨c2≤ gv - 2:=by
   rcases hgapC with ⟨y,hy,hyle⟩;rw [hCp_eq] at hy;rcases mem_cons.mp hy with rfl | hy
   · exact Or.inl hyle
   · rcases mem_cons.mp hy with rfl | hy
     · exact Or.inr hyle
     · have:=hLc_ge y hy;clear * - this hyle hgv4;omega
 have hB2C2:B2L.sum=C2L.sum+(gv - 1):=by
   have hb:=congrArg Multiset.sum (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L hgv4;omega
 have hB1C1U:B1U.sum=C1U.sum+(gv - 1):=by
   have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s;simp only [B1U,C1U,sum_cons,h1,h2];clear * - hU_eq hgv4;omega
 by_cases hc1_le:c1≤ gv - 2
 · rcases hsideL hc1_le with hR | ⟨ha2_eq,hB2_ex⟩
   · exact Or.inl hR
   by_cases hc2_le:c2≤ gv - 2
   · rcases hsideU hc2_le with hR | ⟨ha1_eq,hB1_ex⟩
     · exact Or.inl hR

     have hLb_all : ∀ x ∈ LbM,x=gv - 1:=by
       have hb0':Lb[0]'hLb_pos=gv - 1:=hb0_eq
       have hall : ∀ x ∈ Lb,x=Lb[0]'hLb_pos:=by
         by_cases hk0:k=0
         · exact _aU hLb_s hk_lt_Lb htightB (Or.inl ⟨hk0,fun x hx => by
             have hx_B2:x ∈ B2Lf:=by rw [hB2Lf_eq,← hLb_len,hk0,Nat.sub_zero,List.take_length];exact mem_coe.mpr hx
             have:=hB2_ex x hx_B2;clear * - this hb0';omega⟩)
         · have hLk_in:Lb[k]'hk_lt_Lb ∈ B1Uf:=by
             rw [hB1Uf_eq];exact mem_coe.mpr (mem_iff_getElem.mpr
               ⟨k,by change k < (Lb.take (k+1)).length;rw [length_take];clear * - hk_lt_Lb;omega,by simp only [getElem_take];rfl⟩)
           exact _aU hLb_s hk_lt_Lb htightB (Or.inr ⟨by clear * - hk0;omega,
             by have:=hB1_ex _ hLk_in;clear * - this hb0';omega⟩)
       intro x hx;rw [← hLb_coe] at hx;rw [hall x (mem_coe.mp hx),hb0']
     have hgv_Lc:gv ∈ LcM:=by
       by_contra hnv
       have hLc_all : ∀ y ∈ LcM,y=gv - 1:=fun y hy => by
         have h1:=hLc_ge y hy
         have h2:=(hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).2
         have hne:y≠ gv:=fun h => hnv (h ▸ hy);clear * - h1 h2 hne;omega
       have hB2_mul:B2L.sum=B2L.card * (gv - 1):=by
         have hrep:B2L=Multiset.replicate B2L.card (gv - 1) :=
           _m (fun x hx => by
             rcases mem_cons.mp hx with rfl | hx;exact ha2_eq;exact hB2_ex x hx)
         rw [hrep,sum_replicate,smul_eq_mul,card_replicate]
       have hC2f_mul:C2Lf.sum=C2Lf.card * (gv - 1):=by
         have hrep:C2Lf=Multiset.replicate C2Lf.card (gv - 1) :=
           _m (fun y hy =>
             hLc_all y (by rw [hLc_spL];exact mem_add.mpr (Or.inr hy)))
         rw [hrep,sum_replicate,smul_eq_mul,card_replicate]
       have h1:(gv - 1) ∣ B2L.card * (gv - 1):=⟨B2L.card,Nat.mul_comm _ _⟩
       have h2:(gv - 1) ∣ C2Lf.card * (gv - 1)+(gv - 1):=⟨C2Lf.card+1,by ring⟩
       have hd:=Nat.dvd_sub h1 h2
       have hC2s:C2L.sum=c2+C2Lf.sum:=by simp [C2L]
       rw [show B2L.card * (gv - 1) - (C2Lf.card * (gv - 1)+(gv - 1))=c2 by
         clear * - hB2C2 hB2_mul hC2f_mul hC2s;omega] at hd
       have:=Nat.le_of_dvd (by clear * - hc2_bd;omega) hd;clear * - this hc2_le hgv4;omega
     right;intro b_min hb hbmin c_min hc hcmin
     have hb_eq:b_min=gv - 1:=by
       rw [hBp_eq] at hb;rcases mem_cons.mp hb with rfl | hb
       · exact ha1_eq
       · rcases mem_cons.mp hb with rfl | hb
         · exact ha2_eq
         · exact hLb_all b_min hb
     have hBpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Bp.erase b_min:=by
       rw [hBp_eq,hb_eq,ha1_eq,ha2_eq,erase_cons_head];exact _B hb0_in_LbM
     have hc_cases:c_min=c1∨c_min=c2:=by
       have hle:=hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · exact Or.inl rfl
       · rcases mem_cons.mp hc with rfl | hc
         · exact Or.inr rfl
         · have:=hLc_ge c_min hc;clear * - this hle hc1_le hgv4;omega
     rcases hc_cases with rfl | rfl
     · refine ⟨gv - 1,gv - 1,c2,gv,hBpair,?_,ha2_eq ▸ hnd2,_N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hCp_eq,erase_cons_head];exact _B hgv_Lc
     · refine ⟨gv - 1,gv - 1,c1,gv,hBpair,?_,ha1_eq ▸ hnd1,_N (by clear * - hgv4;omega) hM_ge2⟩
       rw [hCp_eq];exact _S hgv_Lc
   ·
     have hc2_eq:c2=gv:=by
       have hne:c2≠ gv - 1:=fun h => hnd2 (gv - 1)
         (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_of_mem (ha2_eq ▸ mem_cons_self a2 _))))
         ⟨ha2_eq ▸ dvd_refl _,h ▸ dvd_refl _⟩
       clear * - hc2_bd hc2_le hne;omega
     have hC2Lf_2 : ∀ y ∈ C2Lf,y=gv - 1∨y=gv:=fun y hy => by
       have hyM:y ∈ LcM:=by rw [hLc_spL];exact mem_add.mpr (Or.inr hy)
       have h1:=hLc_ge y hyM
       have h2:=(hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hyM))).2
       clear * - h1 h2;omega
     have hC2f_sum:C2Lf.sum=C2Lf.card * (gv - 1)+C2Lf.count gv:=by
       have h1:=(ch_H3__au (a:=gv - 1) (by
         intro y hy;rw [show gv - 1+1=gv by clear * - hgv4;omega];exact hC2Lf_2 y hy)).1
       rwa [show gv - 1+1=gv by clear * - hgv4;omega] at h1
     have hB2_mul:B2L.sum=B2L.card * (gv - 1):=by
       have hrep:B2L=Multiset.replicate B2L.card (gv - 1) :=
         _m (fun x hx => by
           rcases mem_cons.mp hx with rfl | hx;exact ha2_eq;exact hB2_ex x hx)
       rw [hrep,sum_replicate,smul_eq_mul,card_replicate]
     have hd_cnt:(gv - 1) ∣ (C2Lf.count gv+1):=by
       have h1:(gv - 1) ∣ B2L.card * (gv - 1):=⟨B2L.card,Nat.mul_comm _ _⟩;have h2:(gv - 1) ∣ (C2Lf.card+2) * (gv - 1):=⟨C2Lf.card+2,Nat.mul_comm _ _⟩
       have hC2s:C2L.sum=gv+C2Lf.sum:=by simp [C2L,hc2_eq]
       have hd:=Nat.dvd_sub h1 h2
       rwa [show B2L.card * (gv - 1) - (C2Lf.card+2) * (gv - 1)=C2Lf.count gv+1 by
         have hexp:(C2Lf.card+2) * (gv - 1)=C2Lf.card * (gv - 1)+2 * (gv - 1):=by ring
         clear * - hB2C2 hB2_mul hC2s hC2f_sum hgv4 hexp;omega] at hd
     have hC2f_ge2:2≤ C2Lf.count gv:=by
       have:=Nat.le_of_dvd (Nat.succ_pos _) hd_cnt;clear * - this hgv4;omega

     have hB2f_ge2:2≤ B2Lf.card:=by
       by_contra hlt
       have h1:B2Lf.card=1:=by
         have:=congrArg Multiset.card (show B2Lf=(gv - 1)::ₘB2Lf.erase (gv - 1) by exact (cons_erase hb0_B2L).symm)
         rw [card_cons] at this;clear * - this hlt;omega
       have hB2s:B2L.sum=2 * (gv - 1):=by rw [hB2_mul];simp [B2L,h1]
       have hC2_ge:gv≤ C2L.sum:=by simp [C2L,hc2_eq]
       clear * - hB2C2 hB2s hC2_ge hgv4;omega

     have hBp_cnt:3≤ Bp.count (gv - 1):=by
       have h1:B2Lf.count (gv - 1)=B2Lf.card:=by
         nth_rw 1 [_m hB2_ex];rw [count_replicate_self]
       rw [hBp_L,count_add];simp only [B2L,ha2_eq,count_cons_self];clear * - h1 hB2f_ge2;omega
     right;intro b_min hb hbmin c_min hc hcmin
     have hc_eq:c_min=c1:=by
       have hle:=hcmin c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
       rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
       · rfl
       · rcases mem_cons.mp hc with rfl | hc
         · clear * - hle hc1_le hc2_eq hgv4;omega
         · have:=hLc_ge c_min hc;clear * - this hle hc1_le hgv4;omega
     have hCpair:gv::ₘgv::ₘ0≤ Cp.erase c_min:=by
       have hsub:C2Lf≤ Cp.erase c_min:=by
         rw [hCp_eq,hc_eq,erase_cons_head,hLc_spL];exact le_trans (le_add_left _ _) (le_cons_self _ _)
       exact le_trans (ch_H3__w hC2f_ge2) hsub
     have hBpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Bp.erase b_min:=by
       apply ch_H3__w
       have hsub:Bp.count (gv - 1) - 1≤ (Bp.erase b_min).count (gv - 1):=by
         by_cases h:b_min=gv - 1
         · rw [h,Multiset.count_erase_self]
         · rw [Multiset.count_erase_of_ne (Ne.symm h)];omega
       clear * - hBp_cnt hsub;omega
     exact ⟨gv - 1,gv - 1,gv,gv,hBpair,hCpair,
       _N (by clear * - hgv4;omega) hM_ge2,
       _N (by clear * - hgv4;omega) hM_ge2⟩
 ·
   have hc2_le:c2≤ gv - 2:=by rcases hgap12 with h | h;exact absurd h hc1_le;exact h
   rcases hsideU hc2_le with hR | ⟨ha1_eq,hB1_ex⟩
   · exact Or.inl hR
   have hc1_eq:c1=gv:=by
     have hne:c1≠ gv - 1:=fun h => hnd1 (gv - 1)
       (mem_add.mpr (Or.inl (by rw [hBp_eq];exact ha1_eq ▸ mem_cons_self a1 _)))
       ⟨ha1_eq ▸ dvd_refl _,h ▸ dvd_refl _⟩
     clear * - hc1_bd hc1_le hne;omega
   have hC1Uf_2 : ∀ y ∈ C1Uf,y=gv - 1∨y=gv:=fun y hy => by
     have hyM:y ∈ LcM:=by rw [hLc_spU];exact mem_add.mpr (Or.inl hy)
     have h1:=hLc_ge y hyM
     have h2:=(hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hyM))).2
     clear * - h1 h2;omega
   have hC1f_sum:C1Uf.sum=C1Uf.card * (gv - 1)+C1Uf.count gv:=by
     have h1:=(ch_H3__au (a:=gv - 1) (by
       intro y hy;rw [show gv - 1+1=gv by clear * - hgv4;omega];exact hC1Uf_2 y hy)).1
     rwa [show gv - 1+1=gv by clear * - hgv4;omega] at h1
   have hB1_mul:B1U.sum=B1U.card * (gv - 1):=by
     have hrep:B1U=Multiset.replicate B1U.card (gv - 1) :=
       _m (fun x hx => by
         rcases mem_cons.mp hx with rfl | hx;exact ha1_eq;exact hB1_ex x hx)
     rw [hrep,sum_replicate,smul_eq_mul,card_replicate]
   have hd_cnt:(gv - 1) ∣ (C1Uf.count gv+1):=by
     have h1:(gv - 1) ∣ B1U.card * (gv - 1):=⟨B1U.card,Nat.mul_comm _ _⟩;have h2:(gv - 1) ∣ (C1Uf.card+2) * (gv - 1):=⟨C1Uf.card+2,Nat.mul_comm _ _⟩
     have hC1s:C1U.sum=gv+C1Uf.sum:=by simp [C1U,hc1_eq]
     have hd:=Nat.dvd_sub h1 h2
     rwa [show B1U.card * (gv - 1) - (C1Uf.card+2) * (gv - 1)=C1Uf.count gv+1 by
       have hexp:(C1Uf.card+2) * (gv - 1)=C1Uf.card * (gv - 1)+2 * (gv - 1):=by ring
       clear * - hB1C1U hB1_mul hC1s hC1f_sum hgv4 hexp;omega] at hd
   have hC1f_ge2:2≤ C1Uf.count gv:=by
     have:=Nat.le_of_dvd (Nat.succ_pos _) hd_cnt;clear * - this hgv4;omega
   have hB1f_ge2:2≤ B1Uf.card:=by
     by_contra hlt
     have h1:B1Uf.card=1:=by simp only [hB1Uf_c] at hlt ⊢;clear * - hlt;omega
     have hB1s:B1U.sum=2 * (gv - 1):=by rw [hB1_mul];simp [B1U,h1]
     have hC1_ge:gv≤ C1U.sum:=by simp [C1U,hc1_eq]
     clear * - hB1C1U hB1s hC1_ge hgv4;omega
   have hBp_cnt:3≤ Bp.count (gv - 1):=by
     have h1:B1Uf.count (gv - 1)=B1Uf.card:=by
       nth_rw 1 [_m hB1_ex];rw [count_replicate_self]
     rw [hBp_U,count_add];simp only [B1U,ha1_eq,count_cons_self];clear * - h1 hB1f_ge2;omega
   right;intro b_min hb hbmin c_min hc hcmin
   have hc_eq:c_min=c2:=by
     have hle:=hcmin c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
     rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc
     · clear * - hle hc2_le hc1_eq hgv4;omega
     · rcases mem_cons.mp hc with rfl | hc
       · rfl
       · have:=hLc_ge c_min hc;clear * - this hle hc2_le hgv4;omega
   have hCpair:gv::ₘgv::ₘ0≤ Cp.erase c_min:=by
     have hsub:C1Uf≤ Cp.erase c_min:=by
       have hCp':Cp=c2::ₘ(c1::ₘLcM):=by rw [hCp_eq];exact cons_swap c1 c2 LcM
       rw [hCp',hc_eq,erase_cons_head,hLc_spU];exact le_trans (le_add_right _ _) (le_cons_self _ _)
     exact le_trans (ch_H3__w hC1f_ge2) hsub
   have hBpair:(gv - 1)::ₘ(gv - 1)::ₘ0≤ Bp.erase b_min:=by
     apply ch_H3__w
     have hsub:Bp.count (gv - 1) - 1≤ (Bp.erase b_min).count (gv - 1):=by
       by_cases h:b_min=gv - 1
       · rw [h,Multiset.count_erase_self]
       · rw [Multiset.count_erase_of_ne (Ne.symm h)];omega
     clear * - hBp_cnt hsub;omega
   exact ⟨gv - 1,gv - 1,gv,gv,hBpair,hCpair,
     _N (by clear * - hgv4;omega) hM_ge2,
     _N (by clear * - hgv4;omega) hM_ge2⟩

private lemma _cB {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (hgap2:(∃ x ∈ Bp,x≤ gv - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gv : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
     -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_bd:3≤ b0∧b0≤ gv:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos))))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos))))
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_le;set s : ℤ := ((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) - (gv : ℤ);set t : ℤ := -((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ)) - (gv : ℤ)
 have hst_bd : -1≤ s ∧ -1≤ t∧s+t≤ 0∧(gv : ℤ)+(gv : ℤ)+s+t≤ (b0 : ℤ)+(c0 : ℤ):=by
   have hdiff_le:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s,t];clear * - hL_ge hU_le hdiff_le hb0_bd hc0_bd;omega

 have hk'_lo:f1 - 3 - min (f1 - 3) LbM.card≤ r - 1:=by dsimp [r];clear * - hk_lt hr_ge1;omega
 have hk'_lt:r - 1 < min (f1 - 3) LcM.card:=by dsimp [r];clear * - hk_lo hk_lt hr_ge1;omega
 have hswap_r1:f1 - 3 - (r - 1)=k+1:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hswap_r2:f1 - 3 - (r - 1+1)=k:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hBC_pq':C.card+B.card=p+q:=by clear * - hBC_pq;omega
 have hnd1':_G (Cp+Bp) c1 a1:=ch_H3__an (ch_H3__aI hnd1);have hnd2':_G (Cp+Bp) c2 a2:=ch_H3__an (ch_H3__aI hnd2)
 have hst_cases:(s=1∧t = -1)∨(s = -1∧t=1)∨(s=0∧t=0) ∨
     (s=0∧t = -1)∨(s = -1∧t=0)∨(s = -1∧t = -1):=by clear * - hst_bd;omega
 rcases hst_cases with ⟨hs1,ht_m1⟩ | ⟨hsm1,ht1⟩ | ⟨hs0,ht0⟩ | ⟨hs0,htm1⟩ | ⟨hsm1,ht0⟩ | ⟨hsm1,htm1⟩
 ·
   left
   rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
   rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
   have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
   have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
   set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
   have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
   have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
     have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
     have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
   have hc1_in':c1 ∈ C1L.erase c0:=by
     have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
     rw [h1,erase_cons_head];exact mem_cons_self c1 _
   have ha2_in':a2 ∈ B2L.erase b0:=by
     have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
     rw [h1,erase_cons_head];exact mem_cons_self a2 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
     (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
     (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hs1;clear * - hs1;omega)
     ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_bd;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_bd;omega,_a ha2_in',Or.inr (Or.inl ha2_in')⟩)
 ·
   left
   rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
   rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
   have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
   have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
   set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
   have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
   have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q)∨(B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
     have h1:B1U.card+C1U.card+1=f1:=by simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
     have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inr ⟨by omega,h1⟩;exact Or.inl ⟨by omega,h1⟩
   have hc2_in':c2 ∈ C2U.erase c0:=by
     have h1:C2U=c0::ₘ(c2::ₘC2Uf.erase c0):=by dsimp [C2U];rw [cons_swap,cons_erase hc0_C2U]
     rw [h1,erase_cons_head];exact mem_cons_self c2 _
   have ha1_in':a1 ∈ B1U.erase b0:=by
     have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
     rw [h1,erase_cons_head];exact mem_cons_self a1 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
     (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
     (by have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
         have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc
         simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;dsimp [t] at ht1;clear * - hb hc ht1;omega)
     ⟨c0,mem_cons_of_mem hc0_C2U,by clear * - hc0_bd;omega,_a hc2_in',Or.inr (Or.inl hc2_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hb0_bd;omega,_a ha1_in',Or.inr (Or.inl ha1_in')⟩)
 ·
   exfalso
   have hb0_eq:b0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hc0_eq:c0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hb0_eq (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
   have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hc0_eq (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
   dsimp [s] at hs0;rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hs0
   push_cast at hs0
   have hca:c1=a1:=by
     have hd:(gv : ℤ) ∣ ((c1 : ℤ) - (a1 : ℤ)):=⟨(1+(k : ℤ) - (r : ℤ)),by nlinarith only [hs0]⟩
     by_cases hle:a1≤ c1
     · have hd':gv ∣ (c1 - a1):=Int.ofNat_dvd.mp (by rwa [show ((c1 - a1 : ℕ) : ℤ)=(c1 : ℤ) - (a1 : ℤ) by omega])
       by_cases h0:c1 - a1=0;omega;have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
     · have hd':gv ∣ (a1 - c1):=Int.ofNat_dvd.mp (by have:=dvd_neg.mpr hd;rwa [show ((a1 - c1 : ℕ) : ℤ) = -((c1 : ℤ) - (a1 : ℤ)) by omega])
       have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
   exact hnd1 a1 (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_self a1 _))) ⟨dvd_refl a1,hca ▸ dvd_refl a1⟩
 ·
   exact ch_H3__b0 hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
     hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hB_gcd hC_gcd hk_lo hk_lt
     (by dsimp [s,r] at hs0;change (c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ);clear * - hs0;omega)
     (by dsimp [t,r] at htm1;rw [← hr_sub] at htm1;change (c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1);clear * - htm1;omega)
 ·
   have hres:=ch_H3__b0 hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
     hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hC_gcd hB_gcd hk'_lo hk'_lt
     (by rw [hswap_r1];dsimp [t] at ht0;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ);clear * - ht0;omega)
     (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega)
   exact hres.imp ch_H3__b7 ch_H3__ci
 ·
   have hL_eq:(c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=by
     dsimp [s,r] at hsm1;clear * - hsm1;omega
   have hU_eq:(c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=by
     dsimp [t,r] at htm1;rw [← hr_sub] at htm1;clear * - htm1;omega
   have hb0c0_ge:2 * gv - 2≤ b0+c0:=by clear * - hst_bd hsm1 htm1;omega
   have hbc_cases:(b0=gv∧c0=gv)∨(b0=gv∧c0=gv - 2)∨(b0=gv - 2∧c0=gv) ∨
       (b0=gv∧c0=gv - 1)∨(b0=gv - 1∧c0=gv)∨(b0=gv - 1∧c0=gv - 1):=by
     clear * - hb0_bd hc0_bd hb0c0_ge;omega
   rcases hbc_cases with ⟨hbv,hcv⟩ | ⟨hbv,hc2⟩ | ⟨hb2,hcv⟩ | ⟨hbv,hc1⟩ | ⟨hb1,hcv⟩ | ⟨hb1,hc1⟩
   ·
     exfalso
     have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hbv (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
     have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hcv (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
     dsimp [s,t] at hsm1 htm1
     rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hsm1
     rw [_aR hLc_all (by clear * - hr_ge1 hr_le_Lc;omega),_aS hLb_all (by clear * - hk_lt_Lb;omega)] at htm1
     push_cast at hsm1 htm1
     have hr1:(r : ℤ)=((r - 1 : ℕ) : ℤ)+1:=by clear * - hr_ge1;omega
     nlinarith only [hsm1,htm1,hr1,hgv4]
   ·
     left
     rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
     rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
     have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
     have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
     set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
     have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
     have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
     have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
     have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
       have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
       have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
         have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
         have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
         simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
       rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
     have hc1_in':c1 ∈ C1L.erase c0:=by
       have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
       rw [h1,erase_cons_head];exact mem_cons_self c1 _
     exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega) hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
       (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
       (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hsm1;clear * - hsm1;omega)
       ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc2 hgv4;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hbv;omega,Or.inr (Or.inl (by clear * - hbv;omega))⟩)
   ·
     exact ch_H3__aL hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hC_gcd hk_lo hk_lt hL_eq hU_eq hb2 hcv
   ·
     exact ch_H3__aD hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hB_gcd hk_lo hk_lt hL_eq hU_eq hbv hc1
   ·
     have hres:=ch_H3__aD hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
       hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hC_gcd hk'_lo hk'_lt
       (by rw [hswap_r1];dsimp [t] at htm1;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ) - 1;clear * - htm1;omega)
       (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega) hcv hb1
     exact hres.imp ch_H3__b7 ch_H3__ci
   ·
     rcases hgap2 with hgapB | hgapC
     · have hres:=ch_H3__aC hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
         hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hk'_lo hk'_lt
         (by rw [hswap_r1];dsimp [t] at htm1;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ) - 1;clear * - htm1;omega)
         (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega) hc1 hb1 hgapB
       exact hres.imp ch_H3__b7 ch_H3__ci
     · exact ch_H3__aC hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
         hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hk_lo hk_lt hL_eq hU_eq hb1 hc1 hgapC

private lemma ch_H3__bA {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (htail:(∃ x ∈ LbM,x≤ gv - 2)∨(∃ y ∈ LcM,y≤ gv - 2))
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gv : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
     -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_bd:3≤ b0∧b0≤ gv:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos))))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos))))
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_le;set s : ℤ := ((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) - (gv : ℤ);set t : ℤ := -((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ)) - (gv : ℤ)
 have hst_bd : -1≤ s ∧ -1≤ t∧s+t≤ 0∧(gv : ℤ)+(gv : ℤ)+s+t≤ (b0 : ℤ)+(c0 : ℤ):=by
   have hdiff_le:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s,t];clear * - hL_ge hU_le hdiff_le hb0_bd hc0_bd;omega

 have hk'_lo:f1 - 3 - min (f1 - 3) LbM.card≤ r - 1:=by dsimp [r];clear * - hk_lt hr_ge1;omega
 have hk'_lt:r - 1 < min (f1 - 3) LcM.card:=by dsimp [r];clear * - hk_lo hk_lt hr_ge1;omega
 have hswap_r1:f1 - 3 - (r - 1)=k+1:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hswap_r2:f1 - 3 - (r - 1+1)=k:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hBC_pq':C.card+B.card=p+q:=by clear * - hBC_pq;omega
 have hnd1':_G (Cp+Bp) c1 a1:=ch_H3__an (ch_H3__aI hnd1);have hnd2':_G (Cp+Bp) c2 a2:=ch_H3__an (ch_H3__aI hnd2)
 have hbc_tail2:b0≤ gv - 2∨c0≤ gv - 2:=by
   rcases htail with ⟨x,hx,hle⟩ | ⟨y,hy,hle⟩
   · left
     have hx':x ∈ Lb:=by rw [← mem_coe,hLb_coe];exact hx
     rcases mem_iff_getElem.mp hx' with ⟨i,hi,rfl⟩;exact le_trans (_j hLb_s (Nat.zero_le i) hi) hle
   · right
     have hy':y ∈ Lc:=by rw [← mem_coe,hLc_coe];exact hy
     rcases mem_iff_getElem.mp hy' with ⟨i,hi,rfl⟩;exact le_trans (_j hLc_s (Nat.zero_le i) hi) hle
 have hst_cases:(s=1∧t = -1)∨(s = -1∧t=1)∨(s=0∧t=0) ∨
   (s=0∧t = -1)∨(s = -1∧t=0)∨(s = -1∧t = -1):=by clear * - hst_bd;omega
 rcases hst_cases with ⟨hs1,ht_m1⟩ | ⟨hsm1,ht1⟩ | ⟨hs0,ht0⟩ | ⟨hs0,htm1⟩ | ⟨hsm1,ht0⟩ | ⟨hsm1,htm1⟩
 ·
   left
   rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
   rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
   have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
   have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
   set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
   have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
   have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
     have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
     have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
   have hc1_in':c1 ∈ C1L.erase c0:=by
     have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
     rw [h1,erase_cons_head];exact mem_cons_self c1 _
   have ha2_in':a2 ∈ B2L.erase b0:=by
     have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
     rw [h1,erase_cons_head];exact mem_cons_self a2 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
     (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
     (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hs1;clear * - hs1;omega)
     ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_bd;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_bd;omega,_a ha2_in',Or.inr (Or.inl ha2_in')⟩)
 ·
   left
   rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
   rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
   have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
   have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
   set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
   have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
   have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q)∨(B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
     have h1:B1U.card+C1U.card+1=f1:=by simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
     have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inr ⟨by omega,h1⟩;exact Or.inl ⟨by omega,h1⟩
   have hc2_in':c2 ∈ C2U.erase c0:=by
     have h1:C2U=c0::ₘ(c2::ₘC2Uf.erase c0):=by dsimp [C2U];rw [cons_swap,cons_erase hc0_C2U]
     rw [h1,erase_cons_head];exact mem_cons_self c2 _
   have ha1_in':a1 ∈ B1U.erase b0:=by
     have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
     rw [h1,erase_cons_head];exact mem_cons_self a1 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
     (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
     (by have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
         have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc
         simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;dsimp [t] at ht1;clear * - hb hc ht1;omega)
     ⟨c0,mem_cons_of_mem hc0_C2U,by clear * - hc0_bd;omega,_a hc2_in',Or.inr (Or.inl hc2_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hb0_bd;omega,_a ha1_in',Or.inr (Or.inl ha1_in')⟩)
 ·
   exfalso
   have hb0_eq:b0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hc0_eq:c0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hb0_eq (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
   have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hc0_eq (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
   dsimp [s] at hs0;rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hs0
   push_cast at hs0
   have hca:c1=a1:=by
     have hd:(gv : ℤ) ∣ ((c1 : ℤ) - (a1 : ℤ)):=⟨(1+(k : ℤ) - (r : ℤ)),by nlinarith only [hs0]⟩
     by_cases hle:a1≤ c1
     · have hd':gv ∣ (c1 - a1):=Int.ofNat_dvd.mp (by rwa [show ((c1 - a1 : ℕ) : ℤ)=(c1 : ℤ) - (a1 : ℤ) by omega])
       by_cases h0:c1 - a1=0;omega;have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
     · have hd':gv ∣ (a1 - c1):=Int.ofNat_dvd.mp (by have:=dvd_neg.mpr hd;rwa [show ((a1 - c1 : ℕ) : ℤ) = -((c1 : ℤ) - (a1 : ℤ)) by omega])
       have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
   exact hnd1 a1 (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_self a1 _))) ⟨dvd_refl a1,hca ▸ dvd_refl a1⟩
 · exfalso;rcases hbc_tail2 with h | h <;> (clear * - h hst_bd hs0 htm1 hb0_bd hc0_bd hgv4;omega)
 · exfalso;rcases hbc_tail2 with h | h <;> (clear * - h hst_bd hsm1 ht0 hb0_bd hc0_bd hgv4;omega)
 ·
   have hL_eq:(c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=by
     dsimp [s,r] at hsm1;clear * - hsm1;omega
   have hU_eq:(c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=by
     dsimp [t,r] at htm1;rw [← hr_sub] at htm1;clear * - htm1;omega
   have hb0c0_ge:2 * gv - 2≤ b0+c0:=by clear * - hst_bd hsm1 htm1;omega
   have hbc_cases:(b0=gv∧c0=gv)∨(b0=gv∧c0=gv - 2)∨(b0=gv - 2∧c0=gv) ∨
       (b0=gv∧c0=gv - 1)∨(b0=gv - 1∧c0=gv)∨(b0=gv - 1∧c0=gv - 1):=by
     clear * - hb0_bd hc0_bd hb0c0_ge;omega
   rcases hbc_cases with ⟨hbv,hcv⟩ | ⟨hbv,hc2⟩ | ⟨hb2,hcv⟩ | ⟨hbv,hc1⟩ | ⟨hb1,hcv⟩ | ⟨hb1,hc1⟩
   ·
     exfalso
     have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hbv (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
     have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hcv (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
     dsimp [s,t] at hsm1 htm1
     rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hsm1
     rw [_aR hLc_all (by clear * - hr_ge1 hr_le_Lc;omega),_aS hLb_all (by clear * - hk_lt_Lb;omega)] at htm1
     push_cast at hsm1 htm1
     have hr1:(r : ℤ)=((r - 1 : ℕ) : ℤ)+1:=by clear * - hr_ge1;omega
     nlinarith only [hsm1,htm1,hr1,hgv4]
   ·
     left
     rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
     rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
     have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
     have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
     set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
     have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
     have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
     have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
     have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
       have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
       have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
         have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
         have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
         simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
       rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
     have hc1_in':c1 ∈ C1L.erase c0:=by
       have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
       rw [h1,erase_cons_head];exact mem_cons_self c1 _
     exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega) hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
       (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
       (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hsm1;clear * - hsm1;omega)
       ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc2 hgv4;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hbv;omega,Or.inr (Or.inl (by clear * - hbv;omega))⟩)
   ·
     exact ch_H3__aL hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hC_gcd hk_lo hk_lt hL_eq hU_eq hb2 hcv
   · exfalso;rcases hbc_tail2 with h | h <;> (clear * - h hbv hc1 hgv4;omega)
   · exfalso;rcases hbc_tail2 with h | h <;> (clear * - h hb1 hcv hgv4;omega)
   · exfalso;rcases hbc_tail2 with h | h <;> (clear * - h hb1 hc1 hgv4;omega)

private lemma proof_H3 :
   root_H3:=by
 intro d p q s v a1 a2 c1 c2 B C LbM LcM hv4 hp4 hpq hpq_s hB_sum hC_sum
   hB_gcd hC_gcd hB4 hC4 hBC_pq hB3 hC3 hvB hvmaxB hvC hvmaxC hBp_eq hCp_eq
   hnd1 hnd2 hnot_const hA1 htail
 set Bp:=B.erase v;set Cp:=C.erase v;have hB_eq:B=v::ₘBp:=(cons_erase hvB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hLb_ne:LbM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hBp_eq;rw [card_cons,card_cons] at this;clear * - this hBp3;omega)
 have hLc_ne:LcM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hCp_eq;rw [card_cons,card_cons] at this;clear * - this hCp3;omega)
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ v:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hvmaxB x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmaxC y (mem_of_mem_erase hy)⟩
 have hgap2:(∃ x ∈ Bp,x≤ v - 2)∨(∃ y ∈ Cp,y≤ v - 2):=by
   rcases htail with ⟨x,hx,hle⟩ | ⟨y,hy,hle⟩
   · exact Or.inl ⟨x,by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx),hle⟩
   · exact Or.inr ⟨y,by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy),hle⟩
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=v::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=v::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 have hBs:v+a1+a2+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=v::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   rw [hB_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have hCs:v+c1+c2+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=v::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   rw [hC_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hLb3 : ∀ x ∈ LbM,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).1
 have hLc3 : ∀ y ∈ LcM,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).1
 set k_lo:=p - 3 - min (p - 3) Lc.length;set k_hi:=min (p - 3) Lb.length
 have hQ_lo : -((v : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k_lo) : ℤ) - (a1+_e Lb k_lo : ℤ):=by
   by_cases hp3_le_Lc:p - 3≤ LcM.card
   · have hklo0:k_lo=0:=by dsimp [k_lo];rw [Nat.min_eq_left (by rw [hLc_len];exact hp3_le_Lc),Nat.sub_self]
     rw [hklo0,Nat.sub_zero];have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero];clear * - ha1_bd hc1_bd hv4;omega
   · have hkl_pos:LcM.card < p - 3:=by clear * - hp3_le_Lc;omega
     have hklo_eq:k_lo=p - 3 - Lc.length:=by dsimp [k_lo];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
     have hr_eq:p - 3 - k_lo=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
     have hU:=_aw hp4 hpq (Or.inl rfl) le_rfl hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
     dsimp only at hU
     rwa [← hklo_eq,← hr_eq] at hU
 have hP_hi:(c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (v : ℤ) - 2 :=
   _bD hp4 hpq le_rfl hBs hCs hcard_tot (card_pos.mpr hLb_ne)
     ha1_bd.1 ha2_bd.2 hc1_bd.2 hc2_bd.1 hLb3 hLc3
 change _v d p q s B C
 rcases ch_H3__c6 hv4 le_rfl hp4 hpq (Or.inl rfl)
   hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
   hnd1 hnd2 hnot_const hgap2 hP_hi hQ_lo with hR | ⟨k,hk_lo,hk_lt,hL_ge,hU_le⟩
 · exact hR
 · rcases ch_H3__bA hv4 hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd
     hnd1 hnd2 hB_gcd hC_gcd htail hk_lo hk_lt hL_ge hU_le with hR | hA1'
   · exact hR
   · exact absurd hA1' hA1

private lemma ch_H4__bM {d p q s_rem gv f1 k a1 a2 c1 c2 : ℕ}
   {B C Bp Cp LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gv::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=a1::ₘa2::ₘLbM) (hCp_eq:Cp=c1::ₘc2::ₘLcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd1:_G (Bp+Cp) a1 c1) (hnd2:_G (Bp+Cp) a2 c2)
   (hB_gcd:B.gcd=1) (hC_gcd:C.gcd=1)
   (hgap2:(∃ x ∈ Bp,x≤ gv - 2)∨(∃ y ∈ Cp,y≤ gv - 2))
   (hLb_ge : ∀ x ∈ LbM,gv - 1≤ x) (hLc_ge : ∀ y ∈ LcM,gv - 1≤ y)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gv : ℤ) - 1≤ (c1+_e (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (a1+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(c1+_f (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (a1+_e (LbM.sort (· ≤ ·)) (k+1) : ℤ) ≤
     -((gv : ℤ) - 1)) :
   _v d p q s_rem B C∨_bx Bp Cp:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hr_ge1:1≤ r:=by dsimp [r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo hk_lt;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_bd:3≤ b0∧b0≤ gv:=hB_bd b0 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos))))
 have hc0_bd:3≤ c0∧c0≤ gv:=hC_bd c0 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos))))
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hstepB:=_w hLb_s hk_lt_Lb
 have hstepC:=_w hLc_s (k:=r - 1) (by clear * - hr_ge1 hr_le_Lc;omega)
 have hr_succ:r - 1+1=r:=by clear * - hr_ge1;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hr_ge1;omega
 rw [hr_succ] at hstepC;rw [hr_sub] at hU_le;set s : ℤ := ((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) - (gv : ℤ);set t : ℤ := -((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ)) - (gv : ℤ)
 have hst_bd : -1≤ s ∧ -1≤ t∧s+t≤ 0∧(gv : ℤ)+(gv : ℤ)+s+t≤ (b0 : ℤ)+(c0 : ℤ):=by
   have hdiff_le:((c1+_e Lc r : ℤ) - (a1+_f Lb k : ℤ)) -
       ((c1+_f Lc (r - 1) : ℤ) - (a1+_e Lb (k+1) : ℤ))≤ (b0 : ℤ)+(c0 : ℤ):=by
     clear * - hstepB hstepC;omega
   dsimp [s,t];clear * - hL_ge hU_le hdiff_le hb0_bd hc0_bd;omega

 have hk'_lo:f1 - 3 - min (f1 - 3) LbM.card≤ r - 1:=by dsimp [r];clear * - hk_lt hr_ge1;omega
 have hk'_lt:r - 1 < min (f1 - 3) LcM.card:=by dsimp [r];clear * - hk_lo hk_lt hr_ge1;omega
 have hswap_r1:f1 - 3 - (r - 1)=k+1:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hswap_r2:f1 - 3 - (r - 1+1)=k:=by dsimp [r];clear * - hr_ge1 hk_lt;omega
 have hBC_pq':C.card+B.card=p+q:=by clear * - hBC_pq;omega
 have hnd1':_G (Cp+Bp) c1 a1:=ch_H3__an (ch_H3__aI hnd1);have hnd2':_G (Cp+Bp) c2 a2:=ch_H3__an (ch_H3__aI hnd2)
 have hst_cases:(s=1∧t = -1)∨(s = -1∧t=1)∨(s=0∧t=0) ∨
     (s=0∧t = -1)∨(s = -1∧t=0)∨(s = -1∧t = -1):=by clear * - hst_bd;omega
 rcases hst_cases with ⟨hs1,ht_m1⟩ | ⟨hsm1,ht1⟩ | ⟨hs0,ht0⟩ | ⟨hs0,htm1⟩ | ⟨hsm1,ht0⟩ | ⟨hsm1,htm1⟩
 ·
   left
   rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
   rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
   have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
   have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
   set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
   have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
   have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
     have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
     have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
   have hc1_in':c1 ∈ C1L.erase c0:=by
     have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
     rw [h1,erase_cons_head];exact mem_cons_self c1 _
   have ha2_in':a2 ∈ B2L.erase b0:=by
     have h1:B2L=b0::ₘ(a2::ₘB2Lf.erase b0):=by dsimp [B2L];rw [cons_swap,cons_erase hb0_B2L]
     rw [h1,erase_cons_head];exact mem_cons_self a2 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
     (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
     (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hs1;clear * - hs1;omega)
     ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc0_bd;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hb0_bd;omega,_a ha2_in',Or.inr (Or.inl ha2_in')⟩)
 ·
   left
   rcases _O LbM (k+1) (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Uf,B2Uf,hLb_spU,hB1Uf_c,hB1Uf_s,_,hB1Uf_eq⟩
   rcases _a1 LcM (r - 1) (by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega) with ⟨C1Uf,C2Uf,hLc_spU,hC1Uf_c,hC1Uf_s,_,hC2Uf_eq⟩
   have hb0_B1U:b0 ∈ B1Uf:=by rw [hB1Uf_eq];exact _R (by omega) hLb_pos
   have hc0_C2U:c0 ∈ C2Uf:=by rw [hC2Uf_eq];exact _R (by clear * - hLc_len hr_ge1 hr_le_Lc;omega) hLc_pos
   set B1U:=a1::ₘB1Uf;set B2U:=a2::ₘB2Uf;set C1U:=c1::ₘC1Uf;set C2U:=c2::ₘC2Uf
   have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hLb_spU];dsimp [B1U,B2U];simp only [← singleton_add];abel
   have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hLc_spU];dsimp [C1U,C2U];simp only [← singleton_add];abel
   have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
   have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q)∨(B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
     have h1:B1U.card+C1U.card+1=f1:=by simp only [B1U,C1U,card_cons,hB1Uf_c,hC1Uf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4 hr_ge1;omega
     have htot:B1U.card+C1U.card+1+(B2U.card+C2U.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl;exact Or.inr ⟨by omega,h1⟩;exact Or.inl ⟨by omega,h1⟩
   have hc2_in':c2 ∈ C2U.erase c0:=by
     have h1:C2U=c0::ₘ(c2::ₘC2Uf.erase c0):=by dsimp [C2U];rw [cons_swap,cons_erase hc0_C2U]
     rw [h1,erase_cons_head];exact mem_cons_self c2 _
   have ha1_in':a1 ∈ B1U.erase b0:=by
     have h1:B1U=b0::ₘ(a1::ₘB1Uf.erase b0):=by dsimp [B1U];rw [cons_swap,cons_erase hb0_B1U]
     rw [h1,erase_cons_head];exact mem_cons_self a1 _
   exact _ac (s:=1) hgv4 le_rfl (by omega) le_rfl hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_bd hC_bd
     (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2 (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1
     (by have h1:B1Uf.sum=_e Lb (k+1):=hB1Uf_s;have h2:C1Uf.sum=_f Lc (r - 1):=hC1Uf_s
         have hb:=congrArg Multiset.sum (show B=gv::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc
         simp only [B1U,C1U,sum_cons,h1,h2] at hb hc;dsimp [t] at ht1;clear * - hb hc ht1;omega)
     ⟨c0,mem_cons_of_mem hc0_C2U,by clear * - hc0_bd;omega,_a hc2_in',Or.inr (Or.inl hc2_in')⟩
     (Or.inl ⟨b0,mem_cons_of_mem hb0_B1U,by clear * - hb0_bd;omega,_a ha1_in',Or.inr (Or.inl ha1_in')⟩)
 ·
   exfalso
   have hb0_eq:b0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hc0_eq:c0=gv:=by clear * - hst_bd hs0 ht0 hb0_bd hc0_bd;omega
   have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hb0_eq (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
   have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hc0_eq (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
   dsimp [s] at hs0;rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hs0
   push_cast at hs0
   have hca:c1=a1:=by
     have hd:(gv : ℤ) ∣ ((c1 : ℤ) - (a1 : ℤ)):=⟨(1+(k : ℤ) - (r : ℤ)),by nlinarith only [hs0]⟩
     by_cases hle:a1≤ c1
     · have hd':gv ∣ (c1 - a1):=Int.ofNat_dvd.mp (by rwa [show ((c1 - a1 : ℕ) : ℤ)=(c1 : ℤ) - (a1 : ℤ) by omega])
       by_cases h0:c1 - a1=0;omega;have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
     · have hd':gv ∣ (a1 - c1):=Int.ofNat_dvd.mp (by have:=dvd_neg.mpr hd;rwa [show ((a1 - c1 : ℕ) : ℤ) = -((c1 : ℤ) - (a1 : ℤ)) by omega])
       have:=Nat.le_of_dvd (by omega) hd';clear * - this ha1_bd hc1_bd;omega
   exact hnd1 a1 (mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_cons_self a1 _))) ⟨dvd_refl a1,hca ▸ dvd_refl a1⟩
 ·
   exact ch_H3__b0 hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
     hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hB_gcd hC_gcd hk_lo hk_lt
     (by dsimp [s,r] at hs0;change (c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ);clear * - hs0;omega)
     (by dsimp [t,r] at htm1;rw [← hr_sub] at htm1;change (c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1);clear * - htm1;omega)
 ·
   have hres:=ch_H3__b0 hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
     hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hC_gcd hB_gcd hk'_lo hk'_lt
     (by rw [hswap_r1];dsimp [t] at ht0;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ);clear * - ht0;omega)
     (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega)
   exact hres.imp ch_H3__b7 ch_H3__ci
 ·
   have hL_eq:(c1+_e Lc (f1 - 3 - k) : ℤ) - (a1+_f Lb k : ℤ)=(gv : ℤ) - 1:=by
     dsimp [s,r] at hsm1;clear * - hsm1;omega
   have hU_eq:(c1+_f Lc (f1 - 3 - (k+1)) : ℤ) - (a1+_e Lb (k+1) : ℤ) = -((gv : ℤ) - 1):=by
     dsimp [t,r] at htm1;rw [← hr_sub] at htm1;clear * - htm1;omega
   have hb0c0_ge:2 * gv - 2≤ b0+c0:=by clear * - hst_bd hsm1 htm1;omega
   have hbc_cases:(b0=gv∧c0=gv)∨(b0=gv∧c0=gv - 2)∨(b0=gv - 2∧c0=gv) ∨
       (b0=gv∧c0=gv - 1)∨(b0=gv - 1∧c0=gv)∨(b0=gv - 1∧c0=gv - 1):=by
     clear * - hb0_bd hc0_bd hb0c0_ge;omega
   rcases hbc_cases with ⟨hbv,hcv⟩ | ⟨hbv,hc2⟩ | ⟨hb2,hcv⟩ | ⟨hbv,hc1⟩ | ⟨hb1,hcv⟩ | ⟨hb1,hc1⟩
   ·
     exfalso
     have hLb_all : ∀ x ∈ Lb,x=gv:=_C hLb_s hLb_pos hbv (fun u hu => (hB_bd u (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLb_coe];exact mem_coe.mpr hu)))).2)
     have hLc_all : ∀ y ∈ Lc,y=gv:=_C hLc_s hLc_pos hcv (fun u hu => (hC_bd u (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem (by rw [← hLc_coe];exact mem_coe.mpr hu)))).2)
     dsimp [s,t] at hsm1 htm1
     rw [_aS hLc_all hr_le_Lc,_aR hLb_all (by clear * - hk_lt_Lb;omega)] at hsm1
     rw [_aR hLc_all (by clear * - hr_ge1 hr_le_Lc;omega),_aS hLb_all (by clear * - hk_lt_Lb;omega)] at htm1
     push_cast at hsm1 htm1
     have hr1:(r : ℤ)=((r - 1 : ℕ) : ℤ)+1:=by clear * - hr_ge1;omega
     nlinarith only [hsm1,htm1,hr1,hgv4]
   ·
     left
     rcases _a1 LbM k (by rw [← hLb_len];clear * - hk_lt_Lb;omega) with ⟨B1Lf,B2Lf,hLb_spL,hB1Lf_c,hB1Lf_s,_,hB2Lf_eq⟩
     rcases _O LcM r (by rw [← hLc_len];exact hr_le_Lc) with ⟨C1Lf,C2Lf,hLc_spL,hC1Lf_c,hC1Lf_s,_,hC1Lf_eq⟩
     have hb0_B2L:b0 ∈ B2Lf:=by rw [hB2Lf_eq];exact _R (by clear * - hLb_len hk_lt_Lb;omega) hLb_pos
     have hc0_C1L:c0 ∈ C1Lf:=by rw [hC1Lf_eq];exact _R (by clear * - hr_ge1;omega) hLc_pos
     set B1L:=a1::ₘB1Lf;set B2L:=a2::ₘB2Lf;set C1L:=c1::ₘC1Lf;set C2L:=c2::ₘC2Lf
     have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hLb_spL];dsimp [B1L,B2L];simp only [← singleton_add];abel
     have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hLc_spL];dsimp [C1L,C2L];simp only [← singleton_add];abel
     have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
     have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q)∨(B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
       have h1:B1L.card+C1L.card+1=f1:=by simp only [B1L,C1L,card_cons,hB1Lf_c,hC1Lf_c,r];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hf1_ge4;omega
       have htot:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
         have hBc:=congrArg Multiset.card (show B=gv::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
         have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
         simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
       rcases hf1 with rfl | rfl;exact Or.inl ⟨h1,by omega⟩;exact Or.inr ⟨h1,by omega⟩
     have hc1_in':c1 ∈ C1L.erase c0:=by
       have h1:C1L=c0::ₘ(c1::ₘC1Lf.erase c0):=by dsimp [C1L];rw [cons_swap,cons_erase hc0_C1L]
       rw [h1,erase_cons_head];exact mem_cons_self c1 _
     exact _ac (s := -1) hgv4 le_rfl le_rfl (by omega) hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_bd hC_bd
       (mem_cons_self a1 _) (mem_cons_self c1 _) hnd1 (mem_cons_self a2 _) (mem_cons_self c2 _) hnd2
       (by have h1:B1Lf.sum=_f Lb k:=hB1Lf_s;have h2:C1Lf.sum=_e Lc r:=hC1Lf_s;simp only [B1L,C1L,sum_cons,h1,h2];dsimp [s] at hsm1;clear * - hsm1;omega)
       ⟨c0,mem_cons_of_mem hc0_C1L,by clear * - hc2 hgv4;omega,_a hc1_in',Or.inr (Or.inl hc1_in')⟩
       (Or.inr ⟨b0,mem_cons_of_mem hb0_B2L,by clear * - hbv;omega,Or.inr (Or.inl (by clear * - hbv;omega))⟩)
   · exfalso
     have hb0_ge:gv - 1≤ b0:=hLb_ge b0 (by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos))
     clear * - hb0_ge hb2 hgv4;omega
   ·
     exact ch_H3__aD hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
       hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hB_gcd hk_lo hk_lt hL_eq hU_eq hbv hc1
   ·
     have hres:=ch_H3__aD hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
       hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hC_gcd hk'_lo hk'_lt
       (by rw [hswap_r1];dsimp [t] at htm1;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ) - 1;clear * - htm1;omega)
       (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega) hcv hb1
     exact hres.imp ch_H3__b7 ch_H3__ci
   ·
     rcases hgap2 with hgapB | hgapC
     · have hres:=ch_H3__aC hgv4 hp4 hpq hf1 hC_eq hB_eq hCp_eq hBp_eq
         hC_sum hB_sum hpq_s hBC_pq' hC_bd hB_bd hnd1' hnd2' hk'_lo hk'_lt
         (by rw [hswap_r1];dsimp [t] at htm1;change (a1+_e Lb (k+1) : ℤ) - (c1+_f Lc (r - 1) : ℤ)=(gv : ℤ) - 1;clear * - htm1;omega)
         (by rw [hswap_r2,hr_succ];dsimp [s] at hsm1;change (a1+_f Lb k : ℤ) - (c1+_e Lc r : ℤ) = -((gv : ℤ) - 1);clear * - hsm1;omega) hc1 hb1 hgapB
       exact hres.imp ch_H3__b7 ch_H3__ci
     · exact ch_H3__aC hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
         hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd1 hnd2 hk_lo hk_lt hL_eq hU_eq hb1 hc1 hgapC

private lemma proof_H4 :
   root_H4:=by
 intro d p q s v a1 a2 c1 c2 B C LbM LcM hv4 hp4 hpq hpq_s hB_sum hC_sum
   hB_gcd hC_gcd hB4 hC4 hBC_pq hB3 hC3 hvB hvmaxB hvC hvmaxC hBp_eq hCp_eq
   hnd1 hnd2 hnot_const hgap2 hA1 hLb_ge hLc_ge
 set Bp:=B.erase v;set Cp:=C.erase v;have hB_eq:B=v::ₘBp:=(cons_erase hvB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hLb_ne:LbM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hBp_eq;rw [card_cons,card_cons] at this;clear * - this hBp3;omega)
 have hLc_ne:LcM≠ 0:=card_pos.mp (by
   have:=congrArg Multiset.card hCp_eq;rw [card_cons,card_cons] at this;clear * - this hCp3;omega)
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ v:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hvmaxB x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmaxC y (mem_of_mem_erase hy)⟩

 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hBc:=congrArg Multiset.card (show B=v::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   have hCc:=congrArg Multiset.card (show C=v::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   simp only [card_cons] at hBc hCc;clear * - hBC_pq hBc hCc;omega
 have hBs:v+a1+a2+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=v::ₘa1::ₘa2::ₘLbM by rw [hB_eq,hBp_eq])
   rw [hB_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have hCs:v+c1+c2+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=v::ₘc1::ₘc2::ₘLcM by rw [hC_eq,hCp_eq])
   rw [hC_sum] at this;simp only [sum_cons] at this;clear * - this;omega
 have ha1_bd:=hB_bd a1 (by rw [hBp_eq];exact mem_cons_self a1 _)
 have ha2_bd:=hB_bd a2 (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_self a2 _))
 have hc1_bd:=hC_bd c1 (by rw [hCp_eq];exact mem_cons_self c1 _)
 have hc2_bd:=hC_bd c2 (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_self c2 _))
 have hLb3 : ∀ x ∈ LbM,3≤ x:=fun x hx => (hB_bd x (by rw [hBp_eq];exact mem_cons_of_mem (mem_cons_of_mem hx))).1
 have hLc3 : ∀ y ∈ LcM,3≤ y:=fun y hy => (hC_bd y (by rw [hCp_eq];exact mem_cons_of_mem (mem_cons_of_mem hy))).1
 set k_lo:=p - 3 - min (p - 3) Lc.length;set k_hi:=min (p - 3) Lb.length
 have hQ_lo : -((v : ℤ) - 2)≤ (c1+_f Lc (p - 3 - k_lo) : ℤ) - (a1+_e Lb k_lo : ℤ):=by
   by_cases hp3_le_Lc:p - 3≤ LcM.card
   · have hklo0:k_lo=0:=by dsimp [k_lo];rw [Nat.min_eq_left (by rw [hLc_len];exact hp3_le_Lc),Nat.sub_self]
     rw [hklo0,Nat.sub_zero];have hmin0:_e Lb 0=0:=rfl;rw [hmin0,Nat.cast_zero,add_zero];clear * - ha1_bd hc1_bd hv4;omega
   · have hkl_pos:LcM.card < p - 3:=by clear * - hp3_le_Lc;omega
     have hklo_eq:k_lo=p - 3 - Lc.length:=by dsimp [k_lo];rw [Nat.min_eq_right (by rw [hLc_len];clear * - hkl_pos;omega)]
     have hr_eq:p - 3 - k_lo=Lc.length:=by rw [hklo_eq,hLc_len];clear * - hkl_pos;omega
     have hU:=_aw hp4 hpq (Or.inl rfl) le_rfl hBs hCs hcard_tot ha2_bd.1 hc2_bd.2 hLb3 hkl_pos
     dsimp only at hU
     rwa [← hklo_eq,← hr_eq] at hU
 have hP_hi:(c1+_e Lc (p - 3 - k_hi) : ℤ) - (a1+_f Lb k_hi : ℤ)≤ (v : ℤ) - 2 :=
   _bD hp4 hpq le_rfl hBs hCs hcard_tot (card_pos.mpr hLb_ne)
     ha1_bd.1 ha2_bd.2 hc1_bd.2 hc2_bd.1 hLb3 hLc3
 change _v d p q s B C
 rcases ch_H3__c6 hv4 le_rfl hp4 hpq (Or.inl rfl)
   hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hLb_ne hLc_ne hB_bd hC_bd
   hnd1 hnd2 hnot_const hgap2 hP_hi hQ_lo with hR | ⟨k,hk_lo,hk_lt,hL_ge,hU_le⟩
 · exact hR
 · rcases ch_H4__bM hv4 hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd
     hnd1 hnd2 hB_gcd hC_gcd hgap2 hLb_ge hLc_ge hk_lo hk_lt hL_ge hU_le with hR | hA1'
   · exact hR
   · exact absurd hA1' hA1

private lemma root_main :
    root_H1 → root_H2 → root_H3 → root_H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax _hm1 hnot_const hgap2 h2m
  rcases h2m with ⟨a1, a2, c1, c2, LbM, LcM, hBp_eq, hCp_eq, hnd1, hnd2⟩
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · by_cases hA1 : ∀ b_min ∈ B.erase v, (∀ x ∈ B.erase v, b_min ≤ x) →
        ∀ c_min ∈ C.erase v, (∀ y ∈ C.erase v, c_min ≤ y) →
          ∃ b1 b2 d1 d2 : ℕ,
            b1 ::ₘ b2 ::ₘ 0 ≤ (B.erase v).erase b_min ∧
            d1 ::ₘ d2 ::ₘ 0 ≤ (C.erase v).erase c_min ∧
            (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b1 ∧ g ∣ d1)) ∧
            (∀ g ∈ B.erase v + C.erase v, ¬ (g ∣ b2 ∧ g ∣ d2))
    · exact h2 d p q s v B C hv4 hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hnot_const hgap2 hA1
    · by_cases htail : (∃ x ∈ LbM, x ≤ v - 2) ∨ (∃ y ∈ LcM, y ≤ v - 2)
      · exact h3 d p q s v a1 a2 c1 c2 B C LbM LcM hv4 hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hBp_eq hCp_eq hnd1 hnd2 hnot_const hA1 htail
      · push Not at htail
        have hLb_ge : ∀ x ∈ LbM, v - 1 ≤ x := fun x hx => by have := htail.1 x hx; omega
        have hLc_ge : ∀ y ∈ LcM, v - 1 ≤ y := fun y hy => by have := htail.2 y hy; omega
        exact h4 d p q s v a1 a2 c1 c2 B C LbM LcM hv4 hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hBp_eq hCp_eq hnd1 hnd2 hnot_const hgap2 hA1
          hLb_ge hLc_ge
  · exact h1 d p q s w v a1 a2 c1 c2 B C LbM LcM hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hBp_eq hCp_eq hnd1 hnd2 hnot_const hgap2

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 :=
  root_main proof_H1 proof_H2 proof_H3 proof_H4

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2.solution_impl
