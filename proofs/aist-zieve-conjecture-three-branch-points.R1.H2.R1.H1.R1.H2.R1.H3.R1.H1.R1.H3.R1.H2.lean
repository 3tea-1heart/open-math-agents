import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

-- Proof of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2 (m = 1, p = 3)
-- Credit: @pokemonlover1234
--
-- Proves H2 (leaf-free two-sided r = 2 with 4 <= w, ((B.erase w) + (C.erase v)).gcd = 1, p = 3).
-- Strategy: reserve an endpoint-safe no-divisor pair (r1, r2) in T2; because f1 = p = 3, every
-- T1 is either a singleton star (k = 0/2) or a two-part pair {x}, {y} with x != y (automatic
-- 2 * gcd(x, y) <= max(x, y)). Step 1 exhausts all unconditional M1 gluings (including w2 = v2
-- ties via multiTree_edge_tt_star); failure pins (Lb, Lc) into three rigid cases:
-- Case A (exists x < y): y - x = w - v, closed by direct k = 1 or alt-glue at (w, y0)/(w, x0).
-- Case B (common element c in Lb and Lc): Lc = [c^b], closed by C_6 + c-stars + 1 multi-tree.
-- Case C (all x >= y + v - 1): forces 3 <= |Lc| and w ~ 2c, closed by alt k = 0 or C_6 + c-stars + 1 MT.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_erase_add_one card_erase_of_mem card_pos card_replicate card_singleton card_zero cons_add cons_erase cons_le_cons cons_ne_zero cons_swap count_add count_cons count_eq_zero count_erase_self count_replicate_self eq_replicate erase_add_right_pos erase_comm erase_cons_head erase_le exists_mem_of_ne_zero gcd_dvd induction_on insert_eq_cons le_add_left le_cons_self le_sum_of_mem map_cons mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_singleton_self ofList one_le_count_iff_mem pair_comm replicate_add replicate_le_replicate replicate_one replicate_succ replicate_zero singleton_add singleton_ne_zero sum_add sum_cons sum_replicate sum_singleton)
open List (ofFn)
open Finset (add_sum_erase card_bij card_product card_univ mem_erase mem_filter mem_image mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aC {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bh {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _a1 {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _aa {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _Y {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ak {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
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

private lemma _aJ {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _v (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _aq (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_v,_v,cons_swap]

private lemma _y {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _D {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _d {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _a6 {d w v r1 r2 : ℕ} {br cr:Multiset ℕ}
   (_hne:w≠ v)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   ((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v:=by
 set g:=((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd
 by_cases hg1:g≤ 1
 · have hsum2:=_a (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add] at hsum2
   have hle1:g * (br.card+cr.card)≤ br.card+cr.card:=by nlinarith only [hg1]
   have hmin_le:2 * min w v≤ w+v:=by omega
   clear * - hsum2 hle1 hbsum hcsum hmin_le;omega
 · have hg2:2≤ g:=by omega
   have hgr1:g ∣ r1:=gcd_dvd (mem_cons_of_mem hr1);have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem hr2);have hg_not_mem:g ∉ br+cr:=hnodiv g hg2 hgr1 hgr2
   have hge_2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
     have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hx2:2≤ x:=hge2 x hx;rcases hgx with ⟨k,rfl⟩
     have hk0:k≠ 0:=by intro hk;subst hk;omega
     have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hg_not_mem hx
     have hk2:2≤ k:=by omega
     nlinarith only [hk2,hg2]
   have hsum_2g:=_a (s:=br+cr) (m:=2 * g) hge_2g;rw [card_add,sum_add] at hsum_2g
   have hmul_eq:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
   have hmin_le:2 * min w v≤ w+v:=by omega
   clear * - hsum_2g hmul_eq hbsum hcsum hmin_le;omega

private lemma _aw {m:Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,x≤ k) :
   m.sum≤ m.card * k:=by
 induction m using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [sum_cons,card_cons,Nat.add_mul,one_mul];clear * - ha ht;omega

private lemma _aS {m:Multiset ℕ} (k : ℕ) :
   m.filter (· ≠ k)+Multiset.replicate (m.count k) k=m:=by
 induction m using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:a=k
   · subst h
     rw [Multiset.filter_cons_of_neg t (by simp),Multiset.count_cons_self,
       replicate_succ,add_cons,ih]
   · rw [Multiset.filter_cons_of_pos t h,Multiset.count_cons_of_ne (Ne.symm h),
       cons_add,ih]

private noncomputable def _R {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_R p a).card

private lemma _o {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _R p a↔p.SameCycle a x:=by
 classical
 simp [_R]

private lemma _bK {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _R p a :=
 _o.mpr (SameCycle.refl p a)

private lemma _bj {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_R p a=_R p b:=by
 ext x
 simp only [_o];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _aU {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_R p a) (_R p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_o.mp ha).trans (_o.mp hb).symm)

private lemma _aX {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_R p a={a}:=by
 ext x
 simp only [_o,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ag {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_R p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_o,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bR {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bK p a⟩

private lemma _a7 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ag hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_aX h]

private lemma _az {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ag h]

private lemma _h {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bj h]

private lemma _ac {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_R p⁻¹ a=_R p a:=by
   ext x
   simp only [_o]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _al {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _t {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _S {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _K {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _r {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _u {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_S p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_S p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_t p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_t p]
       exact _K h1
   exact _K (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_t p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_t p]
       exact (_K h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_t p]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_K rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _K hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _K (by rw [hpow n,hn])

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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_t p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_u p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_u p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_t p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_ax p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aK {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_R (swap a b * p) a=_R p a ∪ _R p b:=by
   ext x
   simp only [_o,mem_union];exact _u p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aU hab)]

private lemma _am {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_R (p * swap a b) a=_R p a ∪ _R p b:=by
   ext x
   simp only [_o,mem_union];exact _m p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aU hab)]

private lemma _ba {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_R (swap a b * p) x=_R p x:=by
   ext y
   simp only [_o];exact _ax p ha hb
 simp [oL,horb]

private lemma _aE {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_R (p * swap a b) x=_R p x:=by
   ext y
   simp only [_o];exact _W p ha hb
 simp [oL,horb]

private def _s {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _X {m : ℕ} (p:Perm (Fin m)):_s p 0=0:=rfl

private lemma _F {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _s p i.succ=(p i).succ:=rfl

private lemma _bN {m : ℕ}:_s (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _br {m : ℕ} (p q:Perm (Fin m)):_s (p * q)=_s p * _s q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bU {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _s (p ^ k)=(_s p) ^ k:=by
 induction k with
 | zero => exact _bN
 | succ k ih => rw [pow_succ,pow_succ,_br,ih]

private lemma _L {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_s p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bU,_F] at hk;exact _K (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _K (by rw [← _bU,_F,hk])

private lemma _w {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_s p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_X p);exact Fin.succ_ne_zero i this.symm

private lemma _aZ {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_s p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_s p)⁻¹ = _s p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_X]
   · rw [Perm.inv_eq_iff_eq];simp [_F]
 have hpow : ∀ n : ℤ,(_s p ^ n) a.succ=((p ^ n) a).succ:=by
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

private lemma _a5 {m : ℕ} (p:Perm (Fin m)):oL (_s p) 0=1 :=
 (_a7 (_s p) 0).mpr (_X p)

private lemma _O {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_s p) i.succ=oL p i:=by
 have hbij:_R (_s p) i.succ=(_R p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_o,_w]
   · simp only [_o,mem_image,_L,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bM {m : ℕ} (p:Perm (Fin m)) :
   (_s p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_s p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_X]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_F]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _z {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_s p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_s p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_F]
 have hqu:q u.succ=0:=by simp [q,t,_X]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_t] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _ad {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _s p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _s p)⁻¹ = _s p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _r,hinv_eq,_z,_r]

private def _b {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _T {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_b]

private lemma _a3 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _b p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_b]

private lemma _bb {d₁ d₂ : ℕ} :
   _b (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _aT {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _b (p₁ * q₁) (p₂ * q₂)=_b p₁ p₂ * _b q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_b]

private lemma _ah {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_b p₁ p₂)⁻¹ = _b p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _aT,mul_inv_cancel,mul_inv_cancel,_bb])).symm

private lemma _aM {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_T,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ah,_T,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bi {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_b p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a3,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ah,_a3,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aG {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aM] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aM p₁ p₂ k a⟩

private lemma _aH {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bi] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bi p₁ p₂ k a⟩

private lemma _i {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_b p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aM] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _J {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_R (_b p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_R p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_o,mem_image,_aG];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_o,mem_image];constructor
     · intro hsc;exact absurd hsc (_i p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _V {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_b p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_R (_b p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_R p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_o,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_i p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_o,mem_image,_aH];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _b0 {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _l {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _bm {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _p {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _ar {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _bB {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_l,hx],by rw [_l,hz],
   by rw [_l,hy],?_,?_⟩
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

private lemma _ab {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_t p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_t p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_t p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_t p]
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
 have horb_q:_R q a=_R p a ∪ _R p b:=by
   ext x
   simp only [_o,mem_union];exact _u p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_u p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _ag hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_aU hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_u p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_u p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_u p hab (p x)).mp h with h1 | h2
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_a7 p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_az hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_al q;have hple:=_al p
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

private lemma _P {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_b0];exact _ab p hab

private lemma _aD {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_a7 p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_R p u=Finset.univ:=by
     ext x
     simp only [_o,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _a4 {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_s p)=fullCycleType p+{1}:=by
 have hle:=_al p;simp only [fullCycleType,_bM]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,replicate_one,add_assoc]

private lemma _x {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bR p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_a7,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aC];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_a7 p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _az hu_ne];exact ho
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
       rw [_az hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _g {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _x];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _bx {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_x p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _C {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_x,_x,_x]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_b p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_J]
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
     rw [Finset.disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aL {d₁ d₂ : ℕ}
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
     simp only [Perm.mul_apply,_T]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a3 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_T]
   | inr b =>
     simp only [Perm.mul_apply,_a3]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_T y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a3]
 calc (_b x₁ x₂ * swap j₁ j₂) * (_b y₁ y₂ * swap i₁ i₂) * _b z₁ z₂
     = _b x₁ x₂ * (swap j₁ j₂ * _b y₁ y₂) * swap i₁ i₂ * _b z₁ z₂ := by group
   _=_b x₁ x₂ * (_b y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _b z₁ z₂ := by rw [hcomm]
   _=_b x₁ x₂ * _b y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _b z₁ z₂ := by group
   _=_b x₁ x₂ * _b y₁ y₂ * _b z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_b (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_aT,_aT]
   _=1:=by rw [hxyz₁,hxyz₂,_bb]

private lemma _aB {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_b x₁ x₂ * swap j₁ j₂) (_b y₁ y₂ * swap i₁ i₂) (_b z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aL hxyz₁ hxyz₂ u₁ u₂;rw [_p hxyz'];set y':=_b y₁ y₂ * swap i₁ i₂;set z':=_b z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _i y₁ y₂ u₁ u₂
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
   intro a b;have h1:=(_p hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aG y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_T z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_t] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_p hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aH y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a3 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_t] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _b y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a3]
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

private lemma _bW {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_s x * ty;let y':=_s y;let z':=t * _s z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _s y=_s y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_X,_F]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_X,_F]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_F,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_s x * (ty * _s y) * (t * _s z):=by simp [x',y',z',mul_assoc]
     _=_s x * (_s y * t) * (t * _s z):=by rw [hty_conj]
     _=_s x * _s y * (t * t) * _s z:=by group
     _=_s x * _s y * _s z:=by simp [t]
     _=_s (x * y * z):=by rw [← _br,← _br]
     _=1:=by rw [hxyz,_bN]
 have htr':Transitive x' y' z':=by
   rw [_p hmul];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_X]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_F,_X,haz]⟩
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
       rw [← h',_S g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_s x).SameCycle (y u).succ 0:=_w x (y u);have hnz : ¬ (_s z).SameCycle u.succ 0:=_w z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_P (_s x) hnx;rw [_a4,_O,_a5] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_a4 y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ab (_s z) hnz;rw [_a4,_O,_a5] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_u (_s z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_a5 y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _h hz_sc0,_aK (_s z) hnz,_O,_a5]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_s z).SameCycle u.succ e.succ:=fun h =>
     hne ((_L z u e).mp h)
   have h2 : ¬ (_s z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _w z e h.symm
   refine ⟨by rw [_ba (_s z) h1 h2,_O],fun hsc => ?_⟩
   rcases (_u (_s z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_s z).SameCycle u.succ e.succ:=(_L z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_u (_s z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_aK (_s z) hnz,_O,_a5,
     _h hse]
 · intro e;exact ⟨_O y e,fun f => _L y e f⟩

private lemma _bQ {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _s x * t;let y':=t * _s y;let z':=_s z * t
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
   calc x' * y' * z'=t * _s x * (t * t) * _s y * _s z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_s x * _s y * _s z) * t:=by simp [t,mul_assoc]
     _=t * _s (x * y * z) * t:=by rw [← _br,← _br]
     _=1:=by rw [hxyz,_bN,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_p hmul];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_X]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_F,_X,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_F,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_X,_F]⟩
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
       rw [← h',_S g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_s y).SameCycle u.succ 0:=_w y u;have hnz : ¬ (_s z).SameCycle u.succ 0:=_w z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _s x * t⁻¹ by rw [← htinv],_b0,_a4]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ab (_s y) hny;rw [_a4,_O,_a5] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_P (_s z) hnz;rw [_a4,_O,_a5] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_s y).SameCycle u.succ e.succ:=fun h =>
     hne ((_L y u e).mp h)
   have h2 : ¬ (_s y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _w y e h.symm
   refine ⟨by rw [_ba (_s y) h1 h2,_O],fun hsc => ?_⟩
   rcases (_u (_s y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_s y).SameCycle u.succ e.succ:=(_L y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_u (_s y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_aK (_s y) hny,_O,_a5,
     _h hse]
 · intro e hne
   have h1 : ¬ (_s z).SameCycle u.succ e.succ:=fun h =>
     hne ((_L z u e).mp h)
   have h2 : ¬ (_s z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _w z e h.symm
   refine ⟨by rw [_aE (_s z) h1 h2,_O],fun hsc => ?_⟩
   rcases (_m (_s z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_s z).SameCycle u.succ e.succ:=(_L z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_m (_s z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_am (_s z) hnz,_O,_a5,
     _h hse]

private def _j (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a0 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_j d b c):_j d' b c:=by
 subst h;exact ht

private lemma _I {d : ℕ} {b c:Multiset ℕ}
   (ht:_j d b c):_j d c b:=by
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
   simp only [oL];congr 1;ext v;simp only [_o];exact _r x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_l,hfx,add_comm]
 · rw [_l,hfz]
 · rw [_l,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bz:_j 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_aX (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bA (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bQ hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _s x * t;let y':=t * _s y;let z':=_s z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_s x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _s x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _s x * t⁻¹) ^ n=t * (_s x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _s x * t⁻¹) ^ n=t * (_s x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_R x' g').card=(_R (_s x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_o] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_o] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_o,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_O,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _s x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_F]
     rw [h1,h2,_aZ];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_X]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_X]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ad y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ad y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_z z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_z z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _Q {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_j d b ((y0 - m)::ₘc)) :
   _j (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _g hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _h hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _h hu_face,hgoL]
 rcases _bW hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_s x * swap (y u).succ (0:Fin (d+1));let y1:=_s y;let z1:=swap u.succ (0:Fin (d+1)) * _s z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_z x (y u) g (y u)).mpr hu_face;rw [_h hsc_gu];have hns : ¬ (_s x).SameCycle (y u).succ 0:=_w x (y u);have ho:=_am (_s x) hns;rw [_O,_a5,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_z x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_X]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_X] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aZ y e w).mpr hw1,
       by simpa [y1,_F] using (_z x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_X] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ad z u e w).mpr hw1,
       by simpa [y1,_F] using (_z x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bA (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a0 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bF {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_j d b c) :
   _j (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_S,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_t,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_S,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_t,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_t]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_t]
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
   rw [_p hXYZ'];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_o] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_o,hsc_congr];exact _o.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_R Yp (e,k)=_R y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_o,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_R Zp (e,k)=_R z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_o,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_o,hXp_sc0] at h;exact _o.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_o,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_o.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_o.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_a7 Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _g h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _g hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _bR p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_x]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _x]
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
         rcases _g h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _g h with ⟨u,hu⟩;exact (_bR _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_x,count_add,mul_add,_x]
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
         count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,mem_erase] at h1 h2;exact h2.2.1 h1.2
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_al x;omega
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

private lemma _an {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _ak (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_Y (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_Y (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_y hyc_in hy2_er))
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

private lemma _a2 (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _j d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _j d b c:=by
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
         subst hd1;exact _bz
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
         have hsub_s:=_I hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_a (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_Q (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_I (_a0 (d':=d) (by omega) hatt)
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
         have hatt:=_Q (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a0 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _j d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _aa hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
             have hatt:=_Q (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a0 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _a1 hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _ak (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _j d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_I hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Q (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_I (_a0 (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_Y (by simp) (fun z hz => by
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
                 have hg2_pos:0 < g2:=_Y (by simp) (fun z hz => by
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
               have hsub_s:=_I hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Q (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_I (_a0 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _I (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _a1 hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _a1 hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _aa hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _aa hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _an hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ak hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_Q (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a0 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _an hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ak hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_Q (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_I (_a0 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_Y hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bh hg_pos hgb;have hdc:=_bh hg_pos hgc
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
     have hpos':0 < (b'+c').gcd:=_Y (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bF hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a0 (Nat.div_mul_cancel hdg) hinf

private def _f (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _aA {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_f d b c w v):_f d' b c w v:=by
 subst h;exact ht

private lemma _bq {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_f d b c w v):_f d c b v w:=by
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
 · rw [_l,hfx,add_comm c.card b.card]
 · rw [_l,hfz]
 · rw [_l,hfy]
 · rw [_ac,hzu]
 · rw [_ac,hyu]

private lemma _bo {d₁ d₂ : ℕ}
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
         simp only [τ,swap_mul_self,mul_one,← _aT]
     _=1:=by rw [hxyz₁,hxyz₂,_bb]
 rw [_ar hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_b y₁ y₂).SameCycle e₁ e₂ := _i y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_m (_b y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_m (_b y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _T y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_m (_b y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a3 y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_T]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ah,_T,_S]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_T]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ah]
           rw [hinv,Perm.mul_apply,_T,_S,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_ar hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a3]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_b x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ah,_a3,_S]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _b y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a3]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _b y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ah]
           rw [hinv,Perm.mul_apply,_a3,_S,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_ar hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_S,hgbe]

private lemma _bs {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _f d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _f d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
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
         simp only [τ,swap_mul_self,mul_one,← _aT]
     _=1:=by rw [hxyz₁,hxyz₂,_bb]
 have htr':Transitive x' y' z' :=
   _bo hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_C,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_P (_b y₁ y₂) (_i y₁ y₂ u₁ u₂);rw [_J,_V,hyu₁,hyu₂,_C,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_v,
             cons_add,add_cons,_v]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_ab (_b z₁ z₂) (_i z₁ z₂ u₁ u₂);rw [_J,_V,hzu₁,hzu₂,_C,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_v,
             cons_add,add_cons,_v]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _at {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_j (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _f d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _g (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _h hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _h hxu₁,hgoL,hcard_sub]
 rcases _bW hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_s x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_s x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_s x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_aq _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_s y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_v]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _s z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _s z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _s z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_aq _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _aA hdim
 refine ⟨_s x₀ * swap (y₀ u₁).succ 0,_s y₀,swap u₁.succ 0 * _s z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bw {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_j (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _f d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _bq (_at hw2 hd1 (by omega) (_I hmt))

private lemma _Z {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_al p;omega

private lemma _bJ {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _s x * t;let y':=t * _s y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_F]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_s x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _s x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_s x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_o] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_o] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_O]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _L x (y a) (y b)

private lemma _bI {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_f d (w::ₘbr) (v::ₘcr) w v) :
   _f (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _bQ hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _s x * t;let y':=t * _s y;let z':=_s z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_Z x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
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
   _f d (w::ₘbr) (v::ₘcr) w v →
   _f (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_bI (ih ht);simpa [Nat.add_assoc] using h1

private lemma _ai {d w v : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w) (hv1:1≤ v) (hne:w≠ v)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hgcd:((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v) :
   _f d (w::ₘbr) (v::ₘcr) w v:=by
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hmin:min w v=w:=Nat.min_eq_left (le_of_lt hlt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=v - w:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((v - w)::ₘ(br+cr)).gcd :=
     _Y cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:br.card+cr.card+1≤ d - (w - 1):=by
     have:1 * (br.card+cr.card)≤ ((v - w)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hw1 hbsum;omega
   have hmt:_j (d - w) br ((v - w)::ₘcr):=by
     apply _a2 (br.card+cr.card+1)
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
   have he1:_f (d - (w - 1)) (1::ₘbr) ((v - w+1)::ₘcr) 1 (v - w+1) :=
     _at (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_b7 (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _aA h1 hsh
 · have hmin:min w v=v:=Nat.min_eq_right (le_of_lt hgt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=w - v:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((w - v)::ₘ(br+cr)).gcd :=
     _Y cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:cr.card+br.card+1≤ d - (v - 1):=by
     have:1 * (br.card+cr.card)≤ ((w - v)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hv1 hcsum;omega
   have hmt:_j (d - v) ((w - v)::ₘbr) cr:=by
     apply _a2 (br.card+cr.card+1)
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
   have he1:_f (d - (v - 1)) ((w - v+1)::ₘbr) (1::ₘcr) (w - v+1) 1 :=
     _bw (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_b7 (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _aA h1 hsh

private lemma _b6 (t : ℕ) (ht:1≤ t):_j t {t} {t}:=by
 apply _a2 2
 · simp
 · exact singleton_ne_zero _
 · exact singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _D ht (gcd_dvd (by simp))
   omega

private lemma _ao {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _j d br cr:=by
 apply _a2 (br.card+cr.card)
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

private lemma _b1 {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_j dL brL (t::ₘcrL))
   (hR:_j dR (t::ₘbrR) crR) :
   _f (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_Z x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_f (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _at (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_a7 y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_a7 z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_a7 x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _bx x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _g ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _h hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _h hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_b x₁ x₂ * swap j₁ j₂;let Y:=_b y₁ y₂ * swap i₁ i₂;let Z:=_b z₁ z₂;have hXYZ:X * Y * Z=1:=_aL hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aB hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_b x₁ x₂).SameCycle j₁ j₂ := _i x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_b y₁ y₂).SameCycle i₁ i₂ := _i y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_P (_b x₁ x₂) hnot_x;rw [_C,_J,_V,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_Z x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_Z x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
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
   have h:=_P (_b y₁ y₂) hnot_y;rw [_C,_J,_V,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_b z₁ z₂ from rfl,_C,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_b y₁ y₂ * swap i₁ i₂ from rfl,_am (_b y₁ y₂) hnot_y,
     _J,_V,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_b z₁ z₂ from rfl,_J,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _a8 {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_j d br cr) :
   _f (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_b1 ht1 hd1 hmt (_b6 t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_aA hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _ap {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_j d br cr) :
   _f (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _bq (_a8 ht1 hd1 ht_mem (_I hmt))

private lemma _b5 {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_j d₂ B_t (v_t::ₘC_t)) :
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
 rcases _g hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _h hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _h hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_p hxyz₁'];rw [_p hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_p hxyz₂'];rw [_p hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_b x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_b z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_b y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_aL hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aB hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_p hxyz];rw [_p halg'] at htr'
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
   _i x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _i z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_P (_b x₁⁻¹ x₂⁻¹) hnot_x
   rw [_C,_J,_V,_l,_l,
     _ac,_ac,hfx₁,hfx₂,hfT_eq,_h hsc_x_z1,hxyu₀,
     _h hsc_x_z2,hxyu₂] at h
   rw [← _l X'] at h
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
 have hy_eq:y=_b y₁ y₂ := by simp [y,Y',_ah]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_C,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_P (_b z₁⁻¹ z₂⁻¹) hnot_z
   rw [_C,_J,_V,_l,_l,
     _ac,_ac,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _l Z'] at h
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
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_T,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ah,_T,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_b p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_T,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ah,_T,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_T]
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
       _i z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_W (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _i z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_W (_b z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_b z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _i z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_ac,_aE (_b z₁⁻¹ z₂⁻¹) hw1 hw2,
     _J,_ac]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_m (_b z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_ac,← _h hsc,
     _am (_b z₁⁻¹ z₂⁻¹) hnot_z,_J,_V,
     _ac,_ac,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_b x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _i x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ac,_aE (_b x₁⁻¹ x₂⁻¹) hw1 hw2,
       _J,_ac]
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
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ac,← _h hjw,
       _am (_b x₁⁻¹ x₂⁻¹) hnot_x,_J,_V,
       _ac,_ac,_h hsc_x_z1,hxyu₀,_h hsc_x_z2,hxyu₂]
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
       _i x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_W (_b x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_J]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _af {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_j d₂ (w_t::ₘB_t) C_t) :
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
   rw [_p hxyz₁'];rw [_p hxyz₁] at htr₁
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
   rw [_ac,hz1_eq w]
   exact (_h (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _b5 x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_l,hfx₁]) (by rw [_l,hfz₁])
   (by rw [_l,hfy₁]) (by rw [_ac,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_I ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_p hxyz];rw [_p hXYZ] at htrX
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
   rw [_ac];exact (_h (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_r]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_l,hfx,hcard_comm]
 · rw [_l,hfz]
 · rw [_l,hfy]
 · intro a b hab;rw [_r];exact hzsc a b ((_r _ _ _).mpr hab)
 · intro a b h1 h3;rw [_r];exact hzdisj a b (mt (_r _ _ _).mp h1) (mt (_r _ _ _).mp h3)
 · intro w hw;rw [_ac,hzo_out w (mt (_r _ _ _).mp hw),_ac]
 · intro w hw;rw [_ac,hzo_in w ((_r _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_ac,hyo w,_ac]
 · intro a b;rw [_r,hysc a b,_r]

private lemma _bv {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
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
 rcases _bQ hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _s x * t;let y':=t * _s y;let z':=_s z * t;have hxpres:=_bJ (x:=x) (y:=y) u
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

private lemma _aW (t : ℕ) :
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
   rcases _bv x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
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
   rw [_ar hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_S,hgeb]⟩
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
   · intro w hw;rw [_o] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_o];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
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
     rcases _g hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_Z y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _g hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_Z z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _g hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_Z x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _bD (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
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
         apply List.ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
       rw [h1];rfl
     have hZ0:ofList (ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=Multiset.replicate k 2:=by
       have h1:(ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=List.replicate k 2:=by
         apply List.ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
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
     rcases _aW tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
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
     rcases _aW tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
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
       exact ⟨hoL_E,by rw [← _h hsc12,hoL_E],hsc12⟩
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
       exact ⟨hoL_E,by rw [← _h hsc12,hoL_E],hsc12⟩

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

private lemma _b2 {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _j L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
 apply _a2 (L.card+1)
 · simp
 · exact hL_ne
 · exact singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _D (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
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
 have heE : ∀ i,1≤ eE i:=fun i => by have:=hL L[i.val] (List.getElem_mem i.isLt);dsimp [eE];omega
 have hD:(∑ i:Fin L.length,(eE i+eO i))=L.sum:=by
   have h1:(∑ i:Fin L.length,(eE i+eO i)) = ∑ i:Fin L.length,L[i.val] :=
     sum_congr rfl (fun i _ => by have:=hL L[i.val] (List.getElem_mem i.isLt);dsimp [eE,eO];omega)
   rw [h1]
   have h2:L=ofFn (fun i:Fin L.length => L[i.val]):=by
     apply List.ext_getElem;simp;intro i hi _;simp
   conv_rhs => rw [h2,List.sum_ofFn]
 have hY:ofList (ofFn fun i:Fin L.length => eE i+eO ⟨(i.val+L.length - 1) % L.length,Nat.mod_lt _ (by omega)⟩) =
     (L:Multiset ℕ):=by
   congr 1;apply List.ext_getElem;simp;intro i hi _
   have:=hL L[i] (List.getElem_mem (by simp at hi;exact hi));simp only [List.getElem_ofFn,eE,eO];omega
 have hval : ∀ i:Fin L.length,eE i+eO i=L[i.val]:=fun i => by
   have:=hL L[i.val] (List.getElem_mem i.isLt);dsimp [eE,eO];omega
 have hres:=_bD L.length hk eE eO heE (fun _ => le_rfl);dsimp only at hres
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

private lemma _bd {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2:Multiset ℕ}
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
   · subst hL10;simp only [Multiset.sum_zero,card_zero,add_zero,Nat.sub_self]
     exact ⟨x,y,z,id,hxyz,htr,hfx,hfy,hfz,fun _ _ h => h,fun _ _ _ h => h,fun _ _ => rfl,
       fun w hw => (_h hw).symm.trans hy1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_h hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_j L1.sum (L1.sum::ₘ0) L1:=by simpa using _I (_b2 hL10 hL1)
     rcases _af x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hy1 hx1 hst with
       ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hysc1,hydisj1,hyo_out1,hyo_in1,hxo_out1,hxo_in1,hxsc1,hzo1,hzsc1⟩
     have hfx1':fullCycleType x1=(f1+L1.card)::ₘf2::ₘMultiset.replicate (s+(L1.sum - L1.card)) 1:=by
       rw [hfx1,cons_swap];simp
     have hfy1':fullCycleType y1=(dy+L1.sum)::ₘY_rem:=by simpa using hfy1
     exact ⟨x1,y1,z1,fun w => finSumFinEquiv (Sum.inl w),hxyz1,htr1,hfx1',hfy1',hfz1,
       hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,
       fun w hw => by simpa using hxo_in1 w hw,hxo_out1,hxsc1⟩
 rcases hstep1 with ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,hxo_in1,hxo_out1,hxsc1⟩
 by_cases hL20:L2=0
 · subst hL20;simp only [Multiset.sum_zero,card_zero,add_zero,Nat.sub_self]
   refine ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hysc1,hydisj1,hyo_out1,hyo_in1,hzo1,hzsc1,
     hxo_in1,?_,hxsc1,(hxo_out1 u2 hxnot).2⟩
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_h hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_j L2.sum (L2.sum::ₘ0) L2:=by simpa using _I (_b2 hL20 hL2)
   have hy1_u2:oL y1 (emb1 u2)=dy+L1.sum:=hyo_in1 u2 hysc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _af x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hy1_u2 hx1_u2 hst2 with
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
     rcases _bd (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _h hsc,hoE],hsc⟩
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

private lemma _bn (L:List ℕ) (hk:2≤ L.length) (hL : ∀ x ∈ L,2≤ x)
   {m : ℕ} (hm:2≤ m) (r1 r2:Fin L.length→ ℕ) :
   let k:=L.length;let T1 := ∑ i:Fin k,r1 i;let T2 := ∑ i:Fin k,r2 i;let Z_deg:Fin k→ ℕ := fun i => L[i.val];let Y_new:Fin k→ ℕ := fun i => L[i.val]+(r1 i+r2 i) * m
   ∃ (x y z:Perm (Fin (L.sum+(T1+T2) * m)))
     (uE uO:Fin k→ Fin (L.sum+(T1+T2) * m)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(k+T1)::ₘ(k+T2) ::ₘ
       Multiset.replicate (L.sum - 2 * k+(T1+T2) * (m - 1)) 1 ∧
     fullCycleType y=ofList (ofFn Y_new) ∧
     fullCycleType z=(L:Multiset ℕ)+Multiset.replicate (T1+T2) m ∧
     (∀ i:Fin k,oL y (uE i)=Y_new i ∧
       oL y (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y_new i ∧
       y.SameCycle (uE i) (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z (uE i)=Z_deg i∧oL z (uO i)=Z_deg i∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k+T1∧oL x (y (uE i))=k+T2 ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 intro k T1 T2 Z_deg Y_new
 rcases _bL L hk hL with
   ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 have hofFn:ofFn Z_deg=L:=List.ofFn_getElem
 have hfy0':fullCycleType y0=ofList (ofFn Z_deg)+0:=by
   rw [hfy0,hofFn,add_zero]
 have hfz0':fullCycleType z0=ofList (ofFn Z_deg)+0:=by
   rw [hfz0,hofFn,add_zero]
 rcases _bp hk (by omega:1≤ m) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
   hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 r1 r2 with
   ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩
 rw [add_zero] at hfy;rw [hofFn,add_zero] at hfz;exact ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy,hz,hx,hyd,hzd,hxsc⟩

private def _k (d q s : ℕ) (B C:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
   fullCycleType x=3::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=B∧fullCycleType z=C ∧
   x * y * z=1∧Transitive x y z

private lemma _aF {d q s : ℕ} {B C:Multiset ℕ}
   (h:_k d q s B C):_k d q s C B :=
 _bB h

private lemma _aI {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (hcr : ∀ y ∈ cr,0 < y) (hsum:v1+cr.sum=d) :
   _f d {d} (v1::ₘcr) d v1:=by
 have hpos : ∀ y ∈ (v1::ₘcr),0 < y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hmem
   · clear * - hv1;omega
   · exact hcr y hmem
 have hmt0:_j (v1::ₘcr).sum {((v1::ₘcr).sum)} (v1::ₘcr) :=
   _I (_b2 cons_ne_zero hpos)
 have hsum':(v1::ₘcr).sum=d:=by simpa [sum_cons] using hsum
 have hmt:_j d {d} (v1::ₘcr):=by
   rw [hsum'] at hmt0;exact hmt0
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;obtain ⟨u,hzu⟩:=_g (p:=z) (hfz ▸ mem_cons_self v1 cr);have hyu:=_aD hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _b3 {x y : ℕ} (hy2:2≤ y) (hyx:y < x) :
   _f (x+1) (1::ₘ{x}) ((x - y+1)::ₘ{y}) 1 (x - y+1):=by
 have hne:(1 : ℕ)≠ x - y+1:=by clear * - hyx;omega
 have hbr_ne:({x}:Multiset ℕ)≠ 0:=singleton_ne_zero x;have hcr_ne:({y}:Multiset ℕ)≠ 0:=singleton_ne_zero y
 have hbr_pos : ∀ a ∈ ({x}:Multiset ℕ),0 < a:=fun a ha => by
   simp only [mem_singleton] at ha;clear * - ha hy2 hyx;omega
 have hcr_pos : ∀ a ∈ ({y}:Multiset ℕ),0 < a:=fun a ha => by
   simp only [mem_singleton] at ha;clear * - ha hy2;omega
 have hbsum:1+({x}:Multiset ℕ).sum=x+1:=by simp [Nat.add_comm]
 have hcsum:(x - y+1)+({y}:Multiset ℕ).sum=x+1:=by
   simp only [sum_singleton];clear * - hyx;omega
 have hgcd:((Int.natAbs ((1 : ℤ) - ((x - y+1 : ℕ) : ℤ)))::ₘ(({x}:Multiset ℕ)+{y})).gcd *
     (({x}:Multiset ℕ).card+({y}:Multiset ℕ).card)≤ (x+1) - min 1 (x - y+1):=by
   set g:=((Int.natAbs ((1 : ℤ) - ((x - y+1 : ℕ) : ℤ)))::ₘ(({x}:Multiset ℕ)+{y})).gcd;have hgy:g ∣ y:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_singleton_self y))));have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_singleton_self x))));have hgd:g ∣ x - y:=Nat.dvd_sub hgx hgy
   have hg_le_y:g≤ y:=_D (by clear * - hy2;omega) hgy
   have hg_le_d:g≤ x - y:=_D (by clear * - hyx;omega) hgd
   have hmin:min 1 (x - y+1)=1:=min_eq_left (by clear * - hyx;omega)
   simp only [card_singleton,hmin];clear * - hg_le_y hg_le_d hyx;omega
 exact _ai le_rfl (by clear * - hyx;omega) hne
   hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum hgcd

private lemma _bC {x y : ℕ} (hx2:2≤ x) (hxy:x < y) :
   _f (y+1) ((y - x+1)::ₘ{x}) (1::ₘ{y}) (y - x+1) 1 :=
 _bq (_b3 hx2 hxy)

private lemma _ae {diff D : ℕ} {M:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M,1≤ x)
   (hsum:diff+M.sum=2 * D)
   (hcnt:M.count (diff::ₘM).gcd≤ 1) :
   (diff::ₘM).gcd * M.card≤ D:=by
 set g:=(diff::ₘM).gcd;have hg_diff:g ∣ diff:=gcd_dvd (mem_cons_self diff M)
 have hg_le_diff:g≤ diff:=_D (by clear * - hdiff;omega) hg_diff
 by_cases hgM:g ∈ M
 · have hnot:g ∉ M.erase g:=by
     intro hmem;have h1:=count_erase_self g M;have h2:1≤ (M.erase g).count g:=one_le_count_iff_mem.mpr hmem;clear * - hcnt h1 h2;omega
   have hge2g : ∀ x ∈ M.erase g,2 * g≤ x:=by
     intro x hx;have hxM:x ∈ M:=mem_of_mem_erase hx;have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem hxM);have hne:x≠ g:=fun h => hnot (h ▸ hx);rcases hgx with ⟨k,hk⟩;have hxpos:=hMpos x hxM
     have hk2:2≤ k:=by
       by_contra hlt
       have hk01:k=0∨k=1:=by clear * - hlt;omega
       rcases hk01 with rfl | rfl
       · clear * - hk hxpos;omega
       · apply hne;clear * - hk;omega
     calc 2 * g=g * 2:=Nat.mul_comm 2 g
       _≤ g * k:=Nat.mul_le_mul_left g hk2
       _=x:=hk.symm
   have hsum_er:(M.erase g).card * (2 * g)≤ (M.erase g).sum :=
     _a hge2g
   have hcard_er:(M.erase g).card+1=M.card:=card_erase_add_one hgM
   have hsum_eq:g+(M.erase g).sum=M.sum:=by
     have:=congrArg Multiset.sum (cons_erase hgM);simpa [sum_cons] using this
   have h2D:2 * (g * M.card)≤ 2 * D:=by
     calc 2 * (g * M.card)=g+g+(M.erase g).card * (2 * g):=by
           rw [← hcard_er];ring
       _≤ diff+g+(M.erase g).sum:=by clear * - hg_le_diff hsum_er;omega
       _=diff+M.sum:=by rw [← hsum_eq];ring
       _=2 * D:=hsum
   clear * - h2D;omega
 · have hge2g : ∀ x ∈ M,2 * g≤ x:=by
     intro x hx;have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hne:x≠ g:=fun h => hgM (h ▸ hx);rcases hgx with ⟨k,hk⟩;have hxpos:=hMpos x hx
     have hk2:2≤ k:=by
       by_contra hlt
       have hk01:k=0∨k=1:=by clear * - hlt;omega
       rcases hk01 with rfl | rfl
       · clear * - hk hxpos;omega
       · apply hne;clear * - hk;omega
     calc 2 * g=g * 2:=Nat.mul_comm 2 g
       _≤ g * k:=Nat.mul_le_mul_left g hk2
       _=x:=hk.symm
   have hsum_M:M.card * (2 * g)≤ M.sum:=_a hge2g
   have h2D:2 * (g * M.card)≤ 2 * D:=by
     calc 2 * (g * M.card)=M.card * (2 * g):=by ring
       _≤ diff+M.sum:=by clear * - hsum_M;omega
       _=2 * D:=hsum
   clear * - h2D;omega

private lemma _b4 {diff D r1 r2 : ℕ} {M:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M,1≤ x)
   (hsum:diff+M.sum=2 * D)
   (hr1_pos:0 < r1) (hmin : ∀ x ∈ M,r1≤ x) (hndvd : ¬ (r1 ∣ r2))
   (hgr1:(diff::ₘM).gcd ∣ r1) (hgr2:(diff::ₘM).gcd ∣ r2) :
   (diff::ₘM).gcd * M.card≤ D:=by
 apply _ae hdiff hMpos hsum;have hle:(diff::ₘM).gcd≤ r1:=_D hr1_pos hgr1;have hne:(diff::ₘM).gcd≠ r1:=fun h => hndvd (h ▸ hgr2)
 have hnotmem:(diff::ₘM).gcd ∉ M:=fun hm => by
   have:=hmin _ hm;clear * - hle hne this;omega
 rw [count_eq_zero.mpr hnotmem];exact Nat.zero_le 1

private lemma _aP {d q s w0 v0 w1 w2 v1 v2 d1 d2 : ℕ}
   {B C B1' B2' C1' C2':Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_eq:B=w0::ₘ(B1'+B2')) (hC_eq:C=v0::ₘ(C1'+C2'))
   (hc1:B1'.card+C1'.card=2)
   (hw:w1+w2=w0) (hv:v1+v2=v0) (hd12:d1+d2=d)
   (hd1:3≤ d1) (hd2:q≤ d2)
   (ht1:_f d1 (w1::ₘB1') (v1::ₘC1') w1 v1)
   (ht2:_f d2 (w2::ₘB2') (v2::ₘC2') w2 v2) :
   _k d q s B C:=by
 have hc2:B2'.card+C2'.card+1=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq;simp only [card_cons,card_add] at hBc hCc;clear * - hBC_card hBc hCc hc1;omega
 have hr:=_bs ht1 ht2;apply _bm hd12;rcases hr with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,hc1,hc2];have h1:(2+1 : ℕ)=3:=rfl;rw [h1]
   have hrep:Multiset.replicate (d1 - 3) 1+Multiset.replicate (d2 - q) 1 =
       Multiset.replicate s 1:=by
     rw [← replicate_add]
     congr 1;clear * - hd hd12 hd1 hd2;omega
   calc (3::ₘMultiset.replicate (d1 - 3) 1)+(q::ₘMultiset.replicate (d2 - q) 1)
       = 3::ₘq::ₘ(Multiset.replicate (d1 - 3) 1+Multiset.replicate (d2 - q) 1):=by
         simp only [cons_add,add_cons];rw [cons_swap]
     _=3::ₘq::ₘMultiset.replicate s 1:=by rw [hrep]
 · rw [hfy,hw,← hB_eq]
 · rw [hfz,hv,← hC_eq]

private lemma _U {d q s w0 v0 x y : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C)
   (hx:x ∈ B.erase w0) (hy:y ∈ C.erase v0)
   (hyx:y < x) (hle:x - y+2≤ v0)
   (hne:w0 - 1≠ v0 - (x - y) - 1)
   (hgcd:((Int.natAbs (((w0 - 1 : ℕ) : ℤ) - ((v0 - (x - y) - 1 : ℕ) : ℤ))) ::ₘ
       (((B.erase w0).erase x)+((C.erase v0).erase y))).gcd *
       (((B.erase w0).erase x).card+((C.erase v0).erase y).card) ≤
       (d - (x+1)) - min (w0 - 1) (v0 - (x - y) - 1)) :
   _k d q s B C:=by
 set B2':=(B.erase w0).erase x;set C2':=(C.erase v0).erase y;have hxB:x ∈ B:=mem_of_mem_erase hx;have hyC:y ∈ C:=mem_of_mem_erase hy;have hx2:2≤ x:=hB2 x hxB;have hy2:2≤ y:=hC2 y hyC;have hw0_2:2≤ w0:=hB2 w0 hw0
 have hB_eq:B=w0::ₘ({x}+B2'):=by
   rw [singleton_add,cons_erase hx,cons_erase hw0]
 have hC_eq:C=v0::ₘ({y}+C2'):=by
   rw [singleton_add,cons_erase hy,cons_erase hv0]
 have hB2_card:2≤ B2'.card:=by
   have h1:=card_erase_add_one hw0;have h2:=card_erase_add_one hx;dsimp only [B2'];clear * - hB4 h1 h2;omega
 have hC2_card:2≤ C2'.card:=by
   have h1:=card_erase_add_one hv0;have h2:=card_erase_add_one hy;dsimp only [C2'];clear * - hC4 h1 h2;omega
 have hB2_ne:B2'≠ 0:=card_pos.mp (by clear * - hB2_card;omega)
 have hC2_ne:C2'≠ 0:=card_pos.mp (by clear * - hC2_card;omega)
 have hB2_ge2 : ∀ a ∈ B2',2≤ a:=fun a ha =>
   hB2 a (mem_of_mem_erase (mem_of_mem_erase ha))
 have hC2_ge2 : ∀ a ∈ C2',2≤ a:=fun a ha =>
   hC2 a (mem_of_mem_erase (mem_of_mem_erase ha))
 have hB2_sum_eq:w0+x+B2'.sum=d:=by
   have h:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h;simp only [sum_cons,sum_add,sum_singleton] at h;clear * - h;omega
 have hC2_sum_eq:v0+y+C2'.sum=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons,sum_add,sum_singleton] at h;clear * - h;omega
 have hB2_ge:B2'.card * 2≤ B2'.sum:=_a hB2_ge2;have hC2_ge:C2'.card * 2≤ C2'.sum:=_a hC2_ge2
 have hd1_le:x+1≤ d:=by clear * - hB2_sum_eq hw0_2;omega
 have hq_eq:B2'.card+C2'.card+1=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq;simp only [card_cons,card_add,card_singleton] at hBc hCc;clear * - hBC_card hBc hCc;omega
 have hd2_ge:q≤ d - (x+1):=by
   clear * - hB2_sum_eq hC2_sum_eq hB2_ge hC2_ge hq_eq hw0_2 hle hyx;omega
 have ht1:=_b3 hy2 hyx
 have ht2:_f (d - (x+1)) ((w0 - 1)::ₘB2') ((v0 - (x - y) - 1)::ₘC2')
     (w0 - 1) (v0 - (x - y) - 1):=by
   apply _ai (by clear * - hw0_2;omega) (by clear * - hle;omega) hne
     hB2_ne hC2_ne
     (fun a ha => by have:=hB2_ge2 a ha;clear * - this;omega)
     (fun a ha => by have:=hC2_ge2 a ha;clear * - this;omega)
     (by clear * - hB2_sum_eq hw0_2;omega)
     (by clear * - hC2_sum_eq hle hyx;omega)
     hgcd
 exact _aP hd hBC_card hB_eq hC_eq (by simp)
   (by clear * - hw0_2;omega) (by clear * - hle;omega) (by clear * - hd1_le;omega)
   (by clear * - hx2;omega) hd2_ge ht1 ht2

private lemma _M {d q s w0 v0 x y : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C)
   (hx:x ∈ B.erase w0) (hy:y ∈ C.erase v0)
   (hxy:x < y) (hle:y - x+2≤ w0)
   (hne:v0 - 1≠ w0 - (y - x) - 1)
   (hgcd:((Int.natAbs (((v0 - 1 : ℕ) : ℤ) - ((w0 - (y - x) - 1 : ℕ) : ℤ))) ::ₘ
       (((C.erase v0).erase y)+((B.erase w0).erase x))).gcd *
       (((C.erase v0).erase y).card+((B.erase w0).erase x).card) ≤
       (d - (y+1)) - min (v0 - 1) (w0 - (y - x) - 1)) :
   _k d q s B C :=
 _aF (_U hd (by clear * - hBC_card;omega) hC_sum hB_sum
   hC2 hB2 hC4 hB4 hv0 hw0 hy hx hxy hle hne hgcd)

private lemma _bH {d q s w0 v0 x y : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C) (hv3:3≤ v0) (hvw:v0≤ w0)
   (hx:x ∈ B.erase w0) (hy:y ∈ C.erase v0)
   (hxy:x < y) (hdiff:y - x=w0 - v0)
   (hmem:v0 - 2 ∈ (B.erase w0).erase x∨v0 - 2 ∈ (C.erase v0).erase y)
   (hmt:_j (d - (y+1) - (v0 - 1)) ((B.erase w0).erase x) ((C.erase v0).erase y)) :
   _k d q s B C:=by
 set B2':=(B.erase w0).erase x;set C2':=(C.erase v0).erase y;have hx2:2≤ x:=hB2 x (mem_of_mem_erase hx);have hy2:2≤ y:=hC2 y (mem_of_mem_erase hy)
 have hB_eq:B=w0::ₘ({x}+B2'):=by
   rw [singleton_add,cons_erase hx,cons_erase hw0]
 have hC_eq:C=v0::ₘ({y}+C2'):=by
   rw [singleton_add,cons_erase hy,cons_erase hv0]
 have hB2_card:2≤ B2'.card:=by
   have h1:=card_erase_add_one hw0;have h2:=card_erase_add_one hx;dsimp only [B2'];clear * - hB4 h1 h2;omega
 have hC2_card:2≤ C2'.card:=by
   have h1:=card_erase_add_one hv0;have h2:=card_erase_add_one hy;dsimp only [C2'];clear * - hC4 h1 h2;omega
 have hB2_ge2 : ∀ a ∈ B2',2≤ a:=fun a ha =>
   hB2 a (mem_of_mem_erase (mem_of_mem_erase ha))
 have hC2_ge2 : ∀ a ∈ C2',2≤ a:=fun a ha =>
   hC2 a (mem_of_mem_erase (mem_of_mem_erase ha))
 have hB2_sum_eq:w0+x+B2'.sum=d:=by
   have h:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h;simp only [sum_cons,sum_add,sum_singleton] at h;clear * - h;omega
 have hC2_sum_eq:v0+y+C2'.sum=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons,sum_add,sum_singleton] at h;clear * - h;omega
 have hB2_ge:B2'.card * 2≤ B2'.sum:=_a hB2_ge2;have hC2_ge:C2'.card * 2≤ C2'.sum:=_a hC2_ge2
 have hq_eq:B2'.card+C2'.card+1=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq;simp only [card_cons,card_add,card_singleton] at hBc hCc;clear * - hBC_card hBc hCc;omega
 have hd_inner_pos:1≤ d - (y+1) - (v0 - 1):=by
   clear * - hC2_sum_eq hC2_ge hC2_card hv3;omega
 have hd2_eq:(d - (y+1) - (v0 - 1))+(v0 - 2)+1=d - (y+1):=by
   clear * - hC2_sum_eq hC2_ge hC2_card hv3;omega
 have hv_eq:(v0 - 2)+1=v0 - 1:=by clear * - hv3;omega
 have ht2_raw:_f ((d - (y+1) - (v0 - 1))+(v0 - 2)+1)
     (((v0 - 2)+1)::ₘB2') (((v0 - 2)+1)::ₘC2') ((v0 - 2)+1) ((v0 - 2)+1):=by
   rcases hmem with hmB | hmC
   · exact _ap (by clear * - hv3;omega) hd_inner_pos hmB hmt
   · exact _a8 (by clear * - hv3;omega) hd_inner_pos hmC hmt
 have ht2:_f (d - (y+1)) ((v0 - 1)::ₘB2') ((v0 - 1)::ₘC2')
     (v0 - 1) (v0 - 1):=by
   rw [hv_eq] at ht2_raw;exact _aA hd2_eq ht2_raw
 have ht1:=_bC hx2 hxy
 have hd2_ge:q≤ d - (y+1):=by
   clear * - hB2_sum_eq hC2_sum_eq hB2_ge hC2_ge hq_eq hv3 hvw hxy hdiff;omega
 exact _aP hd hBC_card hB_eq hC_eq (by simp)
   (by clear * - hvw hxy hdiff hv3;omega) (by clear * - hv3;omega)
   (by clear * - hC2_sum_eq hv3;omega) (by clear * - hy2;omega) hd2_ge ht1 ht2

private lemma _av {d q s w0 v0 y1 y2 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C)
   (hy1:y1 ∈ C.erase v0) (hy2:y2 ∈ (C.erase v0).erase y1)
   (hle:y1+y2+2≤ w0)
   (hne:w0 - (1+y1+y2)≠ v0 - 1)
   (hgcd:((Int.natAbs (((w0 - (1+y1+y2) : ℕ) : ℤ) - ((v0 - 1 : ℕ) : ℤ))) ::ₘ
       ((B.erase w0)+(((C.erase v0).erase y1).erase y2))).gcd *
       ((B.erase w0).card+(((C.erase v0).erase y1).erase y2).card) ≤
       (d - (1+y1+y2)) - min (w0 - (1+y1+y2)) (v0 - 1)) :
   _k d q s B C:=by
 set B2':=B.erase w0;set C2':=((C.erase v0).erase y1).erase y2;have hv0_2:2≤ v0:=hC2 v0 hv0;have hy1_2:2≤ y1:=hC2 y1 (mem_of_mem_erase hy1);have hy2_2:2≤ y2:=hC2 y2 (mem_of_mem_erase (mem_of_mem_erase hy2))
 have hB_eq:B=w0::ₘ(0+B2'):=by rw [zero_add,cons_erase hw0]
 have hC_eq:C=v0::ₘ({y1,y2}+C2'):=by
   have h1:({y1,y2}:Multiset ℕ)+C2'=y1::ₘy2::ₘC2':=by
     simp only [insert_eq_cons,cons_add,singleton_add]
   rw [h1,cons_erase hy2,cons_erase hy1,cons_erase hv0]
 have hB2_card:3≤ B2'.card:=by
   have h1:=card_erase_add_one hw0;dsimp only [B2'];clear * - hB4 h1;omega
 have hC2_card:1≤ C2'.card:=by
   have h1:=card_erase_add_one hv0;have h2:=card_erase_add_one hy1;have h3:=card_erase_add_one hy2;dsimp only [C2'];clear * - hC4 h1 h2 h3;omega
 have hB2_ne:B2'≠ 0:=card_pos.mp (by clear * - hB2_card;omega)
 have hC2_ne:C2'≠ 0:=card_pos.mp (by clear * - hC2_card;omega)
 have hB2_ge2 : ∀ a ∈ B2',2≤ a:=fun a ha => hB2 a (mem_of_mem_erase ha)
 have hC2_ge2 : ∀ a ∈ C2',2≤ a:=fun a ha =>
   hC2 a (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ha)))
 have hB2_sum_eq:w0+B2'.sum=d:=by
   have h:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h;simp only [sum_cons,zero_add] at h;exact h.symm
 have hC2_sum_eq:v0+y1+y2+C2'.sum=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons,sum_add,insert_eq_cons,sum_singleton] at h;clear * - h;omega
 have hB2_ge:B2'.card * 2≤ B2'.sum:=_a hB2_ge2;have hC2_ge:C2'.card * 2≤ C2'.sum:=_a hC2_ge2
 have hq_eq:B2'.card+C2'.card+1=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq
   simp only [card_cons,card_add,card_zero,
     insert_eq_cons,card_singleton] at hBc hCc
   clear * - hBC_card hBc hCc;omega
 have ht1:_f (1+y1+y2) ((1+y1+y2)::ₘ0) (1::ₘ{y1,y2}) (1+y1+y2) 1:=by
   have h:=_aI (d:=1+y1+y2) (v1:=1) (cr:={y1,y2}) le_rfl
     (fun a ha => by
       simp only [insert_eq_cons,mem_cons,mem_singleton] at ha
       rcases ha with rfl | rfl <;> (clear * - hy1_2 hy2_2;omega))
     (by simp only [insert_eq_cons,sum_cons,sum_singleton];ring)
   simpa [Multiset.cons_zero] using h
 have ht2:_f (d - (1+y1+y2)) ((w0 - (1+y1+y2))::ₘB2') ((v0 - 1)::ₘC2')
     (w0 - (1+y1+y2)) (v0 - 1):=by
   apply _ai (by clear * - hle;omega) (by clear * - hv0_2;omega) hne
     hB2_ne hC2_ne
     (fun a ha => by have:=hB2_ge2 a ha;clear * - this;omega)
     (fun a ha => by have:=hC2_ge2 a ha;clear * - this;omega)
     (by clear * - hB2_sum_eq hle;omega)
     (by clear * - hC2_sum_eq hv0_2;omega)
     hgcd
 have hd2_ge:q≤ d - (1+y1+y2):=by
   clear * - hB2_sum_eq hC2_sum_eq hB2_ge hC2_ge hq_eq hle hv0_2;omega
 exact _aP hd hBC_card hB_eq hC_eq (by simp)
   (by clear * - hle;omega) (by clear * - hv0_2;omega)
   (by clear * - hB2_sum_eq hle;omega) (by clear * - hy1_2 hy2_2;omega) hd2_ge ht1 ht2

private lemma _bG {d q s w0 v0 y1 y2 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C) (hv3:3≤ v0) (hvw:v0≤ w0)
   (hy1:y1 ∈ C.erase v0) (hy2:y2 ∈ (C.erase v0).erase y1)
   (hdiff:y1+y2=w0 - v0)
   (hmem:v0 - 2 ∈ B.erase w0∨v0 - 2 ∈ ((C.erase v0).erase y1).erase y2)
   (hmt:_j (d - (1+y1+y2) - (v0 - 1)) (B.erase w0) (((C.erase v0).erase y1).erase y2)) :
   _k d q s B C:=by
 set B2':=B.erase w0;set C2':=((C.erase v0).erase y1).erase y2;have hy1_2:2≤ y1:=hC2 y1 (mem_of_mem_erase hy1);have hy2_2:2≤ y2:=hC2 y2 (mem_of_mem_erase (mem_of_mem_erase hy2))
 have hB_eq:B=w0::ₘ(0+B2'):=by rw [zero_add,cons_erase hw0]
 have hC_eq:C=v0::ₘ({y1,y2}+C2'):=by
   have h1:({y1,y2}:Multiset ℕ)+C2'=y1::ₘy2::ₘC2':=by
     simp only [insert_eq_cons,cons_add,singleton_add]
   rw [h1,cons_erase hy2,cons_erase hy1,cons_erase hv0]
 have hB2_card:3≤ B2'.card:=by
   have h1:=card_erase_add_one hw0;dsimp only [B2'];clear * - hB4 h1;omega
 have hC2_card:1≤ C2'.card:=by
   have h1:=card_erase_add_one hv0;have h2:=card_erase_add_one hy1;have h3:=card_erase_add_one hy2;dsimp only [C2'];clear * - hC4 h1 h2 h3;omega
 have hB2_ge2 : ∀ a ∈ B2',2≤ a:=fun a ha => hB2 a (mem_of_mem_erase ha)
 have hC2_ge2 : ∀ a ∈ C2',2≤ a:=fun a ha =>
   hC2 a (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ha)))
 have hB2_sum_eq:w0+B2'.sum=d:=by
   have h:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h;simp only [sum_cons,zero_add] at h;exact h.symm
 have hC2_sum_eq:v0+y1+y2+C2'.sum=d:=by
   have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons,sum_add,insert_eq_cons,sum_singleton] at h;clear * - h;omega
 have hB2_ge:B2'.card * 2≤ B2'.sum:=_a hB2_ge2;have hC2_ge:C2'.card * 2≤ C2'.sum:=_a hC2_ge2
 have hq_eq:B2'.card+C2'.card+1=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq
   simp only [card_cons,card_add,card_zero,
     insert_eq_cons,card_singleton] at hBc hCc
   clear * - hBC_card hBc hCc;omega
 have hd_inner_pos:1≤ d - (1+y1+y2) - (v0 - 1):=by
   clear * - hC2_sum_eq hC2_ge hC2_card hv3;omega
 have hd2_eq:(d - (1+y1+y2) - (v0 - 1))+(v0 - 2)+1=d - (1+y1+y2):=by
   clear * - hC2_sum_eq hC2_ge hC2_card hv3;omega
 have hv_eq:(v0 - 2)+1=v0 - 1:=by clear * - hv3;omega
 have ht2_raw:_f ((d - (1+y1+y2) - (v0 - 1))+(v0 - 2)+1)
     (((v0 - 2)+1)::ₘB2') (((v0 - 2)+1)::ₘC2') ((v0 - 2)+1) ((v0 - 2)+1):=by
   rcases hmem with hmB | hmC
   · exact _ap (by clear * - hv3;omega) hd_inner_pos hmB hmt
   · exact _a8 (by clear * - hv3;omega) hd_inner_pos hmC hmt
 have ht2:_f (d - (1+y1+y2)) ((v0 - 1)::ₘB2') ((v0 - 1)::ₘC2')
     (v0 - 1) (v0 - 1):=by
   rw [hv_eq] at ht2_raw;exact _aA hd2_eq ht2_raw
 have ht1:_f (1+y1+y2) ((1+y1+y2)::ₘ0) (1::ₘ{y1,y2}) (1+y1+y2) 1:=by
   have h:=_aI (d:=1+y1+y2) (v1:=1) (cr:={y1,y2}) le_rfl
     (fun a ha => by
       simp only [insert_eq_cons,mem_cons,mem_singleton] at ha
       rcases ha with rfl | rfl <;> (clear * - hy1_2 hy2_2;omega))
     (by simp only [insert_eq_cons,sum_cons,sum_singleton];ring)
   simpa [Multiset.cons_zero] using h
 have hd2_ge:q≤ d - (1+y1+y2):=by
   clear * - hB2_sum_eq hC2_sum_eq hB2_ge hC2_ge hq_eq hv3 hvw hdiff;omega
 exact _aP hd hBC_card hB_eq hC_eq (by simp)
   (by clear * - hvw hdiff hv3;omega) (by clear * - hv3;omega)
   (by clear * - hB2_sum_eq hvw hdiff hv3;omega) (by clear * - hy1_2 hy2_2;omega) hd2_ge ht1 ht2

private lemma _bT {d q s w0 v0 x1 x2 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hw0:w0 ∈ B) (hv0:v0 ∈ C)
   (hx1:x1 ∈ B.erase w0) (hx2:x2 ∈ (B.erase w0).erase x1)
   (hle:x1+x2+2≤ v0)
   (hne:v0 - (1+x1+x2)≠ w0 - 1)
   (hgcd:((Int.natAbs (((v0 - (1+x1+x2) : ℕ) : ℤ) - ((w0 - 1 : ℕ) : ℤ))) ::ₘ
       ((C.erase v0)+(((B.erase w0).erase x1).erase x2))).gcd *
       ((C.erase v0).card+(((B.erase w0).erase x1).erase x2).card) ≤
       (d - (1+x1+x2)) - min (v0 - (1+x1+x2)) (w0 - 1)) :
   _k d q s B C :=
 _aF (_av hd (by clear * - hBC_card;omega) hC_sum hB_sum
   hC2 hB2 hC4 hB4 hv0 hw0 hx1 hx2 hle hne hgcd)

private lemma _G {d q s c z0 z1 z2 r0 r1 r2 y0 y1 y2 : ℕ}
   {B C B_t C_t:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hc2:2≤ c) (hy0:y0=z0+r0 * c) (hy1:y1=z1+r1 * c) (hy2:z2+r2 * c < y2)
   (hB_eq:B=y0::ₘy1::ₘy2::ₘB_t)
   (hC_eq:C=z0::ₘz1::ₘz2::ₘ(Multiset.replicate (r0+r1+r2) c+C_t))
   (hCt_ne:C_t≠ 0)
   (hgcd:((y2 - (z2+r2 * c))::ₘ(B_t+C_t)).gcd * (B_t.card+C_t.card)≤ C_t.sum) :
   _k d q s B C:=by
 let L:List ℕ := [z0,z1,z2];have hL_len:L.length=3:=rfl
 have hz0_2:2≤ z0:=hC2 z0 (by rw [hC_eq];exact mem_cons_self _ _)
 have hz1_2:2≤ z1:=hC2 z1 (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_self _ _))
 have hz2_2:2≤ z2:=hC2 z2 (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))
 have hL2 : ∀ x ∈ L,2≤ x:=fun x hx => by
   simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl | rfl | rfl <;> assumption
 let rv1:Fin L.length→ ℕ := fun _ => 0
 let rv2:Fin L.length→ ℕ := fun i => match i.val with | 0 => r0 | 1 => r1 | _ => r2
 have hT1:(∑ i:Fin L.length,rv1 i)=0:=by simp [rv1]
 have hT2:(∑ i:Fin L.length,rv2 i)=r0+r1+r2:=by
   change (∑ i:Fin 3,rv2 i)=r0+r1+r2;rw [Fin.sum_univ_three];rfl
 rcases _bn L (by simp [L]) hL2 hc2 rv1 rv2 with
   ⟨x1,y1p,z1p,uE,_,hxyz1,htr1,hfx1,hfy1,hfz1,hy_tr,_,hx_tr,_,_,_⟩
 have hD1_eq:L.sum+((∑ i:Fin L.length,rv1 i)+(∑ i:Fin L.length,rv2 i)) * c =
     z0+z1+z2+(r0+r1+r2) * c:=by
   rw [hT1,hT2];simp [L];ring
 set w0:=z2+r2 * c;set w_t:=y2 - w0
 have hwt_pos:1≤ w_t:=by clear * - hy2;omega
 have hY_eq:ofList (ofFn (fun i:Fin L.length => L[i.val]+(rv1 i+rv2 i) * c)) =
     w0::ₘy0::ₘ{y1}:=by
   have hlist:ofFn (fun i:Fin L.length => L[i.val]+(rv1 i+rv2 i) * c)=[y0,y1,w0]:=by
     rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
     simp only [L,rv1,rv2,zero_add,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,
       List.getElem_cons_succ,hy0,hy1,w0]
   rw [hlist];change y0::ₘy1::ₘw0::ₘ0=w0::ₘy0::ₘy1::ₘ0;rw [cons_swap y1 w0,cons_swap y0 w0]
 have hZ_eq:(L:Multiset ℕ)+Multiset.replicate ((∑ i:Fin L.length,rv1 i)+(∑ i:Fin L.length,rv2 i)) c =
     z0::ₘz1::ₘz2::ₘMultiset.replicate (r0+r1+r2) c:=by
   rw [hT1,hT2,zero_add];change (z0::ₘz1::ₘz2::ₘ(0:Multiset ℕ))+Multiset.replicate (r0+r1+r2) c=_;simp only [cons_add,zero_add]
 have hfx1':fullCycleType x1=3::ₘ(3+(r0+r1+r2)) ::ₘ
     Multiset.replicate (L.sum - 2 * 3+(r0+r1+r2) * (c - 1)) 1:=by
   simpa [hL_len,hT1,hT2] using hfx1
 have hfy1':fullCycleType y1p=w0::ₘ(y0::ₘ{y1}):=by
   rw [hfy1,hY_eq]
 have hfz1':fullCycleType z1p=z0::ₘz1::ₘz2::ₘMultiset.replicate (r0+r1+r2) c:=by
   rw [hfz1,hZ_eq]
 have hi2:2 < L.length:=by simp [L]
 have hyu2:oL y1p (uE ⟨2,hi2⟩)=w0:=by
   have h:=(hy_tr ⟨2,hi2⟩).1;simpa [L,rv1,rv2,w0] using h
 have hxu2:oL x1 (y1p (uE ⟨2,hi2⟩))=3+(r0+r1+r2):=by
   have h:=(hx_tr ⟨2,hi2⟩).2.1;simpa [hL_len,hT2] using h
 have hBt_pos : ∀ a ∈ w_t::ₘB_t,0 < a:=fun a ha => by
   rcases mem_cons.mp ha with rfl | hm
   · clear * - hwt_pos;omega
   · have:=hB2 a (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hm)))
     clear * - this;omega
 have hCt_pos : ∀ a ∈ C_t,0 < a:=fun a ha => by
   have:=hC2 a (by
     rw [hC_eq]
     exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem
       (mem_add.mpr (Or.inr ha)))))
   clear * - this;omega
 have hwt_sum:(w_t::ₘB_t).sum=C_t.sum:=by
   have hBs:=congrArg Multiset.sum hB_eq;have hCs:=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs;rw [hC_sum] at hCs;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs hCs ⊢
   have hmul:(r0+r1+r2) * c=r0 * c+r1 * c+r2 * c:=by ring
   clear * - hBs hCs hy0 hy1 hy2 hmul;omega
 have hmt:_j C_t.sum (w_t::ₘB_t) C_t:=by
   apply _a2 ((w_t::ₘB_t).card+C_t.card) rfl cons_ne_zero hCt_ne
     hBt_pos hCt_pos hwt_sum rfl
   have hcard_sub:(w_t::ₘB_t).card+C_t.card - 1=B_t.card+C_t.card:=by
     simp only [card_cons];clear * - ;omega
   rw [hcard_sub,cons_add];exact hgcd
 rcases _af x1 y1p z1p (uE ⟨2,hi2⟩) hxyz1 htr1 hfx1' hfy1' hfz1'
     hyu2 hxu2 hmt with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 have hD_total:(L.sum+((∑ i:Fin L.length,rv1 i)+(∑ i:Fin L.length,rv2 i)) * c)+C_t.sum=d:=by
   rw [hD1_eq];have hCs:=congrArg Multiset.sum hC_eq;rw [hC_sum] at hCs;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hCs;clear * - hCs;omega
 have hq_eq:3+(r0+r1+r2)+(B_t.card+C_t.card)=q:=by
   have hBc:=congrArg Multiset.card hB_eq;have hCc:=congrArg Multiset.card hC_eq;simp only [card_cons,card_add,card_replicate] at hBc hCc;clear * - hBC_card hBc hCc;omega
 have hCt_ge:C_t.card * 2≤ C_t.sum:=_a (fun a ha => by
   exact hC2 a (by
     rw [hC_eq]
     exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem
       (mem_add.mpr (Or.inr ha))))))
 have hBt_ge:B_t.card * 2≤ B_t.sum:=_a (fun a ha => by
   exact hB2 a (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem ha))))
 have hCt_ge_bc:B_t.card+C_t.card≤ C_t.sum:=by
   simp only [sum_cons] at hwt_sum;clear * - hwt_sum hBt_ge hCt_ge hwt_pos;omega
 have hs_eq:(L.sum - 2 * 3+(r0+r1+r2) * (c - 1))+(C_t.sum - (B_t.card+C_t.card))=s:=by
   have hLsum:L.sum=z0+z1+z2:=by simp [L];ring
   have hrc:(r0+r1+r2) * (c - 1)+(r0+r1+r2)=(r0+r1+r2) * c:=by
     have hc1:c - 1+1=c:=by clear * - hc2;omega
     calc (r0+r1+r2) * (c - 1)+(r0+r1+r2)
         = (r0+r1+r2) * (c - 1+1):=by ring
       _=(r0+r1+r2) * c:=by rw [hc1]
   have hCs:=congrArg Multiset.sum hC_eq;rw [hC_sum] at hCs;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hCs;clear * - hd hq_eq hLsum hz0_2 hz1_2 hz2_2 hrc hCs hCt_ge_bc;omega
 apply _bm hD_total;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,hq_eq,hs_eq]
 · rw [hfy]
   have hw_add:w0+w_t=y2:=by clear * - hy2;omega
   rw [hw_add,hB_eq];simp only [cons_add,singleton_add];rw [cons_swap y2 y0,cons_swap y2 y1]
 · rw [hfz,hC_eq];simp only [cons_add]

private lemma _bt {d q s c z0 z1 z2 r0 r1 r2 y0 y1 y2 : ℕ}
   {B C B_t C_t:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hc2:2≤ c) (hy0:y0=z0+r0 * c) (hy1:y1=z1+r1 * c) (hy2:z2+r2 * c < y2)
   (hC_eq:C=y0::ₘy1::ₘy2::ₘC_t)
   (hB_eq:B=z0::ₘz1::ₘz2::ₘ(Multiset.replicate (r0+r1+r2) c+B_t))
   (hBt_ne:B_t≠ 0)
   (hgcd:((y2 - (z2+r2 * c))::ₘ(C_t+B_t)).gcd * (C_t.card+B_t.card)≤ B_t.sum) :
   _k d q s B C :=
 _aF (_G hd (by clear * - hBC_card;omega) hC_sum hB_sum
   hC2 hB2 hc2 hy0 hy1 hy2 hC_eq hB_eq hBt_ne hgcd)

private lemma _by {Bp Cp:Multiset ℕ}
   (hBp3:3≤ Bp.card) (_hCp3:3≤ Cp.card)
   (hBp2 : ∀ x ∈ Bp,2≤ x) (hCp2 : ∀ y ∈ Cp,2≤ y)
   (hg1:(Bp+Cp).gcd=1) :
   ∃ (r1 r2 : ℕ) (Lb Lc:Multiset ℕ),
     2≤ r1∧2≤ r2 ∧ ¬ (r1 ∣ r2) ∧
     (∀ x ∈ Bp+Cp,r1≤ x) ∧
     (∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Bp+Cp) ∧
     ( (r1 ∈ Bp∧r2 ∈ Cp∧Lb=Bp.erase r1∧Lc=Cp.erase r2) ∨
       (r1 ∈ Cp∧r2 ∈ Bp∧Lb=Bp.erase r2∧Lc=Cp.erase r1) ∨
       (r1 ∈ Bp∧r2 ∈ Bp.erase r1∧(∀ y ∈ Cp,r1 ∣ y)∧Lb=(Bp.erase r1).erase r2∧Lc=Cp) ∨
       (r1 ∈ Cp∧r2 ∈ Cp.erase r1∧(∀ x ∈ Bp,r1 ∣ x)∧Lb=Bp∧Lc=(Cp.erase r1).erase r2) ):=by
 have hne:Bp+Cp≠ 0:=by
   intro h0;have:=congrArg Multiset.card h0;simp only [card_add,card_zero] at this;clear * - hBp3 this;omega
 rcases _a1 hne with ⟨r1,hr1_mem,hr1_min⟩
 have hr1_2:2≤ r1:=by
   rcases mem_add.mp hr1_mem with h | h
   · exact hBp2 r1 h
   · exact hCp2 r1 h
 have hnodiv_of : ∀ {r2 : ℕ},¬ (r1 ∣ r2)→ ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Bp+Cp:=by
   intro r2 hnd g _ hgr1 hgr2 hgm
   have hle:=_D (by clear * - hr1_2;omega) hgr1
   have hne':g≠ r1:=fun h => hnd (h ▸ hgr2);have hge:=hr1_min g hgm;clear * - hle hne' hge;omega
 have hex_ndvd : ∃ r2 ∈ Bp+Cp,¬ (r1 ∣ r2):=by
   by_contra hall
   push Not at hall;have hdvd:r1 ∣ (Bp+Cp).gcd:=Multiset.dvd_gcd.mpr hall;rw [hg1] at hdvd;have:=Nat.le_of_dvd Nat.one_pos hdvd;clear * - hr1_2 this;omega
 rcases mem_add.mp hr1_mem with hr1B | hr1C
 · by_cases hopp : ∃ y ∈ Cp,¬ (r1 ∣ y)
   · rcases hopp with ⟨r2,hr2C,hnd⟩
     exact ⟨r1,r2,Bp.erase r1,Cp.erase r2,hr1_2,hCp2 r2 hr2C,hnd,hr1_min,
       hnodiv_of hnd,Or.inl ⟨hr1B,hr2C,rfl,rfl⟩⟩
   · push Not at hopp;rcases hex_ndvd with ⟨r2,hr2_mem,hnd⟩
     have hr2B:r2 ∈ Bp:=by
       rcases mem_add.mp hr2_mem with h | h
       · exact h
       · exact absurd (hopp r2 h) hnd
     have hr2_ne:r2≠ r1:=fun h => hnd (h ▸ dvd_refl r1);have hr2_er:r2 ∈ Bp.erase r1:=(mem_erase_of_ne hr2_ne).mpr hr2B
     exact ⟨r1,r2,(Bp.erase r1).erase r2,Cp,hr1_2,hBp2 r2 hr2B,hnd,hr1_min,
       hnodiv_of hnd,Or.inr (Or.inr (Or.inl ⟨hr1B,hr2_er,hopp,rfl,rfl⟩))⟩
 · by_cases hopp : ∃ x ∈ Bp,¬ (r1 ∣ x)
   · rcases hopp with ⟨r2,hr2B,hnd⟩
     exact ⟨r1,r2,Bp.erase r2,Cp.erase r1,hr1_2,hBp2 r2 hr2B,hnd,hr1_min,
       hnodiv_of hnd,Or.inr (Or.inl ⟨hr1C,hr2B,rfl,rfl⟩)⟩
   · push Not at hopp;rcases hex_ndvd with ⟨r2,hr2_mem,hnd⟩
     have hr2C:r2 ∈ Cp:=by
       rcases mem_add.mp hr2_mem with h | h
       · exact absurd (hopp r2 h) hnd
       · exact h
     have hr2_ne:r2≠ r1:=fun h => hnd (h ▸ dvd_refl r1);have hr2_er:r2 ∈ Cp.erase r1:=(mem_erase_of_ne hr2_ne).mpr hr2C
     exact ⟨r1,r2,Bp,(Cp.erase r1).erase r2,hr1_2,hCp2 r2 hr2C,hnd,hr1_min,
       hnodiv_of hnd,Or.inr (Or.inr (Or.inr ⟨hr1C,hr2_er,hopp,rfl,rfl⟩))⟩

private lemma _q {a b : ℕ} (h:b≤ a) :
   Int.natAbs ((a : ℤ) - (b : ℤ))=a - b:=by omega

private lemma _E {a b : ℕ} (h:a≤ b) :
   Int.natAbs ((a : ℤ) - (b : ℤ))=b - a:=by omega

private lemma _H {g a b : ℕ} (hba:b≤ a) (ha:g ∣ a) (hsub:g ∣ a - b) :
   g ∣ b:=by
 have heq:a - (a - b)=b:=by clear * - hba;omega
 rw [← heq];exact Nat.dvd_sub ha hsub

private lemma _au {g a b : ℕ} (hba:b≤ a) (hb:g ∣ b) (hsub:g ∣ a - b) :
   g ∣ a:=by
 have heq:b+(a - b)=a:=by clear * - hba;omega
 rw [← heq];exact Nat.dvd_add hb hsub

private lemma _aN {c : ℕ} (hc:1≤ c):Nat.gcd (c - 1) c=1:=by
 have hc1:c - 1+1=c:=by omega
 have h1:Nat.gcd (c - 1) (c - 1+1)=Nat.gcd (c - 1) 1:=by
   rw [Nat.gcd_comm,add_comm (c - 1) 1,Nat.gcd_add_self_left,Nat.gcd_comm]
 rw [hc1,Nat.gcd_one_right] at h1;exact h1

private lemma _aO (c : ℕ):Nat.gcd (c+1) c=1:=by
 rw [add_comm c 1,Nat.gcd_add_self_left,Nat.gcd_one_left]

private lemma _a9 {c : ℕ} (hc:1≤ c):Nat.gcd (2 * c - 1) c=1:=by
 have h1:2 * c - 1=(c - 1)+c:=by omega
 rw [h1,Nat.gcd_add_self_left];exact _aN hc

private lemma _aj (c : ℕ):Nat.gcd (2 * c+1) c=1:=by
 have h1:2 * c+1=(c+1)+c:=by omega
 rw [h1,Nat.gcd_add_self_left];exact _aO c

private lemma _n {g a b : ℕ} (ha:g ∣ a) (hb:g ∣ b)
   (hcop:Nat.gcd a b=1):g=1 :=
 Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ha hb)

private lemma _B {M:Multiset ℕ} {k : ℕ}
   (hk2:2≤ k) (hg1:M.gcd=1) : ∃ x ∈ M,¬ (k ∣ x):=by
 by_contra hall
 push Not at hall;have hdvd:k ∣ M.gcd:=Multiset.dvd_gcd.mpr hall;rw [hg1] at hdvd;have:=Nat.le_of_dvd Nat.one_pos hdvd;clear * - hk2 this;omega

private lemma _aR {M:Multiset ℕ} {a b : ℕ}
   (hne:a≠ b) (hsub : ∀ x ∈ M,x=a∨x=b) :
   M=Multiset.replicate (M.count a) a+Multiset.replicate (M.count b) b:=by
 have hf:=_aS (m:=M) b
 have hfa:M.filter (· ≠ b)=Multiset.replicate (M.count a) a:=by
   have hall : ∀ x ∈ M.filter (· ≠ b),x=a:=fun x hx => by
     rcases Multiset.mem_filter.mp hx with ⟨hxM,hxb⟩;rcases hsub x hxM with rfl | rfl
     · rfl
     · exact absurd rfl hxb
   have hcard:(M.filter (· ≠ b)).card=M.count a:=by
     have h1:=Multiset.count_filter (p:=(· ≠ b)) (s:=M) (a:=a)
     rw [if_pos hne] at h1;have h2:=_d hall;have h3:=congrArg (Multiset.count a) h2;rw [count_replicate_self,h1] at h3;exact h3.symm
   rw [_d hall,hcard]
 rw [hfa] at hf;exact hf.symm

private lemma _bc {M:Multiset ℕ} (h3:3≤ M.card) :
   ∃ y1 y2 ymax : ℕ,
     y1 ∈ M∧y2 ∈ M.erase y1∧ymax ∈ M ∧
     (∀ y ∈ M,y1≤ y)∧(∀ y ∈ M.erase y1,y2≤ y)∧(∀ y ∈ M,y≤ ymax) ∧
     y1≤ y2∧y2≤ ymax:=by
 have hne:M≠ 0:=card_pos.mp (by omega)
 rcases _a1 hne with ⟨y1,hy1,hy1_min⟩
 have hne1:M.erase y1≠ 0:=by
   have hc:=card_erase_add_one hy1
   exact card_pos.mp (by clear * - h3 hc;omega)
 rcases _a1 hne1 with ⟨y2,hy2,hy2_min⟩;rcases _aa hne with ⟨ymax,hymax,hymax_max⟩
 exact ⟨y1,y2,ymax,hy1,hy2,hymax,hy1_min,hy2_min,hymax_max,
   hy1_min y2 (mem_of_mem_erase hy2),hymax_max y2 (mem_of_mem_erase hy2)⟩

private lemma _aY {diff D : ℕ} {M:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M,2≤ x)
   (hsum:diff+M.sum=2 * D)
   (hg1:(diff::ₘM).gcd=1) :
   (diff::ₘM).gcd * M.card≤ D:=by
 apply _ae hdiff (fun x hx => by have:=hMpos x hx;clear * - this;omega) hsum
 rw [hg1]
 have hnot:1 ∉ M:=fun h => by have:=hMpos 1 h;clear * - this;omega
 rw [count_eq_zero.mpr hnot];exact Nat.zero_le 1

private lemma _A {diff D : ℕ} {M1 M2:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M1+M2,1≤ x)
   (hsum:diff+(M1+M2).sum=2 * D)
   (hcnt:(M1+M2).count (diff::ₘ(M1+M2)).gcd≤ 1) :
   (diff::ₘ(M1+M2)).gcd * (M1.card+M2.card)≤ D:=by
 rw [← card_add];exact _ae hdiff hMpos hsum hcnt

private lemma _e {diff D r1 r2 : ℕ} {M1 M2:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M1+M2,1≤ x)
   (hsum:diff+(M1+M2).sum=2 * D)
   (hr1_pos:0 < r1) (hmin : ∀ x ∈ M1+M2,r1≤ x) (hndvd : ¬ (r1 ∣ r2))
   (hgr1:(diff::ₘ(M1+M2)).gcd ∣ r1) (hgr2:(diff::ₘ(M1+M2)).gcd ∣ r2) :
   (diff::ₘ(M1+M2)).gcd * (M1.card+M2.card)≤ D:=by
 rw [← card_add];exact _b4 hdiff hMpos hsum hr1_pos hmin hndvd hgr1 hgr2

private lemma _N {diff D : ℕ} {M1 M2:Multiset ℕ}
   (hdiff:1≤ diff) (hMpos : ∀ x ∈ M1+M2,2≤ x)
   (hsum:diff+(M1+M2).sum=2 * D)
   (hg1:(diff::ₘ(M1+M2)).gcd=1) :
   (diff::ₘ(M1+M2)).gcd * (M1.card+M2.card)≤ D:=by
 rw [← card_add];exact _aY hdiff hMpos hsum hg1

private lemma _be {d q s c z0 z1 z2 r0 r1 r2 y0 y1 y2 : ℕ}
   {B C B_t C_t:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hc2:2≤ c) (hy0:y0=z0+r0 * c) (hy1:y1=z1+r1 * c) (hy2:y2=z2+r2 * c+1)
   (hB_eq:B=y0::ₘy1::ₘy2::ₘB_t)
   (hC_eq:C=z0::ₘz1::ₘz2::ₘ(Multiset.replicate (r0+r1+r2) c+C_t))
   (hCt_ne:C_t≠ 0) :
   _k d q s B C:=by
 apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 hy0 hy1
   (by clear * - hy2;omega) hB_eq hC_eq hCt_ne
 have hwt1:y2 - (z2+r2 * c)=1:=by clear * - hy2;omega
 rw [hwt1]
 have hsum2:1+(B_t+C_t).sum=2 * C_t.sum:=by
   have hBs:=congrArg Multiset.sum hB_eq;have hCs:=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs;rw [hC_sum] at hCs;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs hCs ⊢
   have hmul:(r0+r1+r2) * c=r0 * c+r1 * c+r2 * c:=by ring
   clear * - hBs hCs hy0 hy1 hy2 hmul;omega
 apply _N le_rfl (fun a ha => by
   rcases mem_add.mp ha with h | h
   · exact hB2 a (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem h)))
   · exact hC2 a (by
       rw [hC_eq]
       exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem
         (mem_add.mpr (Or.inr h)))))) hsum2
 exact _aJ (mem_cons_self 1 _)

private lemma _ay {Bp Cp Lb Lc:Multiset ℕ} {r1 r2 : ℕ}
   (hBp3:3≤ Bp.card) (hCp3:3≤ Cp.card)
   (hsp:(r1 ∈ Bp∧r2 ∈ Cp∧Lb=Bp.erase r1∧Lc=Cp.erase r2) ∨
     (r1 ∈ Cp∧r2 ∈ Bp∧Lb=Bp.erase r2∧Lc=Cp.erase r1) ∨
     (r1 ∈ Bp∧r2 ∈ Bp.erase r1∧(∀ y ∈ Cp,r1 ∣ y)∧Lb=(Bp.erase r1).erase r2∧Lc=Cp) ∨
     (r1 ∈ Cp∧r2 ∈ Cp.erase r1∧(∀ x ∈ Bp,r1 ∣ x)∧Lb=Bp∧Lc=(Cp.erase r1).erase r2)) :
   ∃ Rb Rc:Multiset ℕ,
     Rb+Lb=Bp∧Rc+Lc=Cp∧Rb+Rc={r1,r2} ∧
     1≤ Lb.card∧1≤ Lc.card∧Lb.card+Lc.card+2=Bp.card+Cp.card:=by
 rcases hsp with ⟨h1,h2,rfl,rfl⟩ | ⟨h1,h2,rfl,rfl⟩ | ⟨h1,h2,_,rfl,rfl⟩ | ⟨h1,h2,_,rfl,rfl⟩
 · have c1:=card_erase_add_one h1;have c2:=card_erase_add_one h2
   refine ⟨{r1},{r2},by rw [singleton_add,cons_erase h1],
     by rw [singleton_add,cons_erase h2],
     by simp [insert_eq_cons,singleton_add],
     by clear * - hBp3 c1;omega,by clear * - hCp3 c2;omega,by clear * - c1 c2;omega⟩
 · have c1:=card_erase_add_one h1;have c2:=card_erase_add_one h2
   refine ⟨{r2},{r1},by rw [singleton_add,cons_erase h2],
     by rw [singleton_add,cons_erase h1],
     by
       simp only [insert_eq_cons,singleton_add];change r2::ₘr1::ₘ0=r1::ₘr2::ₘ0
       rw [cons_swap],
     by clear * - hBp3 c2;omega,by clear * - hCp3 c1;omega,by clear * - c1 c2;omega⟩
 · have c1:=card_erase_add_one h1;have c2:=card_erase_add_one h2
   refine ⟨{r1,r2},0,?_,by rw [zero_add],by rw [add_zero],
     by clear * - hBp3 c1 c2;omega,by clear * - hCp3;omega,by clear * - c1 c2;omega⟩
   simp only [insert_eq_cons,cons_add,singleton_add];rw [cons_erase h2,cons_erase h1]
 · have c1:=card_erase_add_one h1;have c2:=card_erase_add_one h2
   refine ⟨0,{r1,r2},by rw [zero_add],?_,by rw [zero_add],
     by clear * - hBp3;omega,by clear * - hCp3 c1 c2;omega,by clear * - c1 c2;omega⟩
   simp only [insert_eq_cons,cons_add,singleton_add];rw [cons_erase h2,cons_erase h1]

private lemma _c1 {d q s w v r1 r2 : ℕ} {B C Lb Lc Rb Rc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B.erase w+C.erase v)
   (hRb:Rb+Lb=B.erase w) (hRc:Rc+Lc=C.erase v) (hR:Rb+Rc={r1,r2})
   (hcond :
     (∃ x ∈ Lb,∃ y ∈ Lc,
       (y < x∧x - y≤ v - 2) ∨
       (x < y∧y - x≠ w - v) ∨
       (x < y∧y - x=w - v∧(v - 2 ∈ (B.erase w).erase x∨v - 2 ∈ (C.erase v).erase y))) ∨
     (∃ y1 ∈ Lc,∃ y2 ∈ Lc.erase y1,
       (y1+y2+2≤ w∧y1+y2≠ w - v) ∨
       (y1+y2=w - v∧(v - 2 ∈ B.erase w∨v - 2 ∈ ((C.erase v).erase y1).erase y2))) ∨
     (∃ x1 ∈ Lb,∃ x2 ∈ Lb.erase x1,x1+x2+2≤ v)) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by rw [← hRb];exact le_add_left _ _
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hB2_er : ∀ a ∈ B.erase w,2≤ a:=fun a ha => hB2 a (mem_of_mem_erase ha);have hC2_er : ∀ a ∈ C.erase v,2≤ a:=fun a ha => hC2 a (mem_of_mem_erase ha);rcases hcond with ⟨x,hxL,y,hyL,h1 | h2 | h3⟩ | ⟨y1,hy1L,y2,hy2L,h4 | h5⟩ | ⟨x1,hx1L,x2,hx2L,h6⟩
 ·
   have hxB:x ∈ B.erase w:=mem_of_le hLb_le hxL;have hyC:y ∈ C.erase v:=mem_of_le hLc_le hyL
   have hsplit:(B.erase w).erase x+(C.erase v).erase y =
       {r1,r2}+(Lb.erase x+Lc.erase y):=by
     have hb:(B.erase w).erase x=Rb+Lb.erase x:=by
       rw [← hRb,erase_add_right_pos _ hxL]
     have hc:(C.erase v).erase y=Rc+Lc.erase y:=by
       rw [← hRc,erase_add_right_pos _ hyL]
     rw [hb,hc,← hR];abel
   have hsub:(B.erase w).erase x+(C.erase v).erase y≤ B.erase w+C.erase v :=
     add_le_add (erase_le _ _) (erase_le _ _)
   have hr1_in:r1 ∈ (B.erase w).erase x+(C.erase v).erase y:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ (B.erase w).erase x+(C.erase v).erase y:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hne:w - 1≠ v - (x - y) - 1:=by clear * - hvw h1 hv3;omega
   have hBs:w+x+((B.erase w).erase x).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hxB);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:v+y+((C.erase v).erase y).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hyC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hxB hyC h1.1
     (by clear * - h1 hv3;omega) hne
   exact _a6 hne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hBs hvw hv3;omega)
     (by clear * - hCs h1 hv3;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))
 ·
   have hxB:x ∈ B.erase w:=mem_of_le hLb_le hxL;have hyC:y ∈ C.erase v:=mem_of_le hLc_le hyL;have hx2:2≤ x:=hB2_er x hxB;have hyv:y≤ v:=hvmax y (mem_of_mem_erase hyC)
   have hsplit:(C.erase v).erase y+(B.erase w).erase x =
       {r1,r2}+(Lc.erase y+Lb.erase x):=by
     have hb:(B.erase w).erase x=Rb+Lb.erase x:=by
       rw [← hRb,erase_add_right_pos _ hxL]
     have hc:(C.erase v).erase y=Rc+Lc.erase y:=by
       rw [← hRc,erase_add_right_pos _ hyL]
     rw [hb,hc,← hR];abel
   have hsub:(C.erase v).erase y+(B.erase w).erase x≤ B.erase w+C.erase v:=by
     rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
   have hr1_in:r1 ∈ (C.erase v).erase y+(B.erase w).erase x:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ (C.erase v).erase y+(B.erase w).erase x:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hne:v - 1≠ w - (y - x) - 1:=by clear * - hvw h2 hv3 hx2 hyv;omega
   have hBs:w+x+((B.erase w).erase x).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hxB);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:v+y+((C.erase v).erase y).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hyC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hxB hyC h2.1
     (by clear * - hvw h2 hx2 hyv;omega) hne
   exact _a6 hne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hCs hv3;omega)
     (by clear * - hBs h2 hvw hx2 hyv;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))
 ·
   have hxB:x ∈ B.erase w:=mem_of_le hLb_le hxL;have hyC:y ∈ C.erase v:=mem_of_le hLc_le hyL
   have hsplit:(B.erase w).erase x+(C.erase v).erase y =
       {r1,r2}+(Lb.erase x+Lc.erase y):=by
     have hb:(B.erase w).erase x=Rb+Lb.erase x:=by
       rw [← hRb,erase_add_right_pos _ hxL]
     have hc:(C.erase v).erase y=Rc+Lc.erase y:=by
       rw [← hRc,erase_add_right_pos _ hyL]
     rw [hb,hc,← hR];abel
   have hsub:(B.erase w).erase x+(C.erase v).erase y≤ B.erase w+C.erase v :=
     add_le_add (erase_le _ _) (erase_le _ _)
   have hr1_in:r1 ∈ (B.erase w).erase x+(C.erase v).erase y:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ (B.erase w).erase x+(C.erase v).erase y:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hBs:w+x+((B.erase w).erase x).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hxB);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:v+y+((C.erase v).erase y).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hyC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hB2_ne:(B.erase w).erase x≠ 0:=by
     have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hxB
     exact card_pos.mp (by clear * - hB4 c1 c2;omega)
   have hC2_ne:(C.erase v).erase y≠ 0:=by
     have c1:=card_erase_add_one hvC;have c2:=card_erase_add_one hyC
     exact card_pos.mp (by clear * - hC4 c1 c2;omega)
   apply _bH hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hxB hyC
     h3.1 h3.2.1 h3.2.2
   exact _ao hB2_ne hC2_ne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hBs h3 hvw hv3;omega)
     (by clear * - hCs hv3;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))
 ·
   have hy1C:y1 ∈ C.erase v:=mem_of_le hLc_le hy1L
   have hy2C:y2 ∈ (C.erase v).erase y1 :=
     mem_of_le (Multiset.erase_le_erase y1 hLc_le) hy2L
   have hsplit:B.erase w+((C.erase v).erase y1).erase y2 =
       {r1,r2}+(Lb+(Lc.erase y1).erase y2):=by
     have hc:((C.erase v).erase y1).erase y2=Rc+(Lc.erase y1).erase y2:=by
       rw [← hRc,erase_add_right_pos _ hy1L,erase_add_right_pos _ hy2L]
     rw [← hRb,hc,← hR];abel
   have hsub:B.erase w+((C.erase v).erase y1).erase y2≤ B.erase w+C.erase v :=
     add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _))
   have hr1_in:r1 ∈ B.erase w+((C.erase v).erase y1).erase y2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ B.erase w+((C.erase v).erase y1).erase y2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hne:w - (1+y1+y2)≠ v - 1:=by clear * - h4 hv3 hvw;omega
   have hBs:w+(B.erase w).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum] at h;simp only [sum_cons] at h;exact h
   have hCs:v+y1+y2+(((C.erase v).erase y1).erase y2).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hy1C);have h'':=congrArg Multiset.sum (cons_erase hy2C);rw [hC_sum] at h;simp only [sum_cons] at h h' h'';clear * - h h' h'';omega
   apply _av hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hy1C hy2C h4.1 hne
   exact _a6 hne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hBs h4;omega)
     (by clear * - hCs hv3;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))
 ·
   have hy1C:y1 ∈ C.erase v:=mem_of_le hLc_le hy1L
   have hy2C:y2 ∈ (C.erase v).erase y1 :=
     mem_of_le (Multiset.erase_le_erase y1 hLc_le) hy2L
   have hsplit:B.erase w+((C.erase v).erase y1).erase y2 =
       {r1,r2}+(Lb+(Lc.erase y1).erase y2):=by
     have hc:((C.erase v).erase y1).erase y2=Rc+(Lc.erase y1).erase y2:=by
       rw [← hRc,erase_add_right_pos _ hy1L,erase_add_right_pos _ hy2L]
     rw [← hRb,hc,← hR];abel
   have hsub:B.erase w+((C.erase v).erase y1).erase y2≤ B.erase w+C.erase v :=
     add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _))
   have hr1_in:r1 ∈ B.erase w+((C.erase v).erase y1).erase y2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ B.erase w+((C.erase v).erase y1).erase y2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hBs:w+(B.erase w).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum] at h;simp only [sum_cons] at h;exact h
   have hCs:v+y1+y2+(((C.erase v).erase y1).erase y2).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hy1C);have h'':=congrArg Multiset.sum (cons_erase hy2C);rw [hC_sum] at h;simp only [sum_cons] at h h' h'';clear * - h h' h'';omega
   have hB2_ne:B.erase w≠ 0:=by
     have c1:=card_erase_add_one hwB
     exact card_pos.mp (by clear * - hB4 c1;omega)
   have hC2_ne:((C.erase v).erase y1).erase y2≠ 0:=by
     have c1:=card_erase_add_one hvC;have c2:=card_erase_add_one hy1C;have c3:=card_erase_add_one hy2C
     exact card_pos.mp (by clear * - hC4 c1 c2 c3;omega)
   apply _bG hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hy1C hy2C
     h5.1 h5.2
   exact _ao hB2_ne hC2_ne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hBs h5 hvw hv3;omega)
     (by clear * - hCs hv3;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))
 ·
   have hx1B:x1 ∈ B.erase w:=mem_of_le hLb_le hx1L
   have hx2B:x2 ∈ (B.erase w).erase x1 :=
     mem_of_le (Multiset.erase_le_erase x1 hLb_le) hx2L
   have hx1_2:2≤ x1:=hB2_er x1 hx1B;have hx2_2:2≤ x2:=hB2_er x2 (mem_of_mem_erase hx2B)
   have hsplit:C.erase v+((B.erase w).erase x1).erase x2 =
       {r1,r2}+(Lc+(Lb.erase x1).erase x2):=by
     have hb:((B.erase w).erase x1).erase x2=Rb+(Lb.erase x1).erase x2:=by
       rw [← hRb,erase_add_right_pos _ hx1L,erase_add_right_pos _ hx2L]
     rw [← hRc,hb,← hR];abel
   have hsub:C.erase v+((B.erase w).erase x1).erase x2≤ B.erase w+C.erase v:=by
     rw [add_comm];exact add_le_add (le_trans (erase_le _ _) (erase_le _ _)) le_rfl
   have hr1_in:r1 ∈ C.erase v+((B.erase w).erase x1).erase x2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hr2_in:r2 ∈ C.erase v+((B.erase w).erase x1).erase x2:=by
     rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))
   have hne:v - (1+x1+x2)≠ w - 1:=by clear * - h6 hvw hx1_2 hx2_2;omega
   have hBs:w+x1+x2+(((B.erase w).erase x1).erase x2).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx1B);have h'':=congrArg Multiset.sum (cons_erase hx2B);rw [hB_sum] at h;simp only [sum_cons] at h h' h'';clear * - h h' h'';omega
   have hCs:v+(C.erase v).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);rw [hC_sum] at h;simp only [sum_cons] at h;exact h
   apply _bT hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hx1B hx2B h6 hne
   exact _a6 hne hr1_in hr2_in
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · exact hB2_er a h
       · exact hC2_er a h)
     (by clear * - hCs h6;omega)
     (by clear * - hBs hvw hv3;omega)
     (fun g hg h1' h2' hm => hnodiv g hg h1' h2' (mem_of_le hsub hm))

private lemma _bu {d q s w v x0 y0 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hxy:x0 < y0) (hyv:y0≤ v) (hdiff:y0 - x0=w - v)
   (hBcnt:2≤ (B.erase w).count x0) (hCcnt:2≤ (C.erase v).count y0)
   (hCp_sub : ∀ y ∈ C.erase v,y=x0∨y=y0) :
   _k d q s B C:=by
 have hx0B:x0 ∈ B.erase w:=one_le_count_iff_mem.mp (by clear * - hBcnt;omega)
 have hx0_2:2≤ x0:=hB2 x0 (mem_of_mem_erase hx0B)
 have hx0_in_B2:x0 ∈ (B.erase w).erase x0:=by
   apply one_le_count_iff_mem.mp;rw [count_erase_self];clear * - hBcnt;omega
 by_cases hy_lt_v:y0 < v
 ·
   have hy0Cp:y0 ∈ C.erase v:=one_le_count_iff_mem.mp (by clear * - hCcnt;omega)
   have hy0C:y0 ∈ C:=mem_of_mem_erase hy0Cp
   have hy0_er:y0 ∈ C.erase y0:=by
     apply one_le_count_iff_mem.mp;rw [count_erase_self];have h1:(C.erase v).count y0≤ C.count y0:=Multiset.count_le_of_le _ (erase_le _ _);clear * - hCcnt h1;omega
   have hv_in_C2:v ∈ (C.erase y0).erase y0:=by
     rw [mem_erase_of_ne (by clear * - hy_lt_v;omega),
       mem_erase_of_ne (by clear * - hy_lt_v;omega)]
     exact hvC
   have hne:y0 - 1≠ w - (y0 - x0) - 1:=by clear * - hy_lt_v hdiff hvw hxy hx0_2;omega
   have hBs:w+x0+((B.erase w).erase x0).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx0B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:y0+y0+((C.erase y0).erase y0).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hy0C);have h':=congrArg Multiset.sum (cons_erase hy0_er);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hy0C hx0B hy0_er hxy
     (by clear * - hdiff hvw hv3 hxy hyv hx0_2;omega) hne
   rw [_E (by clear * - hy_lt_v hdiff hvw hxy;omega)]
   have hsub_eq:w - (y0 - x0) - 1 - (y0 - 1)=v - y0:=by clear * - hy_lt_v hdiff hvw hxy;omega
   have hmin_eq:min (y0 - 1) (w - (y0 - x0) - 1)=y0 - 1 :=
     min_eq_left (by clear * - hy_lt_v hdiff hvw hxy;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(v - y0)+(((C.erase y0).erase y0)+((B.erase w).erase x0)).sum =
       2 * (d - (y0+1) - (y0 - 1)):=by
     rw [sum_add];clear * - hBs hCs hdiff hvw hxy hy_lt_v hx0_2;omega
   apply _N (by clear * - hy_lt_v;omega)
     (fun a ha => by
       rcases mem_add.mp ha with h | h
       · exact hC2 a (mem_of_mem_erase (mem_of_mem_erase h))
       · exact hB2 a (mem_of_mem_erase (mem_of_mem_erase h)))
     hsum2
   set g:=((v - y0)::ₘ(((C.erase y0).erase y0)+((B.erase w).erase x0))).gcd;have hgd:g ∣ v - y0:=gcd_dvd (mem_cons_self _ _);have hgv:g ∣ v:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hv_in_C2)));have hgx0:g ∣ x0:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hx0_in_B2)))
   have hgy0:g ∣ y0:=_H (by clear * - hy_lt_v;omega) hgv hgd
   have hgC:g ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun a ha => by
     by_cases hav:a=v
     · exact hav ▸ hgv
     · have haer:a ∈ C.erase v:=(mem_erase_of_ne hav).mpr ha;rcases hCp_sub a haer with rfl | rfl
       · exact hgx0
       · exact hgy0)
   rw [hCg1] at hgC;exact Nat.dvd_one.mp hgC
 ·
   have hyv_eq:y0=v:=by clear * - hyv hy_lt_v;omega
   subst y0
   have hx0Cp:x0 ∈ C.erase v:=by
     rcases _B (k:=v) (by clear * - hv3;omega) hCg1 with ⟨a,haC,hnd⟩
     have hav:a≠ v:=fun h => hnd (h ▸ dvd_refl v);have haer:a ∈ C.erase v:=(mem_erase_of_ne hav).mpr haC;rcases hCp_sub a haer with rfl | rfl
     · exact haer
     · exact absurd rfl hav
   have hx0C:x0 ∈ C:=mem_of_mem_erase hx0Cp
   have hv_er_x0:v ∈ C.erase x0:=(mem_erase_of_ne (by clear * - hxy;omega)).mpr hvC
   have hv_in_C2:v ∈ (C.erase x0).erase v:=by
     have hv_in_Cp:v ∈ C.erase v:=one_le_count_iff_mem.mp (by clear * - hCcnt;omega)
     rw [erase_comm]
     exact (mem_erase_of_ne (by clear * - hxy;omega)).mpr hv_in_Cp
   have hne:x0 - 1≠ w - (v - x0) - 1:=by clear * - hxy hdiff hvw hx0_2;omega
   have hBs:w+x0+((B.erase w).erase x0).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx0B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:x0+v+((C.erase x0).erase v).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hx0C);have h':=congrArg Multiset.sum (cons_erase hv_er_x0);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hx0C hx0B hv_er_x0 hxy
     (by clear * - hdiff hvw hxy hx0_2;omega) hne
   rw [_E (by clear * - hxy hdiff hvw hx0_2;omega)]
   have hsub_eq:w - (v - x0) - 1 - (x0 - 1)=v - x0:=by clear * - hxy hdiff hvw hx0_2;omega
   have hmin_eq:min (x0 - 1) (w - (v - x0) - 1)=x0 - 1 :=
     min_eq_left (by clear * - hxy hdiff hvw hx0_2;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(v - x0)+(((C.erase x0).erase v)+((B.erase w).erase x0)).sum =
       2 * (d - (v+1) - (x0 - 1)):=by
     rw [sum_add];clear * - hBs hCs hdiff hvw hxy hx0_2;omega
   apply _N (by clear * - hxy;omega)
     (fun a ha => by
       rcases mem_add.mp ha with h | h
       · exact hC2 a (mem_of_mem_erase (mem_of_mem_erase h))
       · exact hB2 a (mem_of_mem_erase (mem_of_mem_erase h)))
     hsum2
   set g:=((v - x0)::ₘ(((C.erase x0).erase v)+((B.erase w).erase x0))).gcd;have hgv:g ∣ v:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hv_in_C2)));have hgx0:g ∣ x0:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hx0_in_B2)))
   have hgC:g ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun a ha => by
     by_cases hav:a=v
     · exact hav ▸ hgv
     · have haer:a ∈ C.erase v:=(mem_erase_of_ne hav).mpr ha;rcases hCp_sub a haer with rfl | rfl
       · exact hgx0
       · exact hgv)
   rw [hCg1] at hgC;exact Nat.dvd_one.mp hgC

private lemma _bO {d q s w v r1 r2 x0 y0 : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hvw:v≤ w)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hsp:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hx0B:x0 ∈ B.erase w) (hy0C:y0 ∈ C.erase v)
   (hx0L:x0 ∈ Lb) (hy0L:y0 ∈ Lc)
   (hxy:x0 < y0) (hy0_v:y0≤ v) (hdiff:y0 - x0=w - v) (hr1_lt:r1 < x0) :
   _k d q s B C:=by
 have hB2_er : ∀ a ∈ B.erase w,2≤ a:=fun a ha => hB2 a (mem_of_mem_erase ha);have hC2_er : ∀ a ∈ C.erase v,2≤ a:=fun a ha => hC2 a (mem_of_mem_erase ha)
 have hmin_sub : ∀ {M:Multiset ℕ},M≤ B.erase w+C.erase v→ ∀ a ∈ M,r1≤ a :=
   fun hM a ha => hr1_min a (mem_of_le hM ha)
 have hpos_sub : ∀ {M:Multiset ℕ},M≤ B.erase w+C.erase v→ ∀ a ∈ M,1≤ a:=fun hM a ha => by
   rcases mem_add.mp (mem_of_le hM ha) with h | h
   · have:=hB2_er a h;clear * - this;omega
   · have:=hC2_er a h;clear * - this;omega
 have hsum_B_er : ∀ {x : ℕ},x ∈ B.erase w→ w+x+((B.erase w).erase x).sum=d:=by
   intro x hx;have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hsum_C_er : ∀ {y : ℕ},y ∈ C.erase v→ v+y+((C.erase v).erase y).sum=d:=by
   intro y hy;have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hy);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 rcases hsp with ⟨hr1B,hr2C,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2B,hLb_eq,hLc_eq⟩ |
   ⟨hr1B,hr2B,_,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2C,_,hLb_eq,hLc_eq⟩
 ·
   have hne:v - 1≠ w - (y0 - r1) - 1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr1B hy0C
     (by clear * - hr1_lt hxy;omega) (by clear * - hr1_lt hxy hr1_2 hy0_v hvw;omega) hne
   rw [_q (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)]
   have hsub_eq:v - 1 - (w - (y0 - r1) - 1)=x0 - r1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hmin_eq:min (v - 1) (w - (y0 - r1) - 1)=w - (y0 - r1) - 1 :=
     min_eq_right (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)
   rw [hsub_eq,hmin_eq]
   have hsub:(C.erase v).erase y0+(B.erase w).erase r1≤ B.erase w+C.erase v:=by
     rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
   have hsum2:(x0 - r1)+((C.erase v).erase y0+(B.erase w).erase r1).sum =
       2 * (d - (y0+1) - (w - (y0 - r1) - 1)):=by
     rw [sum_add];have h1:=hsum_B_er hr1B;have h2:=hsum_C_er hy0C;clear * - h1 h2 hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hx0_in:x0 ∈ (B.erase w).erase r1:=hLb_eq ▸ hx0L;have hr2_in:r2 ∈ (C.erase v).erase y0:=_y hr2C (hLc_eq ▸ hy0L)
   apply _e (by clear * - hr1_lt;omega) (hpos_sub hsub) hsum2
     (by clear * - hr1_2;omega) (hmin_sub hsub) hndvd
   · exact _H (by clear * - hr1_lt;omega)
       (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hx0_in))))
       (gcd_dvd (mem_cons_self _ _))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hr2_in)))
 ·
   have hne:w - 1≠ v - (x0 - r1) - 1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hx0B hr1C
     hr1_lt (by clear * - hr1_lt hr1_2 hxy hy0_v;omega) hne
   rw [_q (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)]
   have hsub_eq:w - 1 - (v - (x0 - r1) - 1)=y0 - r1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hmin_eq:min (w - 1) (v - (x0 - r1) - 1)=v - (x0 - r1) - 1 :=
     min_eq_right (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)
   rw [hsub_eq,hmin_eq]
   have hsub:(B.erase w).erase x0+(C.erase v).erase r1≤ B.erase w+C.erase v :=
     add_le_add (erase_le _ _) (erase_le _ _)
   have hsum2:(y0 - r1)+((B.erase w).erase x0+(C.erase v).erase r1).sum =
       2 * (d - (x0+1) - (v - (x0 - r1) - 1)):=by
     rw [sum_add];have h1:=hsum_B_er hx0B;have h2:=hsum_C_er hr1C;clear * - h1 h2 hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hy0_in:y0 ∈ (C.erase v).erase r1:=hLc_eq ▸ hy0L;have hr2_in:r2 ∈ (B.erase w).erase x0:=_y hr2B (hLb_eq ▸ hx0L)
   apply _e (by clear * - hr1_lt hxy;omega) (hpos_sub hsub) hsum2
     (by clear * - hr1_2;omega) (hmin_sub hsub) hndvd
   · exact _H (by clear * - hr1_lt hxy;omega)
       (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hy0_in))))
       (gcd_dvd (mem_cons_self _ _))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hr2_in)))
 ·
   have hne:v - 1≠ w - (y0 - r1) - 1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr1B hy0C
     (by clear * - hr1_lt hxy;omega) (by clear * - hr1_lt hxy hr1_2 hy0_v hvw;omega) hne
   rw [_q (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)]
   have hsub_eq:v - 1 - (w - (y0 - r1) - 1)=x0 - r1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hmin_eq:min (v - 1) (w - (y0 - r1) - 1)=w - (y0 - r1) - 1 :=
     min_eq_right (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)
   rw [hsub_eq,hmin_eq]
   have hsub:(C.erase v).erase y0+(B.erase w).erase r1≤ B.erase w+C.erase v:=by
     rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
   have hsum2:(x0 - r1)+((C.erase v).erase y0+(B.erase w).erase r1).sum =
       2 * (d - (y0+1) - (w - (y0 - r1) - 1)):=by
     rw [sum_add];have h1:=hsum_B_er hr1B;have h2:=hsum_C_er hy0C;clear * - h1 h2 hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hx0_in:x0 ∈ (B.erase w).erase r1:=mem_of_mem_erase (hLb_eq ▸ hx0L)
   apply _e (by clear * - hr1_lt;omega) (hpos_sub hsub) hsum2
     (by clear * - hr1_2;omega) (hmin_sub hsub) hndvd
   · exact _H (by clear * - hr1_lt;omega)
       (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hx0_in))))
       (gcd_dvd (mem_cons_self _ _))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hr2B)))
 ·
   have hne:w - 1≠ v - (x0 - r1) - 1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hx0B hr1C
     hr1_lt (by clear * - hr1_lt hr1_2 hxy hy0_v;omega) hne
   rw [_q (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)]
   have hsub_eq:w - 1 - (v - (x0 - r1) - 1)=y0 - r1:=by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hmin_eq:min (w - 1) (v - (x0 - r1) - 1)=v - (x0 - r1) - 1 :=
     min_eq_right (by clear * - hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega)
   rw [hsub_eq,hmin_eq]
   have hsub:(B.erase w).erase x0+(C.erase v).erase r1≤ B.erase w+C.erase v :=
     add_le_add (erase_le _ _) (erase_le _ _)
   have hsum2:(y0 - r1)+((B.erase w).erase x0+(C.erase v).erase r1).sum =
       2 * (d - (x0+1) - (v - (x0 - r1) - 1)):=by
     rw [sum_add];have h1:=hsum_B_er hx0B;have h2:=hsum_C_er hr1C;clear * - h1 h2 hr1_lt hxy hdiff hvw hr1_2 hy0_v;omega
   have hy0_in:y0 ∈ (C.erase v).erase r1:=mem_of_mem_erase (hLc_eq ▸ hy0L)
   apply _e (by clear * - hr1_lt hxy;omega) (hpos_sub hsub) hsum2
     (by clear * - hr1_2;omega) (hmin_sub hsub) hndvd
   · exact _H (by clear * - hr1_lt hxy;omega)
       (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hy0_in))))
       (gcd_dvd (mem_cons_self _ _))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hr2C)))

private lemma _bl {d q s w v r2 x0 y0 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hvw:v≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hx0_2:2≤ x0) (hndvd : ¬ (x0 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,x0≤ a)
   (hx0B:x0 ∈ B.erase w) (hr2C:r2 ∈ C.erase v)
   (hxy:x0 < y0) (hdiff:y0 - x0=w - v) (hr2_gt:x0 < r2) (hr2_ne:r2≠ y0)
   (hx0_in:x0 ∈ (C.erase v).erase r2+(B.erase w).erase x0)
   (hy0_in:y0 ∈ (C.erase v).erase r2) :
   _k d q s B C:=by
 have hr2_v:r2≤ v:=hvmax r2 (mem_of_mem_erase hr2C)
 have hne:v - 1≠ w - (r2 - x0) - 1:=by clear * - hr2_gt hr2_ne hr2_v hdiff hvw hx0_2 hxy;omega
 have hsum_B:w+x0+((B.erase w).erase x0).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx0B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hsum_C:v+r2+((C.erase v).erase r2).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hsub:(C.erase v).erase r2+(B.erase w).erase x0≤ B.erase w+C.erase v:=by
   rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
 have hpos : ∀ a ∈ (C.erase v).erase r2+(B.erase w).erase x0,1≤ a:=fun a ha => by
   rcases mem_add.mp (mem_of_le hsub ha) with h | h
   · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
   · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega
 have hmin : ∀ a ∈ (C.erase v).erase r2+(B.erase w).erase x0,x0≤ a :=
   fun a ha => hr1_min a (mem_of_le hsub ha)
 apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hx0B hr2C
   hr2_gt (by clear * - hr2_gt hx0_2 hr2_v hvw;omega) hne
 by_cases hlt:r2 < y0
 · rw [_E (by clear * - hlt hr2_gt hr2_v hdiff hvw hx0_2 hxy;omega)]
   have hsub_eq:w - (r2 - x0) - 1 - (v - 1)=y0 - r2:=by clear * - hlt hr2_gt hr2_v hdiff hvw hx0_2 hxy;omega
   have hmin_eq:min (v - 1) (w - (r2 - x0) - 1)=v - 1 :=
     min_eq_left (by clear * - hlt hr2_gt hr2_v hdiff hvw hx0_2 hxy;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(y0 - r2)+((C.erase v).erase r2+(B.erase w).erase x0).sum =
       2 * (d - (r2+1) - (v - 1)):=by
     rw [sum_add];clear * - hsum_B hsum_C hlt hr2_gt hr2_v hdiff hvw hx0_2 hxy;omega
   apply _e (by clear * - hlt;omega) hpos hsum2
     (by clear * - hx0_2;omega) hmin hndvd
     (gcd_dvd (mem_cons_of_mem hx0_in))
   exact _H (by clear * - hlt;omega)
     (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hy0_in))))
     (gcd_dvd (mem_cons_self _ _))
 · have hgt:y0 < r2:=by clear * - hlt hr2_ne;omega
   rw [_q (by clear * - hgt hr2_v hdiff hvw hx0_2 hxy;omega)]
   have hsub_eq:v - 1 - (w - (r2 - x0) - 1)=r2 - y0:=by clear * - hgt hr2_v hdiff hvw hx0_2 hxy;omega
   have hmin_eq:min (v - 1) (w - (r2 - x0) - 1)=w - (r2 - x0) - 1 :=
     min_eq_right (by clear * - hgt hr2_v hdiff hvw hx0_2 hxy;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(r2 - y0)+((C.erase v).erase r2+(B.erase w).erase x0).sum =
       2 * (d - (r2+1) - (w - (r2 - x0) - 1)):=by
     rw [sum_add];clear * - hsum_B hsum_C hgt hr2_v hdiff hvw hx0_2 hxy;omega
   apply _e (by clear * - hgt;omega) hpos hsum2
     (by clear * - hx0_2;omega) hmin hndvd
     (gcd_dvd (mem_cons_of_mem hx0_in))
   exact _au (by clear * - hgt;omega)
     (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hy0_in))))
     (gcd_dvd (mem_cons_self _ _))

private lemma _bk {d q s w v r2 x0 y0 : ℕ} {B C:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hvw:v≤ w) (hwmax : ∀ x ∈ B,x≤ w)
   (hx0_2:2≤ x0) (hndvd : ¬ (x0 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,x0≤ a)
   (hr2B:r2 ∈ B.erase w) (hy0C:y0 ∈ C.erase v)
   (hxy:x0 < y0) (hy0_v:y0≤ v) (hdiff:y0 - x0=w - v) (hr2_gt:x0 < r2) (hr2_ne:r2≠ y0)
   (hx0_in:x0 ∈ (B.erase w).erase r2+(C.erase v).erase y0) :
   _k d q s B C:=by
 have hr2_w:r2≤ w:=hwmax r2 (mem_of_mem_erase hr2B)
 have hsum_B:w+r2+((B.erase w).erase r2).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hsum_C:v+y0+((C.erase v).erase y0).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hy0C);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hsub:(B.erase w).erase r2+(C.erase v).erase y0≤ B.erase w+C.erase v :=
   add_le_add (erase_le _ _) (erase_le _ _)
 have hpos : ∀ a ∈ (B.erase w).erase r2+(C.erase v).erase y0,1≤ a:=fun a ha => by
   rcases mem_add.mp (mem_of_le hsub ha) with h | h
   · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
   · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega
 have hmin : ∀ a ∈ (B.erase w).erase r2+(C.erase v).erase y0,x0≤ a :=
   fun a ha => hr1_min a (mem_of_le hsub ha)
 by_cases hlt:r2 < y0
 · have hne:v - 1≠ w - (y0 - r2) - 1:=by clear * - hlt hr2_gt hdiff hvw hx0_2 hy0_v;omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hy0C
     hlt (by clear * - hlt hr2_gt hx0_2 hy0_v hvw;omega) hne
   rw [_E (by clear * - hlt hr2_gt hdiff hvw hx0_2 hy0_v;omega)]
   have hsub_eq:w - (y0 - r2) - 1 - (v - 1)=r2 - x0:=by clear * - hlt hr2_gt hdiff hvw hx0_2 hy0_v;omega
   have hmin_eq:min (v - 1) (w - (y0 - r2) - 1)=v - 1 :=
     min_eq_left (by clear * - hlt hr2_gt hdiff hvw hx0_2 hy0_v;omega)
   rw [hsub_eq,hmin_eq,add_comm ((C.erase v).erase y0),add_comm ((C.erase v).erase y0).card]
   have hsum2:(r2 - x0)+((B.erase w).erase r2+(C.erase v).erase y0).sum =
       2 * (d - (y0+1) - (v - 1)):=by
     rw [sum_add];clear * - hsum_B hsum_C hlt hr2_gt hdiff hvw hx0_2 hy0_v;omega
   apply _e (by clear * - hr2_gt;omega) hpos hsum2
     (by clear * - hx0_2;omega) hmin hndvd
     (gcd_dvd (mem_cons_of_mem hx0_in))
   exact _au (by clear * - hr2_gt;omega)
     (gcd_dvd (mem_cons_of_mem hx0_in))
     (gcd_dvd (mem_cons_self _ _))
 · have hgt:y0 < r2:=by clear * - hlt hr2_ne;omega
   have hne:w - 1≠ v - (r2 - y0) - 1:=by clear * - hgt hr2_w hdiff hvw hx0_2 hxy;omega
   apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hy0C
     hgt (by clear * - hgt hr2_w hdiff hvw hx0_2 hxy;omega) hne
   rw [_q (by clear * - hgt hr2_w hdiff hvw hx0_2 hxy;omega)]
   have hsub_eq:w - 1 - (v - (r2 - y0) - 1)=r2 - x0:=by clear * - hgt hr2_w hdiff hvw hx0_2 hxy;omega
   have hmin_eq:min (w - 1) (v - (r2 - y0) - 1)=v - (r2 - y0) - 1 :=
     min_eq_right (by clear * - hgt hr2_w hdiff hvw hx0_2 hxy;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(r2 - x0)+((B.erase w).erase r2+(C.erase v).erase y0).sum =
       2 * (d - (r2+1) - (v - (r2 - y0) - 1)):=by
     rw [sum_add];clear * - hsum_B hsum_C hgt hr2_w hdiff hvw hx0_2 hxy;omega
   apply _e (by clear * - hr2_gt;omega) hpos hsum2
     (by clear * - hx0_2;omega) hmin hndvd
     (gcd_dvd (mem_cons_of_mem hx0_in))
   exact _au (by clear * - hr2_gt;omega)
     (gcd_dvd (mem_cons_of_mem hx0_in))
     (gcd_dvd (mem_cons_self _ _))

private lemma _bY {d q s w v r1 r2 x0 y0 : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hsp:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hpos : ∀ x ∈ Lb,∀ y ∈ Lc,y < x→ v - 1≤ x - y)
   (hneg : ∀ x ∈ Lb,∀ y ∈ Lc,x < y→ y - x=w - v)
   (hx0L:x0 ∈ Lb) (hy0L:y0 ∈ Lc) (hxy:x0 < y0) :
   _k d q s B C:=by
 have hBp3:3≤ (B.erase w).card:=by
   have:=card_erase_add_one hwB;clear * - hB4 this;omega
 have hCp3:3≤ (C.erase v).card:=by
   have:=card_erase_add_one hvC;clear * - hC4 this;omega
 rcases _ay hBp3 hCp3 hsp with ⟨Rb,Rc,hRb,hRc,hR,_,_,_⟩
 have hLb_le:Lb≤ B.erase w:=by rw [← hRb];exact le_add_left _ _
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hx0B:x0 ∈ B.erase w:=mem_of_le hLb_le hx0L;have hy0C:y0 ∈ C.erase v:=mem_of_le hLc_le hy0L;have hx0_2:2≤ x0:=hB2 x0 (mem_of_mem_erase hx0B);have hy0_v:y0≤ v:=hvmax y0 (mem_of_mem_erase hy0C);have hdiff:y0 - x0=w - v:=hneg x0 hx0L y0 hy0L hxy
 have hLc_sub : ∀ y ∈ Lc,y=x0∨y=y0:=fun y hy => by
   by_cases h1:y < x0
   · have h2:=hpos x0 hx0L y hy h1;have hy2:2≤ y:=hC2 y (mem_of_mem_erase (mem_of_le hLc_le hy));clear * - h1 h2 hy2 hxy hy0_v;omega
   · by_cases h2:x0 < y
     · have h3:=hneg x0 hx0L y hy h2
       exact Or.inr (by clear * - h2 h3 hdiff hxy;omega)
     · exact Or.inl (by clear * - h1 h2;omega)
 have hLb_sub : ∀ x ∈ Lb,x=x0∨x=y0:=fun x hx => by
   by_cases h1:x < y0
   · have h3:=hneg x hx y0 hy0L h1
     exact Or.inl (by clear * - h1 h3 hdiff hxy;omega)
   · by_cases h2:y0 < x
     · have h3:=hpos x hx y0 hy0L h2;have hxw:x≤ w:=hwmax x (mem_of_mem_erase (mem_of_le hLb_le hx));clear * - h2 h3 hxw hdiff hvw hx0_2 hxy;omega
     · exact Or.inr (by clear * - h1 h2;omega)
 have hr1_le_x0:r1≤ x0:=hr1_min x0 (mem_add.mpr (Or.inl hx0B))
 by_cases hr1_lt:r1 < x0
 · exact _bO hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hvw hr1_2 hndvd
     hr1_min hsp hx0B hy0C hx0L hy0L hxy hy0_v hdiff hr1_lt
 · have hr1_eq:r1=x0:=by clear * - hr1_le_x0 hr1_lt;omega
   subst r1
   have hr2_gt_x0:x0 < r2:=by
     have h1:x0≤ r2:=by
       have:r2 ∈ Rb+Rc:=by rw [hR];simp [insert_eq_cons]
       rcases mem_add.mp this with h | h
       · exact hr1_min r2 (mem_add.mpr (Or.inl (hRb ▸ mem_add.mpr (Or.inl h))))
       · exact hr1_min r2 (mem_add.mpr (Or.inr (hRc ▸ mem_add.mpr (Or.inl h))))
     have hne:r2≠ x0:=fun h => hndvd (h ▸ dvd_refl x0);clear * - h1 hne;omega
   rcases hsp with ⟨hr1B,hr2C,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2B,hLb_eq,hLc_eq⟩ |
     ⟨hr1B,hr2B,hdvdC,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2C,hdvdB,hLb_eq,hLc_eq⟩
   · by_cases hr2_ne:r2≠ y0
     · exact _bl hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hvw hvmax
         hx0_2 hndvd hr1_min hx0B hr2C hxy hdiff hr2_gt_x0 hr2_ne
         (mem_add.mpr (Or.inr (hLb_eq ▸ hx0L))) (hLc_eq ▸ hy0L)
     · push Not at hr2_ne;subst r2
       have hBcnt:2≤ (B.erase w).count x0:=by
         have h1:=one_le_count_iff_mem.mpr (hLb_eq ▸ hx0L);rw [count_erase_self] at h1;clear * - h1;omega
       have hCcnt:2≤ (C.erase v).count y0:=by
         have h1:=one_le_count_iff_mem.mpr (hLc_eq ▸ hy0L);rw [count_erase_self] at h1;clear * - h1;omega
       have hCp_sub : ∀ y ∈ C.erase v,y=x0∨y=y0:=fun y hy => by
         by_cases hy2:y=y0
         · exact Or.inr hy2
         · exact hLc_sub y (hLc_eq ▸ (mem_erase_of_ne hy2).mpr hy)
       exact _bu hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw
         hxy hy0_v hdiff hBcnt hCcnt hCp_sub
   · by_cases hr2_ne:r2≠ y0
     · exact _bk hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hvw hwmax
         hx0_2 hndvd hr1_min hr2B hy0C hxy hy0_v hdiff hr2_gt_x0 hr2_ne
         (mem_add.mpr (Or.inr (_y hr1C (hLc_eq ▸ hy0L))))
     · push Not at hr2_ne;subst r2
       have hne:w - 1≠ v - (y0 - x0) - 1:=by clear * - hxy hdiff hvw hx0_2 hy0_v;omega
       apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hr1C
         hxy (by clear * - hxy hx0_2 hy0_v;omega) hne
       have hsub:(B.erase w).erase y0+(C.erase v).erase x0≤ B.erase w+C.erase v :=
         add_le_add (erase_le _ _) (erase_le _ _)
       rw [_q (by clear * - hxy hdiff hvw hx0_2 hy0_v;omega)]
       have hmin_eq:min (w - 1) (v - (y0 - x0) - 1)=v - (y0 - x0) - 1 :=
         min_eq_right (by clear * - hxy hdiff hvw hx0_2 hy0_v;omega)
       rw [hmin_eq]
       have h1:w+y0+((B.erase w).erase y0).sum=d:=by
         have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
       have h2:v+x0+((C.erase v).erase x0).sum=d:=by
         have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
       have hsum2:(w - 1 - (v - (y0 - x0) - 1))+((B.erase w).erase y0+(C.erase v).erase x0).sum =
           2 * (d - (y0+1) - (v - (y0 - x0) - 1)):=by
         rw [sum_add];clear * - h1 h2 hxy hdiff hvw hx0_2 hy0_v;omega
       apply _e (by clear * - hxy hdiff hvw hx0_2 hy0_v;omega)
         (fun a ha => by
           rcases mem_add.mp (mem_of_le hsub ha) with h | h
           · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
         hsum2 (by clear * - hx0_2;omega)
         (fun a ha => hr1_min a (mem_of_le hsub ha)) hndvd
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (hLb_eq ▸ hx0L))))
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (hLc_eq ▸ hy0L))))
   · have hr2_ne:r2≠ y0:=fun h => hndvd (h ▸ hdvdC y0 hy0C)
     exact _bk hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hvw hwmax
       hx0_2 hndvd hr1_min (mem_of_mem_erase hr2B) hy0C hxy hy0_v hdiff hr2_gt_x0 hr2_ne
       (mem_add.mpr (Or.inl (_y hr1B hr2B)))
   · by_cases hr2_ne:r2≠ y0
     · exact _bl hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hvw hvmax
         hx0_2 hndvd hr1_min hx0B (mem_of_mem_erase hr2C) hxy hdiff hr2_gt_x0 hr2_ne
         (mem_add.mpr (Or.inl (_y hr1C hr2C)))
         (mem_of_mem_erase (by rw [erase_comm,← hLc_eq];exact hy0L))
     · push Not at hr2_ne;subst r2
       have hBp_all : ∀ x ∈ B.erase w,x=x0:=fun x hx => by
         rcases hLb_sub x (hLb_eq.symm ▸ hx) with rfl | rfl
         · rfl
         · exact absurd (hdvdB x hx) hndvd
       have hBcnt:2≤ (B.erase w).count x0:=by
         have heq:=_d hBp_all;have h1:=congrArg (Multiset.count x0) heq;rw [count_replicate_self] at h1;clear * - hBp3 h1;omega
       have hCcnt:2≤ (C.erase v).count y0:=by
         have hy0_er:y0 ∈ (C.erase v).erase y0 :=
           mem_of_mem_erase (by rw [erase_comm,← hLc_eq];exact hy0L)
         have h1:=one_le_count_iff_mem.mpr hy0_er;rw [count_erase_self] at h1;clear * - h1;omega
       have hCp_sub : ∀ y ∈ C.erase v,y=x0∨y=y0:=fun y hy => by
         by_cases hy1:y=x0
         · exact Or.inl hy1
         · by_cases hy2:y=y0
           · exact Or.inr hy2
           · exact hLc_sub y (hLc_eq ▸ (mem_erase_of_ne hy2).mpr ((mem_erase_of_ne hy1).mpr hy))
       exact _bu hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw
         hxy hy0_v hdiff hBcnt hCcnt hCp_sub

private lemma _bV {d q s w v r1 r2 c : ℕ} {B C Lb Lc Rb Rc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hRb:Rb+Lb=B.erase w) (hRc:Rc+Lc=C.erase v) (hR:Rb+Rc={r1,r2})
   (hsp:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hcL_b:c ∈ Lb) (hcL_c:c ∈ Lc)
   (hLc_all : ∀ y ∈ Lc,y=c) (hLb_dich : ∀ x ∈ Lb,x=c∨c+v - 1≤ x)
   (hLb_cnt:2≤ Lb.count c) (hLc_cnt:2≤ Lc.count c) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by rw [← hRb];exact le_add_left _ _
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hc2:2≤ c:=hB2 c (mem_of_mem_erase (mem_of_le hLb_le hcL_b))
 have hc_er_b:c ∈ Lb.erase c:=one_le_count_iff_mem.mp (by rw [count_erase_self];clear * - hLb_cnt;omega)
 have hc_er_c:c ∈ Lc.erase c:=one_le_count_iff_mem.mp (by rw [count_erase_self];clear * - hLc_cnt;omega)
 have hB_ccw:B=c::ₘc::ₘw::ₘ(Rb+(Lb.erase c).erase c):=by
   have h1:Lb=c::ₘc::ₘ(Lb.erase c).erase c:=by
     rw [cons_erase hc_er_b,cons_erase hcL_b]
   calc B=w::ₘB.erase w:=(cons_erase hwB).symm
     _=w::ₘ(Rb+(c::ₘc::ₘ(Lb.erase c).erase c)):=by rw [← hRb,← h1]
     _=c::ₘc::ₘw::ₘ(Rb+(Lb.erase c).erase c):=by
       simp only [add_cons];rw [cons_swap w c,cons_swap w c]
 by_cases hvw_lt:v < w
 ·
   have hC_ccv:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+0+0) c+(Rc+(Lc.erase c).erase c)):=by
     have h1:Lc=c::ₘc::ₘ(Lc.erase c).erase c:=by
       rw [cons_erase hc_er_c,cons_erase hcL_c]
     simp only [replicate_zero,zero_add]
     calc C=v::ₘC.erase v:=(cons_erase hvC).symm
       _=v::ₘ(Rc+(c::ₘc::ₘ(Lc.erase c).erase c)):=by rw [← hRc,← h1]
       _=c::ₘc::ₘv::ₘ(Rc+(Lc.erase c).erase c):=by
         simp only [add_cons];rw [cons_swap v c,cons_swap v c]
   have hCt_ne:Rc+(Lc.erase c).erase c≠ 0:=by
     have hc:=congrArg Multiset.card hC_ccv;simp only [replicate_zero,zero_add,card_cons] at hc
     exact card_pos.mp (by clear * - hC4 hc;omega)
   apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
     (by clear * - hvw_lt;omega) hB_ccw hC_ccv hCt_ne
   have hsub:(Rb+(Lb.erase c).erase c)+(Rc+(Lc.erase c).erase c)≤ B.erase w+C.erase v:=by
     rw [← hRb,← hRc]
     exact add_le_add (add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _)))
       (add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _)))
   have hsplit:(Rb+(Lb.erase c).erase c)+(Rc+(Lc.erase c).erase c) =
       {r1,r2}+((Lb.erase c).erase c+(Lc.erase c).erase c):=by rw [← hR];abel
   have hsum2:(w - (v+0 * c))+((Rb+(Lb.erase c).erase c)+(Rc+(Lc.erase c).erase c)).sum =
       2 * (Rc+(Lc.erase c).erase c).sum:=by
     have hBs:=congrArg Multiset.sum hB_ccw;have hCs:=congrArg Multiset.sum hC_ccv;rw [hB_sum] at hBs;rw [hC_sum] at hCs;simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs hCs ⊢;clear * - hBs hCs hvw_lt;omega
   apply _e (by clear * - hvw_lt;omega)
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2 (by clear * - hr1_2;omega)
     (fun a ha => hr1_min a (mem_of_le hsub ha)) hndvd
   · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))))
   · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_add.mpr (Or.inl (by simp [insert_eq_cons]))))
 ·
   have hv_eq:v=w:=by clear * - hvw hvw_lt;omega
   subst v
   have hLb_all : ∀ x ∈ Lb,x=c:=fun x hx => by
     rcases hLb_dich x hx with h | h
     · exact h
     · have hxw:x≤ w:=hwmax x (mem_of_mem_erase (mem_of_le hLb_le hx));clear * - h hxw hc2;omega
   by_cases hc_eq:c=w
   ·
     subst c
     have hr1_lt:r1 < w:=by
       have hle:r1≤ w:=hr1_min w (mem_add.mpr (Or.inl (mem_of_le hLb_le hcL_b)))
       have hr2_le:r2≤ w:=by
         have:r2 ∈ Rb+Rc:=by rw [hR];simp [insert_eq_cons]
         rcases mem_add.mp this with h | h
         · exact hwmax r2 (mem_of_mem_erase (hRb ▸ mem_add.mpr (Or.inl h)))
         · exact hvmax r2 (mem_of_mem_erase (hRc ▸ mem_add.mpr (Or.inl h)))
       have hr2_ge:r1≤ r2:=by
         have:r2 ∈ Rb+Rc:=by rw [hR];simp [insert_eq_cons]
         rcases mem_add.mp this with h | h
         · exact hr1_min r2 (mem_add.mpr (Or.inl (hRb ▸ mem_add.mpr (Or.inl h))))
         · exact hr1_min r2 (mem_add.mpr (Or.inr (hRc ▸ mem_add.mpr (Or.inl h))))
       by_contra hge
       have hr1_w:r1=w:=by clear * - hle hge;omega
       have hr2_w:r2=w:=by clear * - hr1_w hr2_le hr2_ge;omega
       exact hndvd (by rw [hr1_w,hr2_w])
     have hwB_er:w ∈ B.erase w:=mem_of_le hLb_le hcL_b;have hwC_er:w ∈ C.erase w:=mem_of_le hLc_le hcL_c
     have hB_s : ∀ {x : ℕ},x ∈ B.erase w→ w+x+((B.erase w).erase x).sum=d:=by
       intro x hx;have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hx);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
     have hC_s : ∀ {y : ℕ},y ∈ C.erase w→ w+y+((C.erase w).erase y).sum=d:=by
       intro y hy;have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hy);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
     have h_r1B:r1 ∈ B.erase w→ w ∈ (B.erase w).erase r1 →
         r2 ∈ (C.erase w).erase w+(B.erase w).erase r1→ _k d q s B C:=by
       intro hr1B hw_in hr2_in
       have hne:w - 1≠ w - (w - r1) - 1:=by clear * - hr1_lt hr1_2;omega
       apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr1B hwC_er
         hr1_lt (by clear * - hr1_lt hr1_2;omega) hne
       rw [_q (by clear * - hr1_lt hr1_2;omega)]
       have hsub_eq:w - 1 - (w - (w - r1) - 1)=w - r1:=by clear * - hr1_lt hr1_2;omega
       have hmin_eq:min (w - 1) (w - (w - r1) - 1)=w - (w - r1) - 1 :=
         min_eq_right (by clear * - hr1_lt hr1_2;omega)
       rw [hsub_eq,hmin_eq]
       have hsub:(C.erase w).erase w+(B.erase w).erase r1≤ B.erase w+C.erase w:=by
         rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
       have hsum2:(w - r1)+((C.erase w).erase w+(B.erase w).erase r1).sum =
           2 * (d - (w+1) - (w - (w - r1) - 1)):=by
         rw [sum_add];have h1:=hB_s hr1B;have h2:=hC_s hwC_er;clear * - h1 h2 hr1_lt hr1_2;omega
       apply _e (by clear * - hr1_lt;omega)
         (fun a ha => by
           rcases mem_add.mp (mem_of_le hsub ha) with h | h
           · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
         hsum2 (by clear * - hr1_2;omega)
         (fun a ha => hr1_min a (mem_of_le hsub ha)) hndvd
       · exact _H (by clear * - hr1_lt;omega)
           (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hw_in))))
           (gcd_dvd (mem_cons_self _ _))
       · exact gcd_dvd (mem_cons_of_mem hr2_in)
     have h_r1C:r1 ∈ C.erase w→ w ∈ (C.erase w).erase r1 →
         r2 ∈ (B.erase w).erase w+(C.erase w).erase r1→ _k d q s B C:=by
       intro hr1C hw_in hr2_in
       have hne:w - 1≠ w - (w - r1) - 1:=by clear * - hr1_lt hr1_2;omega
       apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hwB_er hr1C
         hr1_lt (by clear * - hr1_lt hr1_2;omega) hne
       rw [_q (by clear * - hr1_lt hr1_2;omega)]
       have hsub_eq:w - 1 - (w - (w - r1) - 1)=w - r1:=by clear * - hr1_lt hr1_2;omega
       have hmin_eq:min (w - 1) (w - (w - r1) - 1)=w - (w - r1) - 1 :=
         min_eq_right (by clear * - hr1_lt hr1_2;omega)
       rw [hsub_eq,hmin_eq]
       have hsub:(B.erase w).erase w+(C.erase w).erase r1≤ B.erase w+C.erase w :=
         add_le_add (erase_le _ _) (erase_le _ _)
       have hsum2:(w - r1)+((B.erase w).erase w+(C.erase w).erase r1).sum =
           2 * (d - (w+1) - (w - (w - r1) - 1)):=by
         rw [sum_add];have h1:=hB_s hwB_er;have h2:=hC_s hr1C;clear * - h1 h2 hr1_lt hr1_2;omega
       apply _e (by clear * - hr1_lt;omega)
         (fun a ha => by
           rcases mem_add.mp (mem_of_le hsub ha) with h | h
           · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
         hsum2 (by clear * - hr1_2;omega)
         (fun a ha => hr1_min a (mem_of_le hsub ha)) hndvd
       · exact _H (by clear * - hr1_lt;omega)
           (gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hw_in))))
           (gcd_dvd (mem_cons_self _ _))
       · exact gcd_dvd (mem_cons_of_mem hr2_in)
     rcases hsp with ⟨hr1B,hr2C,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2B,hLb_eq,hLc_eq⟩ |
       ⟨hr1B,hr2B,_,hLb_eq,_⟩ | ⟨hr1C,hr2C,_,_,hLc_eq⟩
     · exact h_r1B hr1B (hLb_eq ▸ hcL_b) (mem_add.mpr (Or.inl (_y hr2C (hLc_eq ▸ hcL_c))))
     · exact h_r1C hr1C (hLc_eq ▸ hcL_c) (mem_add.mpr (Or.inl (_y hr2B (hLb_eq ▸ hcL_b))))
     · exact h_r1B hr1B (mem_of_mem_erase (hLb_eq ▸ hcL_b)) (mem_add.mpr (Or.inr hr2B))
     · exact h_r1C hr1C (mem_of_mem_erase (hLc_eq ▸ hcL_c)) (mem_add.mpr (Or.inr hr2C))
   ·
     have hcw:c < w:=by
       have hle:=hwmax c (mem_of_mem_erase (mem_of_le hLb_le hcL_b));clear * - hle hc_eq;omega
     have hLb_eq_rep:Lb=Multiset.replicate Lb.card c:=_d hLb_all;have hLc_eq_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
     by_cases hLc3:3≤ Lc.card
     ·
       have hc_er2_c:c ∈ (Lc.erase c).erase c:=by
         apply one_le_count_iff_mem.mp;rw [count_erase_self,count_erase_self]
         have hc_cnt_eq:Lc.count c=Lc.card:=by
           have:=congrArg (Multiset.count c) hLc_eq_rep
           rwa [count_replicate_self] at this
         clear * - hLc3 hc_cnt_eq;omega
       have hC_ccc:C=c::ₘc::ₘc::ₘ(Multiset.replicate (0+0+0) c+(w::ₘ(Rc+((Lc.erase c).erase c).erase c))):=by
         have h1:Lc=c::ₘc::ₘc::ₘ((Lc.erase c).erase c).erase c:=by
           rw [cons_erase hc_er2_c,cons_erase hc_er_c,cons_erase hcL_c]
         simp only [replicate_zero,zero_add]
         calc C=w::ₘC.erase w:=(cons_erase hvC).symm
           _=w::ₘ(Rc+(c::ₘc::ₘc::ₘ((Lc.erase c).erase c).erase c)):=by rw [← hRc,← h1]
           _=c::ₘc::ₘc::ₘ(w::ₘ(Rc+((Lc.erase c).erase c).erase c)):=by
             simp only [add_cons];rw [cons_swap w c,cons_swap w c,cons_swap w c]
       apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
         (by clear * - hcw;omega) hB_ccw hC_ccc cons_ne_zero
       have hsubB:Rb+(Lb.erase c).erase c≤ B.erase w:=by
         rw [← hRb];exact add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _))
       have hsubC:Rc+((Lc.erase c).erase c).erase c≤ C.erase w:=by
         rw [← hRc];exact add_le_add le_rfl (le_trans (erase_le _ _) (le_trans (erase_le _ _) (erase_le _ _)))
       have hsub:(Rb+(Lb.erase c).erase c)+(Rc+((Lc.erase c).erase c).erase c)≤ B.erase w+C.erase w :=
         add_le_add hsubB hsubC
       have hsplit:(Rb+(Lb.erase c).erase c)+(w::ₘ(Rc+((Lc.erase c).erase c).erase c)) =
           w::ₘ({r1,r2}+((Lb.erase c).erase c+((Lc.erase c).erase c).erase c)):=by
         rw [add_cons,← hR];congr 1;abel
       have hsum2:(w - (c+0 * c))+((Rb+(Lb.erase c).erase c)+(w::ₘ(Rc+((Lc.erase c).erase c).erase c))).sum =
           2 * (w::ₘ(Rc+((Lc.erase c).erase c).erase c)).sum:=by
         have hBs:=congrArg Multiset.sum hB_ccw;have hCs:=congrArg Multiset.sum hC_ccc;rw [hB_sum] at hBs;rw [hC_sum] at hCs;simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs hCs ⊢;clear * - hBs hCs hcw;omega
       apply _e (by clear * - hcw;omega)
         (fun a ha => by
           rw [mem_add,mem_cons] at ha;rcases ha with h | rfl | h
           · have:=hB2 a (mem_of_mem_erase (mem_of_le hsubB h));clear * - this;omega
           · clear * - hv3;omega
           · have:=hC2 a (mem_of_mem_erase (mem_of_le hsubC h))
             clear * - this;omega)
         hsum2 (by clear * - hr1_2;omega)
         (fun a ha => by
           rw [mem_add,mem_cons] at ha;rcases ha with h | rfl | h
           · exact hr1_min a (mem_of_le hsub (mem_add.mpr (Or.inl h)))
           · have hle:=hr1_min c (mem_add.mpr (Or.inl (mem_of_le hLb_le hcL_b)));clear * - hle hcw;omega
           · exact hr1_min a (mem_of_le hsub (mem_add.mpr (Or.inr h)))) hndvd
       · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
       · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
     · by_cases hLb3:3≤ Lb.card
       ·
         have hc_er2_b:c ∈ (Lb.erase c).erase c:=by
           apply one_le_count_iff_mem.mp;rw [count_erase_self,count_erase_self]
           have hc_cnt_eq:Lb.count c=Lb.card:=by
             have:=congrArg (Multiset.count c) hLb_eq_rep
             rwa [count_replicate_self] at this
           clear * - hLb3 hc_cnt_eq;omega
         have hC_ccw:C=c::ₘc::ₘw::ₘ(Rc+(Lc.erase c).erase c):=by
           have h1:Lc=c::ₘc::ₘ(Lc.erase c).erase c:=by
             rw [cons_erase hc_er_c,cons_erase hcL_c]
           calc C=w::ₘC.erase w:=(cons_erase hvC).symm
             _=w::ₘ(Rc+(c::ₘc::ₘ(Lc.erase c).erase c)):=by rw [← hRc,← h1]
             _=c::ₘc::ₘw::ₘ(Rc+(Lc.erase c).erase c):=by
               simp only [add_cons];rw [cons_swap w c,cons_swap w c]
         have hB_ccc:B=c::ₘc::ₘc::ₘ(Multiset.replicate (0+0+0) c+(w::ₘ(Rb+((Lb.erase c).erase c).erase c))):=by
           have h1:Lb=c::ₘc::ₘc::ₘ((Lb.erase c).erase c).erase c:=by
             rw [cons_erase hc_er2_b,cons_erase hc_er_b,cons_erase hcL_b]
           simp only [replicate_zero,zero_add]
           calc B=w::ₘB.erase w:=(cons_erase hwB).symm
             _=w::ₘ(Rb+(c::ₘc::ₘc::ₘ((Lb.erase c).erase c).erase c)):=by rw [← hRb,← h1]
             _=c::ₘc::ₘc::ₘ(w::ₘ(Rb+((Lb.erase c).erase c).erase c)):=by
               simp only [add_cons];rw [cons_swap w c,cons_swap w c,cons_swap w c]
         apply _bt hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
           (by clear * - hcw;omega) hC_ccw hB_ccc cons_ne_zero
         have hsub:(Rc+(Lc.erase c).erase c)+(Rb+((Lb.erase c).erase c).erase c)≤ B.erase w+C.erase w:=by
           rw [← hRb,← hRc,add_comm (Rb+Lb)]
           exact add_le_add (add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _)))
             (add_le_add le_rfl (le_trans (erase_le _ _) (le_trans (erase_le _ _) (erase_le _ _))))
         have hsplit:(Rc+(Lc.erase c).erase c)+(w::ₘ(Rb+((Lb.erase c).erase c).erase c)) =
             w::ₘ({r1,r2}+((Lc.erase c).erase c+((Lb.erase c).erase c).erase c)):=by
           rw [add_cons,← hR];congr 1;abel
         have hsum2:(w - (c+0 * c))+((Rc+(Lc.erase c).erase c)+(w::ₘ(Rb+((Lb.erase c).erase c).erase c))).sum =
             2 * (w::ₘ(Rb+((Lb.erase c).erase c).erase c)).sum:=by
           have hBs:=congrArg Multiset.sum hB_ccc;have hCs:=congrArg Multiset.sum hC_ccw;rw [hB_sum] at hBs;rw [hC_sum] at hCs;simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs hCs ⊢;clear * - hBs hCs hcw;omega
         apply _e (by clear * - hcw;omega)
           (fun a ha => by
             rw [mem_add,mem_cons] at ha;rcases ha with h | rfl | h
             · have:=hC2 a (mem_of_mem_erase (mem_of_le (by rw [← hRc];exact add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _))) h))
               clear * - this;omega
             · clear * - hv3;omega
             · have:=hB2 a (mem_of_mem_erase (mem_of_le (by rw [← hRb];exact add_le_add le_rfl (le_trans (erase_le _ _) (le_trans (erase_le _ _) (erase_le _ _)))) h))
               clear * - this;omega)
           hsum2 (by clear * - hr1_2;omega)
           (fun a ha => by
             rw [mem_add,mem_cons] at ha;rcases ha with h | rfl | h
             · exact hr1_min a (mem_of_le hsub (mem_add.mpr (Or.inl h)))
             · have hle:=hr1_min c (mem_add.mpr (Or.inl (mem_of_le hLb_le hcL_b)));clear * - hle hcw;omega
             · exact hr1_min a (mem_of_le hsub (mem_add.mpr (Or.inr h)))) hndvd
         · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
         · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
       ·
         have hLb2:Lb.card=2:=by
           have:=Multiset.count_le_card c Lb;clear * - hLb_cnt this hLb3;omega
         have hLc2:Lc.card=2:=by
           have:=Multiset.count_le_card c Lc;clear * - hLc_cnt this hLc3;omega
         have hB_s:B.sum=w+Rb.sum+2 * c:=by
           have h1:=congrArg Multiset.sum (cons_erase hwB);rw [← hRb,hLb_eq_rep,hLb2] at h1;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at h1;clear * - h1;omega
         have hC_s:C.sum=w+Rc.sum+2 * c:=by
           have h1:=congrArg Multiset.sum (cons_erase hvC);rw [← hRc,hLc_eq_rep,hLc2] at h1;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at h1;clear * - h1;omega
         have hRb_eq_Rc:Rb.sum=Rc.sum:=by clear * - hB_s hC_s hB_sum hC_sum;omega
         have hRb_c:1≤ Rb.card:=by
           have c1:=card_erase_add_one hwB;have c2:=congrArg Multiset.card hRb;simp only [card_add] at c2;clear * - hB4 c1 c2 hLb2;omega
         have hRc_c:1≤ Rc.card:=by
           have c1:=card_erase_add_one hvC;have c2:=congrArg Multiset.card hRc;simp only [card_add] at c2;clear * - hC4 c1 c2 hLc2;omega
         have hR_c:Rb.card+Rc.card=2:=by
           have:=congrArg Multiset.card hR;simp only [card_add,insert_eq_cons,card_cons,card_singleton] at this;exact this
         have hRb1:Rb.card=1:=by clear * - hRb_c hRc_c hR_c;omega
         have hRc1:Rc.card=1:=by clear * - hRb_c hRc_c hR_c;omega
         rcases card_eq_one.mp hRb1 with ⟨a,ha⟩;rcases card_eq_one.mp hRc1 with ⟨b,hb⟩;rw [ha,hb,sum_singleton,sum_singleton] at hRb_eq_Rc;subst b;rw [ha,hb] at hR
         have h1:r1 ∈ ({a}:Multiset ℕ)+{a}:=by rw [hR];simp [insert_eq_cons]
         have h2:r2 ∈ ({a}:Multiset ℕ)+{a}:=by rw [hR];simp [insert_eq_cons]
         simp only [mem_add,mem_singleton,or_self] at h1 h2
         exact absurd (by rw [h1,h2]) hndvd

private lemma _bg {d q s w v r1 r2 c : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hspC:(r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hcL_b:c ∈ Lb) (hcL_c:c ∈ Lc)
   (hLc_all : ∀ y ∈ Lc,y=c) (hLb_dich : ∀ x ∈ Lb,x=c∨c+v - 1≤ x)
   (hr1_lt:r1 < c) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by
   rcases hspC with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
   · exact erase_le _ _
   · exact le_rfl
 have hLc_le:Lc≤ C.erase v:=by
   rcases hspC with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
   · exact erase_le _ _
   · exact le_trans (erase_le _ _) (erase_le _ _)
 have hcB:c ∈ B.erase w:=mem_of_le hLb_le hcL_b;have hcC:c ∈ C.erase v:=mem_of_le hLc_le hcL_c;have hc2:2≤ c:=hB2 c (mem_of_mem_erase hcB);have hcv:c≤ v:=hvmax c (mem_of_mem_erase hcC)
 have hr1C:r1 ∈ C.erase v:=by rcases hspC with ⟨h,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> exact h
 have hM_eq:(B.erase w).erase c+(C.erase v).erase r1={r2}+(Lb.erase c+Lc):=by
   rcases hspC with ⟨_,hr2B,rfl,rfl⟩ | ⟨_,hr2C,_,rfl,rfl⟩
   · have h1:(B.erase w).erase c=r2::ₘ((B.erase w).erase r2).erase c:=by
       rw [erase_comm (B.erase w) r2 c,cons_erase (_y hr2B hcL_b)]
     rw [h1,singleton_add,cons_add]
   · have h1:(C.erase v).erase r1=r2::ₘ((C.erase v).erase r1).erase r2 :=
       (cons_erase hr2C).symm
     conv_lhs => rw [h1]
     rw [singleton_add,add_cons]
 have hsub:(B.erase w).erase c+(C.erase v).erase r1≤ B.erase w+C.erase v :=
   add_le_add (erase_le _ _) (erase_le _ _)
 have hBs:w+c+((B.erase w).erase c).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hcB);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hCs:v+r1+((C.erase v).erase r1).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 set diff:=w - 1 - (v - (c - r1) - 1)
 have hdiff_eq:diff=(w - v)+(c - r1):=by dsimp only [diff];clear * - hvw hr1_lt hr1_2 hcv;omega
 have hdiff_pos:1≤ diff:=by clear * - hdiff_eq hr1_lt;omega
 set g:=(diff::ₘ((B.erase w).erase c+(C.erase v).erase r1)).gcd
 by_cases hcnt:((B.erase w).erase c+(C.erase v).erase r1).count g≤ 1
 · have hne:w - 1≠ v - (c - r1) - 1:=by clear * - hvw hr1_lt hr1_2 hcv;omega
   apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hcB hr1C
     hr1_lt (by clear * - hr1_lt hr1_2 hcv;omega) hne
   rw [_q (by clear * - hvw hr1_lt hr1_2 hcv;omega)]
   have hmin_eq:min (w - 1) (v - (c - r1) - 1)=v - (c - r1) - 1 :=
     min_eq_right (by clear * - hvw hr1_lt hr1_2 hcv;omega)
   rw [hmin_eq]
   have hsum2:diff+((B.erase w).erase c+(C.erase v).erase r1).sum =
       2 * (d - (c+1) - (v - (c - r1) - 1)):=by
     rw [sum_add];clear * - hBs hCs hdiff_eq hvw hr1_lt hr1_2 hcv;omega
   exact _A hdiff_pos
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2 hcnt
 ·
   have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (by rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hcL_c)))))
   have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem (by rw [hM_eq];exact mem_add.mpr (Or.inl (mem_singleton_self r2))))
   have hg_mem:g ∈ (B.erase w).erase c+(C.erase v).erase r1 :=
     one_le_count_iff_mem.mp (by clear * - hcnt;omega)
   have hg_ge_r1:r1≤ g:=hr1_min g (mem_of_le hsub hg_mem);have hg_ne_r1:g≠ r1:=fun h => hndvd (h ▸ hgr2)
   have hg_le_c:g≤ c:=_D (by clear * - hc2;omega) hgc
   have hg_eq_c:g=c:=by
     by_contra hne
     have hlt:g < c:=by clear * - hg_le_c hne;omega
     have hnot_rem:g ∉ Lb.erase c+Lc:=by
       intro hm;rcases mem_add.mp hm with h | h
       · rcases hLb_dich g (mem_of_mem_erase h) with h1 | h1
         · clear * - hlt h1;omega
         · clear * - hlt h1 hv3;omega
       · have h1:=hLc_all g h;clear * - hlt h1;omega
     have hcnt_le:((B.erase w).erase c+(C.erase v).erase r1).count g≤ 1:=by
       rw [hM_eq,count_add,count_eq_zero.mpr hnot_rem,add_zero,Multiset.count_singleton]
       split_ifs <;> decide
     exact hcnt hcnt_le
   have hc_dvd_r2:c ∣ r2:=hg_eq_c ▸ hgr2;have hndvd_c : ¬ (r1 ∣ c):=fun h => hndvd (dvd_trans h hc_dvd_r2);have hc_dvd_diff:c ∣ diff:=hg_eq_c ▸ gcd_dvd (mem_cons_self _ _)
   have hvw_lt:v < w:=by
     by_contra hge
     have hveq:v=w:=by clear * - hvw hge;omega
     have hdeq:diff=c - r1:=by clear * - hdiff_eq hveq;omega
     rw [hdeq] at hc_dvd_diff
     have:=_D (by clear * - hr1_lt;omega) hc_dvd_diff
     clear * - this hr1_2 hr1_lt;omega
   rcases hspC with ⟨_,hr2B,hLb_eq,hLc_eq⟩ | ⟨_,_,hdvdB,hLb_eq,_⟩
   ·
     have hr2_ge2:2≤ r2:=hB2 r2 (mem_of_mem_erase hr2B)
     have hc_le_r2:c≤ r2:=_D (by clear * - hr2_ge2;omega) hc_dvd_r2
     set k:=r2 / c - 1
     have hk_eq:r2=c+k * c:=by
       have h1:=Nat.div_mul_cancel hc_dvd_r2
       have h2:1≤ r2 / c:=Nat.div_pos hc_le_r2 (by clear * - hc2;omega)
       have h3:r2 / c=1+k:=by dsimp only [k];clear * - h2;omega
       calc r2=r2 / c * c:=h1.symm
         _=(1+k) * c:=by rw [h3]
         _=c+k * c:=by ring
     set B_t:=Lb.erase c
     have hBt_ne:B_t≠ 0:=by
       have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr2B;have c3:=card_erase_add_one hcL_b;rw [← hLb_eq] at c2
       exact card_pos.mp (by dsimp only [B_t];clear * - hB4 c1 c2 c3;omega)
     have hBt_sum_ge:c≤ B_t.sum:=by
       rcases exists_mem_of_ne_zero hBt_ne with ⟨x,hx⟩
       have hxc:c ∣ x:=hg_eq_c ▸ gcd_dvd (mem_cons_of_mem
         (by rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl hx)))))
       have hxpos:0 < x:=by
         have:=hB2 x (mem_of_mem_erase (mem_of_le hLb_le (mem_of_mem_erase hx)));clear * - this;omega
       have hle:=_D hxpos hxc;have hmem_le:=le_sum_of_mem hx;clear * - hle hmem_le;omega
     have hB_eq:B=c::ₘr2::ₘw::ₘB_t:=by
       have h1:B.erase w=r2::ₘc::ₘB_t:=by
         rw [← cons_erase hr2B,← hLb_eq,← cons_erase hcL_b]
       rw [← cons_erase hwB,h1,cons_swap w r2,cons_swap w c,cons_swap r2 c]
     have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
     have hC_sum_eq:v+r1+Lc.card * c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2;clear * - h1 h2;omega
     have hB_sum_eq:c+r2+w+B_t.sum=d:=by
       have h1:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h1;simp only [sum_cons] at h1;clear * - h1;omega
     have hLc_ge:k+3≤ Lc.card:=by
       have hmul:(k+2) * c < Lc.card * c:=by
         have:c+r2=(k+2) * c:=by rw [hk_eq];ring
         clear * - hC_sum_eq hB_sum_eq this hvw_lt hBt_sum_ge hr1_lt;omega
       exact Nat.lt_of_mul_lt_mul_right hmul
     set C_t:=r1::ₘMultiset.replicate (Lc.card - (k+2)) c
     have hC_eq:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+k+0) c+C_t):=by
       have hrep:Multiset.replicate Lc.card c =
           c::ₘc::ₘ(Multiset.replicate k c+Multiset.replicate (Lc.card - (k+2)) c):=by
         rw [← replicate_add]
         have hadd:k+(Lc.card - (k+2))+2=Lc.card:=by clear * - hLc_ge;omega
         conv_lhs => rw [← hadd]
         simp only [replicate_succ]
       have h0k:0+k+0=k:=by clear * - ;omega
       rw [h0k]
       calc C=v::ₘr1::ₘLc:=by rw [hLc_eq,cons_erase hr1C,cons_erase hvC]
         _=v::ₘr1::ₘ(c::ₘc::ₘ(Multiset.replicate k c+Multiset.replicate (Lc.card - (k+2)) c)):=by
             conv_lhs => rw [hLc_rep,hrep]
         _=c::ₘc::ₘv::ₘ(Multiset.replicate k c+C_t):=by
             dsimp only [C_t];simp only [add_cons]
             rw [cons_swap r1 c,cons_swap r1 c,cons_swap v c,
               cons_swap v c,cons_swap v r1]
     apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) hk_eq
       (by clear * - hvw_lt;omega) hB_eq hC_eq cons_ne_zero
     have hsub_t:B_t+C_t≤ B.erase w+C.erase v:=by
       have h1:B_t≤ B.erase w:=le_trans (erase_le _ _) hLb_le
       have h2:C_t≤ C.erase v:=by
         rw [← cons_erase hr1C,← hLc_eq,hLc_rep];apply cons_le_cons
         exact (replicate_le_replicate c).mpr (by clear * - hLc_ge;omega)
       exact add_le_add h1 h2
     have hsum2:(w - (v+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
       have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢
       have h0k:(0+k+0) * c=k * c:=by ring
       clear * - hBs' hCs' hk_eq h0k hvw_lt;omega
     have hr1_Ct:r1 ∈ C_t:=mem_cons_self _ _
     have hc_Ct:c ∈ C_t:=mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hLc_ge;omega,rfl⟩)
     apply _e (by clear * - hvw_lt;omega)
       (fun a ha => by
         rcases mem_add.mp (mem_of_le hsub_t ha) with h | h
         · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
       hsum2 (by clear * - hr1_2;omega)
       (fun a ha => hr1_min a (mem_of_le hsub_t ha)) hndvd_c
     · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hr1_Ct)))
     · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc_Ct)))
   ·
     exact absurd (hdvdB c (hLb_eq ▸ hcL_b)) hndvd_c

private lemma _bf {d q s w v r1 r2 c : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hspB:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v))
   (hcL_b:c ∈ Lb) (hcL_c:c ∈ Lc)
   (hLc_all : ∀ y ∈ Lc,y=c) (hLb_dich : ∀ x ∈ Lb,x=c∨c+v - 1≤ x)
   (hLb_cnt1:Lb.count c=1) (hr1_lt:r1 < c) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by
   rcases hspB with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
   · exact erase_le _ _
   · exact le_trans (erase_le _ _) (erase_le _ _)
 have hLc_le:Lc≤ C.erase v:=by
   rcases hspB with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
   · exact erase_le _ _
   · exact le_rfl
 have hcB:c ∈ B.erase w:=mem_of_le hLb_le hcL_b;have hcC:c ∈ C.erase v:=mem_of_le hLc_le hcL_c;have hc2:2≤ c:=hB2 c (mem_of_mem_erase hcB);have hcv:c≤ v:=hvmax c (mem_of_mem_erase hcC)
 have hr1B:r1 ∈ B.erase w:=by rcases hspB with ⟨h,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> exact h
 have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
 by_cases hdiff_eq:c - r1=w - v
 ·
   have hLb_all : ∀ x ∈ Lb,x=c:=fun x hx => by
     rcases hLb_dich x hx with h | h
     · exact h
     · have hxw:=hwmax x (mem_of_mem_erase (mem_of_le hLb_le hx));clear * - h hxw hdiff_eq hvw hr1_2 hr1_lt;omega
   have hLb_card1:Lb.card=1:=by
     have h1:=congrArg (Multiset.count c) (_d hLb_all);rw [count_replicate_self] at h1;clear * - h1 hLb_cnt1;omega
   rcases hspB with ⟨_,_,hLb_eq,_⟩ | ⟨_,hr2B,hdvdC,hLb_eq,hLc_eq⟩
   · have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr1B;rw [← hLb_eq] at c2;clear * - hB4 c1 c2 hLb_card1;omega
   · have hLb_sing:Lb={c}:=by
       rw [_d hLb_all,hLb_card1];rfl
     have hBs:w+r1+r2+c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hwB);have h2:=congrArg Multiset.sum (cons_erase hr1B);have h3:=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h1;rw [← hLb_eq,hLb_sing] at h3;simp only [sum_cons,sum_singleton] at h1 h2 h3;clear * - h1 h2 h3;omega
     have hCs:v+Lc.card * c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);rw [hC_sum,← hLc_eq,hLc_rep] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1;exact h1
     have hr2_eq:r2+2 * c=Lc.card * c:=by clear * - hBs hCs hdiff_eq hvw hr1_lt;omega
     have hc_dvd_r2:c ∣ r2:=by
       have h1:c ∣ Lc.card * c:=dvd_mul_left c Lc.card;have h2:c ∣ 2 * c:=dvd_mul_left c 2
       have h3:r2=Lc.card * c - 2 * c:=by clear * - hr2_eq;omega
       rw [h3];exact Nat.dvd_sub h1 h2
     exact absurd (dvd_trans (hdvdC c hcC) hc_dvd_r2) hndvd
 ·
   have hM_eq:(C.erase v).erase c+(B.erase w).erase r1={r2}+(Lc.erase c+Lb):=by
     rcases hspB with ⟨_,hr2C,rfl,rfl⟩ | ⟨_,hr2B,_,rfl,rfl⟩
     · have h1:(C.erase v).erase c=r2::ₘ((C.erase v).erase r2).erase c:=by
         rw [erase_comm (C.erase v) r2 c,cons_erase (_y hr2C hcL_c)]
       rw [h1,singleton_add,cons_add]
     · have h1:(B.erase w).erase r1=r2::ₘ((B.erase w).erase r1).erase r2 :=
         (cons_erase hr2B).symm
       conv_lhs => rw [h1]
       rw [singleton_add,add_cons]
   have hsub:(C.erase v).erase c+(B.erase w).erase r1≤ B.erase w+C.erase v:=by
     rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
   have hBs:w+r1+((B.erase w).erase r1).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hr1B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:v+c+((C.erase v).erase c).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hcC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   set diff:=Int.natAbs (((v - 1 : ℕ) : ℤ) - ((w - (c - r1) - 1 : ℕ) : ℤ))
   have hne:v - 1≠ w - (c - r1) - 1:=by clear * - hdiff_eq hvw hr1_lt hr1_2 hcv;omega
   have hdiff_pos:1≤ diff:=by
     dsimp only [diff];clear * - hne;omega
   set g:=(diff::ₘ((C.erase v).erase c+(B.erase w).erase r1)).gcd
   by_cases hcnt:((C.erase v).erase c+(B.erase w).erase r1).count g≤ 1
   · apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr1B hcC
       hr1_lt (by clear * - hr1_lt hr1_2 hcv hvw;omega) hne
     have hsum2:diff+((C.erase v).erase c+(B.erase w).erase r1).sum =
         2 * (d - (c+1) - min (v - 1) (w - (c - r1) - 1)):=by
       rw [sum_add]
       by_cases hle:w - (c - r1) - 1≤ v - 1
       · have hd1:diff=(v - 1) - (w - (c - r1) - 1):=_q hle;have hm1:min (v - 1) (w - (c - r1) - 1)=w - (c - r1) - 1:=min_eq_right hle;rw [hd1,hm1];clear * - hBs hCs hle hr1_lt hr1_2 hcv hvw;omega
       · have hge:v - 1≤ w - (c - r1) - 1:=by clear * - hle;omega
         have hd1:diff=(w - (c - r1) - 1) - (v - 1):=_E hge;have hm1:min (v - 1) (w - (c - r1) - 1)=v - 1:=min_eq_left hge;rw [hd1,hm1];clear * - hBs hCs hge hr1_lt hr1_2 hcv hvw;omega
     exact _A hdiff_pos
       (fun a ha => by
         rcases mem_add.mp (mem_of_le hsub ha) with h | h
         · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
       hsum2 hcnt
   ·
     have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (by rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hcL_b)))))
     have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem (by rw [hM_eq];exact mem_add.mpr (Or.inl (mem_singleton_self r2))))
     have hg_le_c:g≤ c:=_D (by clear * - hc2;omega) hgc
     have hg_eq_c:g=c:=by
       by_contra hne'
       have hlt:g < c:=by clear * - hg_le_c hne';omega
       have hnot_rem:g ∉ Lc.erase c+Lb:=by
         intro hm;rcases mem_add.mp hm with h | h
         · have h1:=hLc_all g (mem_of_mem_erase h);clear * - hlt h1;omega
         · rcases hLb_dich g h with h1 | h1
           · clear * - hlt h1;omega
           · clear * - hlt h1 hv3;omega
       have hcnt_le:((C.erase v).erase c+(B.erase w).erase r1).count g≤ 1:=by
         rw [hM_eq,count_add,count_eq_zero.mpr hnot_rem,add_zero,Multiset.count_singleton]
         split_ifs <;> decide
       exact hcnt hcnt_le
     have hc_dvd_r2:c ∣ r2:=hg_eq_c ▸ hgr2;have hndvd_c : ¬ (r1 ∣ c):=fun h => hndvd (dvd_trans h hc_dvd_r2);rcases hspB with ⟨_,hr2C,hLb_eq,hLc_eq⟩ | ⟨_,_,hdvdC,_,_⟩
     ·
       have hLb_er_ne:Lb.erase c≠ 0:=by
         have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr1B;have c3:=card_erase_add_one hcL_b;rw [← hLb_eq] at c2
         exact card_pos.mp (by clear * - hB4 c1 c2 c3;omega)
       rcases exists_mem_of_ne_zero hLb_er_ne with ⟨xb,hxb⟩
       have hxb_ne:xb≠ c:=fun h => by
         have h1:=one_le_count_iff_mem.mpr (h ▸ hxb);rw [count_erase_self] at h1;clear * - h1 hLb_cnt1;omega
       have hxb_ge:c+v - 1≤ xb:=by
         rcases hLb_dich xb (mem_of_mem_erase hxb) with h | h
         · exact absurd h hxb_ne
         · exact h
       have hxb_w:xb≤ w:=hwmax xb (mem_of_mem_erase (mem_of_le hLb_le (mem_of_mem_erase hxb)))
       have hvw_lt:v < w:=by clear * - hxb_ge hxb_w hc2;omega
       have hc_dvd_xb:c ∣ xb:=hg_eq_c ▸ gcd_dvd (mem_cons_of_mem
         (by rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr (mem_of_mem_erase hxb))))))
       have hr2_v:r2≤ v:=hvmax r2 (mem_of_mem_erase hr2C)
       have hr2_le_xb:r2+c≤ xb:=by
         by_contra hlt
         have heq:xb=r2+c - 1:=by clear * - hxb_ge hr2_v hlt;omega
         have hdvd1:c ∣ 1:=by
           have h1:r2+c - xb=1:=by clear * - heq hc2;omega
           rw [← h1];exact Nat.dvd_sub (Nat.dvd_add hc_dvd_r2 (dvd_refl c)) hc_dvd_xb
         have:=Nat.le_of_dvd Nat.one_pos hdvd1;clear * - this hc2;omega
       set k:=(xb - r2) / c
       have hk_eq:xb=r2+k * c:=by
         have hdvd_sub:c ∣ xb - r2:=Nat.dvd_sub hc_dvd_xb hc_dvd_r2;have h1:=Nat.div_mul_cancel hdvd_sub;dsimp only [k];rw [h1];clear * - hr2_le_xb;omega
       set B_t:=r1::ₘ(Lb.erase c).erase xb
       have hB_eq:B=c::ₘxb::ₘw::ₘB_t:=by
         have h1:Lb=c::ₘxb::ₘ(Lb.erase c).erase xb:=by
           rw [cons_erase hxb,cons_erase hcL_b]
         calc B=w::ₘr1::ₘLb:=by rw [hLb_eq,cons_erase hr1B,cons_erase hwB]
           _=w::ₘr1::ₘc::ₘxb::ₘ(Lb.erase c).erase xb:=by conv_lhs => rw [h1]
           _=c::ₘxb::ₘw::ₘB_t:=by
             dsimp only [B_t]
             rw [cons_swap r1 c,cons_swap r1 xb,
               cons_swap w c,cons_swap w xb]
       have hB_sum_eq:c+xb+w+B_t.sum=d:=by
         have h1:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h1;simp only [sum_cons] at h1;clear * - h1;omega
       have hC_sum_eq:v+r2+Lc.card * c=d:=by
         have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2;clear * - h1 h2;omega
       have hLc_ge:k+2≤ Lc.card:=by
         have hmul:(k+1) * c < Lc.card * c:=by
           have h1:c+xb=r2+(k+1) * c:=by rw [hk_eq];ring
           clear * - hB_sum_eq hC_sum_eq h1 hvw_lt;omega
         exact Nat.lt_of_mul_lt_mul_right hmul
       set C_t:=Multiset.replicate (Lc.card - (k+1)) c
       have hCt_ne:C_t≠ 0:=card_pos.mp (by
         dsimp only [C_t];rw [card_replicate];clear * - hLc_ge;omega)
       have hC_eq:C=c::ₘr2::ₘv::ₘ(Multiset.replicate (0+k+0) c+C_t):=by
         have hrep:Multiset.replicate Lc.card c =
             c::ₘ(Multiset.replicate k c+Multiset.replicate (Lc.card - (k+1)) c):=by
           rw [← replicate_add]
           have hadd:k+(Lc.card - (k+1))+1=Lc.card:=by clear * - hLc_ge;omega
           conv_lhs => rw [← hadd]
           simp only [replicate_succ]
         have h0k:0+k+0=k:=by clear * - ;omega
         rw [h0k]
         calc C=v::ₘr2::ₘLc:=by rw [hLc_eq,cons_erase hr2C,cons_erase hvC]
           _=v::ₘr2::ₘ(c::ₘ(Multiset.replicate k c+C_t)):=by rw [hLc_rep,hrep]
           _=c::ₘr2::ₘv::ₘ(Multiset.replicate k c+C_t):=by
             rw [cons_swap r2 c,cons_swap v c,cons_swap v r2]
       apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) hk_eq
         (by clear * - hvw_lt;omega) hB_eq hC_eq hCt_ne
       have hsub_t:B_t+C_t≤ B.erase w+C.erase v:=by
         have h1:B_t≤ B.erase w:=by
           rw [← cons_erase hr1B,← hLb_eq];exact cons_le_cons r1 (le_trans (erase_le _ _) (erase_le _ _))
         have h2:C_t≤ C.erase v:=by
           rw [← cons_erase hr2C,← hLc_eq,hLc_rep];exact le_trans ((replicate_le_replicate c).mpr (Nat.sub_le _ _)) (le_cons_self _ _)
         exact add_le_add h1 h2
       have hsum2:(w - (v+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
         have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢
         have h0k:(0+k+0) * c=k * c:=by ring
         clear * - hBs' hCs' hk_eq h0k hvw_lt;omega
       have hr1_Bt:r1 ∈ B_t:=mem_cons_self _ _
       have hc_Ct:c ∈ C_t:=mem_replicate.mpr ⟨by clear * - hLc_ge;omega,rfl⟩
       apply _e (by clear * - hvw_lt;omega)
         (fun a ha => by
           rcases mem_add.mp (mem_of_le hsub_t ha) with h | h
           · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
         hsum2 (by clear * - hr1_2;omega)
         (fun a ha => hr1_min a (mem_of_le hsub_t ha)) hndvd_c
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hr1_Bt)))
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc_Ct)))
     · exact absurd (hdvdC c hcC) hndvd_c

private lemma _bP {d q s w v r2 c : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hc2:2≤ c) (hndvd : ¬ (c ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,c≤ a)
   (hsp:(c ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase c∧Lc=(C.erase v).erase r2) ∨
     (c ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase c) ∨
     (c ∈ B.erase w∧r2 ∈ (B.erase w).erase c∧(∀ y ∈ C.erase v,c ∣ y) ∧
       Lb=((B.erase w).erase c).erase r2∧Lc=C.erase v) ∨
     (c ∈ C.erase v∧r2 ∈ (C.erase v).erase c∧(∀ x ∈ B.erase w,c ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase c).erase r2))
   (hcL_b:c ∈ Lb) (hcL_c:c ∈ Lc)
   (hLc_all : ∀ y ∈ Lc,y=c) (hLb_dich : ∀ x ∈ Lb,x=c∨c+v - 1≤ x)
   (hnot_B1 : ¬ (2≤ Lb.count c∧2≤ Lc.count c)) :
   _k d q s B C:=by
 have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
 rcases hsp with ⟨hr1B,hr2C,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2B,hLb_eq,hLc_eq⟩ |
   ⟨hr1B,hr2B,_,hLb_eq,hLc_eq⟩ | ⟨hr1C,hr2C,hdvdB,hLb_eq,hLc_eq⟩
 ·
   have hLc2:2≤ Lc.card:=by
     have c1:=card_erase_add_one hvC;have c2:=card_erase_add_one hr2C;rw [← hLc_eq] at c2;clear * - hC4 c1 c2;omega
   have hLc_cnt2:2≤ Lc.count c:=by
     have h1:=congrArg (Multiset.count c) hLc_rep;rw [count_replicate_self] at h1;clear * - h1 hLc2;omega
   have hLb_cnt1:Lb.count c=1:=by
     have h1:=one_le_count_iff_mem.mpr hcL_b;clear * - h1 hnot_B1 hLc_cnt2;omega
   have hLb_er_ne:Lb.erase c≠ 0:=by
     have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr1B;have c3:=card_erase_add_one hcL_b;rw [← hLb_eq] at c2
     exact card_pos.mp (by clear * - hB4 c1 c2 c3;omega)
   rcases exists_mem_of_ne_zero hLb_er_ne with ⟨xb,hxb⟩
   have hxb_ne:xb≠ c:=fun h => by
     have h1:=one_le_count_iff_mem.mpr (h ▸ hxb);rw [count_erase_self] at h1;clear * - h1 hLb_cnt1;omega
   have hxb_ge:c+v - 1≤ xb:=by
     rcases hLb_dich xb (mem_of_mem_erase hxb) with h | h
     · exact absurd h hxb_ne
     · exact h
   have hxb_w:xb≤ w:=hwmax xb (mem_of_mem_erase (mem_of_le (hLb_eq ▸ erase_le _ _) (mem_of_mem_erase hxb)))
   have hvw_lt:v < w:=by clear * - hxb_ge hxb_w hc2;omega
   have hLc3:3≤ Lc.card:=by
     by_contra hlt
     have hLc_eq2:Lc.card=2:=by clear * - hLc2 hlt;omega
     have hC_s:d≤ 2 * v+2 * c:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep,hLc_eq2] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2;have hr2v:=hvmax r2 (mem_of_mem_erase hr2C);clear * - h1 h2 hr2v;omega
     have hB_s:2 * (c+v - 1)+2 * c≤ d:=by
       have h1:=congrArg Multiset.sum (cons_erase hwB);have h2:=congrArg Multiset.sum (cons_erase hr1B);have h3:=congrArg Multiset.sum (cons_erase hcL_b);have h4:=congrArg Multiset.sum (cons_erase hxb);rw [hB_sum] at h1;rw [← hLb_eq] at h2;simp only [sum_cons] at h1 h2 h3 h4;clear * - h1 h2 h3 h4 hxb_ge hxb_w;omega
     clear * - hC_s hB_s hc2;omega
   have hB_eq:B=c::ₘc::ₘw::ₘLb.erase c:=by
     calc B=w::ₘc::ₘLb:=by rw [hLb_eq,cons_erase hr1B,cons_erase hwB]
       _=w::ₘc::ₘc::ₘLb.erase c:=by rw [cons_erase hcL_b]
       _=c::ₘc::ₘw::ₘLb.erase c:=by rw [cons_swap w c,cons_swap w c]
   set C_t:=r2::ₘMultiset.replicate (Lc.card - 2) c
   have hC_eq:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+0+0) c+C_t):=by
     have hrep:Multiset.replicate Lc.card c=c::ₘc::ₘMultiset.replicate (Lc.card - 2) c:=by
       have hadd:Lc.card - 2+2=Lc.card:=by clear * - hLc3;omega
       conv_lhs => rw [← hadd]
       simp only [replicate_succ]
     simp only [replicate_zero,zero_add]
     calc C=v::ₘr2::ₘLc:=by rw [hLc_eq,cons_erase hr2C,cons_erase hvC]
       _=v::ₘr2::ₘc::ₘc::ₘMultiset.replicate (Lc.card - 2) c:=by conv_lhs => rw [hLc_rep,hrep]
       _=c::ₘc::ₘv::ₘC_t:=by
         dsimp only [C_t]
         rw [cons_swap r2 c,cons_swap r2 c,
           cons_swap v c,cons_swap v c,cons_swap v r2]
   apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
     (by clear * - hvw_lt;omega) hB_eq hC_eq cons_ne_zero
   have hsub_t:Lb.erase c+C_t≤ B.erase w+C.erase v:=by
     have h1:Lb.erase c≤ B.erase w:=le_trans (erase_le _ _) (hLb_eq ▸ erase_le _ _)
     have h2:C_t≤ C.erase v:=by
       rw [← cons_erase hr2C,← hLc_eq,hLc_rep]
       exact cons_le_cons r2 ((replicate_le_replicate c).mpr (by clear * - hLc3;omega))
     exact add_le_add h1 h2
   have hsum2:(w - (v+0 * c))+(Lb.erase c+C_t).sum=2 * C_t.sum:=by
     have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs' hCs' ⊢;clear * - hBs' hCs' hvw_lt;omega
   have hc_Ct:c ∈ C_t:=mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hLc3;omega,rfl⟩)
   apply _e (by clear * - hvw_lt;omega)
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub_t ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2 (by clear * - hc2;omega)
     (fun a ha => hr1_min a (mem_of_le hsub_t ha)) hndvd
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc_Ct)))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
 ·
   have hLc2:2≤ Lc.card:=by
     have c1:=card_erase_add_one hvC;have c2:=card_erase_add_one hr1C;rw [← hLc_eq] at c2;clear * - hC4 c1 c2;omega
   have hLc_cnt2:2≤ Lc.count c:=by
     have h1:=congrArg (Multiset.count c) hLc_rep;rw [count_replicate_self] at h1;clear * - h1 hLc2;omega
   have hLb_cnt1:Lb.count c=1:=by
     have h1:=one_le_count_iff_mem.mpr hcL_b;clear * - h1 hnot_B1 hLc_cnt2;omega
   have hLb_er_ne:Lb.erase c≠ 0:=by
     have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr2B;have c3:=card_erase_add_one hcL_b;rw [← hLb_eq] at c2
     exact card_pos.mp (by clear * - hB4 c1 c2 c3;omega)
   rcases exists_mem_of_ne_zero hLb_er_ne with ⟨xb,hxb⟩
   have hxb_ne:xb≠ c:=fun h => by
     have h1:=one_le_count_iff_mem.mpr (h ▸ hxb);rw [count_erase_self] at h1;clear * - h1 hLb_cnt1;omega
   have hxb_ge:c+v - 1≤ xb:=by
     rcases hLb_dich xb (mem_of_mem_erase hxb) with h | h
     · exact absurd h hxb_ne
     · exact h
   have hxb_w:xb≤ w:=hwmax xb (mem_of_mem_erase (mem_of_le (hLb_eq ▸ erase_le _ _) (mem_of_mem_erase hxb)))
   have hvw_lt:v < w:=by clear * - hxb_ge hxb_w hc2;omega
   have hcv_lt:c < v:=by
     have hcv:=hvmax c (mem_of_mem_erase hr1C)
     by_contra hge
     have hcv_eq:c=v:=by clear * - hcv hge;omega
     rcases _B hc2 hCg1 with ⟨y,hyC,hnd⟩
     have hye:y=c:=by
       by_cases hyv:y=v
       · exact hyv.trans hcv_eq.symm
       · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hyC
         by_cases hyc:y=c
         · exact hyc
         · exact hLc_all y (hLc_eq ▸ (mem_erase_of_ne hyc).mpr hyer)
     exact hnd (hye ▸ dvd_refl c)
   have hcB:c ∈ B.erase w:=mem_of_le (hLb_eq ▸ erase_le _ _) hcL_b;have hcC_mem:c ∈ C:=mem_of_mem_erase hr1C
   have hv_er_c:v ∈ C.erase c:=(mem_erase_of_ne (by clear * - hcv_lt;omega)).mpr hvC
   have hne:c - 1≠ w - (v - c) - 1:=by clear * - hvw_lt hcv_lt hc2;omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hcC_mem hcB hv_er_c
     hcv_lt (by clear * - hvw_lt hcv_lt hc2;omega) hne
   rw [_E (by clear * - hvw_lt hcv_lt hc2;omega)]
   have hsub_eq:w - (v - c) - 1 - (c - 1)=w - v:=by clear * - hvw_lt hcv_lt hc2;omega
   have hmin_eq:min (c - 1) (w - (v - c) - 1)=c - 1 :=
     min_eq_left (by clear * - hvw_lt hcv_lt hc2;omega)
   rw [hsub_eq,hmin_eq]
   have hC2_eq:(C.erase c).erase v=Lc:=by rw [erase_comm,← hLc_eq]
   have hsub:(C.erase c).erase v+(B.erase w).erase c≤ B.erase w+C.erase v:=by
     rw [hC2_eq,add_comm];exact add_le_add (erase_le _ _) (hLc_eq ▸ erase_le _ _)
   have hBs:w+c+((B.erase w).erase c).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hcB);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hCs:c+v+((C.erase c).erase v).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hcC_mem);have h':=congrArg Multiset.sum (cons_erase hv_er_c);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hsum2:(w - v)+((C.erase c).erase v+(B.erase w).erase c).sum =
       2 * (d - (v+1) - (c - 1)):=by
     rw [sum_add];clear * - hBs hCs hvw_lt hcv_lt hc2;omega
   have hr2_in:r2 ∈ (B.erase w).erase c:=_y hr2B (hLb_eq ▸ hcL_b)
   apply _e (by clear * - hvw_lt;omega)
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2 (by clear * - hc2;omega)
     (fun a ha => hr1_min a (mem_of_le hsub ha)) hndvd
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (hC2_eq ▸ hcL_c))))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hr2_in)))
 ·
   have hLc3:3≤ Lc.card:=by
     have c1:=card_erase_add_one hvC;rw [← hLc_eq] at c1;clear * - hC4 c1;omega
   have hLc_cnt2:2≤ Lc.count c:=by
     have h1:=congrArg (Multiset.count c) hLc_rep;rw [count_replicate_self] at h1;clear * - h1 hLc3;omega
   have hLb_cnt1:Lb.count c=1:=by
     have h1:=one_le_count_iff_mem.mpr hcL_b;clear * - h1 hnot_B1 hLc_cnt2;omega
   have hvw_lt:v < w:=by
     by_contra hge
     have hv_eq:v=w:=by clear * - hvw hge;omega
     have hLb_all : ∀ x ∈ Lb,x=c:=fun x hx => by
       rcases hLb_dich x hx with h | h
       · exact h
       · have hxw:=hwmax x (mem_of_mem_erase (mem_of_le (hLb_eq ▸ le_trans (erase_le _ _) (erase_le _ _)) hx));clear * - h hxw hv_eq hc2;omega
     have hLb_sing:Lb={c}:=by
       have h1:=congrArg (Multiset.count c) (_d hLb_all);rw [count_replicate_self] at h1
       have hc1:Lb.card=1:=by clear * - h1 hLb_cnt1;omega
       rw [_d hLb_all,hc1];rfl
     have hBs:w+c+r2+c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hwB);have h2:=congrArg Multiset.sum (cons_erase hr1B);have h3:=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h1;rw [← hLb_eq,hLb_sing] at h3;simp only [sum_cons,sum_singleton] at h1 h2 h3;clear * - h1 h2 h3;omega
     have hCs:w+Lc.card * c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);rw [hC_sum,← hLc_eq,hLc_rep,hv_eq] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1;exact h1
     have hr2_eq:r2=Lc.card * c - 2 * c:=by clear * - hBs hCs;omega
     exact hndvd (by rw [hr2_eq];exact Nat.dvd_sub (dvd_mul_left c Lc.card) (dvd_mul_left c 2))
   set B_t:=r2::ₘLb.erase c
   have hB_eq:B=c::ₘc::ₘw::ₘB_t:=by
     calc B=w::ₘc::ₘr2::ₘLb:=by rw [hLb_eq,cons_erase hr2B,cons_erase hr1B,cons_erase hwB]
       _=w::ₘc::ₘr2::ₘc::ₘLb.erase c:=by rw [cons_erase hcL_b]
       _=c::ₘc::ₘw::ₘB_t:=by
         dsimp only [B_t];rw [cons_swap r2 c,cons_swap w c,cons_swap w c]
   set C_t:=Multiset.replicate (Lc.card - 2) c
   have hCt_ne:C_t≠ 0:=card_pos.mp (by dsimp only [C_t];rw [card_replicate];clear * - hLc3;omega)
   have hC_eq:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+0+0) c+C_t):=by
     have hrep:Multiset.replicate Lc.card c=c::ₘc::ₘC_t:=by
       have hadd:Lc.card - 2+2=Lc.card:=by clear * - hLc3;omega
       dsimp only [C_t];conv_lhs => rw [← hadd];simp only [replicate_succ]
     simp only [replicate_zero,zero_add]
     calc C=v::ₘLc:=by rw [hLc_eq,cons_erase hvC]
       _=v::ₘc::ₘc::ₘC_t:=by rw [hLc_rep,hrep]
       _=c::ₘc::ₘv::ₘC_t:=by rw [cons_swap v c,cons_swap v c]
   apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
     (by clear * - hvw_lt;omega) hB_eq hC_eq hCt_ne
   have hsub_t:B_t+C_t≤ B.erase w+C.erase v:=by
     have h1:B_t≤ B.erase w:=by
       rw [← cons_erase hr1B,← cons_erase hr2B,← hLb_eq];exact le_trans (cons_le_cons r2 (erase_le _ _)) (le_cons_self _ _)
     have h2:C_t≤ C.erase v:=by
       rw [← hLc_eq,hLc_rep];exact (replicate_le_replicate c).mpr (by clear * - hLc3;omega)
     exact add_le_add h1 h2
   have hsum2:(w - (v+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
     have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs' hCs' ⊢;clear * - hBs' hCs' hvw_lt;omega
   have hc_Ct:c ∈ C_t:=mem_replicate.mpr ⟨by clear * - hLc3;omega,rfl⟩
   apply _e (by clear * - hvw_lt;omega)
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub_t ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2 (by clear * - hc2;omega)
     (fun a ha => hr1_min a (mem_of_le hsub_t ha)) hndvd
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc_Ct)))
   · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 ·
   by_cases hLb2:2≤ Lb.count c
   · have hc_er_b:c ∈ Lb.erase c:=one_le_count_iff_mem.mp (by rw [count_erase_self];clear * - hLb2;omega)
     have hvw_lt:v < w:=by
       by_contra hge
       have hv_eq:v=w:=by clear * - hvw hge;omega
       have hLb_all : ∀ x ∈ Lb,x=c:=fun x hx => by
         rcases hLb_dich x hx with h | h
         · exact h
         · have hxw:=hwmax x (mem_of_mem_erase (hLb_eq ▸ hx));clear * - h hxw hv_eq hc2;omega
       have hBs:w+Lb.card * c=d:=by
         have h1:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum,← hLb_eq,_d hLb_all] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1;exact h1
       have hCs:w+c+r2+Lc.card * c=d:=by
         have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);have h3:=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h3;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2 h3;clear * - h1 h2 h3 hv_eq;omega
       have hr2_eq:r2=Lb.card * c - (Lc.card+1) * c:=by
         have:c+r2+Lc.card * c=(Lc.card+1) * c+r2:=by ring
         clear * - hBs hCs this;omega
       exact hndvd (by rw [hr2_eq];exact Nat.dvd_sub (dvd_mul_left c Lb.card) (dvd_mul_left c (Lc.card+1)))
     set B_t:=(Lb.erase c).erase c
     have hB_eq:B=c::ₘc::ₘw::ₘB_t:=by
       calc B=w::ₘLb:=by rw [hLb_eq,cons_erase hwB]
         _=w::ₘc::ₘc::ₘB_t:=by dsimp only [B_t];rw [cons_erase hc_er_b,cons_erase hcL_b]
         _=c::ₘc::ₘw::ₘB_t:=by rw [cons_swap w c,cons_swap w c]
     set C_t:=r2::ₘLc.erase c
     have hC_eq:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+0+0) c+C_t):=by
       simp only [replicate_zero,zero_add]
       calc C=v::ₘc::ₘr2::ₘLc:=by rw [hLc_eq,cons_erase hr2C,cons_erase hr1C,cons_erase hvC]
         _=v::ₘc::ₘr2::ₘc::ₘLc.erase c:=by rw [cons_erase hcL_c]
         _=c::ₘc::ₘv::ₘC_t:=by
           dsimp only [C_t];rw [cons_swap r2 c,cons_swap v c,cons_swap v c]
     apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
       (by clear * - hvw_lt;omega) hB_eq hC_eq cons_ne_zero
     have hsum2:(w - (v+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
       have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [replicate_zero,zero_add,sum_cons,sum_add] at hBs' hCs' ⊢;clear * - hBs' hCs' hvw_lt;omega
     apply _A (by clear * - hvw_lt;omega)
       (fun a ha => by
         rcases mem_add.mp ha with h | h
         · have:=hB2 a (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem h)))
           clear * - this;omega
         · have:=hC2 a (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr h)))))
           clear * - this;omega)
       hsum2
     set g:=((w - (v+0 * c))::ₘ(B_t+C_t)).gcd;have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
     have hnot_Bt:g ∉ B_t:=fun hm => by
       have hcd:=hdvdB g (hLb_eq ▸ mem_of_mem_erase (mem_of_mem_erase hm));exact hndvd (dvd_trans hcd hgr2)
     have hnot_Lc:g ∉ Lc.erase c:=fun hm => by
       have heq:=hLc_all g (mem_of_mem_erase hm);exact hndvd (heq ▸ hgr2)
     rw [count_add,count_eq_zero.mpr hnot_Bt,zero_add];dsimp only [C_t];rw [count_cons,count_eq_zero.mpr hnot_Lc,zero_add]
     split_ifs <;> decide
   ·
     have hLb_cnt1:Lb.count c=1:=by
       have h1:=one_le_count_iff_mem.mpr hcL_b;clear * - h1 hLb2;omega
     have hLb3:3≤ Lb.card:=by
       have c1:=card_erase_add_one hwB;rw [← hLb_eq] at c1;clear * - hB4 c1;omega
     have hLb_er_ne:Lb.erase c≠ 0:=by
       have c1:=card_erase_add_one hcL_b
       exact card_pos.mp (by clear * - hLb3 c1;omega)
     rcases exists_mem_of_ne_zero hLb_er_ne with ⟨xb,hxb⟩
     have hxb_ne:xb≠ c:=fun h => by
       have h1:=one_le_count_iff_mem.mpr (h ▸ hxb);rw [count_erase_self] at h1;clear * - h1 hLb_cnt1;omega
     have hxb_ge:c+v - 1≤ xb:=by
       rcases hLb_dich xb (mem_of_mem_erase hxb) with h | h
       · exact absurd h hxb_ne
       · exact h
     have hxb_w:xb≤ w:=hwmax xb (mem_of_mem_erase (hLb_eq ▸ mem_of_mem_erase hxb))
     have hvw_lt:v < w:=by clear * - hxb_ge hxb_w hc2;omega
     have hc_dvd_xb:c ∣ xb:=hdvdB xb (hLb_eq ▸ mem_of_mem_erase hxb);set k:=xb / c - 1
     have hk_eq:xb=c+k * c:=by
       have h1:=Nat.div_mul_cancel hc_dvd_xb
       have h2:1≤ xb / c:=Nat.div_pos (by clear * - hxb_ge hv3;omega) (by clear * - hc2;omega)
       have h3:xb / c=1+k:=by dsimp only [k];clear * - h2;omega
       calc xb=xb / c * c:=h1.symm
         _=(1+k) * c:=by rw [h3]
         _=c+k * c:=by ring
     set B_t:=(Lb.erase c).erase xb
     have hBt_ne:B_t≠ 0:=by
       have c1:=card_erase_add_one hcL_b;have c2:=card_erase_add_one hxb
       exact card_pos.mp (by dsimp only [B_t];clear * - hLb3 c1 c2;omega)
     have hBt_sum_ge:c+v - 1≤ B_t.sum:=by
       rcases exists_mem_of_ne_zero hBt_ne with ⟨x2,hx2⟩
       have hx2_ne:x2≠ c:=fun h => by
         have h1:=one_le_count_iff_mem.mpr (h ▸ mem_of_mem_erase hx2);rw [count_erase_self] at h1;clear * - h1 hLb_cnt1;omega
       have hx2_ge:c+v - 1≤ x2:=by
         rcases hLb_dich x2 (mem_of_mem_erase (mem_of_mem_erase hx2)) with h | h
         · exact absurd h hx2_ne
         · exact h
       exact le_trans hx2_ge (le_sum_of_mem hx2)
     have hB_eq:B=c::ₘxb::ₘw::ₘB_t:=by
       calc B=w::ₘLb:=by rw [hLb_eq,cons_erase hwB]
         _=w::ₘc::ₘxb::ₘB_t:=by dsimp only [B_t];rw [cons_erase hxb,cons_erase hcL_b]
         _=c::ₘxb::ₘw::ₘB_t:=by rw [cons_swap w c,cons_swap w xb]
     have hB_sum_eq:c+xb+w+B_t.sum=d:=by
       have h1:=congrArg Multiset.sum hB_eq;rw [hB_sum] at h1;simp only [sum_cons] at h1;clear * - h1;omega
     have hC_sum_eq:v+r2+(Lc.card+1) * c=d:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);have h3:=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h3;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2 h3
       have:c+Lc.card * c=(Lc.card+1) * c:=by ring
       clear * - h1 h2 h3 this;omega
     have hr2_v:r2≤ v:=hvmax r2 (mem_of_mem_erase (mem_of_mem_erase hr2C))
     have hLc_ge:k+3≤ Lc.card+1:=by
       have hmul:(k+2) * c < (Lc.card+1) * c:=by
         have h1:c+xb=(k+2) * c:=by rw [hk_eq];ring
         clear * - hB_sum_eq hC_sum_eq h1 hxb_ge hxb_w hBt_sum_ge hr2_v hc2;omega
       exact Nat.lt_of_mul_lt_mul_right hmul
     set C_t:=r2::ₘMultiset.replicate (Lc.card+1 - (k+2)) c
     have hC_eq:C=c::ₘc::ₘv::ₘ(Multiset.replicate (0+k+0) c+C_t):=by
       have hrep:c::ₘMultiset.replicate Lc.card c =
           c::ₘc::ₘ(Multiset.replicate k c+Multiset.replicate (Lc.card+1 - (k+2)) c):=by
         rw [← replicate_succ,← replicate_add]
         have hadd:k+(Lc.card+1 - (k+2))+2=Lc.card+1:=by clear * - hLc_ge;omega
         conv_lhs => rw [← hadd]
         simp only [replicate_succ]
       have h0k:0+k+0=k:=by clear * - ;omega
       rw [h0k]
       calc C=v::ₘc::ₘr2::ₘLc:=by rw [hLc_eq,cons_erase hr2C,cons_erase hr1C,cons_erase hvC]
         _=v::ₘr2::ₘ(c::ₘMultiset.replicate Lc.card c):=by
             conv_lhs => rw [hLc_rep]
             rw [cons_swap c r2]
         _=v::ₘr2::ₘ(c::ₘc::ₘ(Multiset.replicate k c+Multiset.replicate (Lc.card+1 - (k+2)) c)):=by rw [hrep]
         _=c::ₘc::ₘv::ₘ(Multiset.replicate k c+C_t):=by
           dsimp only [C_t];simp only [add_cons]
           rw [cons_swap r2 c,cons_swap r2 c,
             cons_swap v c,cons_swap v c,cons_swap v r2]
     apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) hk_eq
       (by clear * - hvw_lt;omega) hB_eq hC_eq cons_ne_zero
     have hsub_t:B_t+C_t≤ B.erase w+C.erase v:=by
       have h1:B_t≤ B.erase w:=hLb_eq ▸ le_trans (erase_le _ _) (erase_le _ _)
       have h2:C_t≤ C.erase v:=by
         rw [← cons_erase hr1C,← cons_erase hr2C,← hLc_eq,hLc_rep,cons_swap c r2];apply cons_le_cons;rw [← replicate_succ]
         exact (replicate_le_replicate c).mpr (by clear * - hLc_ge;omega)
       exact add_le_add h1 h2
     have hsum2:(w - (v+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
       have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢
       have h0k:(0+k+0) * c=k * c:=by ring
       clear * - hBs' hCs' hk_eq h0k hvw_lt;omega
     have hc_Ct:c ∈ C_t:=mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hLc_ge;omega,rfl⟩)
     apply _e (by clear * - hvw_lt;omega)
       (fun a ha => by
         rcases mem_add.mp (mem_of_le hsub_t ha) with h | h
         · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
       hsum2 (by clear * - hc2;omega)
       (fun a ha => hr1_min a (mem_of_le hsub_t ha)) hndvd
     · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr hc_Ct)))
     · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))

private lemma _bZ {d q s w v r1 r2 c : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hsp:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hpos : ∀ x ∈ Lb,∀ y ∈ Lc,y < x→ v - 1≤ x - y)
   (hge_all : ∀ x ∈ Lb,∀ y ∈ Lc,y≤ x)
   (hcL_b:c ∈ Lb) (hcL_c:c ∈ Lc) :
   _k d q s B C:=by
 have hBp3:3≤ (B.erase w).card:=by
   have:=card_erase_add_one hwB;clear * - hB4 this;omega
 have hCp3:3≤ (C.erase v).card:=by
   have:=card_erase_add_one hvC;clear * - hC4 this;omega
 rcases _ay hBp3 hCp3 hsp with ⟨Rb,Rc,hRb,hRc,hR,_,_,_⟩
 have hLb_le:Lb≤ B.erase w:=by rw [← hRb];exact le_add_left _ _
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hcv:c≤ v:=hvmax c (mem_of_mem_erase (mem_of_le hLc_le hcL_c))
 have hLc_all : ∀ y ∈ Lc,y=c:=fun y hy => by
   have hle:=hge_all c hcL_b y hy
   by_contra hne
   have hlt:y < c:=by clear * - hle hne;omega
   have h1:=hpos c hcL_b y hy hlt;have hy2:2≤ y:=hC2 y (mem_of_mem_erase (mem_of_le hLc_le hy));clear * - h1 hy2 hcv hlt;omega
 have hLb_dich : ∀ x ∈ Lb,x=c∨c+v - 1≤ x:=fun x hx => by
   have hge:=hge_all x hx c hcL_c
   by_cases heq:x=c
   · exact Or.inl heq
   · have hlt:c < x:=by clear * - hge heq;omega
     have h1:=hpos x hx c hcL_c hlt
     exact Or.inr (by clear * - h1 hlt hv3;omega)
 by_cases hB1:2≤ Lb.count c∧2≤ Lc.count c
 · exact _bV hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
     hr1_2 hndvd hr1_min hRb hRc hR hsp hcL_b hcL_c hLc_all hLb_dich hB1.1 hB1.2
 · have hr1_le:r1≤ c:=hr1_min c (mem_add.mpr (Or.inl (mem_of_le hLb_le hcL_b)))
   by_cases hr1_lt:r1 < c
   · rcases hsp with h1 | h2 | h3 | h4
     · have hLc_cnt2:2≤ Lc.count c:=by
         have c1:=card_erase_add_one hvC;have c2:=card_erase_add_one h1.2.1;rw [← h1.2.2.2] at c2;have hrep:=congrArg (Multiset.count c) (_d hLc_all);rw [count_replicate_self] at hrep;clear * - hC4 c1 c2 hrep;omega
       have hLb_cnt1:Lb.count c=1:=by
         have hmem:=one_le_count_iff_mem.mpr hcL_b;clear * - hmem hB1 hLc_cnt2;omega
       exact _bf hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
         hr1_2 hndvd hr1_min (Or.inl h1) hcL_b hcL_c hLc_all hLb_dich hLb_cnt1 hr1_lt
     · exact _bg hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hvmax
         hr1_2 hndvd hr1_min (Or.inl h2) hcL_b hcL_c hLc_all hLb_dich hr1_lt
     · have hLc_cnt2:2≤ Lc.count c:=by
         have c1:=card_erase_add_one hvC;rw [← h3.2.2.2.2] at c1;have hrep:=congrArg (Multiset.count c) (_d hLc_all);rw [count_replicate_self] at hrep;clear * - hC4 c1 hrep;omega
       have hLb_cnt1:Lb.count c=1:=by
         have hmem:=one_le_count_iff_mem.mpr hcL_b;clear * - hmem hB1 hLc_cnt2;omega
       exact _bf hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
         hr1_2 hndvd hr1_min (Or.inr h3) hcL_b hcL_c hLc_all hLb_dich hLb_cnt1 hr1_lt
     · exact _bg hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hvmax
         hr1_2 hndvd hr1_min (Or.inr h4) hcL_b hcL_c hLc_all hLb_dich hr1_lt
   · have hr1_eq:r1=c:=by clear * - hr1_le hr1_lt;omega
     subst r1
     exact _bP hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
       hr1_2 hndvd hr1_min hsp hcL_b hcL_c hLc_all hLb_dich hB1

private lemma _bX {d q s w v r1 r2 y1 c : ℕ} {B C Lb Lc Rb Rc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hRb:Rb+Lb=B.erase w) (hRc:Rc+Lc=C.erase v) (hR:Rb+Rc={r1,r2})
   (hLc3:3≤ Lc.card)
   (hy1:y1 ∈ Lc) (hc_er1:c ∈ Lc.erase y1)
   (hy1_min : ∀ y ∈ Lc,y1≤ y) (hc_min : ∀ y ∈ Lc.erase y1,c≤ y)
   (hk0_fail : ∀ a ∈ Lc,∀ b ∈ Lc.erase a,w - 1≤ a+b∨a+b=w - v)
   (hsum_eq:y1+c=w - v) :
   _k d q s B C:=by
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hy1_2:2≤ y1:=hC2 y1 (mem_of_mem_erase (mem_of_le hLc_le hy1));have hc_Lc:c ∈ Lc:=mem_of_mem_erase hc_er1;have hc2:2≤ c:=hC2 c (mem_of_mem_erase (mem_of_le hLc_le hc_Lc));have hcv:c≤ v:=hvmax c (mem_of_mem_erase (mem_of_le hLc_le hc_Lc))
 have hLc_er2_ne:(Lc.erase y1).erase c≠ 0:=by
   have c1:=card_erase_add_one hy1;have c2:=card_erase_add_one hc_er1
   exact card_pos.mp (by clear * - hLc3 c1 c2;omega)
 rcases exists_mem_of_ne_zero hLc_er2_ne with ⟨y3,hy3⟩;have hy3_er1:y3 ∈ Lc.erase y1:=mem_of_mem_erase hy3;have hy3_v:y3≤ v:=hvmax y3 (mem_of_mem_erase (mem_of_le hLc_le (mem_of_mem_erase hy3_er1)))
 have hy3_eq:y3=c:=by
   have hge:=hc_min y3 hy3_er1;rcases hk0_fail y1 hy1 y3 hy3_er1 with hbig | heq
   · clear * - hbig hsum_eq hvw hy3_v hc2;omega
   · clear * - heq hsum_eq;omega
 have hy1_eq:y1=c:=by
   have hc_er_c:c ∈ Lc.erase c:=by
     have h1:c ∈ (Lc.erase y1).erase c:=hy3_eq ▸ hy3;rw [erase_comm] at h1;exact mem_of_mem_erase h1
   have hle:=hy1_min c hc_Lc;rcases hk0_fail c hc_Lc c hc_er_c with hbig | heq
   · clear * - hbig hsum_eq hvw hcv hy1_2;omega
   · clear * - heq hsum_eq;omega
 have hLc_all : ∀ y ∈ Lc,y=c:=fun y hy => by
   by_cases hyc:y=y1
   · exact hyc.trans hy1_eq
   · have hy_er:y ∈ Lc.erase y1:=(mem_erase_of_ne hyc).mpr hy;have hyv:=hvmax y (mem_of_mem_erase (mem_of_le hLc_le hy));rcases hk0_fail y1 hy1 y hy_er with hbig | heq
     · clear * - hbig hsum_eq hvw hyv hc2;omega
     · clear * - heq hsum_eq hy1_eq;omega
 have hw_eq:w=v+2 * c:=by clear * - hsum_eq hy1_eq hvw;omega
 have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all;set Lc3:=Multiset.replicate (Lc.card - 3) c
 have hLc_cons3:Lc=c::ₘc::ₘc::ₘLc3:=by
   have hadd:Lc.card - 3+3=Lc.card:=by clear * - hLc3;omega
   dsimp only [Lc3];conv_lhs => rw [hLc_rep,← hadd]
   simp only [replicate_succ]
 have hLc3_le:Lc3≤ Lc:=by
   rw [hLc_cons3];exact le_trans (le_cons_self _ _) (le_trans (le_cons_self _ _) (le_cons_self _ _))
 by_cases hcv_lt:c < v
 ·
   have hC_eq:C=c::ₘc::ₘc::ₘ(v::ₘ(Rc+Lc3)):=by
     calc C=v::ₘ(Rc+Lc):=by rw [hRc,cons_erase hvC]
       _=v::ₘ(Rc+(c::ₘc::ₘc::ₘLc3)):=by conv_lhs => rw [hLc_cons3]
       _=c::ₘc::ₘc::ₘ(v::ₘ(Rc+Lc3)):=by
         simp only [add_cons];rw [cons_swap v c,cons_swap v c,cons_swap v c]
   have hcC:c ∈ C:=by rw [hC_eq];exact mem_cons_self _ _
   have hCe1:C.erase c=c::ₘc::ₘ(v::ₘ(Rc+Lc3)):=by rw [hC_eq,erase_cons_head]
   have hcC1:c ∈ C.erase c:=by rw [hCe1];exact mem_cons_self _ _
   have hCe2:(C.erase c).erase c=c::ₘ(v::ₘ(Rc+Lc3)):=by rw [hCe1,erase_cons_head]
   have hcC2:c ∈ (C.erase c).erase c:=by rw [hCe2];exact mem_cons_self _ _
   have hCe3:((C.erase c).erase c).erase c=v::ₘ(Rc+Lc3):=by rw [hCe2,erase_cons_head]
   have hne:w - (1+c+c)≠ c - 1:=by clear * - hw_eq hcv_lt hc2;omega
   apply _av hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hcC hcC1 hcC2
     (by clear * - hw_eq hv3;omega) hne
   rw [_q (by clear * - hw_eq hcv_lt hc2;omega)]
   have hsub_eq:w - (1+c+c) - (c - 1)=v - c:=by clear * - hw_eq hcv_lt hc2;omega
   have hmin_eq:min (w - (1+c+c)) (c - 1)=c - 1:=min_eq_right (by clear * - hw_eq hcv_lt hc2;omega)
   rw [hsub_eq,hmin_eq,hCe3]
   have hsplit:B.erase w+(v::ₘ(Rc+Lc3))=v::ₘ({r1,r2}+(Lb+Lc3)):=by
     rw [← hRb,add_cons,← hR];congr 1;abel
   have hsub:{r1,r2}+(Lb+Lc3)≤ B.erase w+C.erase v:=by
     rw [← hRb,← hRc,← hR]
     have:Rb+Rc+(Lb+Lc3)=(Rb+Lb)+(Rc+Lc3):=by abel
     rw [this];exact add_le_add le_rfl (add_le_add le_rfl hLc3_le)
   have hBs:w+(B.erase w).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum] at h;simp only [sum_cons] at h;exact h
   have hCs:c+c+c+(v::ₘ(Rc+Lc3)).sum=d:=by
     have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons] at h ⊢;clear * - h;omega
   have hsum2:(v - c)+(B.erase w+(v::ₘ(Rc+Lc3))).sum =
       2 * (d - (1+c+c) - (c - 1)):=by
     rw [sum_add];clear * - hBs hCs hw_eq hcv_lt hc2;omega
   apply _e (by clear * - hcv_lt;omega)
     (fun a ha => by
       rw [hsplit,mem_cons] at ha;rcases ha with rfl | h
       · clear * - hv3;omega
       · rcases mem_add.mp (mem_of_le hsub h) with h1 | h1
         · have:=hB2 a (mem_of_mem_erase h1);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h1);clear * - this;omega)
     hsum2 (by clear * - hr1_2;omega)
     (fun a ha => by
       rw [hsplit,mem_cons] at ha;rcases ha with rfl | h
       · have hle:=hr1_min c (mem_add.mpr (Or.inr (mem_of_le hLc_le hc_Lc)));clear * - hle hcv_lt;omega
       · exact hr1_min a (mem_of_le hsub h)) hndvd
   · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
   · exact gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl (by simp [insert_eq_cons])))))
 ·
   have hcv_eq:c=v:=by clear * - hcv hcv_lt;omega
   rw [hcv_eq] at hw_eq hLc_all hLc_rep hLc_cons3
   rcases _B (k:=v) (by clear * - hv3;omega) hCg1 with ⟨ys,hysC,hnd_ys⟩
   have hys_ne_v:ys≠ v:=fun h => hnd_ys (h ▸ dvd_refl v)
   have hys_v:ys < v:=by
     have hle:=hvmax ys hysC;clear * - hle hys_ne_v;omega
   have hys_2:2≤ ys:=hC2 ys hysC
   have hys_Rc:ys ∈ Rc:=by
     have h1:ys ∈ C.erase v:=(mem_erase_of_ne hys_ne_v).mpr hysC;rw [← hRc,mem_add] at h1;rcases h1 with h | h
     · exact h
     · exact absurd (hLc_all ys h) hys_ne_v
   have hLc2_le:v::ₘLc3≤ Lc:=by
     rw [hLc_cons3];exact le_trans (le_cons_self _ _) (le_cons_self _ _)
   have hC_eq:C=ys::ₘv::ₘv::ₘ(v::ₘ(Rc.erase ys+(v::ₘLc3))):=by
     calc C=v::ₘ(Rc+Lc):=by rw [hRc,cons_erase hvC]
       _=v::ₘ((ys::ₘRc.erase ys)+(v::ₘv::ₘ(v::ₘLc3))):=by
           conv_lhs => rw [← cons_erase hys_Rc,hLc_cons3]
       _=ys::ₘv::ₘv::ₘ(v::ₘ(Rc.erase ys+(v::ₘLc3))):=by
           simp only [cons_add,add_cons]
           rw [cons_swap v ys,cons_swap v ys,
             cons_swap v ys,cons_swap v ys]
   have hCe1:C.erase ys=v::ₘv::ₘ(v::ₘ(Rc.erase ys+(v::ₘLc3))):=by rw [hC_eq,erase_cons_head]
   have hvC1:v ∈ C.erase ys:=by rw [hCe1];exact mem_cons_self _ _
   have hCe2:(C.erase ys).erase v=v::ₘ(v::ₘ(Rc.erase ys+(v::ₘLc3))):=by rw [hCe1,erase_cons_head]
   have hvC2:v ∈ (C.erase ys).erase v:=by rw [hCe2];exact mem_cons_self _ _
   have hCe3:((C.erase ys).erase v).erase v=v::ₘ(Rc.erase ys+(v::ₘLc3)):=by rw [hCe2,erase_cons_head]
   have hne:w - (1+v+v)≠ ys - 1:=by clear * - hw_eq hys_v hys_2;omega
   apply _av hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hysC hvC1 hvC2
     (by clear * - hw_eq hv3;omega) hne
   rw [_q (by clear * - hw_eq hys_v hys_2;omega)]
   have hsub_eq:w - (1+v+v) - (ys - 1)=v - ys:=by clear * - hw_eq hys_v hys_2;omega
   have hmin_eq:min (w - (1+v+v)) (ys - 1)=ys - 1:=min_eq_right (by clear * - hw_eq hys_v hys_2;omega)
   rw [hsub_eq,hmin_eq,hCe3]
   have hsplit:B.erase w+(v::ₘ(Rc.erase ys+(v::ₘLc3))) =
       v::ₘ((Rb+Rc.erase ys)+(Lb+(v::ₘLc3))):=by
     rw [← hRb,add_cons];congr 1;abel
   have hsub:(Rb+Rc.erase ys)+(Lb+(v::ₘLc3))≤ B.erase w+C.erase v:=by
     rw [← hRb,← hRc]
     have:Rb+Rc.erase ys+(Lb+(v::ₘLc3))=(Rb+Lb)+(Rc.erase ys+(v::ₘLc3)):=by abel
     rw [this];exact add_le_add le_rfl (add_le_add (erase_le _ _) hLc2_le)
   have hBs:w+(B.erase w).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum] at h;simp only [sum_cons] at h;exact h
   have hCs:ys+v+v+(v::ₘ(Rc.erase ys+(v::ₘLc3))).sum=d:=by
     have h:=congrArg Multiset.sum hC_eq;rw [hC_sum] at h;simp only [sum_cons] at h ⊢;clear * - h;omega
   have hsum2:(v - ys)+(B.erase w+(v::ₘ(Rc.erase ys+(v::ₘLc3)))).sum =
       2 * (d - (1+v+v) - (ys - 1)):=by
     rw [sum_add];clear * - hBs hCs hw_eq hys_v hys_2;omega
   have hR_er:ys::ₘ(Rb+Rc.erase ys)={r1,r2}:=by
     rw [← add_cons,cons_erase hys_Rc,hR]
   have hys_r:ys=r1∨ys=r2:=by
     have hm:ys ∈ ({r1,r2}:Multiset ℕ):=by rw [← hR_er];exact mem_cons_self _ _
     simpa [insert_eq_cons] using hm
   set g:=((v - ys)::ₘ(B.erase w+(v::ₘ(Rc.erase ys+(v::ₘLc3))))).gcd;have hgd:g ∣ v - ys:=gcd_dvd (mem_cons_self _ _)
   have hgv:g ∣ v:=gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_self _ _))
   have hgys:g ∣ ys:=_H (by clear * - hys_v;omega) hgv hgd
   have hgr12:g ∣ r1∧g ∣ r2:=by
     rcases hys_r with rfl | rfl
     · have hr2_in:r2 ∈ Rb+Rc.erase ys:=by
         have h1:=congrArg (Multiset.erase · ys) hR_er
         rw [erase_cons_head] at h1
         have h2:({ys,r2}:Multiset ℕ).erase ys={r2}:=by
           simp only [insert_eq_cons,erase_cons_head]
         rw [h2] at h1;rw [h1];exact mem_singleton_self r2
       exact ⟨hgys,gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl hr2_in))))⟩
     · have hr1_in:r1 ∈ Rb+Rc.erase ys:=by
         have h1:=congrArg (Multiset.erase · ys) hR_er
         rw [erase_cons_head] at h1
         have h2:({r1,ys}:Multiset ℕ).erase ys={r1}:=by
           have:({r1,ys}:Multiset ℕ)=ys::ₘ{r1}:=by
             change r1::ₘys::ₘ0=ys::ₘr1::ₘ0;rw [cons_swap]
           rw [this,erase_cons_head]
         rw [h2] at h1;rw [h1];exact mem_singleton_self r1
       exact ⟨gcd_dvd (mem_cons_of_mem (by rw [hsplit];exact mem_cons_of_mem (mem_add.mpr (Or.inl hr1_in)))),hgys⟩
   apply _e (by clear * - hys_v;omega)
     (fun a ha => by
       rw [hsplit,mem_cons] at ha;rcases ha with rfl | h
       · clear * - hv3;omega
       · rcases mem_add.mp (mem_of_le hsub h) with h1 | h1
         · have:=hB2 a (mem_of_mem_erase h1);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h1);clear * - this;omega)
     hsum2 (by clear * - hr1_2;omega)
     (fun a ha => by
       rw [hsplit,mem_cons] at ha;rcases ha with rfl | h
       · have hle:=hr1_min ys (mem_add.mpr (Or.inr ((mem_erase_of_ne hys_ne_v).mpr hysC)));clear * - hle hys_v;omega
       · exact hr1_min a (mem_of_le hsub h)) hndvd hgr12.1 hgr12.2

private lemma _as {r1 r2 y1 c v g : ℕ} {Lb Lc:Multiset ℕ}
   (hr1_2:2≤ r1) (hr1_r2:r1≤ r2) (hndvd : ¬ (r1 ∣ r2))
   (hc2:2≤ c) (hcv:c≤ v) (hy1_ge:v - 2≤ y1) (_hy1_le:y1≤ c)
   (hy1L:y1 ∈ Lc) (hc_min : ∀ y ∈ Lc.erase y1,c≤ y)
   (hLb_ge : ∀ x ∈ Lb,2 * c - 1≤ x)
   (hg_lt:g < c) (hgc:g ∣ c) :
   ({r2}+(Lc.erase c+Lb)).count g≤ 1:=by
 have hLb0:Lb.count g=0:=count_eq_zero.mpr (fun hm => by
   have:=hLb_ge g hm;clear * - this hg_lt hc2;omega)
 have hLcer_le:(Lc.erase c).count g≤ Lc.count g:=Multiset.count_le_of_le g (erase_le _ _)
 have hLc_le1:Lc.count g≤ 1:=by
   rw [← cons_erase hy1L,count_cons]
   have h0:(Lc.erase y1).count g=0:=count_eq_zero.mpr (fun hm => by
     have:=hc_min g hm;clear * - this hg_lt;omega)
   rw [h0,zero_add];split_ifs <;> decide
 by_cases hgr2:g=r2
 · have hg3:3≤ g:=by
     have hne:r1≠ r2:=fun h => hndvd (h ▸ dvd_refl r1);clear * - hr1_2 hr1_r2 hne hgr2;omega
   have hg_ne_y1:g≠ y1:=fun h => by
     have hsub_dvd:g ∣ c - y1:=by rw [h];exact Nat.dvd_sub (h ▸ hgc) (dvd_refl y1)
     have hpos:0 < c - y1:=by clear * - hg_lt h;omega
     have hle:=Nat.le_of_dvd hpos hsub_dvd;clear * - hle hy1_ge hcv hg3 h;omega
   have hLc0:Lc.count g=0:=by
     rw [← cons_erase hy1L,count_cons,if_neg hg_ne_y1,add_zero]
     exact count_eq_zero.mpr (fun hm => by have:=hc_min g hm;clear * - this hg_lt;omega)
   rw [count_add,count_add,hLb0,add_zero,Multiset.count_singleton]
   clear * - hLcer_le hLc0;split_ifs <;> omega
 · rw [count_add,count_add,hLb0,add_zero,Multiset.count_singleton,if_neg hgr2,zero_add];exact le_trans hLcer_le hLc_le1

private lemma _aQ {d q s w v r1 r2 y1 c ymax : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hr1_r2:r1≤ r2) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hspB:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v))
   (hLb_ne:Lb≠ 0) (hy1L:y1 ∈ Lc) (hc_er_c:c ∈ Lc.erase c)
   (hc_min : ∀ y ∈ Lc.erase y1,c≤ y)
   (hy1_ge:v - 2≤ y1) (hy1_le:y1≤ c) (hc_ymax:c≤ ymax) (_hymax_v:ymax≤ v)
   (hw_le:w≤ y1+c+1)
   (hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x)
   (hLb_ge_2c : ∀ x ∈ Lb,2 * c - 1≤ x) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by
   rcases hspB with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
   · exact erase_le _ _
   · exact le_trans (erase_le _ _) (erase_le _ _)
 have hLc_le:Lc≤ C.erase v:=by
   rcases hspB with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
   · exact erase_le _ _
   · exact le_rfl
 have hcL:c ∈ Lc:=mem_of_mem_erase hc_er_c;have hcC:c ∈ C.erase v:=mem_of_le hLc_le hcL;have hc2:2≤ c:=hC2 c (mem_of_mem_erase hcC);have hcv:c≤ v:=hvmax c (mem_of_mem_erase hcC)
 have hr1B:r1 ∈ B.erase w:=by rcases hspB with ⟨h,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> exact h
 have hr1_le_c:r1≤ c:=hr1_min c (mem_add.mpr (Or.inr hcC));rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩;have hx0_w:x0≤ w:=hwmax x0 (mem_of_mem_erase (mem_of_le hLb_le hx0));have hw_ge_yv:ymax+v - 1≤ w:=le_trans (hLb_ge_yv x0 hx0) hx0_w;have hw_ge_2c1:2 * c - 1≤ w:=le_trans (hLb_ge_2c x0 hx0) hx0_w
 have hBs:w+r1+((B.erase w).erase r1).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hr1B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 have hM_eq:(C.erase v).erase c+(B.erase w).erase r1={r2}+(Lc.erase c+Lb):=by
   rcases hspB with ⟨_,hr2C,rfl,rfl⟩ | ⟨_,hr2B,_,rfl,rfl⟩
   · have h1:(C.erase v).erase c=r2::ₘ((C.erase v).erase r2).erase c:=by
       rw [erase_comm (C.erase v) r2 c,cons_erase (_y hr2C hcL)]
     rw [h1,singleton_add,cons_add]
   · have h1:(B.erase w).erase r1=r2::ₘ((B.erase w).erase r1).erase r2 :=
       (cons_erase hr2B).symm
     conv_lhs => rw [h1]
     rw [singleton_add,add_cons]
 have hsub:(C.erase v).erase c+(B.erase w).erase r1≤ B.erase w+C.erase v:=by
   rw [add_comm];exact add_le_add (erase_le _ _) (erase_le _ _)
 by_cases hcv_lt:c < v
 ·
   have hcC_mem:c ∈ C:=mem_of_mem_erase hcC
   have hv_er_c:v ∈ C.erase c:=(mem_erase_of_ne (by clear * - hcv_lt;omega)).mpr hvC
   have hne:c - 1≠ w - (v - r1) - 1:=by clear * - hw_ge_yv hc_ymax hcv_lt hr1_2 hr1_le_c;omega
   have hCs:c+v+((C.erase c).erase v).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hcC_mem);have h':=congrArg Multiset.sum (cons_erase hv_er_c);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hcC_mem hr1B hv_er_c
     (by clear * - hr1_le_c hcv_lt;omega) (by clear * - hw_ge_yv hc_ymax hc2 hr1_2 hr1_le_c hcv_lt;omega) hne
   rw [_E (by clear * - hw_ge_yv hc_ymax hcv_lt hr1_2 hr1_le_c;omega)]
   have hsub_eq:w - (v - r1) - 1 - (c - 1)=w+r1 - v - c:=by
     clear * - hw_ge_yv hc_ymax hc2 hr1_2 hr1_le_c hcv_lt;omega
   have hmin_eq:min (c - 1) (w - (v - r1) - 1)=c - 1 :=
     min_eq_left (by clear * - hw_ge_yv hc_ymax hcv_lt hr1_2 hr1_le_c;omega)
   rw [hsub_eq,hmin_eq,erase_comm C c v]
   have hsum2:(w+r1 - v - c)+((C.erase v).erase c+(B.erase w).erase r1).sum =
       2 * (d - (v+1) - (c - 1)):=by
     rw [sum_add,erase_comm C v c];clear * - hBs hCs hw_ge_yv hc_ymax hc2 hr1_2 hr1_le_c hcv_lt;omega
   apply _A (by clear * - hw_ge_yv hc_ymax hcv_lt hr1_2 hr1_le_c;omega)
     (fun a ha => by
       rcases mem_add.mp (mem_of_le hsub ha) with h | h
       · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
       · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
     hsum2
   set g:=((w+r1 - v - c)::ₘ((C.erase v).erase c+(B.erase w).erase r1)).gcd
   have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (by
     rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl hc_er_c)))))
   have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem (by
     rw [hM_eq];exact mem_add.mpr (Or.inl (mem_singleton_self r2))))
   have hg_le:g≤ c:=_D (by clear * - hc2;omega) hgc
   have hg_ne_c:g≠ c:=fun hg_eq => by
     rcases hspB with ⟨_,_,_,_⟩ | ⟨_,_,hdvdC,_,_⟩
     · by_cases hr1c:r1=c
       · exact hndvd (hr1c ▸ hg_eq ▸ hgr2)
       · have hr1_lt_c:r1 < c:=by clear * - hr1_le_c hr1c;omega
         have hx0_dvd:c ∣ x0:=hg_eq ▸ gcd_dvd (mem_cons_of_mem (by
           rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hx0)))))
         have hx0_ge:2 * c≤ x0:=by have:=hLb_ge_yv x0 hx0;clear * - this hc_ymax hcv_lt;omega
         have hx0_eq:x0=2 * c:=by
           by_contra hne'
           have h1:x0=2 * c+1:=by clear * - hx0_ge hx0_w hw_le hy1_le hne';omega
           have h2:=_n (h1 ▸ hx0_dvd) (dvd_refl c) (_aj c);clear * - h2 hc2;omega
         have hv_eq:v=c+1:=by
           have:=hLb_ge_yv x0 hx0;clear * - this hx0_eq hc_ymax hcv_lt;omega
         have hcd:c ∣ w+r1 - v - c:=by
           have h:g ∣ w+r1 - v - c:=gcd_dvd (mem_cons_self _ _)
           rwa [hg_eq] at h
         have hpos:0 < w+r1 - v - c:=by clear * - hw_ge_yv hc_ymax hcv_lt hr1_2 hr1_le_c;omega
         have hlt_c:w+r1 - v - c < c:=by
           clear * - hx0_eq hx0_w hw_le hy1_le hv_eq hr1_lt_c hr1_2;omega
         have hle:=Nat.le_of_dvd hpos hcd;clear * - hle hlt_c;omega
     · exact hndvd (dvd_trans (hdvdC c hcC) (hg_eq ▸ hgr2))
   rw [hM_eq]
   exact _as hr1_2 hr1_r2 hndvd hc2 hcv hy1_ge hy1_le hy1L hc_min hLb_ge_2c
     (by clear * - hg_le hg_ne_c;omega) hgc
 ·
   have hcv_eq:c=v:=by clear * - hcv hcv_lt;omega
   rcases hspB with ⟨_,_,_,_⟩ | ⟨_,_,hdvdC,_,_⟩
   · have hr1_lt_v:r1 < v:=by
       by_contra hge
       have hr1_eq:r1=v:=by clear * - hr1_le_c hcv_eq hge;omega
       have hv_dvd_C:v ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
         by_cases hyv:y=v
         · exact hyv ▸ dvd_refl v
         · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1:=hr1_min y (mem_add.mpr (Or.inr hyer));have h2:=hvmax y hy
           have heq:y=v:=by clear * - h1 h2 hr1_eq;omega
           exact heq ▸ dvd_refl v)
       rw [hCg1] at hv_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hv_dvd_C;clear * - this hv3;omega
     have hv_Cp:v ∈ C.erase v:=hcv_eq ▸ hcC
     have hne:v - 1≠ w - (v - r1) - 1:=by clear * - hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega
     have hCs:v+v+((C.erase v).erase v).sum=d:=by
       have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hv_Cp);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
     apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr1B hv_Cp
       hr1_lt_v (by clear * - hvw hr1_2 hr1_lt_v;omega) hne
     rw [_E (by clear * - hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega)]
     have hsub_eq:w - (v - r1) - 1 - (v - 1)=w+r1 - 2 * v:=by
       clear * - hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega
     have hmin_eq:min (v - 1) (w - (v - r1) - 1)=v - 1 :=
       min_eq_left (by clear * - hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega)
     rw [hsub_eq,hmin_eq]
     have hsum2:(w+r1 - 2 * v)+((C.erase v).erase v+(B.erase w).erase r1).sum =
         2 * (d - (v+1) - (v - 1)):=by
       rw [sum_add];clear * - hBs hCs hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega
     have hM_eq':(C.erase v).erase v+(B.erase w).erase r1={r2}+(Lc.erase v+Lb) :=
       hcv_eq ▸ hM_eq
     have hsub':(C.erase v).erase v+(B.erase w).erase r1≤ B.erase w+C.erase v :=
       hcv_eq ▸ hsub
     apply _A (by clear * - hw_ge_2c1 hcv_eq hr1_2 hr1_lt_v;omega)
       (fun a ha => by
         rcases mem_add.mp (mem_of_le hsub' ha) with h | h
         · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
         · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
       hsum2
     set g:=((w+r1 - 2 * v)::ₘ((C.erase v).erase v+(B.erase w).erase r1)).gcd
     have hgv:g ∣ v:=gcd_dvd (mem_cons_of_mem (by
       rw [hM_eq'];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (hcv_eq ▸ hc_er_c))))))
     have hg_le:g≤ v:=_D (by clear * - hv3;omega) hgv
     have hg_ne_v:g≠ v:=fun hg_eq => by
       have hv_dvd_C:v ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
         by_cases hyv:y=v
         · exact hyv ▸ dvd_refl v
         · have hyer:y ∈ (C.erase v).erase v :=
             (mem_erase_of_ne hyv).mpr ((mem_erase_of_ne hyv).mpr hy)
           exact hg_eq ▸ gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hyer))))
       rw [hCg1] at hv_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hv_dvd_C;clear * - this hv3;omega
     rw [hM_eq']
     have hcnt_lt:=_as hr1_2 hr1_r2 hndvd hc2 hcv hy1_ge hy1_le hy1L hc_min hLb_ge_2c
       (by clear * - hg_le hg_ne_v hcv_eq;omega) (hcv_eq ▸ hgv)
     simpa [hcv_eq] using hcnt_lt
   · have hr1_dvd_C:r1 ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
       by_cases hyv:y=v
       · exact hyv ▸ hcv_eq ▸ hdvdC c hcC
       · exact hdvdC y ((mem_erase_of_ne hyv).mpr hy))
     rw [hCg1] at hr1_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hr1_dvd_C;clear * - this hr1_2;omega

private lemma _b9 {d q s w v r1 r2 y1 c ymax : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (_hvw:v≤ w) (hwmax : ∀ x ∈ B,x≤ w)
   (hr1_2:2≤ r1) (hr1_r2:r1≤ r2) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hspC:(r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hLb_ne:Lb≠ 0) (hy1L:y1 ∈ Lc) (hc_er_c:c ∈ Lc.erase c)
   (hc_min : ∀ y ∈ Lc.erase y1,c≤ y)
   (hy1_ge:v - 2≤ y1) (hy1_le:y1≤ c) (hc_ymax:c≤ ymax) (hymax_v:ymax≤ v)
   (hw_le:w≤ y1+c+1)
   (hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x)
   (hLb_ge_2c : ∀ x ∈ Lb,2 * c - 1≤ x)
   (hcr1_le:c+r1+2≤ w) :
   _k d q s B C:=by
 have hLb_le:Lb≤ B.erase w:=by
   rcases hspC with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
   · exact erase_le _ _
   · exact le_rfl
 have hLc_le:Lc≤ C.erase v:=by
   rcases hspC with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
   · exact erase_le _ _
   · exact le_trans (erase_le _ _) (erase_le _ _)
 have hcL:c ∈ Lc:=mem_of_mem_erase hc_er_c;have hcC:c ∈ C.erase v:=mem_of_le hLc_le hcL;have hc2:2≤ c:=hC2 c (mem_of_mem_erase hcC)
 have hcv:c≤ v:=by clear * - hc_ymax hymax_v;omega
 have hr1C:r1 ∈ C.erase v:=by rcases hspC with ⟨h,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> exact h
 have hr1_er_c:r1 ∈ (C.erase v).erase c:=by
   rcases hspC with ⟨h1,_,_,hLc_eq⟩ | ⟨h1,h2,_,_,hLc_eq⟩
   · exact _y h1 (hLc_eq ▸ hcL)
   · exact _y h1 (mem_of_mem_erase (hLc_eq ▸ hcL))
 have hM_eq:B.erase w+((C.erase v).erase c).erase r1={r2}+(Lc.erase c+Lb):=by
   rcases hspC with ⟨_,hr2B,rfl,rfl⟩ | ⟨_,hr2C,_,rfl,rfl⟩
   · have h1:B.erase w=r2::ₘ(B.erase w).erase r2:=(cons_erase hr2B).symm;rw [erase_comm (C.erase v) c r1]
     conv_lhs => rw [h1]
     rw [singleton_add,cons_add,add_comm ((B.erase w).erase r2)]
   · have h1:((C.erase v).erase c).erase r1=r2::ₘ(((C.erase v).erase r1).erase r2).erase c:=by
       rw [erase_comm (C.erase v) c r1,erase_comm ((C.erase v).erase r1) r2 c];exact (cons_erase (_y hr2C hcL)).symm
     rw [h1,singleton_add,add_cons,add_comm (B.erase w)]
 have hsub:B.erase w+((C.erase v).erase c).erase r1≤ B.erase w+C.erase v :=
   add_le_add le_rfl (le_trans (erase_le _ _) (erase_le _ _))
 have hBs:w+(B.erase w).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum] at h;simp only [sum_cons] at h;exact h
 have hCs:v+c+r1+(((C.erase v).erase c).erase r1).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hcC);have h'':=congrArg Multiset.sum (cons_erase hr1_er_c);rw [hC_sum] at h;simp only [sum_cons] at h h' h'';clear * - h h' h'';omega
 have hlt_v:w - (1+c+r1) < v - 1:=by clear * - hw_le hy1_le hcv hr1_2 hcr1_le;omega
 have hne:w - (1+c+r1)≠ v - 1:=by clear * - hlt_v;omega
 apply _av hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hcC hr1_er_c hcr1_le hne
 rw [_E (by clear * - hlt_v;omega)]
 have hsub_eq:(v - 1) - (w - (1+c+r1))=v+c+r1 - w:=by clear * - hlt_v hcr1_le hv3;omega
 have hmin_eq:min (w - (1+c+r1)) (v - 1)=w - (1+c+r1):=min_eq_left (by clear * - hlt_v;omega)
 rw [hsub_eq,hmin_eq]
 have hsum2:(v+c+r1 - w)+(B.erase w+((C.erase v).erase c).erase r1).sum =
     2 * (d - (1+c+r1) - (w - (1+c+r1))):=by
   rw [sum_add];clear * - hBs hCs hlt_v hcr1_le hv3 hw_le hy1_le hcv hr1_2;omega
 apply _A (by clear * - hlt_v hcr1_le hv3;omega)
   (fun a ha => by
     rcases mem_add.mp (mem_of_le hsub ha) with h | h
     · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
     · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
   hsum2
 set g:=((v+c+r1 - w)::ₘ(B.erase w+((C.erase v).erase c).erase r1)).gcd
 have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (by
   rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl hc_er_c)))))
 have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem (by
   rw [hM_eq];exact mem_add.mpr (Or.inl (mem_singleton_self r2))))
 have hg_le:g≤ c:=_D (by clear * - hc2;omega) hgc
 have hg_ne_c:g≠ c:=fun hg_eq => by
   have hr1_lt_c:r1 < c:=by
     have hle:=hr1_min c (mem_add.mpr (Or.inr hcC));have hne':r1≠ c:=fun h => hndvd (h ▸ hg_eq ▸ hgr2);clear * - hle hne';omega
   rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩
   have hx0_dvd:c ∣ x0:=hg_eq ▸ gcd_dvd (mem_cons_of_mem (by
     rw [hM_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hx0)))))
   have hx0_ge:2 * c - 1≤ x0:=hLb_ge_2c x0 hx0;have hx0_w:x0≤ w:=hwmax x0 (mem_of_mem_erase (mem_of_le hLb_le hx0))
   have hx0_eq:x0=2 * c:=by
     by_contra hne'
     have hor:x0=2 * c - 1∨x0=2 * c+1:=by clear * - hx0_ge hx0_w hw_le hy1_le hne';omega
     rcases hor with rfl | rfl
     · have h1:=_n hx0_dvd (dvd_refl c) (_a9 (by clear * - hc2;omega))
       clear * - h1 hc2;omega
     · have h1:=_n hx0_dvd (dvd_refl c) (_aj c);clear * - h1 hc2;omega
   have hv_le:v≤ c+1:=by
     have h1:=hLb_ge_yv x0 hx0;clear * - h1 hx0_eq hc_ymax;omega
   have hcd:c ∣ v+c+r1 - w:=by
     have h:g ∣ v+c+r1 - w:=gcd_dvd (mem_cons_self _ _)
     rwa [hg_eq] at h
   have hpos:0 < v+c+r1 - w:=by clear * - hlt_v hcr1_le hv3;omega
   have hlt_c:v+c+r1 - w < c:=by
     clear * - hx0_eq hx0_w hw_le hy1_le hcv hv_le hr1_lt_c hcr1_le;omega
   have hle_c:=Nat.le_of_dvd hpos hcd;clear * - hle_c hlt_c;omega
 rw [hM_eq]
 exact _as hr1_2 hr1_r2 hndvd hc2 hcv hy1_ge hy1_le hy1L hc_min hLb_ge_2c
   (by clear * - hg_le hg_ne_c;omega) hgc

private lemma _bE {d q s w v r1 r2 y1 c ymax : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBg1:B.gcd=1) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (_hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hr1_r2:r1≤ r2) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hr1C:r1 ∈ C.erase v) (hr2B:r2 ∈ B.erase w)
   (hLb_eq:Lb=(B.erase w).erase r2) (hLc_eq:Lc=(C.erase v).erase r1)
   (hLb_ne:Lb≠ 0) (hc_er_c:c ∈ Lc.erase c)
   (hy1_le:y1≤ c) (hc_ymax:c≤ ymax) (hymax_v:ymax≤ v)
   (hw_le:w≤ y1+c+1)
   (hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x)
   (hLb_ge_2c : ∀ x ∈ Lb,2 * c - 1≤ x)
   (hcr1_ge:w - 1≤ c+r1)
   (hr2_small:r2 < 2 * c - 1∨(r2=2 * c - 1∧w=2 * c+1)) :
   _k d q s B C:=by
 have hcL:c ∈ Lc:=mem_of_mem_erase hc_er_c;have hcC:c ∈ C.erase v:=mem_of_mem_erase (hLc_eq ▸ hcL);have hc2:2≤ c:=hC2 c (mem_of_mem_erase hcC)
 have hcv:c≤ v:=by clear * - hc_ymax hymax_v;omega
 have hr1_le_c:r1≤ c:=hr1_min c (mem_add.mpr (Or.inr hcC));have hr1_ne_r2:r1≠ r2:=fun h => hndvd (h ▸ dvd_refl r1);rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩;have hx0_w:x0≤ w:=hwmax x0 (mem_of_mem_erase (mem_of_mem_erase (hLb_eq ▸ hx0)));have hw_ge_yv:ymax+v - 1≤ w:=le_trans (hLb_ge_yv x0 hx0) hx0_w;have hw_ge_2c1:2 * c - 1≤ w:=le_trans (hLb_ge_2c x0 hx0) hx0_w
 have hvw_lt:v < w:=by clear * - hw_ge_yv hc_ymax hc2;omega
 have hc_lt_v_of_r1c:r1=c→ c < v:=fun hr1c => by
   by_contra hge
   have hcv_eq:c=v:=by clear * - hcv hge;omega
   have hc_dvd_C:c ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
     by_cases hyv:y=v
     · exact hyv ▸ hcv_eq ▸ dvd_refl c
     · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1:=hr1_min y (mem_add.mpr (Or.inr hyer));have h2:=hvmax y hy
       have heq:y=c:=by clear * - h1 h2 hr1c hcv_eq;omega
       exact heq ▸ dvd_refl c)
   rw [hCg1] at hc_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_C;clear * - this hc2;omega
 have hBs:w+r2+((B.erase w).erase r2).sum=d:=by
   have h:=congrArg Multiset.sum (cons_erase hwB);have h':=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
 by_cases hr2_lt_c:r2 < c
 ·
   have hr1_eq:r1=c - 2:=by clear * - hr1_r2 hr1_ne_r2 hr2_lt_c hcr1_ge hw_ge_2c1;omega
   have hr2_eq:r2=c - 1:=by clear * - hr1_r2 hr1_ne_r2 hr2_lt_c hr1_eq;omega
   have hw_eq:w=2 * c - 1:=by clear * - hcr1_ge hr1_eq hw_ge_2c1 hr1_2;omega
   have hv_eq:v=c:=by clear * - hw_ge_yv hc_ymax hcv hw_eq hc2;omega
   have hx0_eq:x0=2 * c - 1:=by
     have h1:=hLb_ge_2c x0 hx0;clear * - h1 hx0_w hw_eq;omega
   have hc4:4≤ c:=by clear * - hr1_eq hr1_2;omega
   have hCs:v+c+((C.erase v).erase c).sum=d:=by
     have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hcC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
   have hne:v - 1≠ w - (c - r2) - 1:=by clear * - hw_eq hv_eq hr2_eq hc4;omega
   apply _M hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hcC
     hr2_lt_c (by clear * - hw_eq hr2_eq hc4;omega) hne
   rw [_E (by clear * - hw_eq hv_eq hr2_eq hc4;omega)]
   have hsub_eq:w - (c - r2) - 1 - (v - 1)=c - 2:=by clear * - hw_eq hv_eq hr2_eq hc4;omega
   have hmin_eq:min (v - 1) (w - (c - r2) - 1)=v - 1 :=
     min_eq_left (by clear * - hw_eq hv_eq hr2_eq hc4;omega)
   rw [hsub_eq,hmin_eq]
   have hsum2:(c - 2)+((C.erase v).erase c+(B.erase w).erase r2).sum =
       2 * (d - (c+1) - (v - 1)):=by
     rw [sum_add];clear * - hBs hCs hw_eq hv_eq hr2_eq hc4;omega
   apply _N (by clear * - hc4;omega)
     (fun a ha => by
       rcases mem_add.mp ha with h | h
       · exact hC2 a (mem_of_mem_erase (mem_of_mem_erase h))
       · exact hB2 a (mem_of_mem_erase (mem_of_mem_erase h)))
     hsum2
   set g:=((c - 2)::ₘ((C.erase v).erase c+(B.erase w).erase r2)).gcd
   have hc_in:c ∈ (C.erase v).erase c:=by
     have h1:c ∈ ((C.erase v).erase r1).erase c:=hLc_eq ▸ hc_er_c;rw [erase_comm] at h1;exact mem_of_mem_erase h1
   have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hc_in)))
   have hg2c1:g ∣ 2 * c - 1:=gcd_dvd (mem_cons_of_mem
     (mem_add.mpr (Or.inr (hx0_eq ▸ hLb_eq ▸ hx0))))
   exact _n hg2c1 hgc (_a9 (by clear * - hc4;omega))
 · by_cases hr2_eq_c:r2=c
   ·
     have hr1_lt_c:r1 < c:=by clear * - hr1_le_c hr1_ne_r2 hr2_eq_c;omega
     have hle_v:r2 - r1+2≤ v:=by
       have h1:c - r1≤ 2:=by clear * - hcr1_ge hw_ge_2c1;omega
       by_cases h2:c - r1=2
       · have hc4:4≤ c:=by clear * - h2 hr1_2;omega
         clear * - h2 hr2_eq_c hcv hc4;omega
       · clear * - h1 h2 hr2_eq_c hv3;omega
     have hne:w - 1≠ v - (r2 - r1) - 1:=by clear * - hvw_lt hr1_lt_c hr2_eq_c hle_v;omega
     have hCs:v+r1+((C.erase v).erase r1).sum=d:=by
       have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
     apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hr1C
       (by clear * - hr1_lt_c hr2_eq_c;omega) hle_v hne
     rw [_q (by clear * - hvw_lt hr1_lt_c hr2_eq_c hle_v;omega)]
     have hsub_eq:w - 1 - (v - (r2 - r1) - 1)=w - v+(c - r1):=by
       clear * - hvw_lt hr1_lt_c hr2_eq_c hle_v;omega
     have hmin_eq:min (w - 1) (v - (r2 - r1) - 1)=v - (r2 - r1) - 1 :=
       min_eq_right (by clear * - hvw_lt hr1_lt_c hr2_eq_c hle_v;omega)
     rw [hsub_eq,hmin_eq]
     have hsum2:(w - v+(c - r1))+((B.erase w).erase r2+(C.erase v).erase r1).sum =
         2 * (d - (r2+1) - (v - (r2 - r1) - 1)):=by
       rw [sum_add];clear * - hBs hCs hvw_lt hr1_lt_c hr2_eq_c hle_v;omega
     apply _N (by clear * - hvw_lt hr1_lt_c;omega)
       (fun a ha => by
         rcases mem_add.mp ha with h | h
         · exact hB2 a (mem_of_mem_erase (mem_of_mem_erase h))
         · exact hC2 a (mem_of_mem_erase (mem_of_mem_erase h)))
       hsum2
     set g:=((w - v+(c - r1))::ₘ((B.erase w).erase r2+(C.erase v).erase r1)).gcd;have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (hLc_eq ▸ hcL))))
     by_cases hw1:w=2 * c - 1
     · have hx0_eq:x0=2 * c - 1:=by
         have h1:=hLb_ge_2c x0 hx0;clear * - h1 hx0_w hw1;omega
       have hg2c1:g ∣ 2 * c - 1:=gcd_dvd (mem_cons_of_mem
         (mem_add.mpr (Or.inl (hx0_eq ▸ hLb_eq ▸ hx0))))
       exact _n hg2c1 hgc (_a9 (by clear * - hc2;omega))
     · have hw_eq:w=2 * c:=by clear * - hcr1_ge hr1_lt_c hw_ge_2c1 hw1;omega
       have hr1_eq:r1=c - 1:=by clear * - hcr1_ge hw_eq hr1_lt_c;omega
       by_cases hvc:v=c
       · have hdeq:w - v+(c - r1)=c+1:=by clear * - hw_eq hvc hr1_eq hc2;omega
         have hgd:g ∣ c+1:=hdeq ▸ gcd_dvd (mem_cons_self _ _);exact _n hgd hgc (_aO c)
       ·
         have hv_eq:v=c+1:=by clear * - hw_ge_yv hc_ymax hcv hw_eq hvc;omega
         have hc_dvd_B:c ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
           by_cases hxw:x=w
           · exact hxw ▸ hw_eq ▸ dvd_mul_left c 2
           · have hxer:x ∈ B.erase w:=(mem_erase_of_ne hxw).mpr hx
             by_cases hxr2:x=r2
             · exact hxr2 ▸ hr2_eq_c ▸ dvd_refl c
             · have hxLb:x ∈ Lb:=hLb_eq ▸ (mem_erase_of_ne hxr2).mpr hxer;have h1:=hLb_ge_yv x hxLb;have h2:=hwmax x hx
               have hxeq:x=2 * c:=by clear * - h1 h2 hc_ymax hv_eq hw_eq;omega
               exact hxeq ▸ dvd_mul_left c 2)
         rw [hBg1] at hc_dvd_B;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_B;clear * - this hc2;omega
   ·
     have hc_lt_r2:c < r2:=by clear * - hr2_lt_c hr2_eq_c;omega
     have hle_v:r2 - c+2≤ v:=by
       rcases hr2_small with h1 | ⟨h1,h2⟩
       · clear * - h1 hcv hc_lt_r2;omega
       · have hr1c:r1=c:=by clear * - hcr1_ge h2 hr1_le_c;omega
         have hcv_lt:=hc_lt_v_of_r1c hr1c;clear * - h1 hcv_lt hc_lt_r2;omega
     have hne:w - 1≠ v - (r2 - c) - 1:=by clear * - hvw_lt hc_lt_r2 hle_v;omega
     have hCs:v+c+((C.erase v).erase c).sum=d:=by
       have h:=congrArg Multiset.sum (cons_erase hvC);have h':=congrArg Multiset.sum (cons_erase hcC);rw [hC_sum] at h;simp only [sum_cons] at h h';clear * - h h';omega
     set diff:=w - v+(r2 - c);set M:=(B.erase w).erase r2+(C.erase v).erase c
     have hM_eq:M=Lb+(r1::ₘLc.erase c):=by
       dsimp only [M]
       have h1:(C.erase v).erase c=r1::ₘLc.erase c:=by
         rw [hLc_eq,erase_comm (C.erase v) r1 c,cons_erase (_y hr1C (hLc_eq ▸ hcL))]
       rw [← hLb_eq,h1]
     have hsub:M≤ B.erase w+C.erase v :=
       add_le_add (erase_le _ _) (erase_le _ _)
     set g:=(diff::ₘM).gcd
     by_cases hcnt:M.count g≤ 1
     · apply _U hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hr2B hcC
         hc_lt_r2 hle_v hne
       rw [_q (by clear * - hvw_lt hc_lt_r2 hle_v;omega)]
       have hsub_eq:w - 1 - (v - (r2 - c) - 1)=diff:=by
         dsimp only [diff];clear * - hvw_lt hc_lt_r2 hle_v;omega
       have hmin_eq:min (w - 1) (v - (r2 - c) - 1)=v - (r2 - c) - 1 :=
         min_eq_right (by clear * - hvw_lt hc_lt_r2 hle_v;omega)
       rw [hsub_eq,hmin_eq]
       have hsum2:diff+M.sum=2 * (d - (r2+1) - (v - (r2 - c) - 1)):=by
         dsimp only [M,diff];rw [sum_add];clear * - hBs hCs hvw_lt hc_lt_r2 hle_v;omega
       exact _A (by dsimp only [diff];clear * - hvw_lt hc_lt_r2;omega)
         (fun a ha => by
           rcases mem_add.mp (mem_of_le hsub ha) with h | h
           · have:=hB2 a (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 a (mem_of_mem_erase h);clear * - this;omega)
         hsum2 hcnt
     ·
       have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (by
         rw [hM_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem hc_er_c))))
       have hgr1:g ∣ r1:=gcd_dvd (mem_cons_of_mem (by
         rw [hM_eq];exact mem_add.mpr (Or.inr (mem_cons_self _ _))))
       have hg_ne1:g≠ 1:=fun hg1 => by
         have hnot:1 ∉ M:=fun hm => by
           rcases mem_add.mp (mem_of_le hsub hm) with h | h
           · have:=hB2 1 (mem_of_mem_erase h);clear * - this;omega
           · have:=hC2 1 (mem_of_mem_erase h);clear * - this;omega
         exact hcnt (by rw [hg1,count_eq_zero.mpr hnot];exact Nat.zero_le 1)
       have hr1_eq_c:r1=c:=by
         by_contra hne'
         have hlt:r1 < c:=by clear * - hr1_le_c hne';omega
         by_cases h1:r1=c - 1
         · exact hg_ne1 (_n (h1 ▸ hgr1) hgc (_aN (by clear * - hc2;omega)))
         · have hw1:w=2 * c - 1:=by clear * - hcr1_ge hw_ge_2c1 hlt h1;omega
           have hx0_eq:x0=2 * c - 1:=by have h2:=hLb_ge_2c x0 hx0;clear * - h2 hx0_w hw1;omega
           have hg2c1:g ∣ 2 * c - 1:=gcd_dvd (mem_cons_of_mem (by
             rw [hM_eq];exact mem_add.mpr (Or.inl (hx0_eq ▸ hx0))))
           exact hg_ne1 (_n hg2c1 hgc (_a9 (by clear * - hc2;omega)))
       have hg_eq_c:g=c:=by
         have hle:=_D (by clear * - hc2;omega) hgc
         have hmem:g ∈ M:=one_le_count_iff_mem.mp (by clear * - hcnt;omega)
         have hge:=hr1_min g (mem_of_le hsub hmem);clear * - hle hge hr1_eq_c;omega
       have hcv_lt:c < v:=hc_lt_v_of_r1c hr1_eq_c
       have hLb_all : ∀ x ∈ Lb,x=2 * c:=fun x hx => by
         have hxd:c ∣ x:=hg_eq_c ▸ gcd_dvd (mem_cons_of_mem (by
           rw [hM_eq];exact mem_add.mpr (Or.inl hx)))
         have hx_ge:2 * c≤ x:=by have:=hLb_ge_yv x hx;clear * - this hc_ymax hcv_lt;omega
         have hx_w:=hwmax x (mem_of_mem_erase (mem_of_mem_erase (hLb_eq ▸ hx)))
         by_contra hne'
         have hx_eq:x=2 * c+1:=by clear * - hx_ge hx_w hw_le hy1_le hne';omega
         have h1:=_n (hx_eq ▸ hxd) (dvd_refl c) (_aj c);clear * - h1 hc2;omega
       have hx0_eq:x0=2 * c:=hLb_all x0 hx0
       have hv_eq:v=c+1:=by
         have:=hLb_ge_yv x0 hx0;clear * - this hx0_eq hc_ymax hcv_lt;omega
       have hcdiff:c ∣ diff:=hg_eq_c ▸ gcd_dvd (mem_cons_self _ _)
       have hw_eq:w=2 * c:=by
         by_contra hne'
         have hw1:w=2 * c+1:=by clear * - hx0_eq hx0_w hw_le hy1_le hne';omega
         have hdeq:diff=r2:=by dsimp only [diff];clear * - hw1 hv_eq hc_lt_r2;omega
         exact hndvd (hr1_eq_c ▸ hdeq ▸ hcdiff)
       have hr2_lt_2c1:r2 < 2 * c - 1:=by
         rcases hr2_small with h1 | ⟨_,h2⟩
         · exact h1
         · clear * - hw_eq h2;omega
       have hr2_eq:r2=c+1:=by
         have hdeq:diff=r2 - 1:=by dsimp only [diff];clear * - hw_eq hv_eq hc_lt_r2 hc2;omega
         rw [hdeq] at hcdiff;rcases hcdiff with ⟨k,hk⟩
         have hk1:k=1:=by
           have hk_pos:1≤ k:=by
             by_contra h0;have hk0:k=0:=by omega
             rw [hk0,mul_zero] at hk;clear * - hk hc_lt_r2 hc2;omega
           have hk_lt2:k < 2:=by
             by_contra hge
             have:2 * c≤ c * k:=by
               rw [mul_comm c k];exact Nat.mul_le_mul_right c (by clear * - hge;omega)
             clear * - hk this hr2_lt_2c1;omega
           clear * - hk_pos hk_lt2;omega
         rw [hk1,mul_one] at hk;clear * - hk hc_lt_r2 hc2;omega
       have hLc_all : ∀ y ∈ Lc,y=c:=fun y hy => by
         by_cases hyc:y=c
         · exact hyc
         · have hy_er:y ∈ Lc.erase c:=(mem_erase_of_ne hyc).mpr hy
           have hyd:c ∣ y:=hg_eq_c ▸ gcd_dvd (mem_cons_of_mem (by
             rw [hM_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem hy_er))))
           have hy_ge:=hr1_min y (mem_add.mpr (Or.inr (mem_of_mem_erase (hLc_eq ▸ hy))));have hy_v:=hvmax y (mem_of_mem_erase (mem_of_mem_erase (hLc_eq ▸ hy)))
           have hy_cp1:y=c+1:=by clear * - hy_ge hy_v hr1_eq_c hv_eq hyc;omega
           have h1:=_n (hy_cp1 ▸ hyd) (dvd_refl c) (_aO c);clear * - h1 hc2;omega

       have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(c+1)::ₘLb.erase (2 * c):=by
         have h1:Lb=(2 * c)::ₘLb.erase (2 * c):=(cons_erase (hx0_eq ▸ hx0)).symm
         calc B=w::ₘr2::ₘLb:=by rw [hLb_eq,cons_erase hr2B,cons_erase hwB]
           _=(2 * c)::ₘ(c+1)::ₘ(2 * c)::ₘLb.erase (2 * c):=by
               rw [hw_eq,hr2_eq];conv_lhs => rw [h1]
           _=(2 * c)::ₘ(2 * c)::ₘ(c+1)::ₘLb.erase (2 * c):=by rw [cons_swap (c+1) (2 * c)]
       set m:=Lc.card+1;have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
       have hB_s:d=(Lb.card+1) * (2 * c)+(c+1):=by
         have h1:=congrArg Multiset.sum (cons_erase hwB);have h2:=congrArg Multiset.sum (cons_erase hr2B);rw [hB_sum] at h1;rw [← hLb_eq,_d hLb_all] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2
         have:2 * c+Lb.card * (2 * c)=(Lb.card+1) * (2 * c):=by ring
         clear * - h1 h2 hw_eq hr2_eq this;omega
       have hC_s:d=(c+1)+m * c:=by
         have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2
         have:c+Lc.card * c=m * c:=by dsimp only [m];ring
         clear * - h1 h2 hv_eq hr1_eq_c this;omega
       have hLb_card2:2≤ Lb.card:=by
         have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr2B;rw [← hLb_eq] at c2;clear * - hB4 c1 c2;omega
       have hm6:6≤ m:=by
         have hmul:6 * c≤ m * c:=by
           have h1:3 * (2 * c)≤ (Lb.card+1) * (2 * c):=Nat.mul_le_mul_right _ (by clear * - hLb_card2;omega)
           have h2:3 * (2 * c)=6 * c:=by ring
           clear * - hB_s hC_s h1 h2;omega
         exact Nat.le_of_mul_le_mul_right hmul (by clear * - hc2;omega)
       set C_t:=(c+1)::ₘMultiset.replicate (m - 5) c
       have hC_eq:C=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
         have hrep:Multiset.replicate m c =
             c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by
           rw [← replicate_add]
           have hadd:(1+1+0)+(m - 5)+3=m:=by clear * - hm6;omega
           conv_lhs => rw [← hadd]
           simp only [replicate_succ]
         calc C=(c+1)::ₘc::ₘLc:=by rw [← hv_eq,← hr1_eq_c,hLc_eq,cons_erase hr1C,cons_erase hvC]
           _=(c+1)::ₘMultiset.replicate m c:=by
               dsimp only [m];rw [replicate_succ];conv_lhs => rw [hLc_rep]
           _=(c+1)::ₘc::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by rw [hrep]
           _=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
             dsimp only [C_t];simp only [add_cons];rw [cons_swap (c+1) c,cons_swap (c+1) c,cons_swap (c+1) c]
       exact _be hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring) (by ring)
         hB_eq hC_eq cons_ne_zero

private lemma _b8 {d q s v r1 r2 y1 c ymax : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBg1:B.gcd=1) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card)
   (hwB:2 * c ∈ B) (hvC:v ∈ C) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hr1_min : ∀ a ∈ B.erase (2 * c)+C.erase v,r1≤ a)
   (hspC:(r1 ∈ C.erase v∧r2 ∈ B.erase (2 * c)∧Lb=(B.erase (2 * c)).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase (2 * c),r1 ∣ x) ∧
       Lb=B.erase (2 * c)∧Lc=((C.erase v).erase r1).erase r2))
   (hLb_ne:Lb≠ 0) (hy1L:y1 ∈ Lc) (hc_er_c:c ∈ Lc.erase c)
   (hc_min : ∀ y ∈ Lc.erase y1,c≤ y) (hymax_max : ∀ y ∈ Lc,y≤ ymax)
   (hc_ymax:c≤ ymax) (hymax_v:ymax≤ v)
   (hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x)
   (hB_sub : ∀ x ∈ B,x=2 * c - 1∨x=2 * c)
   (hr1_ge:c - 1≤ r1) :
   _k d q s B C:=by
 have hLc_le:Lc≤ C.erase v:=by
   rcases hspC with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
   · exact erase_le _ _
   · exact le_trans (erase_le _ _) (erase_le _ _)
 have hcL:c ∈ Lc:=mem_of_mem_erase hc_er_c;have hcC:c ∈ C.erase v:=mem_of_le hLc_le hcL;have hc2:2≤ c:=hC2 c (mem_of_mem_erase hcC)
 have hcv:c≤ v:=by clear * - hc_ymax hymax_v;omega
 have hr1_le_c:r1≤ c:=hr1_min c (mem_add.mpr (Or.inr hcC))
 have hB_has_2c1:2 * c - 1 ∈ B:=by
   rcases _B (k:=2 * c) (by clear * - hc2;omega) hBg1 with ⟨x,hxB,hnd⟩
   rcases hB_sub x hxB with rfl | rfl
   · exact hxB
   · exact absurd (dvd_refl _) hnd
 rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩
 have hx0_le:x0≤ 2 * c:=by
   have hLb_le:Lb≤ B.erase (2 * c):=by
     rcases hspC with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
     · exact erase_le _ _
     · exact le_rfl
   rcases hB_sub x0 (mem_of_mem_erase (mem_of_le hLb_le hx0)) with h | h <;>
     (clear * - h;omega)
 have hv_le:v≤ c+1:=by
   have:=hLb_ge_yv x0 hx0;clear * - this hx0_le hc_ymax;omega
 have h_not_sameC : ∀ (hr1_dvd_B : ∀ x ∈ B.erase (2 * c),r1 ∣ x),False:=fun hdvdB => by
   have hmem:2 * c - 1 ∈ B.erase (2 * c) :=
     (mem_erase_of_ne (by clear * - hc2;omega)).mpr hB_has_2c1
   have hd:=hdvdB (2 * c - 1) hmem
   by_cases hr1c:r1=c
   · have h1:=_n (hr1c ▸ hd) (dvd_refl c) (_a9 (by clear * - hc2;omega))
     clear * - h1 hc2;omega
   · have hr1_eq:r1=c - 1:=by clear * - hr1_ge hr1_le_c hr1c;omega
     have h1:2 * c - 1=2 * (c - 1)+1:=by clear * - hc2;omega
     have hd':c - 1 ∣ 2 * c - 1:=by rwa [← hr1_eq]
     have h2:c - 1 ∣ 1:=by
       have hsub:(2 * c - 1) - 2 * (c - 1)=1:=by clear * - h1;omega
       conv_rhs => rw [← hsub]
       exact Nat.dvd_sub hd' (dvd_mul_left (c - 1) 2)
     have:=Nat.le_of_dvd Nat.one_pos h2;clear * - this hr1_eq hr1_2;omega
 rcases hspC with ⟨hr1C,hr2B,hLb_eq,hLc_eq⟩ | ⟨_,_,hdvdB,_,_⟩
 ·
   set a:=B.count (2 * c);set b:=B.count (2 * c - 1)
   have hB_two:B=Multiset.replicate a (2 * c)+Multiset.replicate b (2 * c - 1) :=
     _aR (by clear * - hc2;omega) (fun x hx => (hB_sub x hx).symm)
   have hab_card:a+b=B.card:=by
     have h:=congrArg Multiset.card hB_two;simp only [card_add,card_replicate] at h;exact h.symm
   have hab_sum:a * (2 * c)+b * (2 * c - 1)=d:=by
     have h:=congrArg Multiset.sum hB_two;rw [hB_sum] at h;simp only [sum_add,sum_replicate,smul_eq_mul] at h;exact h.symm
   have ha1:1≤ a:=one_le_count_iff_mem.mpr hwB;have hb1:1≤ b:=one_le_count_iff_mem.mpr hB_has_2c1
   by_cases hv_cp1:v=c+1
   ·
     have hLb_all : ∀ x ∈ Lb,x=2 * c:=fun x hx => by
       have h1:=hLb_ge_yv x hx;have h2:=hB_sub x (mem_of_mem_erase (mem_of_mem_erase (hLb_eq ▸ hx)));clear * - h1 h2 hc_ymax hv_cp1;omega
     have hymax_eq:ymax=c:=by
       have h1:=hLb_ge_yv x0 hx0;clear * - h1 hx0_le hc_ymax hv_cp1;omega
     have hLb_cnt:Lb.card=B.card - 2:=by
       have c1:=card_erase_add_one hwB;have c2:=card_erase_add_one hr2B;rw [← hLb_eq] at c2;clear * - hB4 c1 c2;omega
     have hb_eq1:b=1:=by
       have hnot_Lb:2 * c - 1 ∉ Lb:=fun hm => by
         have:=hLb_all (2 * c - 1) hm;clear * - this hc2;omega
       have hB_cons:B=(2 * c)::ₘr2::ₘLb:=by
         rw [hLb_eq,cons_erase hr2B,cons_erase hwB]
       have hcnt:=congrArg (Multiset.count (2 * c - 1)) hB_cons
       rw [Multiset.count_cons_of_ne (by clear * - hc2;omega),count_cons,
         count_eq_zero.mpr hnot_Lb,zero_add] at hcnt
       dsimp only [b] at hb1 ⊢;rw [hcnt] at hb1 ⊢;clear * - hb1;split_ifs at hb1 ⊢ <;> omega
     have ha3:3≤ a:=by clear * - hab_card hB4 hb_eq1;omega
     have hd_ge:8 * c - 1≤ d:=by
       have h1:3 * (2 * c)≤ a * (2 * c):=Nat.mul_le_mul_right _ ha3;rw [hb_eq1,one_mul] at hab_sum;clear * - hab_sum h1 hc2;omega
     by_cases hr1c:r1=c
     ·
       have hLc_all : ∀ y ∈ Lc,y=c:=fun y hy => by
         have h1:=hr1_min y (mem_add.mpr (Or.inr (mem_of_mem_erase (hLc_eq ▸ hy))));have h2:=hymax_max y hy;clear * - h1 h2 hr1c hymax_eq;omega
       set m:=Lc.card+1;have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all
       have hC_s:d=(c+1)+m * c:=by
         have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2
         have:c+Lc.card * c=m * c:=by dsimp only [m];ring
         clear * - h1 h2 hv_cp1 hr1c this;omega
       have hm6:6≤ m:=by
         have hmul:5 * c < m * c:=by clear * - hd_ge hC_s hc2;omega
         exact Nat.lt_of_mul_lt_mul_right hmul
       set B_t:=Multiset.replicate (a - 2) (2 * c)
       have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(2 * c - 1)::ₘB_t:=by
         have ha_eq:a - 2+2=a:=by clear * - ha3;omega
         rw [hB_two,hb_eq1,replicate_one,← ha_eq];simp only [replicate_succ,cons_add];dsimp only [B_t];rw [_v]
       set C_t:=(c+1)::ₘMultiset.replicate (m - 5) c
       have hC_eq:C=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
         have hrep:Multiset.replicate m c =
             c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by
           rw [← replicate_add]
           have hadd:(1+1+0)+(m - 5)+3=m:=by clear * - hm6;omega
           conv_lhs => rw [← hadd];simp only [replicate_succ]
         calc C=(c+1)::ₘc::ₘLc:=by rw [← hv_cp1,← hr1c,hLc_eq,cons_erase hr1C,cons_erase hvC]
           _=(c+1)::ₘMultiset.replicate m c:=by
               dsimp only [m];rw [replicate_succ];conv_lhs => rw [hLc_rep]
           _=(c+1)::ₘc::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by rw [hrep]
           _=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
             dsimp only [C_t];simp only [add_cons];rw [cons_swap (c+1) c,cons_swap (c+1) c,cons_swap (c+1) c]
       apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
         (by clear * - hc2;omega) hB_eq hC_eq cons_ne_zero
       have hsum2:(2 * c - 1 - (c+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
         have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢;clear * - hBs' hCs' hc2;omega
       apply _N (by clear * - hc2;omega)
         (fun x hx => by
           rcases mem_add.mp hx with h | h
           · exact hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem h)))
           · exact hC2 x (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr h))))))
         hsum2
       set g:=((2 * c - 1 - (c+0 * c))::ₘ(B_t+C_t)).gcd
       have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hm6;omega,rfl⟩)))))
       have hgcp1:g ∣ c+1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))));exact _n hgcp1 hgc (_aO c)
     ·
       have hr1_eq:r1=c - 1:=by clear * - hr1_ge hr1_le_c hr1c;omega
       have hLc_er_all : ∀ y ∈ Lc.erase y1,y=c:=fun y hy => by
         have h1:=hc_min y hy;have h2:=hymax_max y (mem_of_mem_erase hy);clear * - h1 h2 hymax_eq;omega
       set m:=(Lc.erase y1).card;have hLc_er_rep:Lc.erase y1=Multiset.replicate m c:=_d hLc_er_all
       have hy1_le_c:y1≤ c:=by have:=hymax_max y1 hy1L;clear * - this hymax_eq;omega
       have hC_s:d≤ (m+3) * c:=by
         have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);have h3:=congrArg Multiset.sum (cons_erase hy1L);rw [hC_sum] at h1;rw [← hLc_eq] at h2;rw [hLc_er_rep] at h3;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2 h3
         have:(m+3) * c=3 * c+m * c:=by ring
         clear * - h1 h2 h3 hv_cp1 hr1_eq hy1_le_c this hc2;omega
       have hm5:5≤ m:=by
         have hmul:4 * c < m * c:=by
           have:(m+3) * c=m * c+3 * c:=by ring
           clear * - hd_ge hC_s this hc2;omega
         exact Nat.lt_of_mul_lt_mul_right hmul
       set B_t:=(2 * c - 1)::ₘMultiset.replicate (a - 3) (2 * c)
       have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(2 * c)::ₘB_t:=by
         have ha_eq:a - 3+3=a:=by clear * - ha3;omega
         rw [hB_two,hb_eq1,replicate_one,← ha_eq];simp only [replicate_succ,cons_add];dsimp only [B_t];rw [_v]
       set C_t:=(c+1)::ₘy1::ₘMultiset.replicate (m - 5) c
       have hC_eq:C=c::ₘc::ₘ(c - 1)::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
         have hrep:Multiset.replicate m c =
             c::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 5) c):=by
           rw [← replicate_add]
           have hadd:(1+1+1)+(m - 5)+2=m:=by clear * - hm5;omega
           conv_lhs => rw [← hadd];simp only [replicate_succ]
         calc C=(c+1)::ₘ(c - 1)::ₘy1::ₘLc.erase y1:=by
               rw [← hv_cp1,← hr1_eq,cons_erase hy1L,hLc_eq,cons_erase hr1C,cons_erase hvC]
           _=(c+1)::ₘ(c - 1)::ₘy1::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 5) c):=by
               rw [hLc_er_rep,hrep]
           _=c::ₘc::ₘ(c - 1)::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
             dsimp only [C_t];simp only [add_cons]
             rw [cons_swap y1 c,cons_swap y1 c,
               cons_swap (c - 1) c,cons_swap (c - 1) c,
               cons_swap (c+1) c,cons_swap (c+1) c,
               cons_swap (c+1) (c - 1)]
       exact _be hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
         (by clear * - hc2;omega) hB_eq hC_eq cons_ne_zero
   ·
     have hvc:v=c:=by clear * - hcv hv_le hv_cp1;omega
     have hr1_eq:r1=c - 1:=by
       by_contra hne'
       have hr1c:r1=c:=by clear * - hr1_ge hr1_le_c hne';omega
       have hc_dvd_C:c ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
         by_cases hyv:y=v
         · exact hyv ▸ hvc ▸ dvd_refl c
         · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1:=hr1_min y (mem_add.mpr (Or.inr hyer));have h2:=hvmax y hy
           have heq:y=c:=by clear * - h1 h2 hr1c hvc;omega
           exact heq ▸ dvd_refl c)
       rw [hCg1] at hc_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_C;clear * - this hc2;omega
     have hc3:3≤ c:=by clear * - hr1_eq hr1_2;omega
     have hLc_er_all : ∀ y ∈ Lc.erase y1,y=c:=fun y hy => by
       have h1:=hc_min y hy;have h2:=hvmax y (mem_of_mem_erase (mem_of_le hLc_le (mem_of_mem_erase hy)));clear * - h1 h2 hvc;omega
     set m:=(Lc.erase y1).card+1
     have hLc_er_rep:Lc.erase y1=Multiset.replicate (Lc.erase y1).card c :=
       _d hLc_er_all
     have hy1_le_c:y1≤ c:=by
       have:=hvmax y1 (mem_of_mem_erase (mem_of_le hLc_le hy1L));clear * - this hvc;omega
     have hd_ge:8 * c - 3≤ d:=by
       have h1:1 * (2 * c)+3 * (2 * c - 1)≤ a * (2 * c)+b * (2 * c - 1):=by
         have ha_m:2 * c≤ a * (2 * c):=by
           have:=Nat.mul_le_mul_right (2 * c) ha1;rwa [one_mul] at this
         have:3≤ (a - 1)+b:=by clear * - hab_card hB4 ha1;omega
         have:3 * (2 * c - 1)≤ (a - 1) * (2 * c)+b * (2 * c - 1):=by
           have hle1:(a - 1) * (2 * c - 1)≤ (a - 1) * (2 * c):=Nat.mul_le_mul_left _ (by omega)
           have hle2:3 * (2 * c - 1)≤ ((a - 1)+b) * (2 * c - 1):=Nat.mul_le_mul_right _ this
           have hadd:((a - 1)+b) * (2 * c - 1)=(a - 1) * (2 * c - 1)+b * (2 * c - 1):=by ring
           clear * - hle1 hle2 hadd;omega
         have hsplit:a * (2 * c)=2 * c+(a - 1) * (2 * c):=by
           have ha_e:a=1+(a - 1):=by clear * - ha1;omega
           calc a * (2 * c)=(1+(a - 1)) * (2 * c):=by rw [← ha_e]
             _=2 * c+(a - 1) * (2 * c):=by ring
         clear * - this hsplit;omega
       clear * - hab_sum h1 hc3;omega
     have hC_s:d≤ (m+2) * c - 1:=by
       have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);have h3:=congrArg Multiset.sum (cons_erase hy1L);rw [hC_sum] at h1;rw [← hLc_eq] at h2;rw [hLc_er_rep] at h3;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2 h3
       have hm_eq:c+(Lc.erase y1).card * c=m * c:=by dsimp only [m];ring
       have:(m+2) * c=m * c+2 * c:=by ring
       clear * - h1 h2 h3 hvc hr1_eq hy1_le_c hm_eq this hc3;omega
     have hm6:6≤ m:=by
       have hmul:5 * c < m * c:=by
         have:(m+2) * c=m * c+2 * c:=by ring
         clear * - hd_ge hC_s this hc3;omega
       exact Nat.lt_of_mul_lt_mul_right hmul
     by_cases ha2:2≤ a
     ·
       set B_t:=Multiset.replicate (a - 2) (2 * c)+Multiset.replicate (b - 1) (2 * c - 1)
       have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(2 * c - 1)::ₘB_t:=by
         have ha_eq:a - 2+2=a:=by clear * - ha2;omega
         have hb_eq:b - 1+1=b:=by clear * - hb1;omega
         rw [hB_two,← ha_eq,← hb_eq];simp only [replicate_succ,cons_add,add_cons];dsimp only [B_t];rw [cons_swap (2 * c - 1) (2 * c),cons_swap (2 * c - 1) (2 * c)]
       set C_t:=(c - 1)::ₘy1::ₘMultiset.replicate (m - 5) c
       have hC_eq:C=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
         have hrep:Multiset.replicate m c =
             c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by
           rw [← replicate_add]
           have hadd:(1+1+0)+(m - 5)+3=m:=by clear * - hm6;omega
           conv_lhs => rw [← hadd];simp only [replicate_succ]
         calc C=c::ₘ(c - 1)::ₘy1::ₘLc.erase y1:=by
               rw [← hr1_eq,← hvc,cons_erase hy1L,hLc_eq,cons_erase hr1C,cons_erase hvC]
           _=(c - 1)::ₘy1::ₘMultiset.replicate m c:=by
               dsimp only [m];rw [replicate_succ]
               conv_lhs => rw [hLc_er_rep]
               rw [cons_swap c (c - 1),cons_swap c y1]
           _=(c - 1)::ₘy1::ₘc::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 5) c):=by rw [hrep]
           _=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
             dsimp only [C_t];simp only [add_cons]
             rw [cons_swap y1 c,cons_swap y1 c,cons_swap y1 c,
               cons_swap (c - 1) c,cons_swap (c - 1) c,cons_swap (c - 1) c]
       apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring)
         (by clear * - hc3;omega) hB_eq hC_eq cons_ne_zero
       have hsum2:(2 * c - 1 - (c+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
         have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢;clear * - hBs' hCs' hc3;omega
       apply _N (by clear * - hc3;omega)
         (fun x hx => by
           rcases mem_add.mp hx with h | h
           · exact hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem h)))
           · exact hC2 x (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr h))))))
         hsum2
       set g:=((2 * c - 1 - (c+0 * c))::ₘ(B_t+C_t)).gcd
       have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_of_mem (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hm6;omega,rfl⟩))))))
       have hgc1:g ∣ c - 1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
       exact _n hgc1 hgc (_aN (by clear * - hc3;omega))
     ·
       have ha_eq1:a=1:=by clear * - ha1 ha2;omega
       have hb3:3≤ b:=by clear * - hab_card hB4 ha_eq1;omega
       set B_t:=Multiset.replicate (b - 2) (2 * c - 1)
       have hB_eq:B=(2 * c - 1)::ₘ(2 * c)::ₘ(2 * c - 1)::ₘB_t:=by
         have hb_eq:b - 2+2=b:=by clear * - hb3;omega
         rw [hB_two,ha_eq1,replicate_one,← hb_eq];simp only [replicate_succ,singleton_add,add_cons];dsimp only [B_t];rw [cons_swap (2 * c) (2 * c - 1)]
       set C_t:=y1::ₘMultiset.replicate (m - 4) c
       have hC_eq:C=(c - 1)::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
         have hrep:Multiset.replicate m c =
             c::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 4) c):=by
           rw [← replicate_add]
           have hadd:(1+1+0)+(m - 4)+2=m:=by clear * - hm6;omega
           conv_lhs => rw [← hadd];simp only [replicate_succ]
         calc C=c::ₘ(c - 1)::ₘy1::ₘLc.erase y1:=by
               rw [← hr1_eq,← hvc,cons_erase hy1L,hLc_eq,cons_erase hr1C,cons_erase hvC]
           _=(c - 1)::ₘy1::ₘMultiset.replicate m c:=by
               dsimp only [m];rw [replicate_succ]
               conv_lhs => rw [hLc_er_rep]
               rw [cons_swap c (c - 1),cons_swap c y1]
           _=(c - 1)::ₘy1::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+Multiset.replicate (m - 4) c):=by rw [hrep]
           _=(c - 1)::ₘc::ₘc::ₘ(Multiset.replicate (1+1+0) c+C_t):=by
             dsimp only [C_t];simp only [add_cons];rw [cons_swap y1 c,cons_swap y1 c]
       apply _G hd hBC_card hB_sum hC_sum hB2 hC2 hc2
         (by clear * - hc3;omega) (by ring) (by clear * - hc3;omega) hB_eq hC_eq cons_ne_zero
       have hsum2:(2 * c - 1 - (c+0 * c))+(B_t+C_t).sum=2 * C_t.sum:=by
         have hBs':=congrArg Multiset.sum hB_eq;have hCs':=congrArg Multiset.sum hC_eq;rw [hB_sum] at hBs';rw [hC_sum] at hCs';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at hBs' hCs' ⊢;clear * - hBs' hCs' hc3;omega
       apply _N (by clear * - hc3;omega)
         (fun x hx => by
           rcases mem_add.mp hx with h | h
           · exact hB2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem h)))
           · exact hC2 x (by rw [hC_eq];exact mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_add.mpr (Or.inr h))))))
         hsum2
       set g:=((2 * c - 1 - (c+0 * c))::ₘ(B_t+C_t)).gcd
       have hgc:g ∣ c:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr
         (mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hm6;omega,rfl⟩)))))
       have hdeq:2 * c - 1 - (c+0 * c)=c - 1:=by clear * - hc3;omega
       have hgc1:g ∣ c - 1:=hdeq ▸ gcd_dvd (mem_cons_self _ _)
       exact _n hgc1 hgc (_aN (by clear * - hc3;omega))
 · exact absurd (h_not_sameC hdvdB) id

private lemma _aV {d q s v r2 c ymax : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBg1:B.gcd=1) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card)
   (hwB:2 * c+1 ∈ B) (hvC:v ∈ C) (hvmax : ∀ y ∈ C,y≤ v)
   (hc2:2≤ c) (hndvd : ¬ (c ∣ r2))
   (hr1_min : ∀ a ∈ B.erase (2 * c+1)+C.erase v,c≤ a)
   (hspC:(c ∈ C.erase v∧r2 ∈ B.erase (2 * c+1)∧Lb=(B.erase (2 * c+1)).erase r2∧Lc=(C.erase v).erase c) ∨
     (c ∈ C.erase v∧r2 ∈ (C.erase v).erase c∧(∀ x ∈ B.erase (2 * c+1),c ∣ x) ∧
       Lb=B.erase (2 * c+1)∧Lc=((C.erase v).erase c).erase r2))
   (hymax_max : ∀ y ∈ Lc,y≤ ymax) (hc_ymax:c≤ ymax) (hymax_v:ymax≤ v)
   (hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x)
   (hB_sub : ∀ x ∈ B,x=2 * c∨x=2 * c+1) :
   _k d q s B C:=by
 have hcv_lt:c < v:=by
   by_contra hge
   have hcv_eq:c=v:=by clear * - hc_ymax hymax_v hge;omega
   have hc_dvd_C:c ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
     by_cases hyv:y=v
     · exact hyv ▸ hcv_eq ▸ dvd_refl c
     · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1:=hr1_min y (mem_add.mpr (Or.inr hyer));have h2:=hvmax y hy
       have heq:y=c:=by clear * - h1 h2 hcv_eq;omega
       exact heq ▸ dvd_refl c)
   rw [hCg1] at hc_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_C;clear * - this hc2;omega
 have hB_has_2c:2 * c ∈ B:=by
   rcases _B (k:=2 * c+1) (by clear * - hc2;omega) hBg1 with ⟨x,hxB,hnd⟩
   rcases hB_sub x hxB with rfl | rfl
   · exact hxB
   · exact absurd (dvd_refl _) hnd
 have h2c_in_Lb:2 * c ∈ Lb:=by
   have h2c_er:2 * c ∈ B.erase (2 * c+1) :=
     (mem_erase_of_ne (by clear * - hc2;omega)).mpr hB_has_2c
   rcases hspC with ⟨_,_,hLb_eq,_⟩ | ⟨_,_,_,hLb_eq,_⟩
   · have hne:2 * c≠ r2:=fun h => hndvd (h ▸ dvd_mul_left c 2);exact hLb_eq ▸ (mem_erase_of_ne hne).mpr h2c_er
   · exact hLb_eq ▸ h2c_er
 have hv_eq:v=c+1:=by
   have:=hLb_ge_yv (2 * c) h2c_in_Lb;clear * - this hc_ymax hcv_lt;omega
 have hymax_eq:ymax=c:=by
   have:=hLb_ge_yv (2 * c) h2c_in_Lb;clear * - this hc_ymax hv_eq;omega
 have hLc_all : ∀ y ∈ Lc,y=c:=fun y hy => by
   have hLc_le:Lc≤ C.erase v:=by
     rcases hspC with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
     · exact erase_le _ _
     · exact le_trans (erase_le _ _) (erase_le _ _)
   have h1:=hr1_min y (mem_add.mpr (Or.inr (mem_of_le hLc_le hy)));have h2:=hymax_max y hy;clear * - h1 h2 hymax_eq;omega
 set a:=B.count (2 * c);set b:=B.count (2 * c+1)
 have hB_two:B=Multiset.replicate a (2 * c)+Multiset.replicate b (2 * c+1) :=
   _aR (by clear * - hc2;omega) hB_sub
 have hab_card:a+b=B.card:=by
   have h:=congrArg Multiset.card hB_two;simp only [card_add,card_replicate] at h;exact h.symm
 have hab_sum:a * (2 * c)+b * (2 * c+1)=d:=by
   have h:=congrArg Multiset.sum hB_two;rw [hB_sum] at h;simp only [sum_add,sum_replicate,smul_eq_mul] at h;exact h.symm
 have ha1:1≤ a:=one_le_count_iff_mem.mpr hB_has_2c;have hb1:1≤ b:=one_le_count_iff_mem.mpr hwB;set m:=Lc.card+1;have hLc_rep:Lc=Multiset.replicate Lc.card c:=_d hLc_all;rcases hspC with ⟨hr1C,hr2B,_,hLc_eq⟩ | ⟨hr1C,hr2C,hdvdB,_,hLc_eq⟩
 ·
   have hr2_eq:r2=2 * c+1:=by
     rcases hB_sub r2 (mem_of_mem_erase hr2B) with h | h
     · exact absurd (h ▸ dvd_mul_left c 2) hndvd
     · exact h
   have hb2:2≤ b:=by
     have h1:=one_le_count_iff_mem.mpr (hr2_eq ▸ hr2B);rw [count_erase_self] at h1;clear * - h1;omega
   have hC_s:d=(c+1)+m * c:=by
     have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h2;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2
     have:c+Lc.card * c=m * c:=by dsimp only [m];ring
     clear * - h1 h2 hv_eq this;omega
   have hd_ge:8 * c+2≤ d:=by
     have h1:4 * (2 * c)+b≤ a * (2 * c)+b * (2 * c+1):=by
       have hle:4 * (2 * c)≤ (a+b) * (2 * c):=Nat.mul_le_mul_right _ (by clear * - hab_card hB4;omega)
       have hmul:(a+b) * (2 * c)+b=a * (2 * c)+b * (2 * c+1):=by ring
       clear * - hle hmul;omega
     clear * - hab_sum h1 hb2;omega
   have hm8:8≤ m:=by
     have hmul:7 * c < m * c:=by clear * - hd_ge hC_s hc2;omega
     exact Nat.lt_of_mul_lt_mul_right hmul
   by_cases ha2:2≤ a
   ·
     set B_t:=Multiset.replicate (a - 2) (2 * c)+Multiset.replicate (b - 1) (2 * c+1)
     have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(2 * c+1)::ₘB_t:=by
       have ha_eq:a - 2+2=a:=by clear * - ha2;omega
       have hb_eq:b - 1+1=b:=by clear * - hb1;omega
       rw [hB_two,← ha_eq,← hb_eq];simp only [replicate_succ,cons_add,add_cons];dsimp only [B_t];rw [cons_swap (2 * c+1) (2 * c),cons_swap (2 * c+1) (2 * c)]
     set C_t:=(c+1)::ₘMultiset.replicate (m - 6) c
     have hC_eq:C=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
       have hrep:Multiset.replicate m c =
           c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 6) c):=by
         rw [← replicate_add]
         have hadd:(1+1+1)+(m - 6)+3=m:=by clear * - hm8;omega
         conv_lhs => rw [← hadd];simp only [replicate_succ]
       calc C=(c+1)::ₘc::ₘLc:=by rw [← hv_eq,hLc_eq,cons_erase hr1C,cons_erase hvC]
         _=(c+1)::ₘMultiset.replicate m c:=by
             dsimp only [m];rw [replicate_succ];conv_lhs => rw [hLc_rep]
         _=(c+1)::ₘc::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 6) c):=by rw [hrep]
         _=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
           dsimp only [C_t];simp only [add_cons];rw [cons_swap (c+1) c,cons_swap (c+1) c,cons_swap (c+1) c]
     exact _be hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring) (by ring)
       hB_eq hC_eq cons_ne_zero
   ·
     have ha_eq1:a=1:=by clear * - ha1 ha2;omega
     have hb3:3≤ b:=by clear * - hab_card hB4 ha_eq1;omega
     set B_t:=Multiset.replicate (b - 2) (2 * c+1)
     have hB_eq:B=(2 * c)::ₘ(2 * c+1)::ₘ(2 * c+1)::ₘB_t:=by
       have hb_eq:b - 2+2=b:=by clear * - hb3;omega
       rw [hB_two,ha_eq1,replicate_one,← hb_eq];simp only [replicate_succ,singleton_add,add_cons];dsimp only [B_t];rw [cons_swap (2 * c+1) (2 * c),cons_swap (2 * c+1) (2 * c)]
     set C_t:=Multiset.replicate (m - 5) c
     have hCt_ne:C_t≠ 0:=card_pos.mp (by
       dsimp only [C_t];rw [card_replicate];clear * - hm8;omega)
     have hC_eq:C=c::ₘ(c+1)::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
       have hrep:Multiset.replicate m c =
           c::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
         dsimp only [C_t];rw [← replicate_add]
         have hadd:(1+1+1)+(m - 5)+2=m:=by clear * - hm8;omega
         conv_lhs => rw [← hadd];simp only [replicate_succ]
       calc C=(c+1)::ₘc::ₘLc:=by rw [← hv_eq,hLc_eq,cons_erase hr1C,cons_erase hvC]
         _=(c+1)::ₘMultiset.replicate m c:=by
             dsimp only [m];rw [replicate_succ];conv_lhs => rw [hLc_rep]
         _=(c+1)::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by rw [hrep]
         _=c::ₘ(c+1)::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
           rw [cons_swap (c+1) c]
     exact _be hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring) (by ring)
       hB_eq hC_eq hCt_ne
 ·
   have hr2_eq:r2=c+1:=by
     have h1:=hr1_min r2 (mem_add.mpr (Or.inr (mem_of_mem_erase hr2C)));have h2:=hvmax r2 (mem_of_mem_erase (mem_of_mem_erase hr2C));have hne:r2≠ c:=fun h => hndvd (h ▸ dvd_refl c);clear * - h1 h2 hv_eq hne;omega
   have hb_eq1:b=1:=by
     have hnot:2 * c+1 ∉ B.erase (2 * c+1):=fun hm => by
       have hd:=hdvdB (2 * c+1) hm;have h1:=_n hd (dvd_refl c) (_aj c);clear * - h1 hc2;omega
     have hcnt:=congrArg (Multiset.count (2 * c+1)) (cons_erase hwB);rw [Multiset.count_cons_self,count_eq_zero.mpr hnot] at hcnt;dsimp only [b];clear * - hcnt;omega
   have ha3:3≤ a:=by clear * - hab_card hB4 hb_eq1;omega
   have hd_ge:8 * c+1≤ d:=by
     have h1:3 * (2 * c)≤ a * (2 * c):=Nat.mul_le_mul_right _ ha3;rw [hb_eq1,one_mul] at hab_sum;clear * - hab_sum h1;omega
   have hC_s:d=2 * (c+1)+m * c:=by
     have h1:=congrArg Multiset.sum (cons_erase hvC);have h2:=congrArg Multiset.sum (cons_erase hr1C);have h3:=congrArg Multiset.sum (cons_erase hr2C);rw [hC_sum] at h1;rw [← hLc_eq,hLc_rep] at h3;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 h2 h3
     have:c+Lc.card * c=m * c:=by dsimp only [m];ring
     clear * - h1 h2 h3 hv_eq hr2_eq this;omega
   have hm6:6≤ m:=by
     have hmul:5 * c < m * c:=by clear * - hd_ge hC_s hc2;omega
     exact Nat.lt_of_mul_lt_mul_right hmul
   set B_t:=Multiset.replicate (a - 2) (2 * c)
   have hB_eq:B=(2 * c)::ₘ(2 * c)::ₘ(2 * c+1)::ₘB_t:=by
     have ha_eq:a - 2+2=a:=by clear * - ha3;omega
     rw [hB_two,hb_eq1,replicate_one,← ha_eq];simp only [replicate_succ,cons_add];dsimp only [B_t];rw [_v]
   set C_t:=(c+1)::ₘ(c+1)::ₘMultiset.replicate (m - 6) c
   have hC_eq:C=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
     have hrep:Multiset.replicate m c =
         c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 6) c):=by
       rw [← replicate_add]
       have hadd:(1+1+1)+(m - 6)+3=m:=by clear * - hm6;omega
       conv_lhs => rw [← hadd];simp only [replicate_succ]
     calc C=v::ₘc::ₘr2::ₘLc:=by
           rw [hLc_eq,cons_erase hr2C,cons_erase hr1C,cons_erase hvC]
       _=(c+1)::ₘc::ₘ(c+1)::ₘLc:=by rw [hv_eq,hr2_eq]
       _=(c+1)::ₘ(c+1)::ₘMultiset.replicate m c:=by
           dsimp only [m];rw [replicate_succ,cons_swap c (c+1)]
           conv_lhs => rw [hLc_rep]
       _=(c+1)::ₘ(c+1)::ₘc::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+Multiset.replicate (m - 6) c):=by rw [hrep]
       _=c::ₘc::ₘc::ₘ(Multiset.replicate (1+1+1) c+C_t):=by
         dsimp only [C_t];simp only [add_cons]
         rw [cons_swap (c+1) c,cons_swap (c+1) c,cons_swap (c+1) c,
           cons_swap (c+1) c,cons_swap (c+1) c,cons_swap (c+1) c]
   exact _be hd hBC_card hB_sum hC_sum hB2 hC2 hc2 (by ring) (by ring) (by ring)
     hB_eq hC_eq cons_ne_zero

private lemma _c0 {d q s w v r1 r2 : ℕ} {B C Lb Lc:Multiset ℕ}
   (hd:3+q+s=d) (hBC_card:B.card+C.card=3+q)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hBg1:B.gcd=1) (hCg1:C.gcd=1)
   (hB2 : ∀ a ∈ B,2≤ a) (hC2 : ∀ a ∈ C,2≤ a)
   (hB4:4≤ B.card) (hC4:4≤ C.card)
   (hwB:w ∈ B) (hvC:v ∈ C) (hv3:3≤ v) (hvw:v≤ w)
   (hwmax : ∀ x ∈ B,x≤ w) (hvmax : ∀ y ∈ C,y≤ v)
   (hr1_2:2≤ r1) (hndvd : ¬ (r1 ∣ r2))
   (hr1_min : ∀ a ∈ B.erase w+C.erase v,r1≤ a)
   (hsp:(r1 ∈ B.erase w∧r2 ∈ C.erase v∧Lb=(B.erase w).erase r1∧Lc=(C.erase v).erase r2) ∨
     (r1 ∈ C.erase v∧r2 ∈ B.erase w∧Lb=(B.erase w).erase r2∧Lc=(C.erase v).erase r1) ∨
     (r1 ∈ B.erase w∧r2 ∈ (B.erase w).erase r1∧(∀ y ∈ C.erase v,r1 ∣ y) ∧
       Lb=((B.erase w).erase r1).erase r2∧Lc=C.erase v) ∨
     (r1 ∈ C.erase v∧r2 ∈ (C.erase v).erase r1∧(∀ x ∈ B.erase w,r1 ∣ x) ∧
       Lb=B.erase w∧Lc=((C.erase v).erase r1).erase r2))
   (hpos : ∀ x ∈ Lb,∀ y ∈ Lc,y < x→ v - 1≤ x - y)
   (hstrict : ∀ x ∈ Lb,∀ y ∈ Lc,y < x)
   (hk0_fail : ∀ a ∈ Lc,∀ b ∈ Lc.erase a,w - 1≤ a+b∨a+b=w - v) :
   _k d q s B C:=by
 have hBp3:3≤ (B.erase w).card:=by
   have:=card_erase_add_one hwB;clear * - hB4 this;omega
 have hCp3:3≤ (C.erase v).card:=by
   have:=card_erase_add_one hvC;clear * - hC4 this;omega
 rcases _ay hBp3 hCp3 hsp with ⟨Rb,Rc,hRb,hRc,hR,hLb1,hLc1,_⟩
 have hLb_le:Lb≤ B.erase w:=by rw [← hRb];exact le_add_left _ _
 have hLc_le:Lc≤ C.erase v:=by rw [← hRc];exact le_add_left _ _
 have hLb_ne:Lb≠ 0:=card_pos.mp (by clear * - hLb1;omega)
 have hLc_ne:Lc≠ 0:=card_pos.mp (by clear * - hLc1;omega)
 have hr1_r2:r1≤ r2:=by
   have hmem:r2 ∈ Rb+Rc:=by rw [hR];simp [insert_eq_cons]
   rcases mem_add.mp hmem with h | h
   · exact hr1_min r2 (mem_add.mpr (Or.inl (hRb ▸ mem_add.mpr (Or.inl h))))
   · exact hr1_min r2 (mem_add.mpr (Or.inr (hRc ▸ mem_add.mpr (Or.inl h))))

 have hLc3:3≤ Lc.card:=by
   rcases _aa hLc_ne with ⟨ym,hym,hym_max⟩;have hym_2:2≤ ym:=hC2 ym (mem_of_mem_erase (mem_of_le hLc_le hym))
   have hLb_ge : ∀ x ∈ Lb,ym+v - 1≤ x:=fun x hx => by
     have h1:=hstrict x hx ym hym;have h2:=hpos x hx ym hym h1;clear * - h1 h2 hv3;omega
   rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩
   have hw_ge:ym+v - 1≤ w :=
     le_trans (hLb_ge x0 hx0) (hwmax x0 (mem_of_mem_erase (mem_of_le hLb_le hx0)))
   have hLb_sum:Lb.card * (ym+v - 1)≤ Lb.sum:=_a hLb_ge;have hLc_sum:Lc.sum≤ Lc.card * ym:=_aw hym_max
   have hRb_sum:Rb.card * 2≤ Rb.sum:=_a (fun a ha =>
     hB2 a (mem_of_mem_erase (hRb ▸ mem_add.mpr (Or.inl ha))))
   have hRc_sum:Rc.sum≤ Rc.card * v:=_aw (fun a ha =>
     hvmax a (mem_of_mem_erase (hRc ▸ mem_add.mpr (Or.inl ha))))
   have hBs:d=w+Rb.sum+Lb.sum:=by
     have h1:=congrArg Multiset.sum (cons_erase hwB);rw [hB_sum,← hRb,sum_cons,sum_add] at h1;clear * - h1;omega
   have hCs:d=v+Rc.sum+Lc.sum:=by
     have h1:=congrArg Multiset.sum (cons_erase hvC);rw [hC_sum,← hRc,sum_cons,sum_add] at h1;clear * - h1;omega
   by_contra hlt
   have hLc_le2:Lc.card≤ 2:=by clear * - hlt;omega
   have hLc_sum2:Lc.sum≤ 2 * ym:=le_trans hLc_sum (Nat.mul_le_mul_right ym hLc_le2);rcases hsp with ⟨h1,h2,hLb_eq,_⟩ | ⟨h1,h2,hLb_eq,_⟩ | ⟨_,_,_,_,hLc_eq⟩ | ⟨_,_,_,hLb_eq,_⟩
   · have hLb2:2≤ Lb.card:=by
       have c1:=card_erase_add_one h1;rw [← hLb_eq] at c1;clear * - hBp3 c1;omega
     have hRb_c:Rb.card=1:=by
       have c1:=congrArg Multiset.card hRb;rw [card_add] at c1;have c2:=card_erase_add_one h1;rw [← hLb_eq] at c2;clear * - c1 c2;omega
     have hRc_c:Rc.card=1:=by
       have c1:=congrArg Multiset.card hR;simp only [card_add,insert_eq_cons,card_cons,card_singleton] at c1;clear * - c1 hRb_c;omega
     have hLb_s2:2 * (ym+v - 1)≤ Lb.sum:=le_trans (Nat.mul_le_mul_right _ hLb2) hLb_sum;rw [hRb_c,one_mul] at hRb_sum;rw [hRc_c,one_mul] at hRc_sum;clear * - hBs hCs hw_ge hRb_sum hLb_s2 hRc_sum hLc_sum2 hv3 hym_2;omega
   · have hLb2:2≤ Lb.card:=by
       have c1:=card_erase_add_one h2;rw [← hLb_eq] at c1;clear * - hBp3 c1;omega
     have hRb_c:Rb.card=1:=by
       have c1:=congrArg Multiset.card hRb;rw [card_add] at c1;have c2:=card_erase_add_one h2;rw [← hLb_eq] at c2;clear * - c1 c2;omega
     have hRc_c:Rc.card=1:=by
       have c1:=congrArg Multiset.card hR;simp only [card_add,insert_eq_cons,card_cons,card_singleton] at c1;clear * - c1 hRb_c;omega
     have hLb_s2:2 * (ym+v - 1)≤ Lb.sum:=le_trans (Nat.mul_le_mul_right _ hLb2) hLb_sum;rw [hRb_c,one_mul] at hRb_sum;rw [hRc_c,one_mul] at hRc_sum;clear * - hBs hCs hw_ge hRb_sum hLb_s2 hRc_sum hLc_sum2 hv3 hym_2;omega
   · rw [hLc_eq] at hlt;exact hlt hCp3
   · have hLb3:3≤ Lb.card:=by rw [hLb_eq];exact hBp3
     have hRb_c:Rb.card=0:=by
       have c1:=congrArg Multiset.card hRb;rw [card_add,hLb_eq] at c1;clear * - c1;omega
     have hRc_c:Rc.card=2:=by
       have c1:=congrArg Multiset.card hR;simp only [card_add,insert_eq_cons,card_cons,card_singleton] at c1;clear * - c1 hRb_c;omega
     have hLb_s3:3 * (ym+v - 1)≤ Lb.sum:=le_trans (Nat.mul_le_mul_right _ hLb3) hLb_sum;rw [hRc_c] at hRc_sum;clear * - hBs hCs hw_ge hLb_s3 hRc_sum hLc_sum2 hv3 hym_2;omega
 rcases _bc hLc3 with
   ⟨y1,c,ymax,hy1L,hc_er1,hymaxL,hy1_min,hc_min,hymax_max,hy1_le_c,hc_le_ymax⟩
 rcases hk0_fail y1 hy1L c hc_er1 with hw_le' | hsum_eq
 ·
   have hw_le:w≤ y1+c+1:=by clear * - hw_le';omega
   have hymax_v:ymax≤ v:=hvmax ymax (mem_of_mem_erase (mem_of_le hLc_le hymaxL))
   have hLb_ge_yv : ∀ x ∈ Lb,ymax+v - 1≤ x:=fun x hx => by
     have h1:=hstrict x hx ymax hymaxL;have h2:=hpos x hx ymax hymaxL h1;clear * - h1 h2 hv3;omega
   have hLb_ge_2c : ∀ x ∈ Lb,2 * c - 1≤ x:=fun x hx => by
     have:=hLb_ge_yv x hx;clear * - this hc_le_ymax hymax_v;omega
   rcases exists_mem_of_ne_zero hLb_ne with ⟨x0,hx0⟩;have hx0_w:x0≤ w:=hwmax x0 (mem_of_mem_erase (mem_of_le hLb_le hx0));have hw_ge_yv:ymax+v - 1≤ w:=le_trans (hLb_ge_yv x0 hx0) hx0_w;have hw_ge_2c1:2 * c - 1≤ w:=le_trans (hLb_ge_2c x0 hx0) hx0_w
   have hy1_ge:v - 2≤ y1:=by clear * - hw_ge_yv hw_le hc_le_ymax;omega
   have hc_er_c:c ∈ Lc.erase c:=by
     by_cases hy1c:y1=c
     · exact hy1c ▸ hc_er1
     · have hy1_lt:y1 < c:=by clear * - hy1_le_c hy1c;omega
       have hymax_eq:ymax=c:=by clear * - hw_ge_yv hw_le hy1_lt hc_le_ymax hymax_v;omega
       have hne2:(Lc.erase y1).erase c≠ 0:=by
         have c1:=card_erase_add_one hy1L;have c2:=card_erase_add_one hc_er1
         exact card_pos.mp (by clear * - hLc3 c1 c2;omega)
       rcases exists_mem_of_ne_zero hne2 with ⟨y3,hy3⟩
       have hy3_eq:y3=c:=by
         have h1:=hc_min y3 (mem_of_mem_erase hy3);have h2:=hymax_max y3 (mem_of_mem_erase (mem_of_mem_erase hy3));clear * - h1 h2 hymax_eq;omega
       have hmem:c ∈ (Lc.erase y1).erase c:=hy3_eq ▸ hy3;rw [erase_comm] at hmem;exact mem_of_mem_erase hmem
   rcases hsp with h1 | h2 | h3 | h4
   · exact _aQ hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw
       hwmax hvmax hr1_2 hr1_r2 hndvd hr1_min (Or.inl h1) hLb_ne hy1L hc_er_c hc_min
       hy1_ge hy1_le_c hc_le_ymax hymax_v hw_le hLb_ge_yv hLb_ge_2c
   · by_cases hcr1:c+r1+2≤ w
     · exact _b9 hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax
         hr1_2 hr1_r2 hndvd hr1_min (Or.inl h2) hLb_ne hy1L hc_er_c hc_min
         hy1_ge hy1_le_c hc_le_ymax hymax_v hw_le hLb_ge_yv hLb_ge_2c hcr1
     · have hcr1_ge:w - 1≤ c+r1:=by clear * - hcr1;omega
       by_cases hr2s:r2 < 2 * c - 1∨(r2=2 * c - 1∧w=2 * c+1)
       · exact _bE hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw
           hwmax hvmax hr1_2 hr1_r2 hndvd hr1_min h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 hLb_ne hc_er_c
           hy1_le_c hc_le_ymax hymax_v hw_le hLb_ge_yv hLb_ge_2c hcr1_ge hr2s
       · have hr2_ge1:2 * c - 1≤ r2:=by push Not at hr2s;clear * - hr2s;omega
         have hc2:2≤ c:=hC2 c (mem_of_mem_erase (mem_of_le hLc_le (mem_of_mem_erase hc_er_c)))
         have hB_ge1 : ∀ x ∈ B,2 * c - 1≤ x:=fun x hx => by
           by_cases hxw:x=w
           · exact hxw ▸ hw_ge_2c1
           · have hxer:x ∈ B.erase w:=(mem_erase_of_ne hxw).mpr hx
             by_cases hxr2:x=r2
             · exact hxr2 ▸ hr2_ge1
             · exact hLb_ge_2c x (h2.2.2.1 ▸ (mem_erase_of_ne hxr2).mpr hxer)
         by_cases hw1:w=2 * c - 1
         · have h2c1_dvd:2 * c - 1 ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             have hle:=hwmax x hx;have hge:=hB_ge1 x hx
             have heq:x=2 * c - 1:=by clear * - hle hge hw1;omega
             exact heq ▸ dvd_refl _)
           rw [hBg1] at h2c1_dvd;have:=Nat.le_of_dvd Nat.one_pos h2c1_dvd;clear * - this hc2;omega
         · by_cases hw2:w=2 * c
           · subst hw2
             exact _b8 hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hwB hvC hvmax
               hr1_2 hr1_min (Or.inl h2) hLb_ne hy1L hc_er_c hc_min hymax_max hc_le_ymax hymax_v
               hLb_ge_yv (fun x hx => by have h1:=hB_ge1 x hx;have h2':=hwmax x hx;clear * - h1 h2' hc2;omega)
               (by clear * - hcr1_ge hc2;omega)
           · have hw3:w=2 * c+1:=by clear * - hw_ge_2c1 hw_le hy1_le_c hw1 hw2;omega
             have hr1_eq_c:r1=c:=by
               have hle:=hr1_min c (mem_add.mpr (Or.inr (mem_of_le hLc_le (mem_of_mem_erase hc_er_c))));clear * - hle hcr1_ge hw3;omega
             have hr2_ge2c:2 * c≤ r2:=by push Not at hr2s;clear * - hr2s hw3;omega
             have hcv_lt:c < v:=by
               by_contra hge
               have hcv_eq:c=v:=by clear * - hc_le_ymax hymax_v hge;omega
               have hc_dvd_C:c ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
                 by_cases hyv:y=v
                 · exact hyv ▸ hcv_eq ▸ dvd_refl c
                 · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1':=hr1_min y (mem_add.mpr (Or.inr hyer));have h2':=hvmax y hy
                   have heq:y=c:=by clear * - h1' h2' hr1_eq_c hcv_eq;omega
                   exact heq ▸ dvd_refl c)
               rw [hCg1] at hc_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_C;clear * - this hc2;omega
             have hB_sub : ∀ x ∈ B,x=2 * c∨x=2 * c+1:=fun x hx => by
               have hle:=hwmax x hx
               by_cases hxw:x=w
               · exact Or.inr (hxw.trans hw3)
               · have hxer:x ∈ B.erase w:=(mem_erase_of_ne hxw).mpr hx
                 by_cases hxr2:x=r2
                 · clear * - hle hxr2 hr2_ge2c hw3;omega
                 · have hxL:x ∈ Lb:=h2.2.2.1 ▸ (mem_erase_of_ne hxr2).mpr hxer;have hge:=hLb_ge_yv x hxL;clear * - hle hge hc_le_ymax hcv_lt hw3;omega
             subst hw3;subst hr1_eq_c
             exact _aV hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hwB hvC hvmax
               hc2 hndvd hr1_min (Or.inl h2) hymax_max hc_le_ymax hymax_v hLb_ge_yv hB_sub
   · exact _aQ hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw
       hwmax hvmax hr1_2 hr1_r2 hndvd hr1_min (Or.inr h3) hLb_ne hy1L hc_er_c hc_min
       hy1_ge hy1_le_c hc_le_ymax hymax_v hw_le hLb_ge_yv hLb_ge_2c
   · by_cases hcr1:c+r1+2≤ w
     · exact _b9 hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax
         hr1_2 hr1_r2 hndvd hr1_min (Or.inr h4) hLb_ne hy1L hc_er_c hc_min
         hy1_ge hy1_le_c hc_le_ymax hymax_v hw_le hLb_ge_yv hLb_ge_2c hcr1
     · have hcr1_ge:w - 1≤ c+r1:=by clear * - hcr1;omega
       have hc2:2≤ c:=hC2 c (mem_of_mem_erase (mem_of_le hLc_le (mem_of_mem_erase hc_er_c)))
       have hB_ge1 : ∀ x ∈ B,2 * c - 1≤ x:=fun x hx => by
         by_cases hxw:x=w
         · exact hxw ▸ hw_ge_2c1
         · exact hLb_ge_2c x (h4.2.2.2.1 ▸ (mem_erase_of_ne hxw).mpr hx)
       by_cases hw1:w=2 * c - 1
       · have h2c1_dvd:2 * c - 1 ∣ B.gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
           have hle:=hwmax x hx;have hge:=hB_ge1 x hx
           have heq:x=2 * c - 1:=by clear * - hle hge hw1;omega
           exact heq ▸ dvd_refl _)
         rw [hBg1] at h2c1_dvd;have:=Nat.le_of_dvd Nat.one_pos h2c1_dvd;clear * - this hc2;omega
       · by_cases hw2:w=2 * c
         · subst hw2
           exact _b8 hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hwB hvC hvmax
             hr1_2 hr1_min (Or.inr h4) hLb_ne hy1L hc_er_c hc_min hymax_max hc_le_ymax hymax_v
             hLb_ge_yv (fun x hx => by have h1':=hB_ge1 x hx;have h2':=hwmax x hx;clear * - h1' h2' hc2;omega)
             (by clear * - hcr1_ge hc2;omega)
         · have hw3:w=2 * c+1:=by clear * - hw_ge_2c1 hw_le hy1_le_c hw1 hw2;omega
           have hr1_eq_c:r1=c:=by
             have hle:=hr1_min c (mem_add.mpr (Or.inr (mem_of_le hLc_le (mem_of_mem_erase hc_er_c))));clear * - hle hcr1_ge hw3;omega
           have hcv_lt:c < v:=by
             by_contra hge
             have hcv_eq:c=v:=by clear * - hc_le_ymax hymax_v hge;omega
             have hc_dvd_C:c ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
               by_cases hyv:y=v
               · exact hyv ▸ hcv_eq ▸ dvd_refl c
               · have hyer:y ∈ C.erase v:=(mem_erase_of_ne hyv).mpr hy;have h1':=hr1_min y (mem_add.mpr (Or.inr hyer));have h2':=hvmax y hy
                 have heq:y=c:=by clear * - h1' h2' hr1_eq_c hcv_eq;omega
                 exact heq ▸ dvd_refl c)
             rw [hCg1] at hc_dvd_C;have:=Nat.le_of_dvd Nat.one_pos hc_dvd_C;clear * - this hc2;omega
           have hB_sub : ∀ x ∈ B,x=2 * c∨x=2 * c+1:=fun x hx => by
             have hle:=hwmax x hx
             by_cases hxw:x=w
             · exact Or.inr (hxw.trans hw3)
             · have hxL:x ∈ Lb:=h4.2.2.2.1 ▸ (mem_erase_of_ne hxw).mpr hx;have hge:=hLb_ge_yv x hxL;clear * - hle hge hc_le_ymax hcv_lt hw3;omega
           subst hw3;subst hr1_eq_c
           exact _aV hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hwB hvC hvmax
             hc2 hndvd hr1_min (Or.inr h4) hymax_max hc_le_ymax hymax_v hLb_ge_yv hB_sub
 ·
   exact _bX hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hvmax
     hr1_2 hndvd hr1_min hRb hRc hR hLc3 hy1L hc_er1 hy1_min hc_min hk0_fail hsum_eq

private lemma h2_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2:=by
 intro d p q s w v B C _hd10 _hp3 _hpq _hs2 hd hB hC hB4 hC4 hBC_card _hB6 _hC6 _hs8 _hBCs
   hB2 hC2 hwB hwmax hvC hvmax hv3 hvw _hw4 hgcd1 hp_eq
 subst hp_eq;change _k d q s B C;have hB_sum:B.sum=d:=hB.2.1;have hC_sum:C.sum=d:=hC.2.1;have hBg1:B.gcd=1:=hB.2.2.2;have hCg1:C.gcd=1:=hC.2.2.2
 have hBp3:3≤ (B.erase w).card:=by
   have:=card_erase_add_one hwB;clear * - hB4 this;omega
 have hCp3:3≤ (C.erase v).card:=by
   have:=card_erase_add_one hvC;clear * - hC4 this;omega
 have hBp2 : ∀ x ∈ B.erase w,2≤ x:=fun x hx => hB2 x (mem_of_mem_erase hx);have hCp2 : ∀ y ∈ C.erase v,2≤ y:=fun y hy => hC2 y (mem_of_mem_erase hy)
 rcases _by hBp3 hCp3 hBp2 hCp2 hgcd1 with
   ⟨r1,r2,Lb,Lc,hr1_2,_hr2_2,hndvd,hr1_min,hnodiv,hsp⟩
 rcases _ay hBp3 hCp3 hsp with ⟨Rb,Rc,hRb,hRc,hR,_,_,_⟩
 by_cases hstep1 :
     (∃ x ∈ Lb,∃ y ∈ Lc,
       (y < x∧x - y≤ v - 2) ∨
       (x < y∧y - x≠ w - v) ∨
       (x < y∧y - x=w - v∧(v - 2 ∈ (B.erase w).erase x∨v - 2 ∈ (C.erase v).erase y))) ∨
     (∃ y1 ∈ Lc,∃ y2 ∈ Lc.erase y1,
       (y1+y2+2≤ w∧y1+y2≠ w - v) ∨
       (y1+y2=w - v∧(v - 2 ∈ B.erase w∨v - 2 ∈ ((C.erase v).erase y1).erase y2))) ∨
     (∃ x1 ∈ Lb,∃ x2 ∈ Lb.erase x1,x1+x2+2≤ v)
 · exact _c1 hd hBC_card hB_sum hC_sum hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hvmax
     hnodiv hRb hRc hR hstep1
 · have hpos : ∀ x ∈ Lb,∀ y ∈ Lc,y < x→ v - 1≤ x - y:=by
     intro x hx y hy hyx
     by_contra hlt
     exact hstep1 (Or.inl ⟨x,hx,y,hy,Or.inl ⟨hyx,by clear * - hlt hv3;omega⟩⟩)
   have hneg : ∀ x ∈ Lb,∀ y ∈ Lc,x < y→ y - x=w - v:=by
     intro x hx y hy hxy
     by_contra hne
     exact hstep1 (Or.inl ⟨x,hx,y,hy,Or.inr (Or.inl ⟨hxy,hne⟩)⟩)
   have hk0_fail : ∀ a ∈ Lc,∀ b ∈ Lc.erase a,w - 1≤ a+b∨a+b=w - v:=by
     intro a ha b hb
     by_contra hboth
     push Not at hboth
     exact hstep1 (Or.inr (Or.inl ⟨a,ha,b,hb,Or.inl ⟨by clear * - hboth;omega,hboth.2⟩⟩))
   by_cases hcaseA : ∃ x0 ∈ Lb,∃ y0 ∈ Lc,x0 < y0
   · rcases hcaseA with ⟨x0,hx0,y0,hy0,hxy⟩
     exact _bY hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
       hr1_2 hndvd hr1_min hsp hpos hneg hx0 hy0 hxy
   · have hge_all : ∀ x ∈ Lb,∀ y ∈ Lc,y≤ x:=fun x hx y hy => by
       by_contra hlt
       exact hcaseA ⟨x,hx,y,hy,by clear * - hlt;omega⟩
     by_cases hcaseB : ∃ c,c ∈ Lb∧c ∈ Lc
     · rcases hcaseB with ⟨c,hcL_b,hcL_c⟩
       exact _bZ hd hBC_card hB_sum hC_sum hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
         hr1_2 hndvd hr1_min hsp hpos hge_all hcL_b hcL_c
     · have hstrict : ∀ x ∈ Lb,∀ y ∈ Lc,y < x:=fun x hx y hy => by
         have hle:=hge_all x hx y hy;have hne:y≠ x:=fun h => hcaseB ⟨x,hx,h ▸ hy⟩;clear * - hle hne;omega
       exact _c0 hd hBC_card hB_sum hC_sum hBg1 hCg1 hB2 hC2 hB4 hC4 hwB hvC hv3 hvw hwmax hvmax
         hr1_2 hndvd hr1_min hsp hpos hstrict hk0_fail

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2.h2_main
