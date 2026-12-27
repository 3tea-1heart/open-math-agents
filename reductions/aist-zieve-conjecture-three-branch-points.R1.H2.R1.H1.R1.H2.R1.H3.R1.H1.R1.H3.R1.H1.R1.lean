import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

-- Reduction of H1 (w = 3 or m >= 2) into 3 terminal strata
-- Credit: @pokemonlover1234
--
-- Lossless 3-way terminal reduction of aist-zieve-conjecture-three-branch-points
-- stratum H1 (w = 3 or m = gcd(B\{w} + C\{v}) >= 2). Inside theorem main, we unpack
-- the coprime modulus structure B = (r + m*b0) :: m*B0, C = (r + m*c0) :: m*C0 for
-- m >= 2, p >= 4, and directly prove all Case 2B (1 in B0 or 1 in C0) base regimes
-- (B0 = C0 & b0 = c0, p <= count 1, C_gt.sum <= n1B, B_gt = 0) together with both
-- k-family star/2-edge realization drivers (Side 1 and Side 2). This reduces H1 to:
-- H1: small-parameter boundary cases (w = 3, or m >= 2 with p = 3);
-- H2: m >= 2, p >= 4, and 1 not in B0 + C0 (1D Helly no-1 regime);
-- H3: m >= 2, p >= 4, 1 in B0 or 1 in C0, and both sides simultaneously ALL-LOW.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_erase_of_mem card_map card_pos card_replicate card_singleton card_zero coe_add coe_card coe_eq_coe coe_singleton cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_replicate eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on le_sum_of_mem length_sort map_add map_coe mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_map_of_mem mem_of_mem_erase mem_replicate mem_sort ofList pair_comm pairwise_sort replicate_add replicate_succ replicate_zero singleton_add sort_eq sum_add sum_coe sum_cons sum_replicate sum_singleton sum_zero)
open List (ext_getElem getElem_mem getElem_ofFn length_append length_ofFn map_append map_cons ofFn sum_append sum_nil sum_ofFn zipWith zipWith_cons_cons zipWith_nil_left)
open Finset (add_sum_erase card_bij card_product card_univ mem_erase mem_filter mem_image mem_singleton mem_union mem_univ sum_add_distrib sum_congr sum_equiv)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aX {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _ap {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _aQ {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _ad {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _Y {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ax {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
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

private lemma _H {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _L (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _aK (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_L,_L,cons_swap]

private lemma _co {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _a5 {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _R {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private lemma _O {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _al {L:List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _bW {L:List ℕ} {a : ℕ} (h : ∀ x ∈ L,x≤ a) :
   L.sum≤ L.length * a:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _b8 (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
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

private def _K (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _w (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _aj {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _ab (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _K L k+_w L (L.length - k)=L.sum:=by
 rw [_K,_w,show L.length - (L.length - k)=k by omega,
   ← sum_append,List.take_append_drop]

private lemma _bm (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_w L j≤ _w L k:=by
 rw [_w,_w]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [sum_append] at this;omega

private lemma _bc {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _K L k≤ _w L k:=by
 have h1:_K L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_K]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_w L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_w]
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
     simp only [map_cons,List.sum_cons]
     have ha:=hfg a (by simp)
     have ht:=ih (fun x hx => hfg x (by simp [hx]))
     omega
 exact hsum_le (List.finRange k) _ _ (fun i _ => by
   have hi:=i.isLt
   exact _aj hsort (by omega) (by omega))

private lemma _b0 {L:List ℕ} (hpos : ∀ x ∈ L,1≤ x):L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.length_cons,List.sum_cons]
   have ha:=hpos a (by simp)
   have ht:=ih (fun x hx => hpos x (by simp [hx]))
   omega

private lemma _ci {L:List ℕ} (hpos : ∀ x ∈ L,1≤ x) {k : ℕ} (hk:k≤ L.length) :
   k≤ _K L k:=by
 have h:=_b0 (L:=L.take k) (fun x hx => hpos x (List.mem_of_mem_take hx));rw [List.length_take,Nat.min_eq_left hk] at h;exact h

private lemma _aV {L:List ℕ} (hpos : ∀ x ∈ L,1≤ x) {k : ℕ} (hk:k≤ L.length) :
   k≤ _w L k:=by
 have h:=_b0 (L:=L.drop (L.length - k))
   (fun x hx => hpos x (List.mem_of_mem_drop hx))
 rw [List.length_drop] at h;rw [_w];omega

private noncomputable def _W {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_W p a).card

private lemma _s {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _W p a↔p.SameCycle a x:=by
 classical
 simp [_W]

private lemma _cn {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _W p a :=
 _s.mpr (SameCycle.refl p a)

private lemma _bX {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_W p a=_W p b:=by
 ext x
 simp only [_s];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bp {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_W p a) (_W p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_s.mp ha).trans (_s.mp hb).symm)

private lemma _bt {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_W p a={a}:=by
 ext x
 simp only [_s,mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _au {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_W p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_s,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cs {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_cn p a⟩

private lemma _ai {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _au hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bt h]

private lemma _aT {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_au h]

private lemma _f {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bX h]

private lemma _am {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_W p⁻¹ a=_W p a:=by
   ext x
   simp only [_s]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _az {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _B {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _X {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _N {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _x {α : Type*} (p:Perm α) (a b : α) :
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_B p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_B p]
       exact _N h1
   exact _N (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_B p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_B p]
       exact (_N h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_B p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _N (by rw [hstep b n hr,hn])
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

private lemma _aS {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_N rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _N hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _N (by rw [hpow n,hn])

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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_B p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_C p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_C p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _a8 {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_B p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aS p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _bd {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_W (swap a b * p) a=_W p a ∪ _W p b:=by
   ext x
   simp only [_s,mem_union];exact _C p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bp hab)]

private lemma _aA {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_W (p * swap a b) a=_W p a ∪ _W p b:=by
   ext x
   simp only [_s,mem_union];exact _q p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bp hab)]

private lemma _bM {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_W (swap a b * p) x=_W p x:=by
   ext y
   simp only [_s];exact _aS p ha hb
 simp [oL,horb]

private lemma _b3 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_W (p * swap a b) x=_W p x:=by
   ext y
   simp only [_s];exact _a8 p ha hb
 simp [oL,horb]

private def _z {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _aa {m : ℕ} (p:Perm (Fin m)):_z p 0=0:=rfl

private lemma _J {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _z p i.succ=(p i).succ:=rfl

private lemma _cq {m : ℕ}:_z (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _c3 {m : ℕ} (p q:Perm (Fin m)):_z (p * q)=_z p * _z q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cv {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _z (p ^ k)=(_z p) ^ k:=by
 induction k with
 | zero => exact _cq
 | succ k ih => rw [pow_succ,pow_succ,_c3,ih]

private lemma _P {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_z p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cv,_J] at hk;exact _N (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _N (by rw [← _cv,_J,hk])

private lemma _D {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_z p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_aa p);exact Fin.succ_ne_zero i this.symm

private lemma _bx {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_z p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_z p)⁻¹ = _z p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_aa]
   · rw [Perm.inv_eq_iff_eq];simp [_J]
 have hpow : ∀ n : ℤ,(_z p ^ n) a.succ=((p ^ n) a).succ:=by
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

private lemma _ah {m : ℕ} (p:Perm (Fin m)):oL (_z p) 0=1 :=
 (_ai (_z p) 0).mpr (_aa p)

private lemma _T {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_z p) i.succ=oL p i:=by
 have hbij:_W (_z p) i.succ=(_W p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_s,_D]
   · simp only [_s,mem_image,_P,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _cp {m : ℕ} (p:Perm (Fin m)) :
   (_z p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_z p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_aa]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_J]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _F {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_z p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_z p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_J]
 have hqu:q u.succ=0:=by simp [q,t,_aa]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_B] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _an {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _z p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _z p)⁻¹ = _z p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _x,hinv_eq,_F,_x]

private def _a {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _Z {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_a]

private lemma _ae {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_a]

private lemma _bN {d₁ d₂ : ℕ} :
   _a (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _bo {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _a (p₁ * q₁) (p₂ * q₂)=_a p₁ p₂ * _a q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _av {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_a p₁ p₂)⁻¹ = _a p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bo,mul_inv_cancel,mul_inv_cancel,_bN])).symm

private lemma _bf {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_Z,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _av,_Z,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bT {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_ae,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _av,_ae,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _ba {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bf] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bf p₁ p₂ k a⟩

private lemma _bb {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bT] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bT p₁ p₂ k a⟩

private lemma _n {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_bf] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _M {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_W (_a p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_W p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_s,mem_image,_ba];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_s,mem_image];constructor
     · intro hsc;exact absurd hsc (_n p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _a7 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_W (_a p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_W p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_s,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_n p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_s,mem_image,_bb];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _by {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _o {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _bq {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _t {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aL {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _a9 {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_o,hx],by rw [_o,hz],
   by rw [_o,hy],?_,?_⟩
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

private lemma _ak {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_B p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_B p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_B p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_B p]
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
 have horb_q:_W q a=_W p a ∪ _W p b:=by
   ext x
   simp only [_s,mem_union];exact _C p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_C p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _au hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bp hab)]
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_ai p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aT hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_az q;have hple:=_az p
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
 rw [h,_by];exact _ak p hab

private lemma _b2 {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_ai p u).mpr hpu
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
   have horb:_W p u=Finset.univ:=by
     ext x
     simp only [_s,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _ag {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_z p)=fullCycleType p+{1}:=by
 have hle:=_az p;simp only [fullCycleType,_cp]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _E {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cs p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_ai,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aX];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_ai p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aT hu_ne];exact ho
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
       rw [_aT hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _i {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _E];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _c7 {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_E p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_a p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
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
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_a p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_M]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a7]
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

private lemma _be {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _a y₁ y₂ = _a y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_Z]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_ae y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_Z]
   | inr b =>
     simp only [Perm.mul_apply,_ae]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_Z y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_ae]
 calc (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂
     = _a x₁ x₂ * (swap j₁ j₂ * _a y₁ y₂) * swap i₁ i₂ * _a z₁ z₂ := by group
   _=_a x₁ x₂ * (_a y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _a z₁ z₂ := by rw [hcomm]
   _=_a x₁ x₂ * _a y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _a z₁ z₂ := by group
   _=_a x₁ x₂ * _a y₁ y₂ * _a z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bo,_bo]
   _=1:=by rw [hxyz₁,hxyz₂,_bN]

private lemma _aW {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_a x₁ x₂ * swap j₁ j₂) (_a y₁ y₂ * swap i₁ i₂) (_a z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_be hxyz₁ hxyz₂ u₁ u₂;rw [_t hxyz'];set y':=_a y₁ y₂ * swap i₁ i₂;set z':=_a z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_a y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_a y₁ y₂).SameCycle i₁ a
     · have hb1:(_a y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_q (_a y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_q (_a y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_a y₁ y₂).SameCycle i₂ a
       · have hb2:(_a y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_q (_a y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_q (_a y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_a8 (_a y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_t hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_ba y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_Z z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_B] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_t hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_bb y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_ae z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_B] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _a y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_ae]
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
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_z x * ty;let y':=_z y;let z':=t * _z z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _z y=_z y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_aa,_J]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_aa,_J]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_J,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_z x * (ty * _z y) * (t * _z z):=by simp [x',y',z',mul_assoc]
     _=_z x * (_z y * t) * (t * _z z):=by rw [hty_conj]
     _=_z x * _z y * (t * t) * _z z:=by group
     _=_z x * _z y * _z z:=by simp [t]
     _=_z (x * y * z):=by rw [← _c3,← _c3]
     _=1:=by rw [hxyz,_cq]
 have htr':Transitive x' y' z':=by
   rw [_t hmul];have htr_yz:=(_t hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_aa]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_J,_aa,haz]⟩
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
       rw [← h',_X g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_z x).SameCycle (y u).succ 0:=_D x (y u);have hnz : ¬ (_z z).SameCycle u.succ 0:=_D z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_U (_z x) hnx;rw [_ag,_T,_ah] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_ag y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ak (_z z) hnz;rw [_ag,_T,_ah] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_C (_z z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_ah y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _f hz_sc0,_bd (_z z) hnz,_T,_ah]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_z z).SameCycle u.succ e.succ:=fun h =>
     hne ((_P z u e).mp h)
   have h2 : ¬ (_z z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _D z e h.symm
   refine ⟨by rw [_bM (_z z) h1 h2,_T],fun hsc => ?_⟩
   rcases (_C (_z z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_z z).SameCycle u.succ e.succ:=(_P z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_C (_z z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _f hsc,_bd (_z z) hnz,_T,_ah,
     _f hse]
 · intro e;exact ⟨_T y e,fun f => _P y e f⟩

private lemma _cr {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _z x * t;let y':=t * _z y;let z':=_z z * t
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
   calc x' * y' * z'=t * _z x * (t * t) * _z y * _z z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_z x * _z y * _z z) * t:=by simp [t,mul_assoc]
     _=t * _z (x * y * z) * t:=by rw [← _c3,← _c3]
     _=1:=by rw [hxyz,_cq,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_t hmul];have htr_yz:=(_t hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_aa]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_J,_aa,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_J,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_aa,_J]⟩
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
       rw [← h',_X g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_z y).SameCycle u.succ 0:=_D y u;have hnz : ¬ (_z z).SameCycle u.succ 0:=_D z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _z x * t⁻¹ by rw [← htinv],_by,_ag]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ak (_z y) hny;rw [_ag,_T,_ah] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_U (_z z) hnz;rw [_ag,_T,_ah] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_z y).SameCycle u.succ e.succ:=fun h =>
     hne ((_P y u e).mp h)
   have h2 : ¬ (_z y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _D y e h.symm
   refine ⟨by rw [_bM (_z y) h1 h2,_T],fun hsc => ?_⟩
   rcases (_C (_z y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_z y).SameCycle u.succ e.succ:=(_P y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_C (_z y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _f hsc,_bd (_z y) hny,_T,_ah,
     _f hse]
 · intro e hne
   have h1 : ¬ (_z z).SameCycle u.succ e.succ:=fun h =>
     hne ((_P z u e).mp h)
   have h2 : ¬ (_z z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _D z e h.symm
   refine ⟨by rw [_b3 (_z z) h1 h2,_T],fun hsc => ?_⟩
   rcases (_q (_z z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_z z).SameCycle u.succ e.succ:=(_P z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_q (_z z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _f hsc,_aA (_z z) hnz,_T,_ah,
     _f hse]

private def _m (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a6 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_m d b c):_m d' b c:=by
 subst h;exact ht

private lemma _Q {d : ℕ} {b c:Multiset ℕ}
   (ht:_m d b c):_m d c b:=by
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
   intro w;rw [_x,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_s];exact _x x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_o,hfx,add_comm]
 · rw [_o,hfz]
 · rw [_o,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_x z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_x y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _cc:_m 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_bt (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _cd (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _cr hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _z x * t;let y':=t * _z y;let z':=_z z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_z x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _z x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _z x * t⁻¹) ^ n=t * (_z x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _z x * t⁻¹) ^ n=t * (_z x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_W x' g').card=(_W (_z x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_s] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_s] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_s,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_T,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _z x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_J]
     rw [h1,h2,_bx];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_aa]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_aa]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_an y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_an y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_F z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_F z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _V {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_m d b ((y0 - m)::ₘc)) :
   _m (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _f hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _f hu_face,hgoL]
 rcases _cw hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_z x * swap (y u).succ (0:Fin (d+1));let y1:=_z y;let z1:=swap u.succ (0:Fin (d+1)) * _z z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_F x (y u) g (y u)).mpr hu_face;rw [_f hsc_gu];have hns : ¬ (_z x).SameCycle (y u).succ 0:=_D x (y u);have ho:=_aA (_z x) hns;rw [_T,_ah,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_F x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_aa]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_aa] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bx y e w).mpr hw1,
       by simpa [y1,_J] using (_F x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_aa] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_an z u e w).mpr hw1,
       by simpa [y1,_J] using (_F x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _cd (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a6 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bL {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_m d b c) :
   _m (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_X,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_B,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_X,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_B,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_B]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_B]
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
   rw [_t hXYZ'];have htr_yz:=(_t hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_s] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_s,hsc_congr];exact _s.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_W Yp (e,k)=_W y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_s,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_W Zp (e,k)=_W z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_s,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_s,hXp_sc0] at h;exact _s.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_s,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_s.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_s.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_ai Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _i h with ⟨u,hu⟩;exact (_cs _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _i hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _cs p u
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
         rcases _i h with ⟨u,hu⟩;exact (_cs _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _i h with ⟨u,hu⟩;exact (_cs _ u).ne' hu)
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_az x;omega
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

private lemma _aH {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _ax (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_co hyc_in hy2_er))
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

private lemma _a4 (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _m d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _m d b c:=by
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
         subst hd1;exact _cc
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
         have hsub_s:=_Q hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_b (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_V (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_Q (_a6 (d':=d) (by omega) hatt)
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
         have hatt:=_V (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a6 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _m d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _ad hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
             have hatt:=_V (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a6 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _aQ hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _ax (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _m d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_Q hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_V (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_Q (_a6 (d':=d) (by omega) hatt)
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
               have hsub_s:=_Q hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_V (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_Q (_a6 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _Q (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _aQ hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _aQ hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _ad hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _ad hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _aH hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ax hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_V (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a6 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aH hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ax hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_V (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_Q (_a6 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_Y hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_ap hg_pos hgb;have hdc:=_ap hg_pos hgc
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
     have hpos':0 < (b'+c').gcd:=_Y (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bL hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a6 (Nat.div_mul_cancel hdg) hinf

private def _e (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _bj {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_e d b c w v):_e d' b c w v:=by
 subst h;exact ht

private lemma _c2 {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_e d b c w v):_e d c b v w:=by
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
 · rw [_o,hfx,add_comm c.card b.card]
 · rw [_o,hfz]
 · rw [_o,hfy]
 · rw [_am,hzu]
 · rw [_am,hyu]

private lemma _c0 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_a x₁ x₂) (_a y₁ y₂ * τ) (τ * _a z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_a x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_a y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bo]
     _=1:=by rw [hxyz₁,hxyz₂,_bN]
 rw [_aL hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_a y₁ y₂).SameCycle e₁ e₂ := _n y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_q (_a y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_q (_a y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _Z y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_q (_a y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _ae y₁ y₂ u₂⟩))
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
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_av,_Z,_X]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_Z]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_av]
           rw [hinv,Perm.mul_apply,_Z,_X,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aL hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_ae]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_av,_ae,_X]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_ae]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_av]
           rw [hinv,Perm.mul_apply,_ae,_X,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aL hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_X,hgbe]

private lemma _c4 {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _e d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _e d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_a x₁ x₂;let y':=_a y₁ y₂ * τ;let z' := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bo]
     _=1:=by rw [hxyz₁,hxyz₂,_bN]
 have htr':Transitive x' y' z' :=
   _c0 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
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
   have hmerge:=_U (_a y₁ y₂) (_n y₁ y₂ u₁ u₂);rw [_M,_a7,hyu₁,hyu₂,_I,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_L,
             cons_add,add_cons,_L]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_ak (_a z₁ z₂) (_n z₁ z₂ u₁ u₂);rw [_M,_a7,hzu₁,hzu₂,_I,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_L,
             cons_add,add_cons,_L]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _aO {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_m (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _e d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _i (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _f hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _f hxu₁,hgoL,hcard_sub]
 rcases _cw hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_z x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_z x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_z x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_aK _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_z y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_L]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _z z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _z z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _z z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_aK _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _bj hdim
 refine ⟨_z x₀ * swap (y₀ u₁).succ 0,_z y₀,swap u₁.succ 0 * _z z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _c6 {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_m (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _e d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _c2 (_aO hw2 hd1 (by omega) (_Q hmt))

private lemma _a0 {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_az p;omega

private lemma _ck {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _z x * t;let y':=t * _z y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_J]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_z x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _z x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_z x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_s] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_s] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_T]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _P x (y a) (y b)

private lemma _cj {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_e d (w::ₘbr) (v::ₘcr) w v) :
   _e (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _cr hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _z x * t;let y':=t * _z y;let z':=_z z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_a0 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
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

private lemma _bJ (t : ℕ) :
   ∀ {d w v : ℕ} {br cr:Multiset ℕ},
   _e d (w::ₘbr) (v::ₘcr) w v →
   _e (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_cj (ih ht);simpa [Nat.add_assoc] using h1

private lemma _aw {d w v : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w) (hv1:1≤ v) (hne:w≠ v)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hgcd:((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v) :
   _e d (w::ₘbr) (v::ₘcr) w v:=by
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
   have hmt:_m (d - w) br ((v - w)::ₘcr):=by
     apply _a4 (br.card+cr.card+1)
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
   have he1:_e (d - (w - 1)) (1::ₘbr) ((v - w+1)::ₘcr) 1 (v - w+1) :=
     _aO (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_bJ (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _bj h1 hsh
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
   have hmt:_m (d - v) ((w - v)::ₘbr) cr:=by
     apply _a4 (br.card+cr.card+1)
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
   have he1:_e (d - (v - 1)) ((w - v+1)::ₘbr) (1::ₘcr) (w - v+1) 1 :=
     _c6 (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_bJ (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _bj h1 hsh

private lemma _bG (t : ℕ) (ht:1≤ t):_m t {t} {t}:=by
 apply _a4 2
 · simp
 · exact Multiset.singleton_ne_zero _
 · exact Multiset.singleton_ne_zero _
 · intro x hx;rw [Multiset.mem_singleton.mp hx];omega
 · intro y hy;rw [Multiset.mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _a5 ht (gcd_dvd (by simp))
   omega

private lemma _bz {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_m dL brL (t::ₘcrL))
   (hR:_m dR (t::ₘbrR) crR) :
   _e (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_a0 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_e (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _aO (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_ai y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_ai z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_ai x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _c7 x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _i ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _f hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _f hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_a x₁ x₂ * swap j₁ j₂;let Y:=_a y₁ y₂ * swap i₁ i₂;let Z:=_a z₁ z₂;have hXYZ:X * Y * Z=1:=_be hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aW hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_a x₁ x₂).SameCycle j₁ j₂ := _n x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _n y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_U (_a x₁ x₂) hnot_x;rw [_I,_M,_a7,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_a0 x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_a0 x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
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
   have h:=_U (_a y₁ y₂) hnot_y;rw [_I,_M,_a7,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_a z₁ z₂ from rfl,_I,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_a y₁ y₂ * swap i₁ i₂ from rfl,_aA (_a y₁ y₂) hnot_y,
     _M,_a7,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_a z₁ z₂ from rfl,_M,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _aF {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_m d br cr) :
   _e (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_bz ht1 hd1 hmt (_bG t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_bj hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _bv {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_m d br cr) :
   _e (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _c2 (_aF ht1 hd1 ht_mem (_Q hmt))

private lemma _at {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_m d₂ B_t (v_t::ₘC_t)) :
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
 rcases _i hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _f hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _f hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_t hxyz₁'];rw [_t hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_t hxyz₂'];rw [_t hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_a x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_a z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_a y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_be hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aW hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_t hxyz];rw [_t halg'] at htr'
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
 have hnot_x : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _n x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _n z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_U (_a x₁⁻¹ x₂⁻¹) hnot_x
   rw [_I,_M,_a7,_o,_o,
     _am,_am,hfx₁,hfx₂,hfT_eq,_f hsc_x_z1,hxyu₀,
     _f hsc_x_z2,hxyu₂] at h
   rw [← _o X'] at h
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
 have hy_eq:y=_a y₁ y₂ := by simp [y,Y',_av]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_I,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_U (_a z₁⁻¹ z₂⁻¹) hnot_z
   rw [_I,_M,_a7,_o,_o,
     _am,_am,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _o Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_a p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Z,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_av,_Z,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Z,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_av,_Z,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_Z]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_q (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_q (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_a8 (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_a8 (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _n z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_am,_b3 (_a z₁⁻¹ z₂⁻¹) hw1 hw2,
     _M,_am]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_q (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_am,← _f hsc,
     _aA (_a z₁⁻¹ z₂⁻¹) hnot_z,_M,_a7,
     _am,_am,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _n x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_am,_b3 (_a x₁⁻¹ x₂⁻¹) hw1 hw2,
       _M,_am]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_am,← _f hjw,
       _aA (_a x₁⁻¹ x₂⁻¹) hnot_x,_M,_a7,
       _am,_am,_f hsc_x_z1,hxyu₀,_f hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_q (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _n x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_a8 (_a x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_M]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _as {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_m d₂ (w_t::ₘB_t) C_t) :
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
   rw [_t hxyz₁'];rw [_t hxyz₁] at htr₁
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
   intro a b;rw [_x,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_am,hz1_eq w]
   exact (_f (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _at x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_o,hfx₁]) (by rw [_o,hfz₁])
   (by rw [_o,hfy₁]) (by rw [_am,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_Q ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_t hxyz];rw [_t hXYZ] at htrX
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
   rw [_am];exact (_f (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_x]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_o,hfx,hcard_comm]
 · rw [_o,hfz]
 · rw [_o,hfy]
 · intro a b hab;rw [_x];exact hzsc a b ((_x _ _ _).mpr hab)
 · intro a b h1 h3;rw [_x];exact hzdisj a b (mt (_x _ _ _).mp h1) (mt (_x _ _ _).mp h3)
 · intro w hw;rw [_am,hzo_out w (mt (_x _ _ _).mp hw),_am]
 · intro w hw;rw [_am,hzo_in w ((_x _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_am,hyo w,_am]
 · intro a b;rw [_x,hysc a b,_x]

private lemma _c5 {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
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
 rcases _cr hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _z x * t;let y':=t * _z y;let z':=_z z * t;have hxpres:=_ck (x:=x) (y:=y) u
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

private lemma _bs (t : ℕ) :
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
   rcases _c5 x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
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
   rw [_aL hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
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
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_X,hgeb]⟩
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
   · intro w hw;rw [_s] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_s];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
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
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a0 y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a0 z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a0 x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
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

private lemma _cg (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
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
       · rw [huniv,Multiset.map_cons]
       · rw [huniv,Multiset.map_cons];congr 1;exact Multiset.map_congr rfl (fun r hr => (hother r (mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)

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
     rcases _bs tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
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
     rcases _bs tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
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
       exact ⟨hoL_E,by rw [← _f hsc12,hoL_E],hsc12⟩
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
       exact ⟨hoL_E,by rw [← _f hsc12,hoL_E],hsc12⟩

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

private lemma _b4 {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _m L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
 apply _a4 (L.card+1)
 · simp
 · exact hL_ne
 · exact Multiset.singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [Multiset.mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _a5 (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_b (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _bw (Y Z:List ℕ) (hk:2≤ Y.length) (hlen:Z.length=Y.length)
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
 have hres:=_cg k hk eE eO heE heO;dsimp only at hres;rw [hY_ms,hZ_ms] at hres;have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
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

private lemma _bR {d f1 f2 s dz : ℕ} {B_all Z_rem L1 L2:Multiset ℕ}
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
       fun w hw => (_f hw).symm.trans hz1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_f hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_m L1.sum L1 (L1.sum::ₘ0):=by simpa using _b4 hL10 hL1
     rcases _at x y z u1 hxyz htr (by rw [hfx,cons_swap]) hfy hfz hz1 hx1 hst with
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
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_f hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_m L2.sum L2 (L2.sum::ₘ0):=by simpa using _b4 hL20 hL2
   have hz1_u2:oL z1 (emb1 u2)=dz+L1.sum:=hzo_in1 u2 hzsc
   have hx1_u2:oL x1 (y1 (emb1 u2))=f2:=by rw [(hxo_out1 u2 hxnot).1,hx2]
   rcases _at x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hz1_u2 hx1_u2 hst2 with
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

private lemma _bQ {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2:Multiset ℕ}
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
       fun w hw => (_f hw).symm.trans hy1,fun _ => rfl,fun _ _ => Iff.rfl,
       fun w hw => ⟨(_f hw).symm.trans hx1,hw⟩,fun w hw => ⟨rfl,hw⟩,fun _ _ h => h⟩
   · have hst:_m L1.sum (L1.sum::ₘ0) L1:=by simpa using _Q (_b4 hL10 hL1)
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
   intro w hw;have hnot1 : ¬ x.SameCycle (y u1) (y w):=fun h => hxnot (h.trans hw.symm);exact ⟨(hxo_out1 w hnot1).1.trans ((_f hw).symm.trans hx2),hxsc1 u2 w hw⟩
 · have hst2:_m L2.sum (L2.sum::ₘ0) L2:=by simpa using _Q (_b4 hL20 hL2)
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

private lemma _bi {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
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
       · rw [huniv,Multiset.map_cons];simp [zdeg,i0]
       · rw [huniv,Multiset.map_cons];simp only [zdeg,i0,Nat.lt_succ_self,↓reduceIte];congr 1
         exact Multiset.map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hz_erase with ⟨Rz,hRz0,hRz1⟩
     have hfz0':fullCycleType z0=Z_deg i0::ₘ(Rz+C_extra):=by rw [hfz0,hRz0,cons_add]
     rcases _bR (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _f hsc,hoE],hsc⟩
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

private lemma _bh {k D f1 f2 s m : ℕ} (hk:2≤ k) (hm:1≤ m)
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
       · rw [huniv,Multiset.map_cons];simp [ydeg,i0]
       · rw [huniv,Multiset.map_cons];simp only [ydeg,i0,Nat.lt_succ_self,↓reduceIte];congr 1
         exact Multiset.map_congr rfl (fun a ha => by
           have hne:a.val≠ n:=fun h => (mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
           by_cases hlt:a.val < n
           · simp [hlt,Nat.lt_succ_of_lt hlt]
           · simp [hlt,show ¬ (a.val < n+1) by omega])
     rcases hy_erase with ⟨Ry,hRy0,hRy1⟩
     have hfy0':fullCycleType y0=Y_deg i0::ₘ(Ry+B_extra):=by rw [hfy0,hRy0,cons_add]
     have hx_not0 : ¬ x0.SameCycle (y0 (uO0 (predK i0))) (y0 (uE0 i0)):=fun h =>
       (hx0 i0).2.2 ((hxsc0 i0 (predK i0)).1.trans h)
     rcases _bQ (L1:=Multiset.replicate (r1 i0) m) (L2:=Multiset.replicate (r2 i0) m)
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
         exact ⟨hoE,by rw [← _f hsc,hoE],hsc⟩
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

private def _cx (d : ℕ) (a b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _b5 (Y Z:List ℕ) (hk:2≤ Y.length)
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
   _cx (Y.sum+(Tz1+Tz2) * mb+(Ty1+Ty2) * mc)
     ((k+Tz1+Ty1)::ₘ(k+Tz2+Ty2) ::ₘ
       Multiset.replicate (Y.sum - 2 * k+(Tz1+Tz2) * (mb - 1)+(Ty1+Ty2) * (mc - 1)) 1)
     (ofList (ofFn Y_new)+Multiset.replicate (Tz1+Tz2) mb)
     (ofList (ofFn Z_new)+Multiset.replicate (Ty1+Ty2) mc)
     (Y_new i₀) (Z_new i₀):=by
 intro k Tz1 Tz2 Ty1 Ty2 Y_new Z_new
 rcases _bw Y Z hk hlen hY2 hZ2 hsum r0 hr0 hpref with
   ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
 have hofY:ofFn (fun i:Fin k => Y[i.val])=Y:=List.ofFn_getElem
 have hofZ:ofFn (fun i:Fin k => Z[i.val]'(by omega))=Z:=by
   apply ext_getElem (by rw [length_ofFn,hlen])
   intro n h1 h2;simp
 have hfy0':fullCycleType y0=ofList (ofFn (fun i:Fin k => Y[i.val]))+0:=by
   rw [hfy0,hofY,add_zero]
 have hfz0':fullCycleType z0=ofList (ofFn (fun i:Fin k => Z[i.val]'(by omega)))+0:=by
   rw [hfz0,hofZ,add_zero]
 rcases _bi hk (by omega:1≤ mb) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
   hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 rz1 rz2 with
   ⟨x1,y1,z1,uE1,uO1,hxyz1,htr1,hfx1,hfy1,hfz1,hy1,hz1,hx1,hyd1,hzd1,hxsc1⟩
 have hfy1':fullCycleType y1 =
     ofList (ofFn (fun i:Fin k => Y[i.val]))+Multiset.replicate (Tz1+Tz2) mb:=by
   rw [hfy1,add_zero]
 rcases _bh hk (by omega:1≤ mc) x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1
   hfy1' hfz1 hy1 hz1 hx1 hyd1 hzd1 hxsc1 ry1 ry2 with
   ⟨x2,y2,z2,uE2,uO2,hxyz2,htr2,hfx2,hfy2,hfz2,hy2,hz2,_,_,_,_⟩
 rw [add_zero] at hfz2;exact ⟨x2,y2,z2,uE2 i₀,hxyz2,htr2,hfx2,hfy2,hfz2,(hy2 i₀).1,(hz2 i₀).1⟩

private lemma _y (M:Multiset ℕ) (m : ℕ) :
   (M.map (m * ·)).sum=m * M.sum:=by
 induction M using induction_on with
 | empty => simp
 | cons a s ih => simp [ih,mul_add]

private lemma _aZ {g a m : ℕ} (hg:g ∣ a) (hcop:Nat.Coprime a m) :
   Nat.Coprime g m :=
 hcop.coprime_dvd_left hg

private lemma _aY {a r m : ℕ} (hmod:a % m=r) (hcop:Nat.Coprime r m) :
   Nat.Coprime a m:=by
 have h1:a=m * (a / m)+r:=by
   have:=Nat.div_add_mod a m;omega
 rw [h1,add_comm,Nat.coprime_add_mul_left_left];exact hcop

private lemma _bV {w v r m : ℕ} (hm:2≤ m) (hr:r < m)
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
   exact _aY hsub_mod hcop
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
   exact _aY hsub_mod hcop_mr

private lemma _bF {dT m r wT vT : ℕ} {BT0 CT0:Multiset ℕ}
   (hm:2≤ m) (hcop:Nat.Coprime r m)
   (hw1:1≤ wT) (hwm:wT % m=r)
   (hv1:1≤ vT)
   (hB0 : ∀ x ∈ BT0,1≤ x) (hC0 : ∀ y ∈ CT0,1≤ y)
   (hBsum:wT+m * BT0.sum=dT) (hCsum:vT+m * CT0.sum=dT) :
   _m dT (wT::ₘBT0.map (m * ·)) (vT::ₘCT0.map (m * ·)):=by
 let b:=wT::ₘBT0.map (m * ·)
 let c:=vT::ₘCT0.map (m * ·)
 have hb_sum:b.sum=dT:=by
   simp [b,_y,hBsum]
 have hc_sum:c.sum=dT:=by
   simp [c,_y,hCsum]
 have hb_pos : ∀ x ∈ b,0 < x:=by
   intro x hx;rcases mem_cons.mp hx with rfl | hx'
   · omega
   · rcases mem_map.mp hx' with ⟨u,hu,rfl⟩;have hu1:=hB0 u hu;nlinarith only [hm,hu1]
 have hc_pos : ∀ y ∈ c,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · omega
   · rcases mem_map.mp hy' with ⟨u,hu,rfl⟩;have hu1:=hC0 u hu;nlinarith only [hm,hu1]
 let g:=(b+c).gcd;have hg_wT:g ∣ wT:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hg_vT:g ∣ vT:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)));have hg_cop:Nat.Coprime g m:=_aZ hg_wT (_aY hwm hcop)
 have hgw:g≤ wT:=_a5 (by clear * - hw1;omega) hg_wT
 have hgv:g≤ vT:=_a5 (by clear * - hv1;omega) hg_vT
 have hB_ge : ∀ x ∈ BT0.map (m * ·),2 * g≤ x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_a5 (by have:=hB0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hC_ge : ∀ y ∈ CT0.map (m * ·),2 * g≤ y:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hy)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_a5 (by have:=hC0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hB_sum_ge:BT0.card * (2 * g)≤ (BT0.map (m * ·)).sum:=by
   have:=_b hB_ge;simpa using this
 have hC_sum_ge:CT0.card * (2 * g)≤ (CT0.map (m * ·)).sum:=by
   have:=_b hC_ge;simpa using this
 have hgcd_le:g * (b.card+c.card - 1)≤ dT:=by
   have hbc_card:b.card+c.card - 1=BT0.card+CT0.card+1:=by
     simp [b,c];omega
   rw [hbc_card]
   have h2d:2 * dT=wT+(BT0.map (m * ·)).sum+vT+(CT0.map (m * ·)).sum:=by
     have h1:(BT0.map (m * ·)).sum=m * BT0.sum:=_y BT0 m
     have h2:(CT0.map (m * ·)).sum=m * CT0.sum:=_y CT0 m
     clear * - hBsum hCsum h1 h2;omega
   nlinarith only [h2d,hgw,hgv,hB_sum_ge,hC_sum_ge]
 exact _a4 (b.card+c.card) rfl cons_ne_zero
   cons_ne_zero hb_pos hc_pos hb_sum hc_sum hgcd_le

private lemma _b6 {d2 m w2 v2 vT : ℕ} {BT2 CT2_rem:Multiset ℕ}
   (hm:2≤ m)
   (hw2:1≤ w2) (hv2:1≤ v2) (hne:w2≠ v2)
   (hcop:Nat.Coprime (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) m)
   (hBT2_ne:BT2≠ 0) (hvT:1≤ vT)
   (hB0 : ∀ x ∈ BT2,1≤ x) (hC0 : ∀ y ∈ CT2_rem,1≤ y)
   (hBsum:w2+m * BT2.sum=d2) (hCsum:v2+vT+m * CT2_rem.sum=d2) :
   _e d2 (w2::ₘBT2.map (m * ·)) (v2::ₘvT::ₘCT2_rem.map (m * ·)) w2 v2:=by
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
 have hbsum':w2+br.sum=d2:=by simp [br,_y,hBsum]
 have hcsum':v2+cr.sum=d2:=by
   simp only [cr,sum_cons,_y];clear * - hCsum;omega
 let Δ := Int.natAbs ((w2 : ℤ) - (v2 : ℤ))
 have hΔ_pos:0 < Δ := by
   dsimp [Δ];clear * - hne;omega
 let g:=(Δ ::ₘ (br+cr)).gcd;have hg_Δ : g ∣ Δ := gcd_dvd (mem_cons_self _ _)
 have hg_vT:g ∣ vT :=
   gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_self _ _))))
 have hg_cop:Nat.Coprime g m:=_aZ hg_Δ hcop;have hgΔ_le:g≤ Δ := _a5 hΔ_pos hg_Δ
 have hgvT_le:g≤ vT:=_a5 (by clear * - hvT;omega) hg_vT
 have hB_ge : ∀ x ∈ br,2 * g≤ x:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_a5 (by have:=hB0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hC_ge : ∀ y ∈ CT2_rem.map (m * ·),2 * g≤ y:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
   have hgd:g ∣ m * u :=
     gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr (mem_cons_of_mem hy))))
   have hgu:g ∣ u:=hg_cop.dvd_of_dvd_mul_left hgd
   have hgle:g≤ u:=_a5 (by have:=hC0 u hu;clear * - this;omega) hgu
   nlinarith only [hm,hgle]
 have hB_sum_ge:BT2.card * (2 * g)≤ br.sum:=by
   have:=_b hB_ge;simpa [br] using this
 have hC_sum_ge:CT2_rem.card * (2 * g)≤ (CT2_rem.map (m * ·)).sum:=by
   have:=_b hC_ge;simpa using this
 have hgcd_le:g * (br.card+cr.card)≤ d2 - min w2 v2:=by
   have hcard:br.card+cr.card=BT2.card+CT2_rem.card+1:=by
     simp [br,cr];omega
   rw [hcard]
   have h2:2 * (d2 - min w2 v2)=br.sum+(vT+(CT2_rem.map (m * ·)).sum) + Δ := by
     have h1:cr.sum=vT+(CT2_rem.map (m * ·)).sum:=by simp [cr]
     dsimp [Δ];clear * - hbsum' hcsum' h1;omega
   nlinarith only [h2,hgΔ_le,hgvT_le,hB_sum_ge,hC_sum_ge]
 exact _aw hw2 hv2 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum' hcsum' hgcd_le

private lemma _aJ {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (hcr_pos : ∀ y ∈ cr,0 < y) (hcsum:v1+cr.sum=d) :
   _e d {d} (v1::ₘcr) d v1:=by
 have hd_pos:0 < d:=by clear * - hv1 hcsum;omega
 have hb_pos : ∀ x ∈ ({d}:Multiset ℕ),0 < x:=by
   intro x hx;simp at hx;omega
 have hc_pos : ∀ y ∈ v1::ₘcr,0 < y:=by
   intro y hy;rcases mem_cons.mp hy with rfl | hy'
   · omega
   · exact hcr_pos y hy'
 let g:=(({d}:Multiset ℕ)+(v1::ₘcr)).gcd
 have hc_ge : ∀ y ∈ v1::ₘcr,g≤ y:=fun y hy =>
   _a5 (hc_pos y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
 have hsum_ge:(v1::ₘcr).card * g≤ (v1::ₘcr).sum:=_b hc_ge
 have hgcd_le:g * (({d}:Multiset ℕ).card+(v1::ₘcr).card - 1)≤ d:=by
   have hcard:({d}:Multiset ℕ).card+(v1::ₘcr).card - 1=(v1::ₘcr).card:=by simp
   have hsum:(v1::ₘcr).sum=d:=by simp [hcsum]
   rw [hcard,mul_comm];omega
 have hmt:_m d {d} (v1::ₘcr) :=
   _a4 (({d}:Multiset ℕ).card+(v1::ₘcr).card) rfl
     (Multiset.singleton_ne_zero d) cons_ne_zero
     hb_pos hc_pos (by simp) (by simp [hcsum]) hgcd_le
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩
 have hv1_mem:v1 ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hv1_mem with ⟨u,hzu⟩;have hyu:oL y u=d:=_b2 hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _ac {d p q s m r b0 c0 c_gl w1 v1 : ℕ}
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
   (hT1:_e (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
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
 have hT2:_e d2 (w2::ₘB02.map (m * ·))
     (v2::ₘv::ₘC02.map (m * ·)) w2 v2:=by
   by_cases hB02_0:B02=0
   ·
     have hd2_eq:d2=w2:=by dsimp [d2];rw [hB02_0];simp
     have hcr_pos : ∀ y ∈ v::ₘC02.map (m * ·),0 < y:=by
       intro y hy;rcases mem_cons.mp hy with rfl | hy'
       · dsimp [v];nlinarith only [hm,hc0_pos]
       · rcases mem_map.mp hy' with ⟨u,hu,rfl⟩;have hu1:=hC02_pos u hu;nlinarith only [hm,hu1]
     have hcsum':v2+(v::ₘC02.map (m * ·)).sum=d2:=by
       simp [_y];clear * - hd2_c;omega
     have hst:=_aJ hv2_pos hcr_pos hcsum';simpa [hB02_0,hd2_eq] using hst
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
         · rw [habs_eq];exact _aY
             (by rw [add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]) hcop
       · let Kn : ℕ := Int.natAbs K
         have hK_eq:K = -(Kn : ℤ):=by dsimp [Kn];omega
         have h1:=_bV hm hr hcop
           (w:=r) (v:=m * Kn) (Nat.mod_eq_of_lt hr) (dvd_mul_right m Kn)
         have hdiff_eq':(w2 : ℤ) - (v2 : ℤ)=(r : ℤ) - ((m * Kn : ℕ) : ℤ):=by
           rw [hdiff2',hK_eq];push_cast;ring
         refine ⟨?_,?_⟩
         · intro heq
           have:(r : ℤ) - ((m * Kn : ℕ) : ℤ)=0:=by rw [← hdiff_eq',heq,sub_self]
           exact h1.1 (by omega)
         · rw [hdiff_eq'];exact h1.2
     exact _b6 hm hw2_pos hv2_pos hne_cop.1 hne_cop.2
       hB02_0 (by dsimp [v];nlinarith only [hm,hc0_pos]) hB02_pos hC02_pos rfl hd2_c
 rcases _c4 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _bq hd12;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · have hB0_c:B0.card=B01.card+B02.card:=by rw [hB_split,card_add]
   have hC0_c:C0.card=C01.card+C02.card+1:=by
     rw [hC_split,card_cons,card_add]
   have hf1':(B01.map (m * ·)).card+(C01.map (m * ·)).card+1=p:=by
     simp [hf1]
   have hf2':(B02.map (m * ·)).card+(v::ₘC02.map (m * ·)).card+1=q:=by
     simp;clear * - hcard hB0_c hC0_c hf1;omega
   have hp_le_d1:p≤ d1:=by
     have h1:B01.card≤ B01.sum:=by
       have:=_b hB01_pos;simpa using this
     have h2:C01.card≤ C01.sum:=by
       have:=_b hC01_pos;simpa using this
     have h2d1:2 * d1=w1+v1+m * B01.sum+m * C01.sum:=by
       dsimp [d1] at hd1_c ⊢;clear * - hd1_c;omega
     nlinarith only [hm,h1,h2,h2d1,hw1_pos,hv1_pos,hf1]
   have hq_le_d2:q≤ d2:=by
     have h1:B02.card≤ B02.sum:=by
       have:=_b hB02_pos;simpa using this
     have h2:C02.card≤ C02.sum:=by
       have:=_b hC02_pos;simpa using this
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
 · rw [hfz,hC_split,Multiset.map_cons,map_add]
   have hv_eq:v1+v2=m * c_gl:=by dsimp [v2];clear * - hv1_lt;omega
   rw [hv_eq];simp only [← singleton_add];abel

private lemma _af {d p q s m r b0 c0 c_gl : ℕ}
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
   have hT1:_e (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
       (v1::ₘC01.map (m * ·)) w1 v1:=by
     apply _aw (by dsimp [w1];omega) (by dsimp [v1];omega)
       (by dsimp [w1,v1];nlinarith only [hm,hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
       (by simp [_y])
     · simp only [_y];dsimp [w1,v1,Δ0]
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
   exact _ac hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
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
   have hT1:_e (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
       (v1::ₘC01.map (m * ·)) w1 v1:=by
     apply _aw (by dsimp [w1];omega) (by dsimp [v1];omega)
       (by dsimp [w1,v1];nlinarith only [hm,hΔ0_pos]) hbr_ne hcr_ne hbr_pos hcr_pos
       (by simp [_y])
     · simp only [_y];dsimp [w1,v1,Δ0]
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
   exact _ac hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hB_split hC_split hf1 (by dsimp [w1];omega) hw1_lt
     (by dsimp [v1];omega) hv1_lt hdiff_eq hT1

private lemma _aR {d p q s m r b0 c0 c_gl : ℕ}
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
 have hT1:_e (w1+m * (0:Multiset ℕ).sum)
     (w1::ₘ(0:Multiset ℕ).map (m * ·)) (v1::ₘC01.map (m * ·)) w1 v1:=by
   have hcr_pos : ∀ y ∈ C01.map (m * ·),0 < y:=by
     intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
     have hu1:=hC0_pos u (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hu)))
     nlinarith only [hm,hu1]
   have hst:=_aJ (d:=w1) (v1:=1) (cr:=C01.map (m * ·))
     (by omega) hcr_pos (by simp [w1,_y])
   simpa [v1] using hst
 exact _ac hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard (by simp:B0=0+B0) hC_split (by simp [hC01_card];omega)
   (by dsimp [w1];omega) hw1_lt (by dsimp [v1];omega) hv1_lt
   (by dsimp [w1,v1];simp) hT1

private lemma _bn {d p q s m r b0 c0 c_gl : ℕ}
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
 have hT1:_e (w1+m * B01.sum) (w1::ₘB01.map (m * ·))
     (v1::ₘ(0:Multiset ℕ).map (m * ·)) w1 v1:=by
   have hbr_pos : ∀ x ∈ B01.map (m * ·),0 < x:=by
     intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩
     have hu1:=hB0_pos u (by rw [hB_split];exact mem_add.mpr (Or.inl hu))
     nlinarith only [hm,hu1]
   have hst:=_c2 (_aJ (d:=v1) (v1:=1) (cr:=B01.map (m * ·))
     (by omega) hbr_pos (by simp [v1,_y]))
   simpa [w1,v1] using hst
 exact _ac hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard hB_split (by simpa using hC_split:C0=c_gl::ₘ(0+C02))
   (by simp [hB01_card];omega) (by dsimp [w1];omega) hw1_lt
   (by dsimp [v1];omega) hv1_lt (by dsimp [w1,v1];simp) hT1

private lemma _bD {d p q s m r b0 c0 c_gl x_star : ℕ}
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
   (hmt:_m (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·))) :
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
 have hT1_raw:_e (m * B01.sum+t+1)
     ((t+1)::ₘB01.map (m * ·)) ((t+1)::ₘC01.map (m * ·)) (t+1) (t+1):=by
   rcases mem_add.mp hx_mem with h1 | h2
   · exact _bv ht1 hd0_pos (mem_map_of_mem _ h1) hmt
   · exact _aF ht1 hd0_pos (mem_map_of_mem _ h2) hmt
 have hT1:_e ((t+1)+m * B01.sum)
     ((t+1)::ₘB01.map (m * ·)) ((t+1)::ₘC01.map (m * ·)) (t+1) (t+1) :=
   _bj (by omega) hT1_raw
 exact _ac hm hr hcop hp3 hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard hB_split hC_split hf1 (by omega) hw1_lt (by omega) hv1_lt
   (by simp [heq]) hT1

private lemma _cf {d w v : ℕ} {B C:Multiset ℕ}
   (hB:Branch d B) (hC:Branch d C)
   (hBcard:4≤ B.card) (hCcard:4≤ C.card)
   (hw_mem:w ∈ B) (hBmax : ∀ x ∈ B,x≤ w)
   (hv_mem:v ∈ C) (hCmax : ∀ y ∈ C,y≤ v)
   (hvw:v≤ w)
   (hm2:2≤ ((B.erase w)+(C.erase v)).gcd) :
   let m:=((B.erase w)+(C.erase v)).gcd
   ∃ (B0 C0:Multiset ℕ) (r b0 c0 : ℕ),
     2≤ m∧1≤ r∧r < m∧Nat.Coprime r m ∧
     1≤ c0∧c0≤ b0 ∧
     w=r+m * b0∧v=r+m * c0 ∧
     B=(r+m * b0)::ₘB0.map (m * ·) ∧
     C=(r+m * c0)::ₘC0.map (m * ·) ∧
     3≤ B0.card∧3≤ C0.card ∧
     (∀ x ∈ B0,1≤ x∧x≤ b0) ∧
     (∀ y ∈ C0,1≤ y∧y≤ c0) ∧
     (r+m * b0)+m * B0.sum=d ∧
     (r+m * c0)+m * C0.sum=d ∧
     (B0+C0).gcd=1:=by
 intro m
 have hm_pos:0 < m:=by clear * - hm2;omega
 let Bp:=B.erase w;let Cp:=C.erase v;have hB_eq:B=w::ₘBp:=(cons_erase hw_mem).symm;have hC_eq:C=v::ₘCp:=(cons_erase hv_mem).symm
 have hBp_dvd : ∀ x ∈ Bp,m ∣ x:=fun x hx =>
   gcd_dvd (mem_add.mpr (Or.inl hx))
 have hCp_dvd : ∀ y ∈ Cp,m ∣ y:=fun y hy =>
   gcd_dvd (mem_add.mpr (Or.inr hy))
 let B0:=Bp.map (· / m)
 let C0:=Cp.map (· / m)
 have hB0_map:B0.map (m * ·)=Bp:=(_ap hm_pos hBp_dvd).1
 have hC0_map:C0.map (m * ·)=Cp:=(_ap hm_pos hCp_dvd).1
 have hB0_sum:m * B0.sum=Bp.sum:=by
   rw [mul_comm];exact (_ap hm_pos hBp_dvd).2
 have hC0_sum:m * C0.sum=Cp.sum:=by
   rw [mul_comm];exact (_ap hm_pos hCp_dvd).2
 let r:=d % m;have hr_lt:r < m:=Nat.mod_lt d hm_pos
 have hw_sum:w+m * B0.sum=d:=by
   have:=congrArg Multiset.sum hB_eq;rw [hB.2.1,sum_cons,← hB0_sum] at this;exact this.symm
 have hv_sum:v+m * C0.sum=d:=by
   have:=congrArg Multiset.sum hC_eq;rw [hC.2.1,sum_cons,← hC0_sum] at this;exact this.symm
 have hw_mod:w % m=r:=by
   dsimp [r];rw [← hw_sum,Nat.add_mul_mod_self_left]
 have hv_mod:v % m=r:=by
   dsimp [r];rw [← hv_sum,Nat.add_mul_mod_self_left]
 let b0:=w / m;let c0:=v / m
 have hw_eq:w=r+m * b0:=by
   have:=Nat.div_add_mod w m;dsimp [b0];rw [hw_mod] at this;clear * - this;omega
 have hv_eq:v=r+m * c0:=by
   have:=Nat.div_add_mod v m;dsimp [c0];rw [hv_mod] at this;clear * - this;omega
 have hcop:Nat.Coprime r m:=by
   apply Nat.eq_one_of_dvd_one;rw [← hB.2.2.2];apply Multiset.dvd_gcd.mpr;intro x hx;rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | hx'
   · rw [hw_eq];exact dvd_add (Nat.gcd_dvd_left r m) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r m) b0)
   · exact dvd_trans (Nat.gcd_dvd_right r m) (hBp_dvd x hx')
 have hr_pos:1≤ r:=by
   by_contra h0;have hr0:r=0:=by omega
   rw [hr0,Nat.coprime_zero_left] at hcop;clear * - hcop hm2;omega
 have hB0_card:3≤ B0.card:=by
   have:B.card=Bp.card+1:=by rw [hB_eq,card_cons]
   simp only [B0,card_map];clear * - hBcard this;omega
 have hC0_card:3≤ C0.card:=by
   have:C.card=Cp.card+1:=by rw [hC_eq,card_cons]
   simp only [C0,card_map];clear * - hCcard this;omega
 have hB0_bd : ∀ x ∈ B0,1≤ x∧x≤ b0:=by
   intro x hx;rcases mem_map.mp hx with ⟨u,hu,rfl⟩;have hu_B:u ∈ B:=mem_of_mem_erase hu;have hu_pos:0 < u:=hB.1 u hu_B;have hu_dvd:m ∣ u:=hBp_dvd u hu;have hu_le:u≤ w:=hBmax u hu_B;rcases hu_dvd with ⟨k,rfl⟩;have hk_eq:m * k / m=k:=Nat.mul_div_cancel_left k hm_pos;rw [hk_eq];refine ⟨?_,?_⟩
   · by_contra h0;have:k=0:=by omega
     rw [this,mul_zero] at hu_pos;omega
   · by_contra hgt
     have h1:b0+1≤ k:=by omega
     have h2:m * (b0+1)≤ m * k:=Nat.mul_le_mul_left m h1;nlinarith only [hw_eq,hr_lt,hu_le,h2]
 have hC0_bd : ∀ y ∈ C0,1≤ y∧y≤ c0:=by
   intro y hy;rcases mem_map.mp hy with ⟨u,hu,rfl⟩;have hu_C:u ∈ C:=mem_of_mem_erase hu;have hu_pos:0 < u:=hC.1 u hu_C;have hu_dvd:m ∣ u:=hCp_dvd u hu;have hu_le:u≤ v:=hCmax u hu_C;rcases hu_dvd with ⟨k,rfl⟩;have hk_eq:m * k / m=k:=Nat.mul_div_cancel_left k hm_pos;rw [hk_eq];refine ⟨?_,?_⟩
   · by_contra h0;have:k=0:=by omega
     rw [this,mul_zero] at hu_pos;omega
   · by_contra hgt
     have h1:c0+1≤ k:=by omega
     have h2:m * (c0+1)≤ m * k:=Nat.mul_le_mul_left m h1;nlinarith only [hv_eq,hr_lt,hu_le,h2]
 have hc0_pos:1≤ c0:=by
   have hC0_ne:C0≠ 0:=card_pos.mp (by clear * - hC0_card;omega)
   rcases exists_mem_of_ne_zero hC0_ne with ⟨y,hy⟩;have ⟨h1,h2⟩:=hC0_bd y hy;clear * - h1 h2;omega
 have hc0_le_b0:c0≤ b0:=by
   by_contra hgt
   have h1:b0+1≤ c0:=by clear * - hgt;omega
   have h2:m * (b0+1)≤ m * c0:=Nat.mul_le_mul_left m h1;nlinarith only [hw_eq,hv_eq,hvw,h2,hm_pos]
 have hgcd0:(B0+C0).gcd=1:=by
   set g:=(B0+C0).gcd
   have hmg_dvd:m * g ∣ m:=by
     apply Multiset.dvd_gcd.mpr;intro x hx;rcases mem_add.mp hx with hxB | hxC
     · change x ∈ Bp at hxB;rw [← hB0_map] at hxB;rcases mem_map.mp hxB with ⟨u,hu,rfl⟩;exact Nat.mul_dvd_mul_left m (gcd_dvd (mem_add.mpr (Or.inl hu)))
     · change x ∈ Cp at hxC;rw [← hC0_map] at hxC;rcases mem_map.mp hxC with ⟨u,hu,rfl⟩;exact Nat.mul_dvd_mul_left m (gcd_dvd (mem_add.mpr (Or.inr hu)))
   have hg_le:g≤ 1:=by
     have hg_pos:0 < g:=by
       apply _Y
       · exact card_pos.mp (by simp only [card_add];clear * - hB0_card;omega)
       · intro x hx;rcases mem_add.mp hx with h1 | h2
         · have:=(hB0_bd x h1).1;clear * - this;omega
         · have:=(hC0_bd x h2).1;clear * - this;omega
     have hle:=Nat.le_of_dvd hm_pos hmg_dvd;nlinarith only [hm_pos,hg_pos,hle]
   have hg_pos:0 < g:=_Y
     (card_pos.mp (by simp only [card_add];clear * - hB0_card;omega))
     (fun x hx => by
       rcases mem_add.mp hx with h1 | h2
       · have:=(hB0_bd x h1).1;clear * - this;omega
       · have:=(hC0_bd x h2).1;clear * - this;omega)
   clear * - hg_le hg_pos;omega
 exact ⟨B0,C0,r,b0,c0,hm2,hr_pos,hr_lt,hcop,hc0_pos,hc0_le_b0,hw_eq,hv_eq,
   by rw [hB_eq,hw_eq,hB0_map],by rw [hC_eq,hv_eq,hC0_map],
   hB0_card,hC0_card,hB0_bd,hC0_bd,by rwa [← hw_eq],by rwa [← hv_eq],hgcd0⟩

private lemma _bH {d p q s m r b0 c0 w_c : ℕ}
   {B0 C0 B01 B0_rem C01 C0_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (_hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (Y_base Z_base:List ℕ) (hk2:2≤ Y_base.length)
   (hZ_len:Z_base.length=Y_base.length)
   (hY_pos : ∀ x ∈ Y_base,1≤ x) (hZ_pos : ∀ y ∈ Z_base,1≤ y)
   (hYZ_sum:Y_base.sum=Z_base.sum)
   (hpref : ∀ i:Fin Y_base.length,
     let Qprev : ℤ := ∑ j:Fin Y_base.length,
       if j.val < i.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z_base[i.val]'(by omega) : ℤ) - (Y_base[i.val] : ℤ))
     0≤ Qcur∧Qprev≤ (Y_base[i.val] : ℤ) - 1)
   (rz1 rz2 ry1 ry2:Fin Y_base.length→ ℕ)
   (hf1_eq:Y_base.length+(∑ i:Fin Y_base.length,rz1 i)+(∑ i:Fin Y_base.length,ry1 i)=p)
   (hwc_eq:w_c=Y_base[0]'(by clear * - hk2;omega) +
     (ry1 ⟨0,by clear * - hk2;omega⟩+ry2 ⟨0,by clear * - hk2;omega⟩))
   (hwc_le:w_c≤ b0)
   (hB0_eq:B0=B01+B0_rem)
   (hC0_eq:C0=C01+C0_rem)
   (hB01_eq:w_c::ₘB01 =
     ofList (ofFn fun i:Fin Y_base.length => Y_base[i.val]+(ry1 i+ry2 i)) +
     Multiset.replicate ((∑ i:Fin Y_base.length,rz1 i)+(∑ i:Fin Y_base.length,rz2 i)) 1)
   (hC01_eq:C01 =
     ofList (ofFn fun i:Fin Y_base.length => Z_base[i.val]'(by omega)+(rz1 i+rz2 i)) +
     Multiset.replicate ((∑ i:Fin Y_base.length,ry1 i)+(∑ i:Fin Y_base.length,ry2 i)) 1) :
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
 let Zm:=Z_base.map (m * ·)
 have hYm_len:Ym.length=k:=by simp [Ym,k]
 have hZm_len:Zm.length=Ym.length:=by simp [Zm,Ym,hZ_len]
 have hmap_sum : ∀ L:List ℕ,(L.map (m * ·)).sum=m * L.sum:=by
   intro L;induction L with
   | nil => simp
   | cons a l ih => simp [ih,mul_add]
 have hYm_sum:Ym.sum=m * Y_base.sum:=hmap_sum Y_base;have hZm_sum:Zm.sum=m * Z_base.sum:=hmap_sum Z_base
 have hYm_ge2 : ∀ x ∈ Ym,2≤ x:=by
   intro x hx;rcases List.mem_map.mp hx with ⟨u,hu,rfl⟩;have:=hY_pos u hu;nlinarith only [hm,this]
 have hZm_ge2 : ∀ y ∈ Zm,2≤ y:=by
   intro y hy;rcases List.mem_map.mp hy with ⟨u,hu,rfl⟩;have:=hZ_pos u hu;nlinarith only [hm,this]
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
         if j.val < i0.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0):=by
     rw [Finset.mul_sum]
     refine sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun j _ => ?_)
     simp only [finCongr_apply,Fin.val_cast,i0]
     by_cases hj:j.val < i.val
     · rw [if_pos hj,if_pos hj]
       have hZj:Zm[j.val]'(by omega)=m * Z_base[j.val]'(by clear * - j hYm_len hZ_len;omega):=by
         simp [Zm]
       have hYj:Ym[j.val]=m * Y_base[j.val]'(by clear * - j hYm_len;omega):=by
         simp [Ym]
       rw [hZj,hYj];simp only [Nat.cast_mul];ring
     · rw [if_neg hj,if_neg hj,mul_zero]
   have hZi:Zm[i.val]'(by omega)=m * Z_base[i0.val]'(by clear * - i0 hZ_len;omega):=by simp [Zm,i0]
   have hYi:Ym[i.val]=m * Y_base[i0.val]:=by simp [Ym,i0]
   rw [hq_eq,hZi,hYi,zero_add,zero_add];simp only [Nat.cast_mul]
   have hmz:(2 : ℤ)≤ (m : ℤ):=by exact_mod_cast hm
   constructor
   · nlinarith only [hmz,hp0.1]
   · nlinarith only [hmz,hp0.2]
 rcases _bw Ym Zm (by rw [hYm_len];exact hk2) hZm_len hYm_ge2 hZm_ge2
   (by rw [hYm_sum,hZm_sum,hYZ_sum]) 0 (le_refl 0) hpref_m with
   ⟨x₁,y₁,z₁,uE₁,uO₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy₁,hz₁,hx₁,hyd₁,hzd₁,hxsc₁⟩
 let Y_deg:Fin Ym.length→ ℕ := fun i => Ym[i.val]
 let Z_deg:Fin Ym.length→ ℕ := fun i => Zm[i.val]'(by omega)
 let ry1':Fin Ym.length→ ℕ := fun i => ry1 ⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
 let ry2':Fin Ym.length→ ℕ := fun i => ry2 ⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
 let rz1':Fin Ym.length→ ℕ := fun i => rz1 ⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
 let rz2':Fin Ym.length→ ℕ := fun i => rz2 ⟨i.val,by have:=i.isLt;clear * - this hYm_len;omega⟩
 have hfy₁':fullCycleType y₁ = ofList (ofFn Y_deg)+0:=by
   rw [add_zero,hfy₁];congr 1;exact (List.ofFn_getElem (xs:=Ym)).symm
 have hfz₁':fullCycleType z₁ = ofList (ofFn Z_deg)+0:=by
   rw [add_zero,hfz₁];congr 1
   apply ext_getElem (by simp [hZm_len])
   intro j h1 h2;simp [Z_deg]
 have hm1:1≤ m:=by clear * - hm;omega
 rcases _bh (by rw [hYm_len];exact hk2) hm1 x₁ y₁ z₁ uE₁ uO₁
   hxyz₁ htr₁ hfx₁ hfy₁' hfz₁' hy₁ hz₁ hx₁ hyd₁ hzd₁ hxsc₁ ry1' ry2' with
   ⟨x₂,y₂,z₂,uE₂,uO₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy₂,hz₂,hx₂,hyd₂,hzd₂,hxsc₂⟩
 have hfz₂':fullCycleType z₂ = ofList (ofFn Z_deg) +
     Multiset.replicate ((∑ i:Fin Ym.length,ry1' i)+(∑ i:Fin Ym.length,ry2' i)) m:=by
   rw [hfz₂,add_zero]
 rcases _bi (by rw [hYm_len];exact hk2) hm1 x₂ y₂ z₂ uE₂ uO₂
   hxyz₂ htr₂ hfx₂ hfy₂ hfz₂' hy₂ hz₂ hx₂ hyd₂ hzd₂ hxsc₂ rz1' rz2' with
   ⟨x₃,y₃,z₃,uE₃,_,hxyz₃,htr₃,hfx₃,hfy₃,hfz₃,hy₃,_,hx₃,_,_,_⟩
 let Ty1 := ∑ i:Fin k,ry1 i;let Ty2 := ∑ i:Fin k,ry2 i;let Tz1 := ∑ i:Fin k,rz1 i;let Tz2 := ∑ i:Fin k,rz2 i
 have hTy1:(∑ i:Fin Ym.length,ry1' i)=Ty1 :=
   sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
 have hTy2:(∑ i:Fin Ym.length,ry2' i)=Ty2 :=
   sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
 have hTz1:(∑ i:Fin Ym.length,rz1' i)=Tz1 :=
   sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
 have hTz2:(∑ i:Fin Ym.length,rz2' i)=Tz2 :=
   sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => rfl)
 let i0':Fin Ym.length:=⟨0,by clear * - hk2 hYm_len;omega⟩
 have hy3_0:oL y₃ (uE₃ i0')=m * w_c:=by
   have h1:=(hy₃ i0').1;dsimp only [Y_deg,ry1',ry2',i0',Ym] at h1;rw [h1,hwc_eq];simp only [List.getElem_map];ring
 have hxy3_0:oL x₃ (y₃ (uE₃ i0'))=k+Ty2+Tz2:=by
   have h1:=(hx₃ i0').2.1
   exact h1.trans (by rw [hTy2,hTz2,hYm_len])
 have hfx₃':fullCycleType x₃ = p::ₘ(k+Ty2+Tz2) ::ₘ
     Multiset.replicate (Ym.sum - 2 * k+(Ty1+Ty2) * (m - 1)+(Tz1+Tz2) * (m - 1)) 1:=by
   rw [hfx₃,hTy1,hTy2,hTz1,hTz2,hYm_len]
   have hp_eq:k+Ty1+Tz1=p:=by dsimp [k,Ty1,Tz1];clear * - hf1_eq;omega
   rw [hp_eq]
 have hfy₃':fullCycleType y₃ = (m * w_c)::ₘB01.map (m * ·):=by
   rw [hfy₃,add_zero,hTz1,hTz2]
   have h1:ofFn (fun i:Fin Ym.length => Y_deg i+(ry1' i+ry2' i) * m) =
       (ofFn fun i:Fin Y_base.length => Y_base[i.val]+(ry1 i+ry2 i)).map (m * ·):=by
     apply ext_getElem (by simp [hYm_len,k])
     intro j h1 h2;simp only [getElem_ofFn,List.getElem_map,Y_deg,ry1',ry2',Ym];ring
   rw [h1,← map_coe,show Multiset.replicate (Tz1+Tz2) m =
       (Multiset.replicate (Tz1+Tz2) 1).map (m * ·) by simp,
     ← map_add,← hB01_eq,Multiset.map_cons]
 have hfz₃':fullCycleType z₃ = C01.map (m * ·):=by
   rw [hfz₃,hTy1,hTy2]
   have h1:ofFn (fun i:Fin Ym.length => Z_deg i+(rz1' i+rz2' i) * m) =
       (ofFn fun i:Fin Y_base.length => Z_base[i.val]'(by omega)+(rz1 i+rz2 i)).map (m * ·):=by
     apply ext_getElem (by simp [hYm_len,k])
     intro j h1 h2;simp only [getElem_ofFn,List.getElem_map,Z_deg,rz1',rz2',Zm];ring
   rw [h1,← map_coe,show Multiset.replicate (Ty1+Ty2) m =
       (Multiset.replicate (Ty1+Ty2) 1).map (m * ·) by simp,
     ← map_add,← hC01_eq]

 let wT:=r+m * (b0 - w_c);let vT:=r+m * c0;let d2:=wT+m * B0_rem.sum
 have hwT_pos:1≤ wT:=by dsimp [wT];clear * - hr_pos;omega
 have hwT_mod:wT % m=r:=by
   dsimp [wT];rw [add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
 have hvT_pos:1≤ vT:=by dsimp [vT];clear * - hr_pos;omega
 have hBrem_pos : ∀ x ∈ B0_rem,1≤ x:=fun x hx =>
   hB0_pos x (by rw [hB0_eq];exact mem_add.mpr (Or.inr hx))
 have hCrem_pos : ∀ y ∈ C0_rem,1≤ y:=fun y hy =>
   hC0_pos y (by rw [hC0_eq];exact mem_add.mpr (Or.inr hy))
 have hB01_sum:w_c+B01.sum=Y_base.sum+(Ty1+Ty2)+(Tz1+Tz2):=by
   have h1:=congrArg Multiset.sum hB01_eq
   simp only [sum_cons,sum_add,sum_coe,sum_replicate,
     smul_eq_mul,mul_one] at h1
   rw [h1,sum_ofFn,sum_add_distrib,sum_add_distrib]
   have h2:(∑ i:Fin k,Y_base[i.val])=Y_base.sum:=by
     rw [← sum_ofFn,List.ofFn_getElem]
   rw [h2]
 have hC01_sum:C01.sum=Z_base.sum+(Tz1+Tz2)+(Ty1+Ty2):=by
   have h1:=congrArg Multiset.sum hC01_eq;simp only [sum_add,sum_coe,sum_replicate,smul_eq_mul,mul_one] at h1;rw [h1,sum_ofFn,sum_add_distrib,sum_add_distrib]
   have h2:(∑ i:Fin k,Z_base[i.val]'(by omega))=Z_base.sum:=by
     rw [← sum_ofFn]
     congr 1;apply ext_getElem (by simp [hZ_len,k]);intro j h1 h2;simp
   rw [h2]
 have hd2_c:vT+m * C0_rem.sum=d2:=by
   have hBs:B0.sum=B01.sum+B0_rem.sum:=by rw [hB0_eq,sum_add]
   have hCs:C0.sum=C01.sum+C0_rem.sum:=by rw [hC0_eq,sum_add]
   have hmul_b:m * (b0 - w_c)+m * w_c=m * b0:=by
     rw [← mul_add,Nat.sub_add_cancel hwc_le]
   have hEq1:w_c+B01.sum=C01.sum:=by clear * - hB01_sum hC01_sum hYZ_sum;omega
   have hmul1:m * w_c+m * B01.sum=m * C01.sum:=by rw [← mul_add,hEq1]
   have hmul2:m * B0.sum=m * B01.sum+m * B0_rem.sum:=by rw [hBs,mul_add]
   have hmul3:m * C0.sum=m * C01.sum+m * C0_rem.sum:=by rw [hCs,mul_add]
   dsimp [d2,wT,vT];clear * - hBsum hCsum hmul_b hmul1 hmul2 hmul3;omega
 have hT:_m d2 (wT::ₘB0_rem.map (m * ·)) (vT::ₘC0_rem.map (m * ·)) :=
   _bF hm hcop hwT_pos hwT_mod hvT_pos hBrem_pos hCrem_pos rfl hd2_c
 rcases _as x₃ y₃ z₃ (uE₃ i0') hxyz₃ htr₃ hfx₃' hfy₃' hfz₃'
   hy3_0 hxy3_0 hT with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 have hd_eq:(Ym.sum+((∑ i:Fin Ym.length,ry1' i)+(∑ i:Fin Ym.length,ry2' i)) * m +
     ((∑ i:Fin Ym.length,rz1' i)+(∑ i:Fin Ym.length,rz2' i)) * m)+d2=d:=by
   rw [hYm_sum,hTy1,hTy2,hTz1,hTz2,← hd2_c]
   have hCs:C0.sum=C01.sum+C0_rem.sum:=by rw [hC0_eq,sum_add]
   have hmul3:m * C0.sum=m * C01.sum+m * C0_rem.sum:=by rw [hCs,mul_add]
   have hmul4:m * C01.sum=m * Y_base.sum+(Ty1+Ty2) * m+(Tz1+Tz2) * m:=by
     rw [hC01_sum,← hYZ_sum];ring
   dsimp [vT];clear * - hCsum hmul3 hmul4;omega
 apply _bq hd_eq;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · have hB01_c:B01.card+1=k+Tz1+Tz2:=by
     have h1:=congrArg Multiset.card hB01_eq
     simp only [card_cons,card_add,coe_card,length_ofFn,
       card_replicate] at h1
     dsimp [k,Tz1,Tz2];clear * - h1;omega
   have hC01_c:C01.card=k+Ty1+Ty2:=by
     have h1:=congrArg Multiset.card hC01_eq
     simp only [card_add,coe_card,length_ofFn,
       card_replicate] at h1
     dsimp [k,Ty1,Ty2];clear * - h1;omega
   have hB0_c:B0.card=B01.card+B0_rem.card:=by rw [hB0_eq,card_add]
   have hC0_c:C0.card=C01.card+C0_rem.card:=by rw [hC0_eq,card_add]
   have hp_eq:k+Ty1+Tz1=p:=by dsimp [k,Ty1,Tz1];clear * - hf1_eq;omega
   have hq_eq:(k+Ty2+Tz2)+((B0_rem.map (m * ·)).card+(vT::ₘC0_rem.map (m * ·)).card)=q:=by
     simp only [card_cons,card_map];clear * - hcard hB01_c hC01_c hB0_c hC0_c hp_eq;omega
   have hs_eq:(Ym.sum - 2 * k+(Ty1+Ty2) * (m - 1)+(Tz1+Tz2) * (m - 1)) +
       (d2 - ((B0_rem.map (m * ·)).card+(vT::ₘC0_rem.map (m * ·)).card))=s:=by
     have hxsum:=_a0 x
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
 · rw [hfz,hC0_eq,map_add];simp only [vT,← singleton_add];abel

private lemma _bY {d p q s m r b0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (_hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d) (hb0_pos:1≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (Y_base Z_base:List ℕ) (hk1:1≤ Y_base.length)
   (hZ_len:Z_base.length=Y_base.length)
   (hY_pos : ∀ x ∈ Y_base,1≤ x) (hZ_pos : ∀ y ∈ Z_base,1≤ y)
   (hYZ_sum:Y_base.sum=Z_base.sum)
   (hpref : ∀ i:Fin Y_base.length,
     let Qprev : ℤ := ∑ j:Fin Y_base.length,
       if j.val < i.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z_base[i.val]'(by omega) : ℤ) - (Y_base[i.val] : ℤ))
     0≤ Qcur∧Qprev≤ (Y_base[i.val] : ℤ) - 1)
   (rz1 rz2 ry1 ry2:Fin Y_base.length→ ℕ)
   (hf1_eq:(Y_base.length+1)+(∑ i:Fin Y_base.length,rz1 i) +
     (∑ i:Fin Y_base.length,ry1 i)=p)
   (hB0_eq:B0 =
     ofList (ofFn fun i:Fin Y_base.length => Y_base[i.val]+(ry1 i+ry2 i)) +
     Multiset.replicate ((∑ i:Fin Y_base.length,rz1 i)+(∑ i:Fin Y_base.length,rz2 i)) 1)
   (hC0_eq:C0 =
     ofList (ofFn fun i:Fin Y_base.length => Z_base[i.val]'(by omega)+(rz1 i+rz2 i)) +
     Multiset.replicate ((∑ i:Fin Y_base.length,ry1 i)+(∑ i:Fin Y_base.length,ry2 i)) 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * b0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hr_pos:1≤ r:=by
   by_contra h0;have:r=0:=by omega
   rw [this,Nat.coprime_zero_left] at hcop;clear * - hcop hm;omega
 let w:=r+m * b0
 have hw2:2≤ w:=by dsimp [w];nlinarith only [hm,hr_pos,hb0_pos]
 let k:=Y_base.length
 let Ym:=w :: Y_base.map (m * ·)
 let Zm:=w :: Z_base.map (m * ·)
 have hYm_len:Ym.length=k+1:=by simp [Ym,k]
 have hZm_len:Zm.length=Ym.length:=by simp [Zm,Ym,hZ_len]
 have hmap_sum : ∀ L:List ℕ,(L.map (m * ·)).sum=m * L.sum:=by
   intro L;induction L with
   | nil => simp
   | cons a l ih => simp [ih,mul_add]
 have hYm_sum:Ym.sum=w+m * Y_base.sum:=by simp [Ym,hmap_sum]
 have hZm_sum:Zm.sum=w+m * Z_base.sum:=by simp [Zm,hmap_sum]
 have hYm_ge2 : ∀ x ∈ Ym,2≤ x:=by
   intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
   · exact hw2
   · rcases List.mem_map.mp hx' with ⟨u,hu,rfl⟩;have:=hY_pos u hu;nlinarith only [hm,this]
 have hZm_ge2 : ∀ y ∈ Zm,2≤ y:=by
   intro y hy;rcases List.mem_cons.mp hy with rfl | hy'
   · exact hw2
   · rcases List.mem_map.mp hy' with ⟨u,hu,rfl⟩;have:=hZ_pos u hu;nlinarith only [hm,this]
 have hpref_m : ∀ i:Fin Ym.length,
     let Qprev : ℤ := ∑ j:Fin Ym.length,
       if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Zm[i.val]'(by omega) : ℤ) - (Ym[i.val] : ℤ))
     0≤ (0 : ℤ)+Qcur∧(0 : ℤ)+Qprev≤ (Ym[i.val] : ℤ) - 2:=by
   intro i;rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
   · have hq0:(∑ j:Fin Ym.length,
         if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0)=0:=by
       apply Finset.sum_eq_zero;intro j _;rw [if_neg (by clear * - hi0;omega)]
     have hZi:Zm[i.val]'(by omega)=w:=by simp [Zm,hi0]
     have hYi:Ym[i.val]=w:=by simp [Ym,hi0]
     dsimp only;rw [hq0,hZi,hYi];clear * - hw2;omega
   · let i0:Fin k:=⟨i.val - 1,by have:=i.isLt;clear * - this hYm_len hipos;omega⟩
     have hp0:=hpref i0;dsimp only at hp0 ⊢
     have hq_eq:(∑ j:Fin Ym.length,
         if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0) =
         (m : ℤ) * (∑ j:Fin k,
           if j.val < i0.val then (Z_base[j.val]'(by omega) : ℤ) - (Y_base[j.val] : ℤ) else 0):=by
       have hstep:=Fin.sum_univ_succ (n:=k) (f:=fun j:Fin (k+1) =>
         if j.val < i.val then (Zm[j.val]'(by have:=j.isLt;clear * - this hYm_len hZm_len;omega) : ℤ) -
           (Ym[j.val]'(by have:=j.isLt;clear * - this hYm_len;omega) : ℤ) else 0)
       have hcast:(∑ j:Fin Ym.length,
           if j.val < i.val then (Zm[j.val]'(by omega) : ℤ) - (Ym[j.val] : ℤ) else 0) =
           ∑ j:Fin (k+1),
             if j.val < i.val then (Zm[j.val]'(by have:=j.isLt;clear * - this hYm_len hZm_len;omega) : ℤ) -
               (Ym[j.val]'(by have:=j.isLt;clear * - this hYm_len;omega) : ℤ) else 0 :=
         sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => by simp [finCongr_apply])
       rw [hcast,hstep]
       have h0term:(if (0:Fin (k+1)).val < i.val then
           (Zm[(0:Fin (k+1)).val]'(by clear * - hYm_len hZm_len;omega) : ℤ) -
           (Ym[(0:Fin (k+1)).val]'(by clear * - hYm_len;omega) : ℤ) else 0)=0:=by
         simp [Zm,Ym]
       rw [h0term,zero_add,Finset.mul_sum];refine sum_congr rfl fun j _ => ?_;simp only [Fin.val_succ,i0]
       by_cases hj:j.val < i.val - 1
       · rw [if_pos (by clear * - hj hipos;omega),if_pos hj]
         have hZj:Zm[j.val+1]'(by have:=j.isLt;clear * - this hYm_len hZm_len;omega) =
             m * Z_base[j.val]'(by have:=j.isLt;clear * - this hZ_len;omega):=by simp [Zm]
         have hYj:Ym[j.val+1]'(by have:=j.isLt;clear * - this hYm_len;omega) =
             m * Y_base[j.val]:=by simp [Ym]
         rw [hZj,hYj];simp only [Nat.cast_mul];ring
       · rw [if_neg (by clear * - hj hipos;omega),if_neg hj,mul_zero]
     have hZi:Zm[i.val]'(by omega)=m * Z_base[i0.val]'(by clear * - i0 hZ_len;omega):=by
       have h1:i.val=i0.val+1:=by dsimp [i0];clear * - hipos;omega
       simp [Zm,h1]
     have hYi:Ym[i.val]=m * Y_base[i0.val]:=by
       have h1:i.val=i0.val+1:=by dsimp [i0];clear * - hipos;omega
       simp [Ym,h1]
     rw [hq_eq,hZi,hYi,zero_add,zero_add];simp only [Nat.cast_mul]
     have hmz:(2 : ℤ)≤ (m : ℤ):=by exact_mod_cast hm
     constructor
     · nlinarith only [hmz,hp0.1]
     · nlinarith only [hmz,hp0.2]
 let rz1':Fin Ym.length→ ℕ := fun i => if h:i.val=0 then 0 else rz1 ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩
 let rz2':Fin Ym.length→ ℕ := fun i => if h:i.val=0 then 0 else rz2 ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩
 let ry1':Fin Ym.length→ ℕ := fun i => if h:i.val=0 then 0 else ry1 ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩
 let ry2':Fin Ym.length→ ℕ := fun i => if h:i.val=0 then 0 else ry2 ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩
 have hsum_lift : ∀ (f:Fin k→ ℕ),
     (∑ i:Fin Ym.length,if h:i.val=0 then 0 else f ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩) =
     ∑ j:Fin k,f j:=by
   intro f
   have hcast:(∑ i:Fin Ym.length,if h:i.val=0 then 0 else f ⟨i.val - 1,by have:=i.isLt;clear * - this h hYm_len;omega⟩) =
       ∑ i:Fin (k+1),if h:i.val=0 then 0 else f ⟨i.val - 1,by have:=i.isLt;clear * - this h;omega⟩ :=
     sum_equiv (finCongr hYm_len) (fun _ => by simp) (fun _ _ => by simp [finCongr_apply])
   rw [hcast,Fin.sum_univ_succ];simp
 have hTz1:(∑ i:Fin Ym.length,rz1' i) = ∑ j:Fin k,rz1 j:=hsum_lift rz1;have hTz2:(∑ i:Fin Ym.length,rz2' i) = ∑ j:Fin k,rz2 j:=hsum_lift rz2;have hTy1:(∑ i:Fin Ym.length,ry1' i) = ∑ j:Fin k,ry1 j:=hsum_lift ry1;have hTy2:(∑ i:Fin Ym.length,ry2' i) = ∑ j:Fin k,ry2 j:=hsum_lift ry2
 rcases _b5 Ym Zm (by rw [hYm_len];clear * - hk1;omega) hZm_len
   hYm_ge2 hZm_ge2 (by rw [hYm_sum,hZm_sum,hYZ_sum]) 0 (le_refl 0) hpref_m hm hm
   rz1' rz2' ry1' ry2' ⟨0,by clear * - hYm_len;omega⟩ with
   ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
 let Tz1 := ∑ j:Fin k,rz1 j;let Tz2 := ∑ j:Fin k,rz2 j;let Ty1 := ∑ j:Fin k,ry1 j;let Ty2 := ∑ j:Fin k,ry2 j
 have hB0_sum:B0.sum=Y_base.sum+(Ty1+Ty2)+(Tz1+Tz2):=by
   have h1:=congrArg Multiset.sum hB0_eq;simp only [sum_add,sum_coe,sum_replicate,smul_eq_mul,mul_one] at h1;rw [h1,sum_ofFn,sum_add_distrib,sum_add_distrib]
   have h2:(∑ i:Fin k,Y_base[i.val])=Y_base.sum:=by rw [← sum_ofFn,List.ofFn_getElem]
   rw [h2]
 have hd_eq:Ym.sum+((∑ i:Fin Ym.length,rz1' i)+(∑ i:Fin Ym.length,rz2' i)) * m +
     ((∑ i:Fin Ym.length,ry1' i)+(∑ i:Fin Ym.length,ry2' i)) * m=d:=by
   rw [hYm_sum,hTz1,hTz2,hTy1,hTy2,← hBsum,hB0_sum];dsimp [w,Tz1,Tz2,Ty1,Ty2];ring
 apply _bq hd_eq;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · have hB0_c:B0.card=k+Tz1+Tz2:=by
     have h1:=congrArg Multiset.card hB0_eq;simp only [card_add,coe_card,length_ofFn,card_replicate] at h1;dsimp [k,Tz1,Tz2];clear * - h1;omega
   have hC0_c:C0.card=k+Ty1+Ty2:=by
     have h1:=congrArg Multiset.card hC0_eq;simp only [card_add,coe_card,length_ofFn,card_replicate] at h1;dsimp [k,Ty1,Ty2];clear * - h1;omega
   have hp_eq:Ym.length+(∑ i:Fin Ym.length,rz1' i)+(∑ i:Fin Ym.length,ry1' i)=p:=by
     rw [hTz1,hTy1,hYm_len];exact hf1_eq
   have hq_eq:Ym.length+(∑ i:Fin Ym.length,rz2' i)+(∑ i:Fin Ym.length,ry2' i)=q:=by
     rw [hTz2,hTy2,hYm_len];dsimp [k,Tz1,Tz2,Ty1,Ty2] at hB0_c hC0_c ⊢;clear * - hcard hB0_c hC0_c hf1_eq;omega
   have hs_eq:Ym.sum - 2 * Ym.length +
       ((∑ i:Fin Ym.length,rz1' i)+(∑ i:Fin Ym.length,rz2' i)) * (m - 1) +
       ((∑ i:Fin Ym.length,ry1' i)+(∑ i:Fin Ym.length,ry2' i)) * (m - 1)=s:=by
     have hxsum:=_a0 x
     rw [hfx,hp_eq,hq_eq,sum_cons,sum_cons,sum_replicate,
       smul_eq_mul,mul_one,hd_eq] at hxsum
     clear * - hxsum hpqs;omega
   rw [hfx,hp_eq,hq_eq,hs_eq]
 · rw [hfy,hTz1,hTz2]
   have h1:ofFn (fun i:Fin Ym.length => Ym[i.val]+(ry1' i+ry2' i) * m) =
       w :: (ofFn fun i:Fin k => Y_base[i.val]+(ry1 i+ry2 i)).map (m * ·):=by
     apply ext_getElem (by simp [hYm_len])
     intro j h1 h2;rcases Nat.eq_zero_or_pos j with rfl | hjpos
     · simp [Ym,ry1',ry2']
     · have hj1:j - 1 < k:=by simp [hYm_len] at h1;clear * - h1 hjpos;omega
       have hjne:j≠ 0:=by clear * - hjpos;omega
       have hY:Ym[j]'(by rw [hYm_len];clear * - hj1 hjpos;omega)=m * Y_base[j - 1]:=by
         obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hjne;simp [Ym]
       have hR:(w :: (ofFn fun i:Fin k => Y_base[i.val]+(ry1 i+ry2 i)).map (m * ·))[j]'h2 =
           m * (Y_base[j - 1]+(ry1 ⟨j - 1,hj1⟩+ry2 ⟨j - 1,hj1⟩)):=by
         obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hjne;simp
       rw [getElem_ofFn,hY,hR];simp only [ry1',ry2',dif_neg hjne];ring
   rw [h1,_R,show Multiset.replicate (Tz1+Tz2) m =
       (Multiset.replicate (Tz1+Tz2) 1).map (m * ·) by simp,
     cons_add,← map_coe,← map_add,← hB0_eq]
 · rw [hfz,hTy1,hTy2]
   have h1:ofFn (fun i:Fin Ym.length => Zm[i.val]'(by omega)+(rz1' i+rz2' i) * m) =
       w :: (ofFn fun i:Fin k => Z_base[i.val]'(by omega)+(rz1 i+rz2 i)).map (m * ·):=by
     apply ext_getElem (by simp [hYm_len])
     intro j h1 h2;rcases Nat.eq_zero_or_pos j with rfl | hjpos
     · simp [Zm,rz1',rz2']
     · have hj1:j - 1 < k:=by simp [hYm_len] at h1;clear * - h1 hjpos;omega
       have hjne:j≠ 0:=by clear * - hjpos;omega
       have hZ:Zm[j]'(by rw [hZm_len,hYm_len];clear * - hj1 hjpos;omega) =
           m * Z_base[j - 1]'(by clear * - hj1 hZ_len;omega):=by
         obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hjne;simp [Zm]
       have hR:(w :: (ofFn fun i:Fin k => Z_base[i.val]'(by omega)+(rz1 i+rz2 i)).map (m * ·))[j]'h2 =
           m * (Z_base[j - 1]'(by clear * - hj1 hZ_len;omega)+(rz1 ⟨j - 1,hj1⟩+rz2 ⟨j - 1,hj1⟩)):=by
         obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hjne;simp
       rw [getElem_ofFn,hZ,hR];simp only [rz1',rz2',dif_neg hjne];ring
   rw [h1,_R,show Multiset.replicate (Ty1+Ty2) m =
       (Multiset.replicate (Ty1+Ty2) 1).map (m * ·) by simp,
     cons_add,← map_coe,← map_add,← hC0_eq]

private lemma _aB : ∀ (R:List ℕ) (t : ℕ),t≤ R.sum →
   ∃ r1 r2:List ℕ,∃ (h1:r1.length=R.length) (h2:r2.length=R.length),
     (∀ i (hi:i < R.length),r1[i]'(h1.symm ▸ hi)+r2[i]'(h2.symm ▸ hi)=R[i])∧r1.sum=t
 | [],t,ht => by
   have ht0:t=0:=by simp at ht;exact ht
   exact ⟨[],[],rfl,rfl,fun i hi => by simp at hi,by simp [ht0]⟩
 | a :: l,t,ht => by
   let a1:=min a t;have ha1_le_a:a1≤ a:=Nat.min_le_left a t;have ha1_le_t:a1≤ t:=Nat.min_le_right a t
   have hrem:t - a1≤ l.sum:=by
     simp only [List.sum_cons] at ht;rcases le_total a t with hle | hle
     · have:a1=a:=Nat.min_eq_left hle;clear * - ht this;omega
     · have:a1=t:=Nat.min_eq_right hle;clear * - ht this;omega
   rcases _aB l (t - a1) hrem with ⟨r1,r2,h1,h2,hadd,hsum⟩
   refine ⟨a1 :: r1,(a - a1) :: r2,by simp [h1],by simp [h2],?_,?_⟩
   · intro i hi
     cases i with
     | zero => simp;clear * - ha1_le_a;omega
     | succ j =>
       simp only [List.getElem_cons_succ];exact hadd j (Nat.lt_of_succ_lt_succ hi)
   · simp only [List.sum_cons,hsum];exact Nat.add_sub_cancel' ha1_le_t

private structure _d where
 yb:List ℕ
 zb:List ℕ
 rz:List ℕ
 ry:List ℕ
 hlen_pos:1≤ yb.length
 hlen_le2:yb.length≤ 2
 hz_len:zb.length=yb.length
 hrz_len:rz.length=yb.length
 hry_len:ry.length=yb.length
 hy_pos : ∀ x ∈ yb,1≤ x
 hz_pos : ∀ y ∈ zb,1≤ y
 hsum:yb.sum=zb.sum
 hpref : ∀ i:Fin yb.length,
   let Qp : ℤ := ∑ j:Fin yb.length,
     if j.val < i.val then (zb[j.val]'(by omega) : ℤ) - (yb[j.val] : ℤ) else 0
   0≤ Qp+((zb[i.val]'(by omega) : ℤ) - (yb[i.val] : ℤ))∧Qp≤ (yb[i.val] : ℤ) - 1

private def _d.blkB (b:_d):Multiset ℕ :=
 ofList (zipWith (· + ·) b.yb b.ry)+Multiset.replicate b.rz.sum 1

private def _d.blkC (b:_d):Multiset ℕ :=
 ofList (zipWith (· + ·) b.zb b.rz)+Multiset.replicate b.ry.sum 1

private def _d.k (b:_d) : ℕ := b.yb.length

private def _d.l (b:_d) : ℕ := b.rz.sum+b.ry.sum

private def _d.cap (b:_d) : ℕ := b.k+b.l

private def _d.HasBridge (b:_d):Prop :=
 b.yb.length=2 →
   (∃ z1 ∈ b.blkC,2≤ z1∧1 ∈ b.blkB) ∨
   (∃ x1 ∈ b.blkB,∃ z ∈ b.blkC,2≤ x1∧x1≤ z∧1 ∈ b.blkC)

private def _l (y0 z0 rz0 ry0 : ℕ) (hy:1≤ y0) (heq:y0=z0):_d where
 yb:=[y0];zb:=[z0];rz:=[rz0];ry:=[ry0]
 hlen_pos:=by simp
 hlen_le2:=by simp
 hz_len:=rfl;hrz_len:=rfl;hry_len:=rfl
 hy_pos:=by intro x hx;simp at hx;subst hx;exact hy
 hz_pos:=by intro y hy';simp at hy';subst hy';omega
 hsum:=by simp [heq]
 hpref:=by
   intro i
   have hi:i.val=0:=by have h:=i.isLt;simp only [List.length_singleton] at h;clear * - h;omega
   have hq:(∑ j:Fin [y0].length,if j.val < i.val then
       (([z0]:List ℕ)[j.val]'j.isLt : ℤ) - (([y0]:List ℕ)[j.val] : ℤ) else 0)=0:=by
     apply Finset.sum_eq_zero;intro j _;rw [if_neg (by clear * - hi;omega)]
   dsimp only;rw [hq];simp only [hi,List.getElem_cons_zero,zero_add];clear * - hy heq;omega

private lemma _aE (y0 z0 rz0 ry0 : ℕ) (hy:1≤ y0) (heq:y0=z0) :
   (_l y0 z0 rz0 ry0 hy heq).HasBridge:=by
 intro h;simp [_l] at h

private def _d.swap (bk:_d):_d where
 yb:=bk.zb.reverse
 zb:=bk.yb.reverse
 rz:=bk.ry.reverse
 ry:=bk.rz.reverse
 hlen_pos:=by rw [List.length_reverse,bk.hz_len];exact bk.hlen_pos
 hlen_le2:=by rw [List.length_reverse,bk.hz_len];exact bk.hlen_le2
 hz_len:=by simp [bk.hz_len]
 hrz_len:=by simp [bk.hz_len,bk.hry_len]
 hry_len:=by simp [bk.hz_len,bk.hrz_len]
 hy_pos:=fun u hu => bk.hz_pos u (List.mem_reverse.mp hu)
 hz_pos:=fun u hu => bk.hy_pos u (List.mem_reverse.mp hu)
 hsum:=by simp [bk.hsum]
 hpref:=by
   intro idx;let n:=bk.yb.length
   have hzn:bk.zb.reverse.length=n:=by rw [List.length_reverse,bk.hz_len]
   have hi0:n - 1 - idx.val < n:=by have:=idx.isLt;omega
   let i_orig:Fin n:=⟨n - 1 - idx.val,hi0⟩;have hp_orig:=bk.hpref i_orig
   have hQp_ge0:0≤ ∑ j:Fin n,
       if j.val < i_orig.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0:=by
     rcases Nat.eq_zero_or_pos i_orig.val with h0 | hpos
     · rw [Finset.sum_eq_zero (fun j _ => if_neg (by clear * - h0;omega))]
     · let im:Fin n:=⟨i_orig.val - 1,by clear * - hi0 hpos;omega⟩
       have hpm:=(bk.hpref im).1
       have heq_s:(∑ j:Fin n,if j.val < i_orig.val then
           (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) =
           (∑ j:Fin n,if j.val < im.val then
             (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
           ((bk.zb[im.val]'(bk.hz_len.symm ▸ im.isLt) : ℤ) - (bk.yb[im.val] : ℤ)):=by
         have hterm:(∑ j:Fin n,if j.val < i_orig.val then
             (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) =
             ∑ j:Fin n,((if j.val < im.val then
               (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
               if j=im then (bk.zb[im.val]'(bk.hz_len.symm ▸ im.isLt) : ℤ) - (bk.yb[im.val] : ℤ) else 0):=by
           refine sum_congr rfl fun j _ => ?_
           by_cases hj:j.val < im.val
           · have hne:j≠ im:=fun h => by subst h;omega
             rw [if_pos (by dsimp [im] at hj;clear * - hj hpos;omega),if_pos hj,if_neg hne,add_zero]
           · by_cases hje:j=im
             · subst hje;rw [if_pos (by dsimp [im];clear * - hpos;omega),if_neg hj,if_pos rfl,zero_add]
             · have hne_v:j.val≠ im.val:=fun h => hje (Fin.ext h)
               rw [if_neg (by dsimp [im] at hj hne_v;clear * - hj hne_v hpos;omega),
                 if_neg hj,if_neg hje,add_zero]
         rw [hterm,sum_add_distrib,Finset.sum_ite_eq' Finset.univ im];simp
       rw [heq_s];exact hpm
   have htot0:(∑ j:Fin n,((bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ)))=0:=by
     rw [Finset.sum_sub_distrib]
     have hZs:(∑ j:Fin n,(bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ))=(bk.zb.sum : ℤ):=by
       have h:(∑ j:Fin n,bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt))=bk.zb.sum:=by
         rw [← sum_ofFn];congr 1
         apply ext_getElem (by simp [bk.hz_len,n]);intro j h1 h2;simp
       rw [← Nat.cast_sum,h]
     have hYs:(∑ j:Fin n,(bk.yb[j.val] : ℤ))=(bk.yb.sum : ℤ):=by
       have h:(∑ j:Fin n,bk.yb[j.val])=bk.yb.sum:=by rw [← sum_ofFn,List.ofFn_getElem]
       rw [← Nat.cast_sum,h]
     rw [hZs,hYs,bk.hsum,sub_self]
   have hyz_rev:bk.zb.reverse.length=bk.yb.reverse.length:=by simp [bk.hz_len]
   have hQrev:(∑ j:Fin bk.zb.reverse.length,
       if j.val < idx.val then
         (bk.yb.reverse[j.val]'(hyz_rev ▸ j.isLt) : ℤ) - (bk.zb.reverse[j.val] : ℤ) else 0) =
       (∑ j:Fin n,if j.val < i_orig.val then
         (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
       ((bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt) : ℤ) - (bk.yb[i_orig.val] : ℤ)):=by
     let e:Fin bk.zb.reverse.length ≃ Fin n:=(finCongr hzn).trans Fin.revPerm
     have h1:(∑ j:Fin bk.zb.reverse.length,
         if j.val < idx.val then
           (bk.yb.reverse[j.val]'(hyz_rev ▸ j.isLt) : ℤ) - (bk.zb.reverse[j.val] : ℤ) else 0) =
         ∑ j:Fin n,if i_orig.val < j.val then
           (bk.yb[j.val] : ℤ) - (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) else 0:=by
       refine sum_equiv e (fun _ => by simp) fun j _ => ?_
       have hev:(e j).val=n - 1 - j.val:=by
         simp [e,Fin.revPerm,Fin.rev,finCongr_apply];omega
       have hjlt:j.val < n:=by have:=j.isLt;clear * - this hzn;omega
       by_cases hlt:j.val < idx.val
       · rw [if_pos hlt,if_pos (by rw [hev];dsimp [i_orig];clear * - hlt hjlt hzn idx;omega)]
         have hYrev:bk.yb.reverse[j.val]'(hyz_rev ▸ j.isLt) =
             bk.yb[n - 1 - j.val]'(by clear * - hjlt;omega):=by
           rw [List.getElem_reverse]
         have hZrev:bk.zb.reverse[j.val]=bk.zb[n - 1 - j.val]'(by rw [bk.hz_len];clear * - hjlt;omega):=by
           rw [List.getElem_reverse];congr 1;dsimp [n];rw [bk.hz_len]
         simp only [hYrev,hZrev,hev]
       · rw [if_neg hlt,if_neg (by rw [hev];dsimp [i_orig];clear * - hlt hjlt hzn idx;omega)]
     rw [h1]
     have hsplit:(∑ j:Fin n,((bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ))) =
         (∑ j:Fin n,if j.val < i_orig.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
         ((bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt) : ℤ) - (bk.yb[i_orig.val] : ℤ)) +
         (∑ j:Fin n,if i_orig.val < j.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0):=by
       have hpt : ∀ j:Fin n,
           ((bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ)) =
           (if j.val < i_orig.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
           (if j=i_orig then (bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt) : ℤ) - (bk.yb[i_orig.val] : ℤ) else 0) +
           (if i_orig.val < j.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0):=by
         intro j;rcases lt_trichotomy j.val i_orig.val with hlt | heq | hgt
         · have hne:j≠ i_orig:=fun h => by subst h;omega
           rw [if_pos hlt,if_neg hne,if_neg (by clear * - hlt;omega),add_zero,add_zero]
         · have hje:j=i_orig:=Fin.ext heq;subst hje;simp
         · have hne:j≠ i_orig:=fun h => by subst h;omega
           rw [if_neg (by clear * - hgt;omega),if_neg hne,if_pos hgt,zero_add,zero_add]
       calc (∑ j:Fin n,((bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ)))
           = ∑ j:Fin n,((if j.val < i_orig.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0) +
               (if j=i_orig then (bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt) : ℤ) - (bk.yb[i_orig.val] : ℤ) else 0) +
               (if i_orig.val < j.val then (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0)) :=
             sum_congr rfl fun j _ => hpt j
         _=_:=by
             rw [sum_add_distrib,sum_add_distrib,
               Finset.sum_ite_eq' Finset.univ i_orig];simp
     have hneg:(∑ j:Fin n,if i_orig.val < j.val then
         (bk.yb[j.val] : ℤ) - (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) else 0) =
         -(∑ j:Fin n,if i_orig.val < j.val then
           (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0):=by
       rw [← Finset.sum_neg_distrib];refine sum_congr rfl fun j _ => ?_
       by_cases hgt:i_orig.val < j.val
       · rw [if_pos hgt,if_pos hgt];ring
       · rw [if_neg hgt,if_neg hgt,neg_zero]
     rw [hneg];clear * - htot0 hsplit;omega
   have hYrev_i:bk.yb.reverse[idx.val]'(hyz_rev ▸ idx.isLt)=bk.yb[i_orig.val]:=by
     rw [List.getElem_reverse]
   have hZrev_i:bk.zb.reverse[idx.val]=bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt):=by
     rw [List.getElem_reverse];congr 1;simp only [bk.hz_len,n,i_orig]
   dsimp only at hp_orig ⊢;rw [hQrev,hYrev_i,hZrev_i]
   set Qp : ℤ := ∑ j:Fin n,if j.val < i_orig.val then
     (bk.zb[j.val]'(bk.hz_len.symm ▸ j.isLt) : ℤ) - (bk.yb[j.val] : ℤ) else 0
   have hp1:0≤ Qp+((bk.zb[i_orig.val]'(bk.hz_len.symm ▸ i_orig.isLt) : ℤ) - (bk.yb[i_orig.val] : ℤ)) ∧
       Qp≤ (bk.yb[i_orig.val] : ℤ) - 1:=hp_orig
   have hq1:0≤ Qp:=hQp_ge0;clear * - hp1 hq1;omega

private lemma _d.swap_k (bk:_d):bk.swap.k=bk.k:=by
 dsimp [_d.swap,_d.k];rw [List.length_reverse,bk.hz_len]

private lemma _d.swap_l (bk:_d):bk.swap.l=bk.l:=by
 dsimp [_d.swap,_d.l];simp [add_comm]

private lemma _d.swap_blkB (bk:_d):bk.swap.blkB=bk.blkC:=by
 dsimp [_d.swap,_d.blkB,_d.blkC]
 have hlen:bk.zb.length=bk.rz.length:=by rw [bk.hz_len,bk.hrz_len]
 have hrev:zipWith (· + ·) bk.zb.reverse bk.rz.reverse=(zipWith (· + ·) bk.zb bk.rz).reverse:=by
   apply ext_getElem (by simp [hlen])
   intro j h1 h2;simp only [List.getElem_zipWith,List.getElem_reverse,List.length_zipWith,hlen,min_self]
 rw [hrev,Multiset.coe_reverse,List.sum_reverse]

private lemma _d.swap_blkC (bk:_d):bk.swap.blkC=bk.blkB:=by
 dsimp [_d.swap,_d.blkB,_d.blkC];have hlen:bk.yb.length=bk.ry.length:=bk.hry_len.symm
 have hrev:zipWith (· + ·) bk.yb.reverse bk.ry.reverse=(zipWith (· + ·) bk.yb bk.ry).reverse:=by
   apply ext_getElem (by simp [hlen])
   intro j h1 h2;simp only [List.getElem_zipWith,List.getElem_reverse,List.length_zipWith,hlen,min_self]
 rw [hrev,Multiset.coe_reverse,List.sum_reverse]

private lemma _bI {Y1 Z1 Y2 Z2:List ℕ}
   (hZ1:Z1.length=Y1.length) (hZ2:Z2.length=Y2.length)
   (hS1:Y1.sum=Z1.sum)
   (hP1 : ∀ i:Fin Y1.length,
     let Qp : ℤ := ∑ j:Fin Y1.length,
       if j.val < i.val then (Z1[j.val]'(by omega) : ℤ) - (Y1[j.val] : ℤ) else 0
     0≤ Qp+((Z1[i.val]'(by omega) : ℤ) - (Y1[i.val] : ℤ))∧Qp≤ (Y1[i.val] : ℤ) - 1)
   (hP2 : ∀ i:Fin Y2.length,
     let Qp : ℤ := ∑ j:Fin Y2.length,
       if j.val < i.val then (Z2[j.val]'(by omega) : ℤ) - (Y2[j.val] : ℤ) else 0
     0≤ Qp+((Z2[i.val]'(by omega) : ℤ) - (Y2[i.val] : ℤ))∧Qp≤ (Y2[i.val] : ℤ) - 1) :
   ∀ i:Fin (Y1 ++ Y2).length,
     let Qp : ℤ := ∑ j:Fin (Y1 ++ Y2).length,
       if j.val < i.val then ((Z1 ++ Z2)[j.val]'(by have:=j.isLt;simp [hZ1,hZ2] at this ⊢;omega) : ℤ) -
         ((Y1 ++ Y2)[j.val] : ℤ) else 0
     0≤ Qp+(((Z1 ++ Z2)[i.val]'(by have:=i.isLt;simp [hZ1,hZ2] at this ⊢;omega) : ℤ) - ((Y1 ++ Y2)[i.val] : ℤ)) ∧
       Qp≤ ((Y1 ++ Y2)[i.val] : ℤ) - 1:=by
 intro i
 let f:Fin (Y1.length+Y2.length)→ ℤ := fun j =>
   if j.val < i.val then
     ((Z1 ++ Z2)[j.val]'(by have:=j.isLt;rw [length_append,hZ1,hZ2];exact this) : ℤ) -
       ((Y1 ++ Y2)[j.val]'(by have:=j.isLt;rw [length_append];exact this) : ℤ)
   else 0
 have hsplit:(∑ j:Fin (Y1 ++ Y2).length,
     if j.val < i.val then ((Z1 ++ Z2)[j.val]'(by have:=j.isLt;simp [hZ1,hZ2] at this ⊢;omega) : ℤ) -
       ((Y1 ++ Y2)[j.val] : ℤ) else 0) =
     (∑ j:Fin Y1.length,f (Fin.castAdd Y2.length j)) +
     (∑ j:Fin Y2.length,f (Fin.natAdd Y1.length j)):=by
   rw [← Fin.sum_univ_add]
   exact sum_equiv (finCongr (length_append)) (fun _ => by simp)
     (fun _ _ => by simp [f,finCongr_apply])
 dsimp only;rw [hsplit]
 by_cases hi1:i.val < Y1.length
 · have hsum2:(∑ j:Fin Y2.length,f (Fin.natAdd Y1.length j))=0:=by
     apply Finset.sum_eq_zero;intro j _
     dsimp [f];rw [if_neg (by simp;clear * - hi1;omega)]
   have hsum1:(∑ j:Fin Y1.length,f (Fin.castAdd Y2.length j)) =
       ∑ j:Fin Y1.length,if j.val < i.val then (Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ) - (Y1[j.val] : ℤ) else 0:=by
     refine sum_congr rfl fun j _ => ?_;dsimp [f]
     by_cases hj:j.val < i.val
     · rw [if_pos hj,if_pos hj,List.getElem_append_left (hZ1.symm ▸ j.isLt),List.getElem_append_left j.isLt]
     · rw [if_neg hj,if_neg hj]
   rw [hsum2,add_zero,hsum1,List.getElem_append_left (hZ1.symm ▸ hi1),List.getElem_append_left hi1];exact hP1 ⟨i.val,hi1⟩
 · have hi2:i.val - Y1.length < Y2.length:=by
     have hi_lt:i.val < Y1.length+Y2.length:=by simpa only [length_append] using i.isLt
     clear * - hi_lt hi1;omega
   have hsum1:(∑ j:Fin Y1.length,f (Fin.castAdd Y2.length j))=0:=by
     have h1:(∑ j:Fin Y1.length,f (Fin.castAdd Y2.length j)) =
         (∑ j:Fin Y1.length,(Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ)) - (∑ j:Fin Y1.length,(Y1[j.val] : ℤ)):=by
       rw [← Finset.sum_sub_distrib];refine sum_congr rfl fun j _ => ?_;dsimp [f]
       rw [if_pos (by have:=j.isLt;clear * - this hi1;omega),
         List.getElem_append_left (hZ1.symm ▸ j.isLt),List.getElem_append_left j.isLt]
     have hZ_s:(∑ j:Fin Y1.length,(Z1[j.val]'(hZ1.symm ▸ j.isLt) : ℤ))=(Z1.sum : ℤ):=by
       have h:(∑ j:Fin Y1.length,Z1[j.val]'(hZ1.symm ▸ j.isLt))=Z1.sum:=by
         rw [← sum_ofFn];congr 1
         apply ext_getElem (by simp [hZ1]);intro j h1 h2;simp
       rw [← Nat.cast_sum,h]
     have hY_s:(∑ j:Fin Y1.length,(Y1[j.val] : ℤ))=(Y1.sum : ℤ):=by
       have h:(∑ j:Fin Y1.length,Y1[j.val])=Y1.sum:=by rw [← sum_ofFn,List.ofFn_getElem]
       rw [← Nat.cast_sum,h]
     rw [h1,hZ_s,hY_s,hS1,sub_self]
   have hsum2:(∑ j:Fin Y2.length,f (Fin.natAdd Y1.length j)) =
       ∑ j:Fin Y2.length,if j.val < i.val - Y1.length then
         (Z2[j.val]'(hZ2.symm ▸ j.isLt) : ℤ) - (Y2[j.val] : ℤ) else 0:=by
     refine sum_congr rfl fun j _ => ?_;dsimp [f]
     by_cases hj:j.val < i.val - Y1.length
     · rw [if_pos (by clear * - hj hi1;omega),if_pos hj,
         List.getElem_append_right (by rw [hZ1];omega),List.getElem_append_right (by omega)]
       simp only [hZ1,Nat.add_sub_cancel_left]
     · rw [if_neg (by clear * - hj hi1;omega),if_neg hj]
   rw [hsum1,zero_add,hsum2,List.getElem_append_right (by rw [hZ1];omega),
     List.getElem_append_right (by omega)]
   have hP2i:=hP2 ⟨i.val - Y1.length,hi2⟩;dsimp only at hP2i ⊢;simp only [hZ1];exact hP2i

private lemma _bg (L:List _d) :
   (L.flatMap (·.zb)).length=(L.flatMap (·.yb)).length:=by
 induction L with
 | nil => rfl
 | cons b L ih => simp only [List.flatMap_cons,length_append,b.hz_len,ih]

private lemma _c1 (L:List _d) :
   let Y:List ℕ := L.flatMap (·.yb)
   let Z:List ℕ := L.flatMap (·.zb)
   let RZ:List ℕ := L.flatMap (·.rz)
   let RY:List ℕ := L.flatMap (·.ry)
   Z.length=Y.length∧RZ.length=Y.length∧RY.length=Y.length ∧
   Y.length=(L.map (·.k)).sum∧RZ.sum+RY.sum=(L.map (·.l)).sum ∧
   (∀ x ∈ Y,1≤ x)∧(∀ y ∈ Z,1≤ y)∧Y.sum=Z.sum ∧
   (∀ i:Fin Y.length,
     let Qp : ℤ := ∑ j:Fin Y.length,
       if j.val < i.val then (Z[j.val]'((_bg L).symm ▸ j.isLt) : ℤ) - (Y[j.val] : ℤ) else 0
     0≤ Qp+((Z[i.val]'((_bg L).symm ▸ i.isLt) : ℤ) - (Y[i.val] : ℤ))∧Qp≤ (Y[i.val] : ℤ) - 1) ∧
   ofList (zipWith (· + ·) Y RY)+Multiset.replicate RZ.sum 1=(L.map (·.blkB)).sum ∧
   ofList (zipWith (· + ·) Z RZ)+Multiset.replicate RY.sum 1=(L.map (·.blkC)).sum:=by
 induction L with
 | nil =>
   refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ h => by simp at h,fun _ h => by simp at h,rfl,
     fun i => Fin.elim0 i,by simp,by simp⟩
 | cons b L ih =>
   rcases ih with ⟨hZl,hRZl,hRYl,hkl,hll,hYl,hZl_pos,hSl,hPl,hBl,hCl⟩;dsimp only at hZl hRZl hRYl hkl hll hYl hZl_pos hSl hPl hBl hCl ⊢
   simp only [List.flatMap_cons,length_append,map_cons,List.sum_cons,
     sum_append]
   refine ⟨by rw [b.hz_len,hZl],by rw [b.hrz_len,hRZl],by rw [b.hry_len,hRYl],
     by rw [hkl];rfl,by have hbl:b.l=b.rz.sum+b.ry.sum:=rfl;clear * - hll hbl;omega,?_,?_,
     by rw [b.hsum,hSl],?_,?_,?_⟩
   · intro x hx;rcases List.mem_append.mp hx with h1 | h2
     · exact b.hy_pos x h1
     · exact hYl x h2
   · intro y hy;rcases List.mem_append.mp hy with h1 | h2
     · exact b.hz_pos y h1
     · exact hZl_pos y h2
   · exact _bI b.hz_len hZl b.hsum b.hpref hPl
   · have hzw:zipWith (· + ·) (b.yb ++ L.flatMap (·.yb)) (b.ry ++ L.flatMap (·.ry)) =
         zipWith (· + ·) b.yb b.ry ++
         zipWith (· + ·) (L.flatMap (·.yb)) (L.flatMap (·.ry)) :=
       List.zipWith_append (h:=b.hry_len.symm)
     have hbb:b.blkB=ofList (zipWith (· + ·) b.yb b.ry)+Multiset.replicate b.rz.sum 1:=rfl
     rw [hzw,← coe_add,replicate_add,← hBl,hbb];abel
   · have hzw:zipWith (· + ·) (b.zb ++ L.flatMap (·.zb)) (b.rz ++ L.flatMap (·.rz)) =
         zipWith (· + ·) b.zb b.rz ++
         zipWith (· + ·) (L.flatMap (·.zb)) (L.flatMap (·.rz)) :=
       List.zipWith_append (h:=by rw [b.hz_len,b.hrz_len])
     have hbc:b.blkC=ofList (zipWith (· + ·) b.zb b.rz)+Multiset.replicate b.ry.sum 1:=rfl
     rw [hzw,← coe_add,replicate_add,← hCl,hbc];abel

private lemma _a1 {d p q s m r b0 c0 : ℕ}
   {B0 C0 B_rem C_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y) (hc0_pos:1≤ c0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (st:_d) (hst1:st.yb.length=1)
   (P:List _d) (hP_ne:1≤ (P.map (·.k)).sum)
   (hk_le_p:st.k+(P.map (·.k)).sum≤ p)
   (hp_le_cap:p≤ st.k+(P.map (·.k)).sum+(st.l+(P.map (·.l)).sum))
   (hstub_le:st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega)≤ b0)
   (hB0_eq:(st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega))::ₘB0 =
     st.blkB+(P.map (·.blkB)).sum+B_rem)
   (hC0_eq:C0=st.blkC+(P.map (·.blkC)).sum+C_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let L:=st :: P
 let Y:List ℕ := L.flatMap (·.yb)
 let Z:List ℕ := L.flatMap (·.zb)
 let RZ:List ℕ := L.flatMap (·.rz)
 let RY:List ℕ := L.flatMap (·.ry)
 rcases _c1 L with ⟨hZl,hRZl,hRYl,hkl,hll,hYl,hZl_pos,hSl,hPl,hBl,hCl⟩;change Z.length=Y.length at hZl;change RZ.length=Y.length at hRZl;change RY.length=Y.length at hRYl
 have hY_len:Y.length=st.k+(P.map (·.k)).sum:=by simpa [Y,L] using hkl
 have hhk2:2≤ Y.length:=by
   have hstk:st.k=1:=hst1;clear * - hY_len hstk hP_ne;omega
 have hL_sum:RZ.sum+RY.sum=st.l+(P.map (·.l)).sum:=by simpa [RZ,RY,L] using hll
 let t:=p - Y.length;let tz:=min RZ.sum t;let ty:=t - tz;have htz_le:tz≤ RZ.sum:=Nat.min_le_left _ _
 have hty_le:ty≤ RY.sum:=by
   have h1:tz=RZ.sum∨tz=t:=by
     rcases le_total RZ.sum t with h | h
     · left;exact Nat.min_eq_left h
     · right;exact Nat.min_eq_right h
   dsimp [ty,t];clear * - hp_le_cap hY_len hL_sum h1;omega
 rcases _aB RZ tz htz_le with ⟨rz1L,rz2L,hrz1l,hrz2l,hrz_add,hrz1_s⟩;rcases _aB RY ty hty_le with ⟨ry1L,ry2L,hry1l,hry2l,hry_add,hry1_s⟩;have hrz1_Y:rz1L.length=Y.length:=hrz1l.trans hRZl;have hrz2_Y:rz2L.length=Y.length:=hrz2l.trans hRZl;have hry1_Y:ry1L.length=Y.length:=hry1l.trans hRYl;have hry2_Y:ry2L.length=Y.length:=hry2l.trans hRYl;let rz1:Fin Y.length→ ℕ := fun i => rz1L[i.val]'(hrz1_Y.symm ▸ i.isLt);let rz2:Fin Y.length→ ℕ := fun i => rz2L[i.val]'(hrz2_Y.symm ▸ i.isLt);let ry1:Fin Y.length→ ℕ := fun i => ry1L[i.val]'(hry1_Y.symm ▸ i.isLt);let ry2:Fin Y.length→ ℕ := fun i => ry2L[i.val]'(hry2_Y.symm ▸ i.isLt)
 have hsum_fn : ∀ (l:List ℕ) (hl:l.length=Y.length),
     (∑ i:Fin Y.length,l[i.val]'(hl.symm ▸ i.isLt))=l.sum:=by
   intro l hl;rw [← sum_ofFn];congr 1
   apply ext_getElem (by simp [hl]);intro j h1 h2;simp
 have hTz1:(∑ i:Fin Y.length,rz1 i)=tz:=by rw [hsum_fn rz1L hrz1_Y,hrz1_s]
 have hTy1:(∑ i:Fin Y.length,ry1 i)=ty:=by rw [hsum_fn ry1L hry1_Y,hry1_s]
 have hTz_tot:(∑ i:Fin Y.length,rz1 i)+(∑ i:Fin Y.length,rz2 i)=RZ.sum:=by
   rw [← sum_add_distrib]
   have h1:(∑ i:Fin Y.length,(rz1 i+rz2 i)) = ∑ i:Fin Y.length,RZ[i.val]'(hRZl.symm ▸ i.isLt) :=
     sum_congr rfl fun i _ => hrz_add i.val (hRZl.symm ▸ i.isLt)
   rw [h1,hsum_fn RZ hRZl]
 have hTy_tot:(∑ i:Fin Y.length,ry1 i)+(∑ i:Fin Y.length,ry2 i)=RY.sum:=by
   rw [← sum_add_distrib]
   have h1:(∑ i:Fin Y.length,(ry1 i+ry2 i)) = ∑ i:Fin Y.length,RY[i.val]'(hRYl.symm ▸ i.isLt) :=
     sum_congr rfl fun i _ => hry_add i.val (hRYl.symm ▸ i.isLt)
   rw [h1,hsum_fn RY hRYl]
 let w_c:=st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega)
 have hwc_eq:w_c=Y[0]'(by clear * - hhk2;omega) +
     (ry1 ⟨0,by clear * - hhk2;omega⟩+ry2 ⟨0,by clear * - hhk2;omega⟩):=by
   have hY0:Y[0]'(by clear * - hhk2;omega)=st.yb[0]'(by omega):=by
     simp [Y,L,List.flatMap_cons,List.getElem_append_left (by omega:0 < st.yb.length)]
   have hRY0:RY[0]'(by rw [hRYl];clear * - hhk2;omega)=st.ry[0]'(by rw [st.hry_len];omega):=by
     simp [RY,L,List.flatMap_cons,List.getElem_append_left (by rw [st.hry_len];omega:0 < st.ry.length)]
   have hadd0:=hry_add 0 (by rw [hRYl];clear * - hhk2;omega)
   dsimp [w_c,ry1,ry2];rw [hY0,hadd0,hRY0]
 have hB1_eq_ms:ofList (ofFn fun i:Fin Y.length => Y[i.val]+(ry1 i+ry2 i)) +
     Multiset.replicate ((∑ i:Fin Y.length,rz1 i)+(∑ i:Fin Y.length,rz2 i)) 1 =
     st.blkB+(P.map (·.blkB)).sum:=by
   rw [hTz_tot]
   have h1:ofFn (fun i:Fin Y.length => Y[i.val]+(ry1 i+ry2 i))=zipWith (· + ·) Y RY:=by
     apply ext_getElem (by rw [length_ofFn,List.length_zipWith,hRYl,min_self])
     intro j h1 h2
     have hj:j < Y.length:=by rw [length_ofFn] at h1;exact h1
     simp only [getElem_ofFn,List.getElem_zipWith]
     exact congrArg (Y[j]'hj + ·) (hry_add j (hRYl.symm ▸ hj))
   rw [h1];simpa [Y,RY,RZ,L] using hBl
 have hC1_eq_ms:ofList (ofFn fun i:Fin Y.length => Z[i.val]'(hZl.symm ▸ i.isLt)+(rz1 i+rz2 i)) +
     Multiset.replicate ((∑ i:Fin Y.length,ry1 i)+(∑ i:Fin Y.length,ry2 i)) 1 =
     st.blkC+(P.map (·.blkC)).sum:=by
   rw [hTy_tot]
   have h1:ofFn (fun i:Fin Y.length => Z[i.val]'(hZl.symm ▸ i.isLt)+(rz1 i+rz2 i)) =
       zipWith (· + ·) Z RZ:=by
     apply ext_getElem (by rw [length_ofFn,List.length_zipWith,hZl,hRZl,min_self])
     intro j h1 h2
     have hj:j < Y.length:=by rw [length_ofFn] at h1;exact h1
     simp only [getElem_ofFn,List.getElem_zipWith]
     exact congrArg (Z[j]'(hZl.symm ▸ hj) + ·) (hrz_add j (hRZl.symm ▸ hj))
   rw [h1];simpa [Z,RZ,RY,L] using hCl
 have hwc_mem:w_c ∈ st.blkB+(P.map (·.blkB)).sum:=by
   have h0:w_c ∈ st.blkB:=by
     dsimp [_d.blkB,w_c];apply mem_add.mpr;left;rw [mem_coe];obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp hst1;obtain ⟨b,hb⟩:=List.length_eq_one_iff.mp (st.hry_len.trans hst1);simp [ha,hb]
   exact mem_add.mpr (Or.inl h0)
 let B01:=(st.blkB+(P.map (·.blkB)).sum).erase w_c
 have hB01_cons:w_c::ₘB01=st.blkB+(P.map (·.blkB)).sum:=cons_erase hwc_mem
 have hB0_split:B0=B01+B_rem:=by
   have h1:w_c::ₘB0=w_c::ₘ(B01+B_rem):=by
     rw [hB0_eq,← hB01_cons,cons_add]
   exact Multiset.cons_inj_right w_c |>.mp h1
 exact _bH hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
   Y Z hhk2 hZl hYl hZl_pos hSl hPl rz1 rz2 ry1 ry2
   (by rw [hTz1,hTy1];dsimp [ty,tz,t];clear * - hk_le_p hY_len;omega)
   hwc_eq hstub_le hB0_split hC0_eq (hB01_cons.trans hB1_eq_ms.symm) hC1_eq_ms.symm

private lemma _bB {d p q s m r b0 c0 : ℕ}
   {B0 C0 B_rem C_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y) (hb0_pos:1≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (st:_d) (hst1:st.yb.length=1)
   (P:List _d) (hP_ne:1≤ (P.map (·.k)).sum)
   (hk_le_p:st.k+(P.map (·.k)).sum≤ p)
   (hp_le_cap:p≤ st.k+(P.map (·.k)).sum+(st.l+(P.map (·.l)).sum))
   (hstub_le:st.zb[0]'(by rw [st.hz_len];omega)+st.rz[0]'(by rw [st.hrz_len];omega)≤ c0)
   (hB0_eq:B0=st.blkB+(P.map (·.blkB)).sum+B_rem)
   (hC0_eq:(st.zb[0]'(by rw [st.hz_len];omega)+st.rz[0]'(by rw [st.hrz_len];omega))::ₘC0 =
     st.blkC+(P.map (·.blkC)).sum+C_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 apply _a9;let st':=st.swap;let P':=P.map _d.swap
 have hst'1:st'.yb.length=1:=by dsimp [st',_d.swap];rw [List.length_reverse,st.hz_len,hst1]
 have hP'_k:(P'.map (·.k)).sum=(P.map (·.k)).sum:=by
   simp only [P',List.map_map];congr 1;exact List.map_congr_left fun bk _ => bk.swap_k
 have hP'_l:(P'.map (·.l)).sum=(P.map (·.l)).sum:=by
   simp only [P',List.map_map];congr 1;exact List.map_congr_left fun bk _ => bk.swap_l
 have hP'_B:(P'.map (·.blkB)).sum=(P.map (·.blkC)).sum:=by
   simp only [P',List.map_map];congr 1;exact List.map_congr_left fun bk _ => bk.swap_blkB
 have hP'_C:(P'.map (·.blkC)).sum=(P.map (·.blkB)).sum:=by
   simp only [P',List.map_map];congr 1;exact List.map_congr_left fun bk _ => bk.swap_blkC
 have hval_eq:st'.yb[0]'(by omega)+st'.ry[0]'(by rw [st'.hry_len];omega) =
     st.zb[0]'(by rw [st.hz_len];omega)+st.rz[0]'(by rw [st.hrz_len];omega):=by
   obtain ⟨z0,hz0⟩:=List.length_eq_one_iff.mp (st.hz_len.trans hst1);obtain ⟨r0,hr0⟩:=List.length_eq_one_iff.mp (st.hrz_len.trans hst1);simp [st',_d.swap,hz0,hr0]
 exact _a1 hm hr hcop hpqs hC0_pos hB0_pos hb0_pos hCsum hBsum
   (by clear * - hcard;omega) st' hst'1 P' (by rw [hP'_k];exact hP_ne)
   (by rw [st.swap_k,hP'_k];exact hk_le_p)
   (by rw [st.swap_k,st.swap_l,hP'_k,hP'_l];exact hp_le_cap)
   (by rw [hval_eq];exact hstub_le)
   (by rw [hval_eq,st.swap_blkB,hP'_B];exact hC0_eq)
   (by rw [st.swap_blkC,hP'_C];exact hB0_eq)

private lemma _bA {d p q s m r b0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hpqs:p+q+s=d) (hb0_pos:1≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (L:List _d) (hL_ne:1≤ (L.map (·.k)).sum)
   (hk_le_p:(L.map (·.k)).sum+1≤ p)
   (hp_le_cap:p≤ (L.map (·.k)).sum+1+(L.map (·.l)).sum)
   (hB0_eq:B0=(L.map (·.blkB)).sum)
   (hC0_eq:C0=(L.map (·.blkC)).sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * b0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let Y:List ℕ := L.flatMap (·.yb)
 let Z:List ℕ := L.flatMap (·.zb)
 let RZ:List ℕ := L.flatMap (·.rz)
 let RY:List ℕ := L.flatMap (·.ry)
 rcases _c1 L with ⟨hZl,hRZl,hRYl,hkl,hll,hYl,hZl_pos,hSl,hPl,hBl,hCl⟩;change Z.length=Y.length at hZl;change RZ.length=Y.length at hRZl;change RY.length=Y.length at hRYl
 have hY_len:Y.length=(L.map (·.k)).sum:=hkl
 have hhk1:1≤ Y.length:=by rw [hY_len];exact hL_ne
 let t:=p - (Y.length+1);let tz:=min RZ.sum t;let ty:=t - tz;have htz_le:tz≤ RZ.sum:=Nat.min_le_left _ _
 have hty_le:ty≤ RY.sum:=by
   have h1:tz=RZ.sum∨tz=t:=by
     rcases le_total RZ.sum t with h | h
     · left;exact Nat.min_eq_left h
     · right;exact Nat.min_eq_right h
   have hll':RZ.sum+RY.sum=(L.map (·.l)).sum:=hll
   dsimp [ty,t];clear * - hp_le_cap hY_len hll' h1;omega
 rcases _aB RZ tz htz_le with ⟨rz1L,rz2L,hrz1l,hrz2l,hrz_add,hrz1_s⟩;rcases _aB RY ty hty_le with ⟨ry1L,ry2L,hry1l,hry2l,hry_add,hry1_s⟩;have hrz1_Y:rz1L.length=Y.length:=hrz1l.trans hRZl;have hrz2_Y:rz2L.length=Y.length:=hrz2l.trans hRZl;have hry1_Y:ry1L.length=Y.length:=hry1l.trans hRYl;have hry2_Y:ry2L.length=Y.length:=hry2l.trans hRYl;let rz1:Fin Y.length→ ℕ := fun i => rz1L[i.val]'(hrz1_Y.symm ▸ i.isLt);let rz2:Fin Y.length→ ℕ := fun i => rz2L[i.val]'(hrz2_Y.symm ▸ i.isLt);let ry1:Fin Y.length→ ℕ := fun i => ry1L[i.val]'(hry1_Y.symm ▸ i.isLt);let ry2:Fin Y.length→ ℕ := fun i => ry2L[i.val]'(hry2_Y.symm ▸ i.isLt)
 have hsum_fn : ∀ (l:List ℕ) (hl:l.length=Y.length),
     (∑ i:Fin Y.length,l[i.val]'(hl.symm ▸ i.isLt))=l.sum:=by
   intro l hl;rw [← sum_ofFn];congr 1
   apply ext_getElem (by simp [hl]);intro j h1 h2;simp
 have hTz1:(∑ i:Fin Y.length,rz1 i)=tz:=by rw [hsum_fn rz1L hrz1_Y,hrz1_s]
 have hTy1:(∑ i:Fin Y.length,ry1 i)=ty:=by rw [hsum_fn ry1L hry1_Y,hry1_s]
 have hTz_tot:(∑ i:Fin Y.length,rz1 i)+(∑ i:Fin Y.length,rz2 i)=RZ.sum:=by
   rw [← sum_add_distrib]
   have h1:(∑ i:Fin Y.length,(rz1 i+rz2 i)) = ∑ i:Fin Y.length,RZ[i.val]'(hRZl.symm ▸ i.isLt) :=
     sum_congr rfl fun i _ => hrz_add i.val (hRZl.symm ▸ i.isLt)
   rw [h1,hsum_fn RZ hRZl]
 have hTy_tot:(∑ i:Fin Y.length,ry1 i)+(∑ i:Fin Y.length,ry2 i)=RY.sum:=by
   rw [← sum_add_distrib]
   have h1:(∑ i:Fin Y.length,(ry1 i+ry2 i)) = ∑ i:Fin Y.length,RY[i.val]'(hRYl.symm ▸ i.isLt) :=
     sum_congr rfl fun i _ => hry_add i.val (hRYl.symm ▸ i.isLt)
   rw [h1,hsum_fn RY hRYl]
 have hB_ms:B0=ofList (ofFn fun i:Fin Y.length => Y[i.val]+(ry1 i+ry2 i)) +
     Multiset.replicate ((∑ i:Fin Y.length,rz1 i)+(∑ i:Fin Y.length,rz2 i)) 1:=by
   rw [hTz_tot,hB0_eq,← hBl]
   congr 1;congr 1
   apply ext_getElem (by rw [List.length_zipWith,length_ofFn,hRYl,min_self])
   intro j h1 h2
   have hj:j < Y.length:=by rw [length_ofFn] at h2;exact h2
   simp only [getElem_ofFn,List.getElem_zipWith]
   exact (congrArg (Y[j]'hj + ·) (hry_add j (hRYl.symm ▸ hj))).symm
 have hC_ms:C0=ofList (ofFn fun i:Fin Y.length => Z[i.val]'(hZl.symm ▸ i.isLt)+(rz1 i+rz2 i)) +
     Multiset.replicate ((∑ i:Fin Y.length,ry1 i)+(∑ i:Fin Y.length,ry2 i)) 1:=by
   rw [hTy_tot,hC0_eq,← hCl]
   congr 1;congr 1
   apply ext_getElem (by rw [List.length_zipWith,length_ofFn,hZl,hRZl,min_self])
   intro j h1 h2
   have hj:j < Y.length:=by rw [length_ofFn] at h2;exact h2
   simp only [getElem_ofFn,List.getElem_zipWith]
   exact (congrArg (Z[j]'(hZl.symm ▸ hj) + ·) (hrz_add j (hRZl.symm ▸ hj))).symm
 exact _bY hm hr hcop hpqs hb0_pos hBsum hcard Y Z hhk1 hZl hYl hZl_pos hSl hPl
   rz1 rz2 ry1 ry2 (by rw [hTz1,hTy1];dsimp [ty,tz,t];clear * - hk_le_p hY_len;omega) hB_ms hC_ms

private lemma _br : ∀ (L:List _d) (k0 l0 p : ℕ),
   1≤ k0→ k0+l0 < p→ p≤ k0+l0+(L.map (·.cap)).sum →
   (∃ P:List _d,∃ T:List _d,L=P ++ T ∧
     1≤ (P.map (·.k)).sum∧k0+(P.map (·.k)).sum≤ p ∧
     p≤ k0+(P.map (·.k)).sum+(l0+(P.map (·.l)).sum)) ∨
   (∃ P:List _d,∃ b:_d,∃ T:List _d,L=P ++ b :: T ∧
     k0+(P.map (·.k)).sum=p - 1∧l0+(P.map (·.l)).sum=0∧b.yb.length=2)
 | [],k0,l0,p,_,hlt,hge => by simp at hge;omega
 | b :: L,k0,l0,p,hk0,hlt,hge => by
   have hbk1:1≤ b.k:=b.hlen_pos;have hbk2:b.k≤ 2:=b.hlen_le2;have hcap_b:b.cap=b.k+b.l:=rfl
   by_cases hhit:p≤ k0+b.k+(l0+b.l)
   · by_cases hkle:k0+b.k≤ p
     · left;exact ⟨[b],L,rfl,by simp [hbk1],by simp [hkle],by simp [hhit]⟩
     · right
       have hbk_eq2:b.k=2:=by clear * - hlt hkle hbk2;omega
       have hk0_eq:k0=p - 1:=by clear * - hlt hkle hbk_eq2;omega
       have hl0_eq:l0=0:=by clear * - hlt hkle hbk_eq2;omega
       exact ⟨[],b,L,rfl,by simp [hk0_eq],by simp [hl0_eq],hbk_eq2⟩
   · have hlt':(k0+b.k)+(l0+b.l) < p:=by clear * - hhit;omega
     have hge':p≤ (k0+b.k)+(l0+b.l)+(L.map (·.cap)).sum:=by
       simp only [map_cons,List.sum_cons] at hge;clear * - hge hcap_b;omega
     rcases _br L (k0+b.k) (l0+b.l) p (by clear * - hk0;omega) hlt' hge' with
       ⟨P,T,hEq,hP1,hkle,hcap⟩ | ⟨P,b',T,hEq,hkeq,hleq,hb2⟩
     · left
       refine ⟨b :: P,T,by simp [hEq],by simp;clear * - hbk1;omega,
         by simp;clear * - hkle;omega,by simp;clear * - hcap;omega⟩
     · right
       refine ⟨b :: P,b',T,by simp [hEq],by simp;clear * - hkeq;omega,
         by simp;clear * - hleq;omega,hb2⟩

private lemma _b9 {d p q s m r b0 c0 : ℕ}
   {B0 C0 B_rem C_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0) (hcb:c0≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (P:List _d) (b:_d)
   (hP_k:(P.map (·.k)).sum=p - 2) (hP_l:(P.map (·.l)).sum=0)
   (hb2:b.yb.length=2) (hbr:b.HasBridge)
   (hB0_no:B0=(P.map (·.blkB)).sum+b.blkB+B_rem)
   (hC0_no:C0=(P.map (·.blkC)).sum+b.blkC+C_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hbr hb2 with ⟨z1,hz1_C,hz1_2,h1_B⟩ | ⟨x1,hx1_B,z,hz_C,hx1_2,hx1_le_z,h1_C⟩
 · let st':=_l (z1 - 1) (z1 - 1) 1 0 (by clear * - hz1_2;omega) rfl
   have hz1_mem_C0:z1 ∈ C0:=by
     rw [hC0_no];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hz1_C)))
   have hst'_le:z1 - 1+0≤ b0:=by have:=hC0_le z1 hz1_mem_C0;clear * - this hcb;omega
   have hB_sp':(z1 - 1+0)::ₘB0=st'.blkB+(P.map (·.blkB)).sum+(b.blkB.erase 1+B_rem):=by
     have hst'B:st'.blkB={z1 - 1}+{1}:=by simp [st',_l,_d.blkB]
     rw [add_zero,hst'B,hB0_no];conv_lhs => rw [← cons_erase h1_B]
     simp only [← singleton_add];abel
   have hC_sp':C0=st'.blkC+(P.map (·.blkC)).sum+(b.blkC.erase z1+C_rem):=by
     have hst'C:st'.blkC={z1}:=by
       simp only [st',_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
       rw [Nat.sub_add_cancel (by clear * - hz1_2;omega)]
     rw [hst'C,hC0_no];conv_lhs => rw [← cons_erase hz1_C]
     simp only [← singleton_add];abel
   have hst'_k:st'.k=1:=rfl;have hst'_l:st'.l=1:=rfl
   exact _a1 hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
     st' rfl P (by clear * - hP_k hp4;omega) (by rw [hst'_k,hP_k];clear * - hp4;omega)
     (by rw [hst'_k,hst'_l,hP_k,hP_l];clear * - hp4;omega)
     hst'_le hB_sp' hC_sp'
 · let st':=_l (x1 - 1) (x1 - 1) 0 1 (by clear * - hx1_2;omega) rfl
   have hz_mem_C0:z ∈ C0:=by
     rw [hC0_no];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hz_C)))
   have hst'_le:x1 - 1+0≤ c0:=by have:=hC0_le z hz_mem_C0;clear * - this hx1_le_z;omega
   have hB_sp':B0=st'.blkB+(P.map (·.blkB)).sum+(b.blkB.erase x1+B_rem):=by
     have hst'B:st'.blkB={x1}:=by
       simp only [st',_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
       rw [Nat.sub_add_cancel (by clear * - hx1_2;omega)]
     rw [hst'B,hB0_no];conv_lhs => rw [← cons_erase hx1_B]
     simp only [← singleton_add];abel
   have hC_sp':(x1 - 1+0)::ₘC0=st'.blkC+(P.map (·.blkC)).sum+(b.blkC.erase 1+C_rem):=by
     have hst'C:st'.blkC={x1 - 1}+{1}:=by simp [st',_l,_d.blkC]
     rw [add_zero,hst'C,hC0_no];conv_lhs => rw [← cons_erase h1_C]
     simp only [← singleton_add];abel
   have hst'_k:st'.k=1:=rfl;have hst'_l:st'.l=1:=rfl
   exact _bB hm hr hcop hpqs hB0_pos hC0_pos hb0_pos hBsum hCsum hcard
     st' rfl P (by clear * - hP_k hp4;omega) (by rw [hst'_k,hP_k];clear * - hp4;omega)
     (by rw [hst'_k,hst'_l,hP_k,hP_l];clear * - hp4;omega)
     hst'_le hB_sp' hC_sp'

private lemma _aG {d p q s m r b0 c0 : ℕ}
   {B0 C0 B_rem C_rem:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0) (hcb:c0≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (st:_d) (hst1:st.yb.length=1) (hst_lt:st.cap < p)
   (hstub_le:st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega)≤ b0)
   (L:List _d) (hL_br : ∀ b ∈ L,b.HasBridge)
   (hcap_ge:p≤ st.cap+(L.map (·.cap)).sum)
   (hB0_eq:(st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega))::ₘB0 =
     st.blkB+(L.map (·.blkB)).sum+B_rem)
   (hC0_eq:C0=st.blkC+(L.map (·.blkC)).sum+C_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hst_k:st.k=1:=hst1
 rcases _br L st.k st.l p (by clear * - hst_k;omega) hst_lt hcap_ge with
   ⟨P,T,hEq,hP1,hkle,hcap⟩ | ⟨P,b,T,hEq,hkeq,hleq,hb2⟩
 · have hB_sp:(st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega))::ₘB0 =
       st.blkB+(P.map (·.blkB)).sum+((T.map (·.blkB)).sum+B_rem):=by
     rw [hB0_eq,hEq,map_append,sum_append];abel
   have hC_sp:C0=st.blkC+(P.map (·.blkC)).sum+((T.map (·.blkC)).sum+C_rem):=by
     rw [hC0_eq,hEq,map_append,sum_append];abel
   exact _a1 hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
     st hst1 P hP1 hkle hcap hstub_le hB_sp hC_sp
 · have hst_l0:st.l=0:=by clear * - hleq;omega
   have hst_rz0:st.rz.sum=0:=by dsimp [_d.l] at hst_l0;clear * - hst_l0;omega
   have hst_blkB:st.blkB={st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega)}:=by
     dsimp [_d.blkB];obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp hst1;obtain ⟨c,hc⟩:=List.length_eq_one_iff.mp (st.hry_len.trans hst1);simp [ha,hc,hst_rz0]
   have hB0_no:B0=(P.map (·.blkB)).sum+b.blkB+((T.map (·.blkB)).sum+B_rem):=by
     have h1:(st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega))::ₘB0 =
         (st.yb[0]'(by omega)+st.ry[0]'(by rw [st.hry_len];omega)) ::ₘ
           ((P.map (·.blkB)).sum+b.blkB+((T.map (·.blkB)).sum+B_rem)):=by
       rw [hB0_eq,hst_blkB,hEq,map_append,map_cons,sum_append,List.sum_cons];simp only [← singleton_add];abel
     exact Multiset.cons_inj_right _ |>.mp h1
   have hC0_no:C0=(P.map (·.blkC)).sum+b.blkC+(st.blkC+(T.map (·.blkC)).sum+C_rem):=by
     rw [hC0_eq,hEq,map_append,map_cons,sum_append,List.sum_cons];abel
   have hb_mem:b ∈ L:=by rw [hEq];simp
   exact _b9 hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hb0_pos hc0_pos hcb
     hBsum hCsum hcard P b (by clear * - hkeq hst_k;omega) (by clear * - hleq;omega)
     hb2 (hL_br b hb_mem) hB0_no hC0_no

private lemma _aI (L:List _d) :
   (L.map (·.cap)).sum=(L.map (·.k)).sum+(L.map (·.l)).sum:=by
 induction L with
 | nil => simp
 | cons a l ih =>
   simp only [map_cons,List.sum_cons];have hcap:a.cap=a.k+a.l:=rfl;omega

private lemma _aP {d p q s m r b0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ b0) (hb0_pos:1≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * b0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (L:List _d) (hL_br : ∀ b ∈ L,b.HasBridge)
   (hL_ne:1≤ (L.map (·.k)).sum)
   (hcap_ge:p≤ (L.map (·.cap)).sum+1)
   (hB0_eq:B0=(L.map (·.blkB)).sum)
   (hC0_eq:C0=(L.map (·.blkC)).sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * b0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 have hcap_sum:=_aI L
 by_cases hkle:(L.map (·.k)).sum+1≤ p
 · exact _bA hm hr hcop hpqs hb0_pos hBsum hcard L hL_ne hkle
     (by clear * - hcap_ge hcap_sum;omega) hB0_eq hC0_eq
 · have hL_nonempty:L≠ []:=by intro h0;subst h0;simp at hL_ne
   have hL_split:=List.dropLast_append_getLast hL_nonempty;let L0:=L.dropLast;let b_last:=L.getLast hL_nonempty;have hL_eq:L=L0 ++ [b_last]:=hL_split.symm;have hb_last_mem:b_last ∈ L:=List.getLast_mem hL_nonempty;have hb_last_k2:b_last.k≤ 2:=b_last.hlen_le2
   have hL0_k:p - 2≤ (L0.map (·.k)).sum:=by
     have h1:(L.map (·.k)).sum=(L0.map (·.k)).sum+b_last.k:=by
       rw [hL_eq,map_append,sum_append];simp
     clear * - h1 hkle hb_last_k2;omega
   have hL0_cap_eq:=_aI L0
   by_cases hcap0:p - 1≤ (L0.map (·.cap)).sum
   · have hC_ne:b_last.blkC≠ 0:=by
       dsimp [_d.blkC];intro h0
       have hlen:(zipWith (· + ·) b_last.zb b_last.rz).length=b_last.yb.length:=by
         simp [b_last.hz_len,b_last.hrz_len]
       have hcard0:=congrArg Multiset.card h0
       simp only [card_add,coe_card,hlen,card_replicate,
         card_zero] at hcard0
       have:=b_last.hlen_pos;clear * - this hcard0;omega
     rcases exists_mem_of_ne_zero hC_ne with ⟨z_s,hz_mem⟩
     have hz_in_C0:z_s ∈ C0:=by
       rw [hC0_eq,hL_eq,map_append,sum_append];simp [mem_add,hz_mem]
     have hz_pos:1≤ z_s:=hC0_pos z_s hz_in_C0;have hz_le:z_s≤ b0:=hC0_le z_s hz_in_C0;let st:=_l z_s z_s 0 0 hz_pos rfl
     have hB_sp:(z_s+0)::ₘB0=st.blkB+(L0.map (·.blkB)).sum+b_last.blkB:=by
       have hstB:st.blkB={z_s}:=by simp [st,_l,_d.blkB]
       rw [hstB,hB0_eq,hL_eq,map_append,sum_append];simp [← singleton_add];abel
     have hC_sp:C0=st.blkC+(L0.map (·.blkC)).sum+b_last.blkC.erase z_s:=by
       have hstC:st.blkC={z_s}:=by simp [st,_l,_d.blkC]
       rw [hstC,hC0_eq,hL_eq,map_append,sum_append];simp only [List.map_singleton,List.sum_singleton]
       conv_lhs => rw [← cons_erase hz_mem]
       simp only [← singleton_add];abel
     have hst_cap:st.cap=1:=rfl
     exact _aG hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hb0_pos hb0_pos
       (le_refl b0) hBsum hCsum hcard st rfl (by rw [hst_cap];clear * - hp4;omega)
       (by simp [st,_l];exact hz_le) L0 (fun bk hbk => hL_br bk (by rw [hL_eq];exact List.mem_append_left _ hbk))
       (by rw [hst_cap];clear * - hcap0;omega)
       hB_sp hC_sp
   · have hL0_k_eq:(L0.map (·.k)).sum=p - 2:=by clear * - hL0_k hcap0 hL0_cap_eq;omega
     have hL0_l_eq:(L0.map (·.l)).sum=0:=by clear * - hL0_k hcap0 hL0_cap_eq;omega
     have hb_last_2:b_last.yb.length=2:=by
       have h1:(L.map (·.k)).sum=(L0.map (·.k)).sum+b_last.k:=by
         rw [hL_eq,map_append,sum_append];simp
       have hbk:b_last.k=b_last.yb.length:=rfl
       have hkle':p≤ (L.map (·.k)).sum:=by clear * - hkle;omega
       clear * - hp4 h1 hbk hL0_k_eq hkle' hb_last_k2;omega
     have hB0_no:B0=(L0.map (·.blkB)).sum+b_last.blkB+0:=by
       rw [hB0_eq,hL_eq,map_append,sum_append];simp
     have hC0_no:C0=(L0.map (·.blkC)).sum+b_last.blkC+0:=by
       rw [hC0_eq,hL_eq,map_append,sum_append];simp
     exact _b9 hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hb0_pos hb0_pos
       (le_refl b0) hBsum hCsum hcard L0 b_last hL0_k_eq hL0_l_eq hb_last_2 (hL_br b_last hb_last_mem)
       hB0_no hC0_no

private lemma _cu {d p q s m r b0 : ℕ} {B0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hB0_le : ∀ x ∈ B0,x≤ b0) (hb0_pos:1≤ b0)
   (hBsum:(r+m * b0)+m * B0.sum=d)
   (hcard:B0.card+B0.card+2=p+q) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * b0)::ₘB0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let Lb:=B0.sort (· ≤ ·)
 have hLb_ms:(Lb:Multiset ℕ)=B0:=sort_eq _ (· ≤ ·)
 have hLb_len:Lb.length=B0.card:=by have:=congrArg Multiset.card hLb_ms;simpa using this

 have hex : ∀ (l:List ℕ),(∀ x ∈ l,1≤ x) →
     ∃ L:List _d,(∀ b ∈ L,b.HasBridge) ∧
       (L.map (·.k)).sum=l.length∧(L.map (·.l)).sum=0 ∧
       (L.map (·.blkB)).sum=(l:Multiset ℕ)∧(L.map (·.blkC)).sum=(l:Multiset ℕ):=by
   intro l
   induction l with
   | nil => intro _;exact ⟨[],fun _ h => by simp at h,rfl,rfl,rfl,rfl⟩
   | cons a t ih =>
     intro hpos;have ha1:1≤ a:=hpos a (List.mem_cons_self ..);rcases ih (fun u hu => hpos u (List.mem_cons_of_mem a hu)) with ⟨L,hbr,hk,hl,hB,hC⟩;let blk:=_l a a 0 0 ha1 rfl;refine ⟨blk :: L,fun bk hbk => ?_,?_,?_,?_,?_⟩
     · rcases List.mem_cons.mp hbk with rfl | h2
       · exact _aE a a 0 0 ha1 rfl
       · exact hbr bk h2
     · simp only [map_cons,List.sum_cons,hk];dsimp [blk,_l,_d.k];omega
     · simp only [map_cons,List.sum_cons,hl];rfl
     · simp only [map_cons,List.sum_cons,hB]
       have h1:blk.blkB={a}:=by simp [blk,_l,_d.blkB]
       rw [h1,singleton_add,_R]
     · simp only [map_cons,List.sum_cons,hC]
       have h1:blk.blkC={a}:=by simp [blk,_l,_d.blkC]
       rw [h1,singleton_add,_R]
 rcases hex Lb (fun x hx => hB0_pos x (hLb_ms ▸ mem_coe.mpr hx)) with ⟨L,hbr,hk,hl,hB,hC⟩;have hcap_sum:=_aI L
 exact _aP hm hr hcop hp4 hpqs hB0_pos hB0_pos hB0_le hb0_pos hBsum hBsum hcard
   L hbr (by rw [hk,hLb_len];clear * - hp4 hpq hcard;omega)
   (by rw [hcap_sum,hk,hl,hLb_len];clear * - hpq hcard;omega)
   (by rw [hB,hLb_ms]) (by rw [hC,hLb_ms])

private lemma _bk : ∀ (L:List ℕ) (t : ℕ),t < L.sum →
   ∃ P:List ℕ,∃ x : ℕ,∃ T:List ℕ,L=P ++ x :: T∧P.sum≤ t∧t < P.sum+x
 | [],t,hlt => by simp at hlt
 | a :: l,t,hlt => by
   by_cases ha:t < a
   · exact ⟨[],a,l,rfl,by simp,by simp [ha]⟩
   · have hrem:t - a < l.sum:=by simp only [List.sum_cons] at hlt;omega
     rcases _bk l (t - a) hrem with ⟨P,x,T,hEq,hle,hgt⟩
     exact ⟨a :: P,x,T,by simp [hEq],by simp;clear * - ha hle;omega,by simp;clear * - ha hgt;omega⟩

private lemma _bC {d p q s m r b0 c0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0)
   (hB0_card3:3≤ B0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hn1C:p≤ C0.count 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let Lb:=B0.sort (· ≤ ·)
 have hLb_ms:(Lb:Multiset ℕ)=B0:=sort_eq _ (· ≤ ·)
 have hLb_len:Lb.length=B0.card:=by have:=congrArg Multiset.card hLb_ms;simpa using this
 have hLb_pos:0 < Lb.length:=by rw [hLb_len];clear * - hB0_card3;omega
 have hLb_sum:Lb.sum=B0.sum:=by have:=congrArg Multiset.sum hLb_ms;simpa using this
 have hrepC:Multiset.replicate p 1≤ C0:=Multiset.le_iff_count.mpr fun a => by
   by_cases ha:a=1
   · subst ha;simpa using hn1C
   · rw [count_replicate,if_neg (Ne.symm ha)];exact Nat.zero_le _
 rcases Multiset.le_iff_exists_add.mp hrepC with ⟨C_rem,hC_rep⟩
 have hR1 : ∀ (P:List ℕ),(∀ x ∈ P,1≤ x) →
     ∃ L:List _d,(L.map (·.k)).sum=P.length ∧
       (L.map (·.k)).sum+(L.map (·.l)).sum=P.sum ∧
       (L.map (·.blkB)).sum=(P:Multiset ℕ) ∧
       (L.map (·.blkC)).sum=Multiset.replicate P.sum 1:=by
   intro P
   induction P with
   | nil => intro _;exact ⟨[],rfl,rfl,rfl,rfl⟩
   | cons a t ih =>
     intro hpos;have ha1:1≤ a:=hpos a (List.mem_cons_self ..);rcases ih (fun u hu => hpos u (List.mem_cons_of_mem a hu)) with ⟨L,hk,hcap,hB,hC⟩;let blk:=_l 1 1 0 (a - 1) (le_refl 1) rfl;have hbk:blk.k=1:=rfl
     have hbl:blk.l=a - 1:=by dsimp [blk,_l,_d.l];omega
     refine ⟨blk :: L,by simp only [map_cons,List.sum_cons,hbk,hk,List.length_cons];omega,
       by simp only [map_cons,List.sum_cons,hbk,hbl,List.sum_cons];clear * - ha1 hcap;omega,?_,?_⟩
     · have h1:blk.blkB={a}:=by
         simp only [blk,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
         congr 1;clear * - ha1;omega
       simp only [map_cons,List.sum_cons,h1,hB,singleton_add,_R]
     · have h1:blk.blkC=Multiset.replicate a 1:=by
         simp only [blk,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,coe_singleton]
         rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add]
         congr 1;clear * - ha1;omega
       simp only [map_cons,List.sum_cons,h1,hC,List.sum_cons,replicate_add]
 by_cases h0_ge:p≤ Lb[0]
 · have hb0_ge:p≤ b0:=by
     have hmem:Lb[0] ∈ B0:=hLb_ms ▸ mem_coe.mpr (getElem_mem hLb_pos);have:=hB0_le Lb[0] hmem;clear * - h0_ge this;omega
   have hC0_ne:C0≠ 0:=card_pos.mp (by
     have:=Multiset.count_le_card 1 C0;clear * - this hn1C hp4;omega)
   rcases _ad hC0_ne with ⟨c_gl,hcgl_mem,_⟩
   have hcnt_er:p - 1≤ (C0.erase c_gl).count 1:=by
     by_cases hc1:c_gl=1
     · rw [hc1,Multiset.count_erase_self];clear * - hn1C;omega
     · rw [Multiset.count_erase_of_ne (Ne.symm hc1)];clear * - hn1C;omega
   have hrep_er:Multiset.replicate (p - 1) 1≤ C0.erase c_gl:=Multiset.le_iff_count.mpr fun a => by
     by_cases ha:a=1
     · subst ha;simpa using hcnt_er
     · rw [count_replicate,if_neg (Ne.symm ha)];exact Nat.zero_le _
   rcases Multiset.le_iff_exists_add.mp hrep_er with ⟨C02,hCer⟩
   have hC_sp:C0=c_gl::ₘ(Multiset.replicate (p - 1) 1+C02):=by
     rw [← hCer,cons_erase hcgl_mem]
   exact _aR hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hC_sp (by simp) (by simp;clear * - hb0_ge;omega)
 · have hLb0_lt:Lb[0]≤ p - 1:=by clear * - h0_ge;omega
   have hCsum_ge:p≤ C0.sum:=by
     rw [hC_rep];simp
   have hbal:b0+B0.sum=c0+C0.sum:=by
     have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by
       clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
     exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
   by_cases hsum_le:Lb.sum≤ p - 1
   · let y_st:=p - Lb.sum
     have hyst_pos:1≤ y_st:=by dsimp [y_st];clear * - hsum_le hp4;omega
     have hyst_le:y_st≤ b0:=by dsimp [y_st];clear * - hbal hCsum_ge hc0_pos hLb_sum;omega
     rcases hR1 Lb (fun x hx => hB0_pos x (hLb_ms ▸ mem_coe.mpr hx)) with ⟨L,hk,hcap,hB,hC⟩;let st:=_l 1 1 0 (y_st - 1) (le_refl 1) rfl
     have hst_val:st.yb[0]'(by simp [st,_l])+st.ry[0]'(by simp [st,_l])=y_st:=by
       simp only [st,_l,List.getElem_cons_zero];clear * - hyst_pos;omega
     have hstB:st.blkB={y_st}:=by
       simp only [st,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
       rw [Nat.add_sub_cancel' hyst_pos]
     have hstC:st.blkC=Multiset.replicate y_st 1:=by
       simp only [st,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,coe_singleton]
       rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add,
         Nat.add_sub_cancel' hyst_pos]
     have hLb_len_le:Lb.length≤ Lb.sum:=by
       have:=_al (L:=Lb) (a:=1)
         (fun x hx => hB0_pos x (hLb_ms ▸ mem_coe.mpr hx))
       simpa using this
     have hst_k:st.k=1:=rfl
     have hst_l:st.l=y_st - 1:=by dsimp [st,_l,_d.l];omega
     exact _a1 hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
       st rfl L (by rw [hk,hLb_len];clear * - hB0_card3;omega)
       (by rw [hst_k,hk];clear * - hLb_len_le hsum_le hp4;omega)
       (by rw [hst_k,hst_l];dsimp [y_st];clear * - hcap hyst_pos hsum_le hp4;omega)
       (by rw [hst_val];exact hyst_le)
       (by rw [hst_val,hstB,hB,hLb_ms,add_zero,singleton_add])
       (by rw [hstC,hC,← replicate_add,show y_st+Lb.sum=p by dsimp [y_st];clear * - hsum_le hp4;omega,hC_rep])
   · rcases _bk Lb (p - 1) (by clear * - hsum_le;omega) with ⟨P,x_next,T,hEq,hP_le,hP_gt⟩
     have hP_ne:1≤ P.length:=by
       by_contra h0
       have hP0:P=[]:=List.eq_nil_of_length_eq_zero (by clear * - h0;omega)
       subst hP0
       have hx_eq:x_next=Lb[0]:=by simp [hEq]
       simp at hP_gt;clear * - hP_gt hx_eq hLb0_lt;omega
     let y_st:=p - P.sum
     have hyst_pos:1≤ y_st:=by dsimp [y_st];clear * - hP_le hp4;omega
     have hx_mem:x_next ∈ B0:=hLb_ms ▸ mem_coe.mpr (by rw [hEq];simp)
     have hyst_le:y_st≤ b0:=by
       have:=hB0_le x_next hx_mem;dsimp [y_st];clear * - this hP_gt hp4;omega
     have hP_pos : ∀ u ∈ P,1≤ u:=fun u hu =>
       hB0_pos u (hLb_ms ▸ mem_coe.mpr (by rw [hEq];exact List.mem_append_left _ hu))
     rcases hR1 P hP_pos with ⟨L,hk,hcap,hB,hC⟩;let st:=_l 1 1 0 (y_st - 1) (le_refl 1) rfl
     have hst_val:st.yb[0]'(by simp [st,_l])+st.ry[0]'(by simp [st,_l])=y_st:=by
       simp only [st,_l,List.getElem_cons_zero];clear * - hyst_pos;omega
     have hstB:st.blkB={y_st}:=by
       simp only [st,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
       rw [Nat.add_sub_cancel' hyst_pos]
     have hstC:st.blkC=Multiset.replicate y_st 1:=by
       simp only [st,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
         List.sum_cons,sum_nil,add_zero,coe_singleton]
       rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add,
         Nat.add_sub_cancel' hyst_pos]
     have hP_len_le:P.length≤ P.sum:=by
       have:=_al (L:=P) (a:=1) hP_pos;simpa using this
     have hB_sp:(st.yb[0]'(by simp [st,_l])+st.ry[0]'(by simp [st,_l]))::ₘB0 =
         st.blkB+(L.map (·.blkB)).sum+((x_next :: T:List ℕ):Multiset ℕ):=by
       rw [hst_val,hstB,hB,← hLb_ms,hEq,← coe_add,singleton_add,cons_add]
     have hC_sp:C0=st.blkC+(L.map (·.blkC)).sum+C_rem:=by
       rw [hstC,hC,← replicate_add,show y_st+P.sum=p by dsimp [y_st];clear * - hP_le hp4;omega,hC_rep]
     have hst_k:st.k=1:=rfl
     have hst_l:st.l=y_st - 1:=by dsimp [st,_l,_d.l];omega
     exact _a1 hm hr hcop hpqs hB0_pos hC0_pos hc0_pos hBsum hCsum hcard
       st rfl L (by rw [hk];exact hP_ne)
       (by rw [hst_k,hk];clear * - hP_len_le hP_le hp4;omega)
       (by rw [hst_k,hst_l];dsimp [y_st];clear * - hcap hyst_pos hP_le hp4;omega)
       (by rw [hst_val];exact hyst_le) hB_sp hC_sp

private lemma _c8 {d p q s m r b0 c0 : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpq:p≤ q) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hb0_pos:1≤ b0) (hc0_pos:1≤ c0) (hcb:c0≤ b0)
   (hB0_card3:3≤ B0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hn1C_lt:C0.count 1 < p)
   (hCgt_le:(C0.filter (2≤ ·)).sum≤ B0.count 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 let Bgt:=B0.filter (2≤ ·)
 let Cgt:=C0.filter (2≤ ·)
 let n1B:=B0.count 1;let n1C:=C0.count 1
 have hB0_dec:B0=Multiset.replicate n1B 1+Bgt:=by
   have hsp:=(Multiset.filter_add_not (fun x : ℕ => 2≤ x) B0).symm
   have hnot:B0.filter (fun x : ℕ => ¬ 2≤ x)=Multiset.replicate n1B 1:=by
     have hall : ∀ x ∈ B0.filter (fun x : ℕ => ¬ 2≤ x),x=1:=fun x hx => by
       rcases Multiset.mem_filter.mp hx with ⟨hxB,hlt⟩;have:=hB0_pos x hxB;clear * - this hlt;omega
     have hcnt:(B0.filter (fun x : ℕ => ¬ 2≤ x)).card=n1B:=by
       dsimp [n1B];rw [Multiset.count_eq_card_filter_eq];congr 1;refine Multiset.filter_congr fun x hx => ?_;have:=hB0_pos x hx;clear * - this;omega
     rw [_O hall,hcnt]
   rw [hsp,hnot,add_comm]
 have hC0_dec:C0=Multiset.replicate n1C 1+Cgt:=by
   have hsp:=(Multiset.filter_add_not (fun x : ℕ => 2≤ x) C0).symm
   have hnot:C0.filter (fun x : ℕ => ¬ 2≤ x)=Multiset.replicate n1C 1:=by
     have hall : ∀ y ∈ C0.filter (fun x : ℕ => ¬ 2≤ x),y=1:=fun y hy => by
       rcases Multiset.mem_filter.mp hy with ⟨hyC,hlt⟩;have:=hC0_pos y hyC;clear * - this hlt;omega
     have hcnt:(C0.filter (fun x : ℕ => ¬ 2≤ x)).card=n1C:=by
       dsimp [n1C];rw [Multiset.count_eq_card_filter_eq];congr 1;refine Multiset.filter_congr fun y hy => ?_;have:=hC0_pos y hy;clear * - this;omega
     rw [_O hall,hcnt]
   rw [hsp,hnot,add_comm]
 have hbal:b0+B0.sum=c0+C0.sum:=by
   have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 have hB0_sum:B0.sum=n1B+Bgt.sum:=by rw [hB0_dec,sum_add,sum_replicate,smul_eq_mul,mul_one]
 have hC0_sum:C0.sum=n1C+Cgt.sum:=by rw [hC0_dec,sum_add,sum_replicate,smul_eq_mul,mul_one]
 let r1B:=n1B - Cgt.sum
 have hn1C_eq:n1C=Bgt.sum+r1B+(b0 - c0):=by
   have hle:Cgt.sum≤ n1B:=hCgt_le;dsimp [r1B];clear * - hbal hB0_sum hC0_sum hcb hle;omega
 have hR2 : ∀ (l:List ℕ),(∀ z ∈ l,1≤ z) →
     ∃ L:List _d,(∀ b ∈ L,b.HasBridge) ∧
       (L.map (·.k)).sum=l.length∧(L.map (·.cap)).sum=l.sum ∧
       (L.map (·.blkB)).sum=Multiset.replicate l.sum 1∧(L.map (·.blkC)).sum=(l:Multiset ℕ):=by
   intro l
   induction l with
   | nil => intro _;exact ⟨[],fun _ h => by simp at h,rfl,rfl,rfl,rfl⟩
   | cons z t ih =>
     intro hpos;have hz1:=hpos z (List.mem_cons_self ..);rcases ih (fun u hu => hpos u (List.mem_cons_of_mem z hu)) with ⟨L,hbr,hk,hcap,hB,hC⟩;let blk:=_l 1 1 (z - 1) 0 (le_refl 1) rfl;have hbk:blk.k=1:=rfl
     have hbcap:blk.cap=z:=by dsimp [blk,_l,_d.cap,_d.k,_d.l];omega
     refine ⟨blk :: L,fun bk hbk' => by
         rcases List.mem_cons.mp hbk' with rfl | h2
         · exact _aE 1 1 (z - 1) 0 (le_refl 1) rfl
         · exact hbr bk h2,
       by simp only [map_cons,List.sum_cons,hbk,hk,List.length_cons];omega,
       by simp only [map_cons,List.sum_cons,hbcap,hcap],?_,?_⟩
     · have h1:blk.blkB=Multiset.replicate z 1:=by
         simp only [blk,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,coe_singleton]
         rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add,
           Nat.add_sub_cancel' hz1]
       simp only [map_cons,List.sum_cons,h1,hB,List.sum_cons,replicate_add]
     · have h1:blk.blkC={z}:=by
         simp only [blk,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
         rw [Nat.add_sub_cancel' hz1]
       simp only [map_cons,List.sum_cons,h1,hC,singleton_add,_R]
 have hR1 : ∀ (l:List ℕ),(∀ x ∈ l,1≤ x) →
     ∃ L:List _d,(∀ b ∈ L,b.HasBridge) ∧
       (L.map (·.k)).sum=l.length∧(L.map (·.cap)).sum=l.sum ∧
       (L.map (·.blkB)).sum=(l:Multiset ℕ)∧(L.map (·.blkC)).sum=Multiset.replicate l.sum 1:=by
   intro l
   induction l with
   | nil => intro _;exact ⟨[],fun _ h => by simp at h,rfl,rfl,rfl,rfl⟩
   | cons x t ih =>
     intro hpos;have hx1:=hpos x (List.mem_cons_self ..);rcases ih (fun u hu => hpos u (List.mem_cons_of_mem x hu)) with ⟨L,hbr,hk,hcap,hB,hC⟩;let blk:=_l 1 1 0 (x - 1) (le_refl 1) rfl;have hbk:blk.k=1:=rfl
     have hbcap:blk.cap=x:=by dsimp [blk,_l,_d.cap,_d.k,_d.l];omega
     refine ⟨blk :: L,fun bk hbk' => by
         rcases List.mem_cons.mp hbk' with rfl | h2
         · exact _aE 1 1 0 (x - 1) (le_refl 1) rfl
         · exact hbr bk h2,
       by simp only [map_cons,List.sum_cons,hbk,hk,List.length_cons];omega,
       by simp only [map_cons,List.sum_cons,hbcap,hcap],?_,?_⟩
     · have h1:blk.blkB={x}:=by
         simp only [blk,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
         rw [Nat.add_sub_cancel' hx1]
       simp only [map_cons,List.sum_cons,h1,hB,singleton_add,_R]
     · have h1:blk.blkC=Multiset.replicate x 1:=by
         simp only [blk,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
           List.sum_cons,sum_nil,add_zero,coe_singleton]
         rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add,
           Nat.add_sub_cancel' hx1]
       simp only [map_cons,List.sum_cons,h1,hC,List.sum_cons,replicate_add]
 let Lc_gt:=Cgt.sort (· ≤ ·)
 let Lb_gt:=Bgt.sort (· ≤ ·)
 have hLc_ms:(Lc_gt:Multiset ℕ)=Cgt:=sort_eq _ (· ≤ ·)
 have hLb_ms:(Lb_gt:Multiset ℕ)=Bgt:=sort_eq _ (· ≤ ·)
 rcases hR2 Lc_gt (fun z hz => by
     have:=(Multiset.mem_filter.mp (hLc_ms ▸ mem_coe.mpr hz)).2;clear * - this;omega) with
   ⟨L2,hbr2,hk2,hcap2,hB2,hC2⟩
 rcases hR1 Lb_gt (fun x hx => by
     have:=(Multiset.mem_filter.mp (hLb_ms ▸ mem_coe.mpr hx)).2;clear * - this;omega) with
   ⟨L1,hbr1,hk1,hcap1,hB1,hC1⟩
 let L4:List _d:=List.replicate r1B (_l 1 1 0 0 (le_refl 1) rfl)
 have hbr4 : ∀ b ∈ L4,b.HasBridge:=fun b hb => by
   have:=(List.mem_replicate.mp hb).2;subst this;exact _aE 1 1 0 0 (le_refl 1) rfl
 have hk4:(L4.map (·.k)).sum=r1B:=by simp [L4,_l,_d.k]
 have hcap4:(L4.map (·.cap)).sum=r1B:=by simp [L4,_l,_d.cap,_d.k,_d.l]
 have hB4:(L4.map (·.blkB)).sum=Multiset.replicate r1B 1:=by
   have hgen : ∀ n : ℕ,((List.replicate n (_l 1 1 0 0 (le_refl 1) rfl)).map (·.blkB)).sum =
       Multiset.replicate n 1:=by
     intro n;induction n with
     | zero => simp
     | succ n ih =>
       simp only [List.replicate_succ,map_cons,List.sum_cons,ih,replicate_succ]
       have h1:(_l 1 1 0 0 (le_refl 1) rfl).blkB={1}:=by simp [_l,_d.blkB]
       rw [h1,singleton_add]
   exact hgen r1B
 have hC4:(L4.map (·.blkC)).sum=Multiset.replicate r1B 1:=by
   have hgen : ∀ n : ℕ,((List.replicate n (_l 1 1 0 0 (le_refl 1) rfl)).map (·.blkC)).sum =
       Multiset.replicate n 1:=by
     intro n;induction n with
     | zero => simp
     | succ n ih =>
       simp only [List.replicate_succ,map_cons,List.sum_cons,ih,replicate_succ]
       have h1:(_l 1 1 0 0 (le_refl 1) rfl).blkC={1}:=by simp [_l,_d.blkC]
       rw [h1,singleton_add]
   exact hgen r1B
 let L:=L2 ++ L1 ++ L4
 have hbrL : ∀ b ∈ L,b.HasBridge:=fun b hb => by
   simp only [L,List.mem_append] at hb;rcases hb with (h | h) | h
   · exact hbr2 b h
   · exact hbr1 b h
   · exact hbr4 b h
 have hLc_sum:Lc_gt.sum=Cgt.sum:=by have:=congrArg Multiset.sum hLc_ms;simpa using this
 have hLb_sum:Lb_gt.sum=Bgt.sum:=by have:=congrArg Multiset.sum hLb_ms;simpa using this
 have hcapL:(L.map (·.cap)).sum=B0.sum:=by
   simp only [L,map_append,sum_append,hcap2,hcap1,hcap4,hLc_sum,hLb_sum];have hle:Cgt.sum≤ n1B:=hCgt_le;dsimp [r1B];clear * - hB0_sum hle;omega
 have hBL:(L.map (·.blkB)).sum=B0:=by
   simp only [L,map_append,sum_append,hB2,hB1,hB4,hLc_sum,hLb_ms];have hle:Cgt.sum≤ n1B:=hCgt_le
   rw [hB0_dec,show Multiset.replicate n1B 1=Multiset.replicate Cgt.sum 1+Multiset.replicate r1B 1 by
     rw [← replicate_add];congr 1;dsimp [r1B];clear * - hle;omega]
   abel
 have hCL:(L.map (·.blkC)).sum+Multiset.replicate (b0 - c0) 1=C0:=by
   simp only [L,map_append,sum_append,hC2,hC1,hC4,hLb_sum,hLc_ms];rw [hC0_dec,hn1C_eq,replicate_add,replicate_add];abel
 have hB0_ge_card:B0.card≤ B0.sum:=by
   have:=_b hB0_pos;simpa using this
 have hC0_ge_card:C0.card≤ C0.sum:=by
   have:=_b hC0_pos;simpa using this
 by_cases hbc_eq:b0=c0
 · subst hbc_eq
   have hL_ne:1≤ (L.map (·.k)).sum:=by
     simp only [L,map_append,sum_append,hk2,hk1,hk4]
     have hB0_c:B0.card=n1B+Bgt.card:=by rw [hB0_dec,card_add,card_replicate]
     have hLb_len:Lb_gt.length=Bgt.card:=by have:=congrArg Multiset.card hLb_ms;simpa using this
     have hLc_len:Lc_gt.length=Cgt.card:=by have:=congrArg Multiset.card hLc_ms;simpa using this
     rw [hLb_len,hLc_len]
     by_contra h0
     have hBgt0:Bgt.card=0:=by clear * - h0;omega
     have hCgt0:Cgt.card=0:=by clear * - h0;omega
     have hr10:r1B=0:=by clear * - h0;omega
     have hCgt_s0:Cgt.sum=0:=by rw [Multiset.card_eq_zero.mp hCgt0];simp
     have hn1B0:n1B=0:=by dsimp [r1B] at hr10;clear * - hr10 hCgt_s0;omega
     clear * - hB0_card3 hB0_c hBgt0 hn1B0;omega
   have hcap_ge:p≤ (L.map (·.cap)).sum+1:=by
     rw [hcapL];clear * - hbal hB0_ge_card hC0_ge_card hcard hpq;omega
   exact _aP hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hb0_pos hBsum hCsum
     hcard L hbrL hL_ne hcap_ge hBL.symm (by simpa using hCL.symm)
 ·
   have hdiff_pos:1≤ b0 - c0:=by clear * - hcb hbc_eq;omega
   let st:=_l 1 1 0 (b0 - c0 - 1) (le_refl 1) rfl
   have hst_val:st.yb[0]'(by simp [st,_l])+st.ry[0]'(by simp [st,_l])=b0 - c0:=by
     simp [st,_l];clear * - hdiff_pos;omega
   have hstB:st.blkB={b0 - c0}:=by
     simp only [st,_l,_d.blkB,zipWith_cons_cons,zipWith_nil_left,
       List.sum_cons,sum_nil,add_zero,replicate_zero,coe_singleton]
     rw [Nat.add_sub_cancel' hdiff_pos]
   have hstC:st.blkC=Multiset.replicate (b0 - c0) 1:=by
     simp only [st,_l,_d.blkC,zipWith_cons_cons,zipWith_nil_left,
       List.sum_cons,sum_nil,add_zero,coe_singleton]
     rw [show ({1}:Multiset ℕ)=Multiset.replicate 1 1 by rfl,← replicate_add,
       Nat.add_sub_cancel' hdiff_pos]
   have hst_cap:st.cap=b0 - c0:=by
     dsimp [st,_l,_d.cap,_d.k,_d.l];clear * - hdiff_pos;omega
   have hst_lt:st.cap < p:=by rw [hst_cap];clear * - hn1C_eq hn1C_lt;omega
   have hcap_ge:p≤ st.cap+(L.map (·.cap)).sum:=by
     rw [hst_cap,hcapL]
     have hC_eq:(b0 - c0)+B0.sum=C0.sum:=by clear * - hbal hcb;omega
     rw [hC_eq]
     have hC_ge_a:B0.card+1≤ C0.sum:=by clear * - hC_eq hB0_ge_card hdiff_pos;omega
     clear * - hC_ge_a hC0_ge_card hcard hpq;omega
   exact _aG hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hb0_pos hc0_pos hcb
     hBsum hCsum hcard st rfl hst_lt (by rw [hst_val];clear * - hc0_pos hcb;omega)
     L hbrL hcap_ge
     (by rw [hst_val,hstB,hBL,add_zero,singleton_add])
     (by rw [hstC,add_zero,add_comm,hCL])

private lemma _p {M:Multiset ℕ} {x : ℕ} (hx:x ∈ M) :
   (M.erase x).card=M.card - 1:=by
 rw [card_erase_of_mem hx,Nat.pred_eq_sub_one]

private lemma _S (M:Multiset ℕ):(M.sort (· ≤ ·)).sum=M.sum:=by
 rw [← sum_coe,sort_eq]

private lemma _ao (L:List ℕ):_w L 0=0:=by simp [_w]

private lemma _bl (L:List ℕ):_w L L.length=L.sum:=by simp [_w]

private lemma _ch (L:List ℕ):_K L L.length=L.sum:=by simp [_K]

private lemma _bO (L:List ℕ) {k : ℕ} (hk:k≤ L.length):_w L k≤ L.sum:=by
 have h:=_ab L (k:=L.length - k) (Nat.sub_le _ _)
 rw [show L.length - (L.length - k)=k by clear * - hk;omega] at h
 clear * - h;omega

private lemma _aC {L:List ℕ} {k : ℕ} (hk:k < L.length) :
   _w L (k+1)=_w L k+L[L.length - 1 - k]:=by
 dsimp [_w]
 have h1:L.length - (k+1)=L.length - 1 - k:=by omega
 have h2:L.length - (k+1)+1=L.length - k:=by omega
 rw [List.drop_eq_getElem_cons (by omega),List.sum_cons,h2]
 simp only [h1,add_comm]

private lemma _b1 {L:List ℕ} {M k : ℕ}
   (hM : ∀ x ∈ L,x≤ M) (hk:k≤ L.length):_w L k≤ k * M:=by
 dsimp [_w]
 have h1:=_bW (L:=L.drop (L.length - k)) (a:=M)
   (fun x hx => hM x (List.mem_of_mem_drop hx))
 simp only [List.length_drop] at h1
 have h2:L.length - (L.length - k)=k:=by omega
 rwa [h2] at h1

private lemma _bK {L:List ℕ} {a k : ℕ}
   (ha : ∀ x ∈ L,a≤ x) (hk:k≤ L.length):k * a≤ _w L k:=by
 dsimp [_w]
 have h1:=_al (L:=L.drop (L.length - k)) (a:=a)
   (fun x hx => ha x (List.mem_of_mem_drop hx))
 simp only [List.length_drop] at h1
 have h2:L.length - (L.length - k)=k:=by omega
 rwa [h2] at h1

private lemma _a3 {M:Multiset ℕ} {k : ℕ} (hk:k≤ M.card) :
   ∃ s1 s2:Multiset ℕ,M=s1+s2∧s1.card=k∧s1.sum=_w (M.sort (· ≤ ·)) k:=by
 let L:=M.sort (· ≤ ·)
 have hL:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 have hlen:L.length=M.card:=length_sort _;refine ⟨(L.drop (L.length - k):Multiset ℕ),(L.take (L.length - k):Multiset ℕ),?_,?_,?_⟩
 · rw [add_comm,coe_add,List.take_append_drop,hL]
 · simp only [coe_card,List.length_drop];clear * - hk hlen;omega
 · simp [_w,L]

private lemma _ay {M:Multiset ℕ} {k : ℕ} (hk:k≤ M.card) :
   ∃ s1 s2:Multiset ℕ,M=s1+s2∧s1.card=k∧s1.sum=_K (M.sort (· ≤ ·)) k:=by
 let L:=M.sort (· ≤ ·)
 have hL:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 have hlen:L.length=M.card:=length_sort _;refine ⟨(L.take k:Multiset ℕ),(L.drop k:Multiset ℕ),?_,?_,?_⟩
 · rw [coe_add,List.take_append_drop,hL]
 · simp only [coe_card,List.length_take];clear * - hk hlen;omega
 · simp [_K,L]

private lemma _G {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {M k : ℕ} (hM : ∀ x ∈ L,x≤ M) (hk1:1≤ k) (hkl:k≤ L.length)
   (heq:L[L.length - k]'(by omega)=M) :
   (L.drop (L.length - k):Multiset ℕ)=Multiset.replicate k M:=by
 have hall : ∀ x ∈ (L.drop (L.length - k):Multiset ℕ),x=M:=by
   intro x hx;have hx':x ∈ L.drop (L.length - k):=mem_coe.mp hx;rcases List.getElem_of_mem hx' with ⟨j,hj,rfl⟩;rw [List.getElem_drop]
   have hle1:L[L.length - k]'(by omega)≤ L[L.length - k+j]'(by simp at hj;omega) :=
     _aj hsort (by omega) (by simp at hj;omega)
   have hle2:L[L.length - k+j]'(by simp at hj;omega)≤ M :=
     hM _ (getElem_mem _)
   clear * - heq hle1 hle2;omega
 have hcard:(L.drop (L.length - k):Multiset ℕ).card=k:=by
   simp only [coe_card,List.length_drop];clear * - hkl;omega
 rw [_O hall,hcard]

private lemma _bU {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) (h1:1 ∈ M) :
   M.sort (· ≤ ·)=1 :: (M.erase 1).sort (· ≤ ·):=by
 apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (pairwise_sort M (· ≤ ·))
 · rw [List.pairwise_cons]
   refine ⟨fun y hy => ?_,pairwise_sort (M.erase 1) (· ≤ ·)⟩
   have hy':y ∈ M.erase 1:=(mem_sort (· ≤ ·)).mp hy
   exact hpos y (mem_of_mem_erase hy')
 · rw [← coe_eq_coe,sort_eq,_R,sort_eq,
     cons_erase h1]

private lemma _bE {M:Multiset ℕ} {c : ℕ} (hc:c ∈ M) (hmax : ∀ y ∈ M,y≤ c) :
   M.sort (· ≤ ·)=(M.erase c).sort (· ≤ ·) ++ [c]:=by
 apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (pairwise_sort M (· ≤ ·))
 · rw [List.pairwise_append]
   refine ⟨pairwise_sort (M.erase c) (· ≤ ·),List.pairwise_singleton _ _,fun x hx y hy => ?_⟩
   simp only [List.mem_singleton] at hy;subst y
   have hx':x ∈ M.erase c:=(mem_sort (· ≤ ·)).mp hx
   exact hmax x (mem_of_mem_erase hx')
 · rw [← coe_eq_coe,sort_eq,← coe_add,sort_eq,
     coe_singleton,_L,cons_erase hc]

private lemma _a2 {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) :
   M.sort (· ≤ ·)=List.replicate (M.count 1) 1 ++ (M.filter (2≤ ·)).sort (· ≤ ·):=by
 apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
   (pairwise_sort M (· ≤ ·))
 · rw [List.pairwise_append]
   refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl 1)),
     pairwise_sort (M.filter (2≤ ·)) (· ≤ ·),fun x hx y hy => ?_⟩
   rw [List.mem_replicate] at hx
   have hy':y ∈ M.filter (2≤ ·):=(mem_sort (· ≤ ·)).mp hy
   have hy2:2≤ y:=(Multiset.mem_filter.mp hy').2;clear * - hx hy2;omega
 · rw [← coe_eq_coe,sort_eq,← coe_add,sort_eq];have hrep:(List.replicate (M.count 1) 1:Multiset ℕ)=Multiset.replicate (M.count 1) 1:=rfl;rw [hrep]
   ext a
   rw [count_add,count_replicate,Multiset.count_filter]
   by_cases ha:a=1
   · subst ha;simp
   · simp only [if_neg (Ne.symm ha),zero_add]
     by_cases ha2:2≤ a
     · rw [if_pos ha2]
     · rw [if_neg ha2]
       have ha0:a=0:=by clear * - ha ha2;omega
       subst ha0
       exact count_eq_zero.mpr (fun h0 => by have:=hpos 0 h0;omega)

private lemma _c9 {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) (h1:1 ∈ M)
   {k : ℕ} (hk:k < M.card) :
   _w ((M.erase 1).sort (· ≤ ·)) k=_w (M.sort (· ≤ ·)) k:=by
 dsimp [_w];rw [_bU hpos h1,List.length_cons]
 have hlen:((M.erase 1).sort (· ≤ ·)).length=M.card - 1:=by
   rw [length_sort,_p h1]
 have hlt:k≤ ((M.erase 1).sort (· ≤ ·)).length:=by clear * - hk hlen;omega
 have hsub:((M.erase 1).sort (· ≤ ·)).length+1 - k=((M.erase 1).sort (· ≤ ·)).length - k+1:=by
   clear * - hlt;omega
 rw [hsub,List.drop_succ_cons]

private lemma _aN {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) (h1:1 ∈ M) (k : ℕ) :
   _K (M.sort (· ≤ ·)) (k+1)=1+_K ((M.erase 1).sort (· ≤ ·)) k:=by
 dsimp [_K];rw [_bU hpos h1,List.take_succ_cons,List.sum_cons]

private lemma _aD {M:Multiset ℕ} {c : ℕ} (hc:c ∈ M) (hmax : ∀ y ∈ M,y≤ c)
   {k : ℕ} (hk:k < M.card) :
   _w (M.sort (· ≤ ·)) (k+1)=c+_w ((M.erase c).sort (· ≤ ·)) k:=by
 dsimp [_w];rw [_bE hc hmax]
 set E:=(M.erase c).sort (· ≤ ·)
 have hlen:E.length=M.card - 1:=by rw [length_sort,_p hc]
 have hkl:k≤ E.length:=by clear * - hk hlen;omega
 rw [length_append,List.length_singleton,
   show E.length+1 - (k+1)=E.length - k by omega,
   List.drop_append_of_le_length (by omega),sum_append,List.sum_singleton,add_comm]

private lemma _ar {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) {k : ℕ}
   (hge:(M.filter (2≤ ·)).card≤ k) (hle:k≤ M.card) :
   _w (M.sort (· ≤ ·)) k=(M.filter (2≤ ·)).sum+(k - (M.filter (2≤ ·)).card):=by
 dsimp [_w];rw [_a2 hpos];set L1:=List.replicate (M.count 1) 1
 set Lg:=(M.filter (2≤ ·)).sort (· ≤ ·)
 have hlen1:L1.length=M.count 1:=List.length_replicate
 have hlen_g:Lg.length=(M.filter (2≤ ·)).card:=length_sort _
 have htot:M.count 1+(M.filter (2≤ ·)).card=M.card:=by
   have h:=congrArg List.length (_a2 hpos);rw [length_sort,length_append,List.length_replicate,length_sort] at h;exact h.symm
 have hdrop_le:L1.length+Lg.length - k≤ L1.length:=by
   rw [hlen1,hlen_g];clear * - hge hle htot;omega
 rw [length_append,List.drop_append_of_le_length hdrop_le,sum_append]
 have hLg_sum:Lg.sum=(M.filter (2≤ ·)).sum:=_S _
 have hL1_drop:(L1.drop (L1.length+Lg.length - k)).sum=k - (M.filter (2≤ ·)).card:=by
   dsimp [L1];rw [List.drop_replicate,List.sum_replicate,smul_eq_mul,mul_one,hlen1,hlen_g];clear * - hge hle htot;omega
 rw [hLg_sum,hL1_drop,add_comm]

private lemma _cl {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) {k : ℕ}
   (hle:k≤ (M.filter (2≤ ·)).card) :
   _w (M.sort (· ≤ ·)) k=_w ((M.filter (2≤ ·)).sort (· ≤ ·)) k:=by
 dsimp [_w];rw [_a2 hpos];set L1:=List.replicate (M.count 1) 1
 set Lg:=(M.filter (2≤ ·)).sort (· ≤ ·)
 have hlen_g:Lg.length=(M.filter (2≤ ·)).card:=length_sort _
 rw [length_append,show L1.length+Lg.length - k=L1.length+(Lg.length - k) by
   rw [hlen_g];clear * - hle;omega]
 rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_add_right L1.length _),List.nil_append,
   Nat.add_sub_cancel_left]

private lemma _aM {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) {k : ℕ}
   (hle:k≤ (M.filter (2≤ ·)).card) :
   2 * k≤ _w (M.sort (· ≤ ·)) k:=by
 rw [_cl hpos hle]
 have h1:=_bK (L:=(M.filter (2≤ ·)).sort (· ≤ ·)) (a:=2) (k:=k)
   (fun x hx => (Multiset.mem_filter.mp ((mem_sort (· ≤ ·)).mp hx)).2)
   (by rw [length_sort];exact hle)
 clear * - h1;omega

private lemma _b7 {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) {k : ℕ}
   (hge:(M.filter (2≤ ·)).card≤ k) (hlt:k < M.card) :
   _w (M.sort (· ≤ ·)) (k+1)=_w (M.sort (· ≤ ·)) k+1:=by
 rw [_ar hpos (by clear * - hge;omega) (by clear * - hlt;omega),
   _ar hpos hge (by clear * - hlt;omega)]
 clear * - hge;omega

private def _v (B0:Multiset ℕ) : ℕ := if 1 ∈ B0 then 1 else 0

private def _r (B0:Multiset ℕ) : ℕ := 1 - _v B0

private def _u (B0:Multiset ℕ):Multiset ℕ := if 1 ∈ B0 then B0.erase 1 else B0

private def _j (B0 C0:Multiset ℕ) (c_gl : ℕ):Multiset ℕ :=
 if 1 ∈ B0 then C0.erase c_gl else (C0.erase c_gl).erase 1

private def _h (f : ℕ) (B0 C0:Multiset ℕ) (c_gl : ℕ) : ℕ :=
 max (1 - _v B0) (f - (_j B0 C0 c_gl).card)

private def _A (f : ℕ) (B0 _C0:Multiset ℕ) (_c_gl : ℕ) : ℕ :=
 min (_u B0).card (f - (1 - _r B0))

private def _k (B0:Multiset ℕ) (k : ℕ) : ℕ :=
 _v B0+_w ((_u B0).sort (· ≤ ·)) k

private def _g (f : ℕ) (B0 C0:Multiset ℕ) (c_gl k : ℕ) : ℕ :=
 _r B0+_w ((_j B0 C0 c_gl).sort (· ≤ ·)) (f - k)

private structure _aU (f b0 c0 c_gl : ℕ) (B0 C0:Multiset ℕ) where
 hno_star_k0 : ¬ (f+1≤ (C0.erase c_gl).card ∧
   _K ((C0.erase c_gl).sort (· ≤ ·)) (f+1)≤ b0 - 1)
 hno_star_kc0 : ¬ (f+1≤ B0.card∧_K (B0.sort (· ≤ ·)) (f+1)≤ c_gl - 1)
 k_lo : ℕ
 k_hi : ℕ
 hlo_le:_h f B0 C0 c_gl≤ k_lo
 hk_le:k_lo≤ k_hi
 hhi_le:k_hi≤ _A f B0 C0 c_gl
 hk_lo_step:_h f B0 C0 c_gl < k_lo →
   (_k B0 (k_lo - 1) : ℤ) - (_g f B0 C0 c_gl (k_lo - 1) : ℤ)≤ -(b0 : ℤ)
 hk_hi_step:k_hi < _A f B0 C0 c_gl →
   (c_gl : ℤ)≤ (_k B0 (k_hi+1) : ℤ) - (_g f B0 C0 c_gl (k_hi+1) : ℤ)
 hall_low : ∀ k,k_lo≤ k→ k≤ k_hi →
   _k B0 k≤ f∧_g f B0 C0 c_gl k≤ f ∧
     _k B0 k+_g f B0 C0 c_gl k≤ 2 * f - 1
 hdiff_in : ∀ k,k_lo≤ k→ k≤ k_hi →
   -(b0 : ℤ)+1≤ (_k B0 k : ℤ) - (_g f B0 C0 c_gl k : ℤ) ∧
     (_k B0 k : ℤ) - (_g f B0 C0 c_gl k : ℤ)≤ (c_gl : ℤ) - 1

private lemma _aq {f : ℕ} {B0 C0:Multiset ℕ} {c_gl : ℕ}
   (hf2:2≤ f) (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hsum_card:2 * f+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0) (hcgl_mem:c_gl ∈ C0) (hcgl_ge2:2≤ c_gl) :
   _v B0+_r B0=1 ∧
   (_u B0).card=B0.card - _v B0 ∧
   (_j B0 C0 c_gl).card=C0.card - 1 - _r B0 ∧
   _h f B0 C0 c_gl≤ _A f B0 C0 c_gl:=by
 by_cases h1B:1 ∈ B0
 · have hrb:_v B0=1:=if_pos h1B
   have hrc:_r B0=0:=by dsimp [_r];rw [hrb]
   have hBf:(_u B0).card=B0.card - 1:=by
     dsimp [_u];rw [if_pos h1B,_p h1B]
   have hCf:(_j B0 C0 c_gl).card=C0.card - 1:=by
     dsimp [_j];rw [if_pos h1B,_p hcgl_mem]
   refine ⟨by omega,by omega,by omega,?_⟩
   dsimp [_h,_A];rw [hrb,hrc,hBf,hCf];clear * - hf2 hB3 hC3 hsum_card;omega
 · have h1C:1 ∈ C0:=h1_mem.resolve_left h1B
   have h1C_er:1 ∈ C0.erase c_gl :=
     (mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
   have hrb:_v B0=0:=if_neg h1B
   have hrc:_r B0=1:=by dsimp [_r];rw [hrb]
   have hBf:(_u B0).card=B0.card:=by dsimp [_u];rw [if_neg h1B]
   have hCf:(_j B0 C0 c_gl).card=C0.card - 2:=by
     dsimp [_j];rw [if_neg h1B,_p h1C_er,_p hcgl_mem];clear * - hC3;omega
   refine ⟨by omega,by omega,by omega,?_⟩
   dsimp [_h,_A];rw [hrb,hrc,hBf,hCf];clear * - hf2 hB3 hC3 hsum_card;omega

private lemma _bP {d p q s m r b0 c0 c_gl k_lo : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hb0_ge2:2≤ b0) (hc0_pos:1≤ c0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl)
   (hlo_lt:_h (p - 2) B0 C0 c_gl < k_lo) (hle_hi:k_lo≤ _A (p - 2) B0 C0 c_gl)
   (hprev:(_k B0 (k_lo - 1) : ℤ) - (_g (p - 2) B0 C0 c_gl (k_lo - 1) : ℤ)≤ -(b0 : ℤ))
   (hcur:(c_gl : ℤ)≤ (_k B0 k_lo : ℤ) - (_g (p - 2) B0 C0 c_gl k_lo : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hb0_pos:1≤ b0:=by clear * - hb0_ge2;omega
 rcases _aq hf2 hB3 hC3 hsum_card h1_mem hcgl_mem hcgl_ge2 with ⟨hr_sum,_,_,_⟩
 set Lb:=(_u B0).sort (· ≤ ·)
 set Lc:=(_j B0 C0 c_gl).sort (· ≤ ·)
 have hLb_len:Lb.length=(_u B0).card:=length_sort _;have hLc_len:Lc.length=(_j B0 C0 c_gl).card:=length_sort _
 have hklo_pos:1≤ k_lo:=by clear * - hlo_lt;omega
 have hklo_le_f:k_lo≤ f:=by
   have:_A f B0 C0 c_gl≤ f - (1 - _r B0):=Nat.min_le_right _ _;clear * - hle_hi this;omega
 have hklo_le_Lb:k_lo≤ Lb.length:=by
   rw [hLb_len];have:_A f B0 C0 c_gl≤ (_u B0).card:=Nat.min_le_left _ _;clear * - hle_hi this;omega
 have hfklo_lt_Lc:f - k_lo < Lc.length:=by
   rw [hLc_len];have h1:f - (_j B0 C0 c_gl).card≤ _h f B0 C0 c_gl:=Nat.le_max_right _ _;clear * - h1 hlo_lt hklo_le_f;omega
 have hMB_step:_k B0 k_lo=_k B0 (k_lo - 1)+Lb[Lb.length - k_lo]'(by omega):=by
   dsimp [_k]
   have h1:=_aC (L:=Lb) (k:=k_lo - 1) (by clear * - hklo_pos hklo_le_Lb;omega)
   have h2:Lb[Lb.length - 1 - (k_lo - 1)]'(by clear * - hklo_pos hklo_le_Lb;omega) =
       Lb[Lb.length - k_lo]'(by clear * - hklo_pos hklo_le_Lb;omega):=by congr 1;omega
   rw [show k_lo - 1+1=k_lo by clear * - hklo_pos;omega,h2] at h1
   dsimp [Lb] at h1 ⊢;clear * - h1;omega
 have hMC_step:_g f B0 C0 c_gl (k_lo - 1) =
     _g f B0 C0 c_gl k_lo+Lc[Lc.length - 1 - (f - k_lo)]'(by omega):=by
   dsimp [_g]
   rw [show f - (k_lo - 1)=(f - k_lo)+1 by clear * - hklo_pos hklo_le_f;omega]
   have h1:=_aC (L:=Lc) (k:=f - k_lo) hfklo_lt_Lc;dsimp [Lc] at h1 ⊢;clear * - h1;omega
 have hBf_sub : ∀ x ∈ Lb,x≤ b0:=fun x hx => by
   have hx':x ∈ _u B0:=(mem_sort (· ≤ ·)).mp hx
   dsimp [_u] at hx';split_ifs at hx'
   · exact hB0_le x (mem_of_mem_erase hx')
   · exact hB0_le x hx'
 have hCf_sub : ∀ y ∈ Lc,y≤ c_gl:=fun y hy => by
   have hy':y ∈ _j B0 C0 c_gl:=(mem_sort (· ≤ ·)).mp hy
   dsimp [_j] at hy';split_ifs at hy'
   · exact hcgl_max y (mem_of_mem_erase hy')
   · exact hcgl_max y (mem_of_mem_erase (mem_of_mem_erase hy'))
 have hbi_le:Lb[Lb.length - k_lo]'(by omega)≤ b0:=hBf_sub _ (getElem_mem _)
 have hcj_le:Lc[Lc.length - 1 - (f - k_lo)]'(by omega)≤ c_gl:=hCf_sub _ (getElem_mem _)
 have hbi_eq:Lb[Lb.length - k_lo]'(by omega)=b0:=by
   clear * - hcur hprev hMB_step hMC_step hbi_le hcj_le;omega
 have hcj_eq0:Lc[Lc.length - 1 - (f - k_lo)]'(by omega)=c_gl:=by
   clear * - hcur hprev hMB_step hMC_step hbi_le hcj_le;omega
 have hcj_eq:Lc[Lc.length - (f - k_lo+1)]'(by omega)=c_gl:=by
   convert hcj_eq0 using 2;omega
 have hcur_eq:(_k B0 k_lo : ℤ) - (_g f B0 C0 c_gl k_lo : ℤ)=(c_gl : ℤ):=by
   clear * - hcur hprev hMB_step hMC_step hbi_le hcj_le;omega
 have hBrep_eq:=_G (pairwise_sort _ (· ≤ ·))
   hBf_sub hklo_pos hklo_le_Lb hbi_eq
 have hCrep_eq:=_G (L:=Lc) (pairwise_sort _ (· ≤ ·))
   hCf_sub (by omega:1≤ f - k_lo+1) (by clear * - hfklo_lt_Lc;omega) hcj_eq
 have hMB_val:_k B0 k_lo=_v B0+k_lo * b0:=by
   have h1:(Lb.drop (Lb.length - k_lo)).sum=k_lo * b0:=by
     have:=congrArg Multiset.sum hBrep_eq;simp only [sum_coe,sum_replicate,smul_eq_mul] at this;exact this
   dsimp [_k,_w];dsimp [Lb] at h1;rw [h1]
 have hMC_val:_g f B0 C0 c_gl k_lo=_r B0+(f - k_lo) * c_gl:=by
   have h1:(Lc.drop (Lc.length - (f - k_lo+1))).sum=(f - k_lo+1) * c_gl:=by
     have:=congrArg Multiset.sum hCrep_eq;simp only [sum_coe,sum_replicate,smul_eq_mul] at this;exact this
   have h2:_g f B0 C0 c_gl (k_lo - 1)=_r B0+(f - k_lo+1) * c_gl:=by
     dsimp [_g,_w]
     rw [show f - (k_lo - 1)=f - k_lo+1 by clear * - hklo_pos hklo_le_f;omega]
     dsimp [Lc] at h1;rw [h1]
   rw [h2,hcj_eq0] at hMC_step;clear * - hMC_step;nlinarith only [hMC_step]
 let B01:=Multiset.replicate k_lo b0;let C01:=Multiset.replicate (f - k_lo+1) c_gl
 have hBf_split:_u B0=B01+(Lb.take (Lb.length - k_lo):Multiset ℕ):=by
   dsimp [B01];rw [← hBrep_eq,add_comm,coe_add,List.take_append_drop,sort_eq]
 have hCf_split:_j B0 C0 c_gl=C01+(Lc.take (Lc.length - (f - k_lo+1)):Multiset ℕ):=by
   change _j B0 C0 c_gl=Multiset.replicate (f - k_lo+1) c_gl+(Lc.take (Lc.length - (f - k_lo+1)):Multiset ℕ);rw [← hCrep_eq,add_comm,coe_add,List.take_append_drop,sort_eq]
 have hB_sp : ∃ B02,B0=B01+B02:=by
   by_cases h1B:1 ∈ B0
   · refine ⟨1::ₘ(Lb.take (Lb.length - k_lo):Multiset ℕ),?_⟩;dsimp [_u] at hBf_split;rw [if_pos h1B] at hBf_split;rw [← cons_erase h1B,hBf_split,add_cons]
   · refine ⟨(Lb.take (Lb.length - k_lo):Multiset ℕ),?_⟩;dsimp [_u] at hBf_split;rwa [if_neg h1B] at hBf_split
 have hC_sp : ∃ C02,C0=c_gl::ₘ(C01+C02):=by
   by_cases h1B:1 ∈ B0
   · refine ⟨(Lc.take (Lc.length - (f - k_lo+1)):Multiset ℕ),?_⟩;dsimp [_j] at hCf_split;rw [if_pos h1B] at hCf_split;rw [← hCf_split,cons_erase hcgl_mem]
   · have h1C:1 ∈ C0:=h1_mem.resolve_left h1B
     have h1C_er:1 ∈ C0.erase c_gl :=
       (mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
     refine ⟨1::ₘ(Lc.take (Lc.length - (f - k_lo+1)):Multiset ℕ),?_⟩;dsimp [_j] at hCf_split;rw [if_neg h1B] at hCf_split;rw [← cons_erase hcgl_mem,← cons_erase h1C_er,hCf_split,add_cons]
 rcases hB_sp with ⟨B02,hB_split⟩;rcases hC_sp with ⟨C02,hC_split⟩
 have hB01_sum:B01.sum=k_lo * b0:=by simp [B01]
 have hC01_sum:C01.sum=(f - k_lo+1) * c_gl:=by
   simp only [C01,sum_replicate,smul_eq_mul]
 have hdiff_pm1:(B01.sum : ℤ) - (C01.sum : ℤ)=(_r B0 : ℤ) - (_v B0 : ℤ):=by
   rw [hMB_val,hMC_val] at hcur_eq;rw [hB01_sum,hC01_sum];push_cast at hcur_eq ⊢;clear * - hcur_eq;linarith
 have habs1:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=1:=by
   rw [hdiff_pm1]
   have hrb01:_v B0=0∨_v B0=1:=by dsimp [_v];split_ifs <;> simp
   rcases hrb01 with h0 | h1
   · have hrc1:_r B0=1:=by clear * - hr_sum h0;omega
     rw [h0,hrc1];decide
   · have hrc0:_r B0=0:=by clear * - hr_sum h1;omega
     rw [h1,hrc0];decide
 have hcard_f1:B01.card+C01.card+1=p:=by
   simp only [B01,C01,card_replicate];dsimp [f];clear * - hklo_le_f hp4;omega
 have hsum_ge:2 * (f+1)≤ B01.sum+C01.sum:=by
   rw [hB01_sum,hC01_sum]
   have h1:2 * k_lo≤ k_lo * b0:=by nlinarith only [hb0_ge2]
   have h2:2 * (f - k_lo+1)≤ (f - k_lo+1) * c_gl:=by nlinarith only [hcgl_ge2]
   clear * - h1 h2 hklo_le_f;omega
 have hmax_ge:B01.card+C01.card≤ max B01.sum C01.sum:=by
   have hc:B01.card+C01.card=f+1:=by
     simp only [B01,C01,card_replicate];clear * - hklo_le_f;omega
   have h1:B01.sum+C01.sum≤ 2 * max B01.sum C01.sum:=by
     rcases le_total B01.sum C01.sum with h | h
     · rw [max_eq_right h];clear * - h;omega
     · rw [max_eq_left h];clear * - h;omega
   rw [hc];clear * - hsum_ge h1;omega
 exact _af hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
   hBsum hCsum hcard hB_split hC_split hcard_f1
   (card_pos.mp (by simp only [B01,card_replicate];clear * - hklo_pos;omega))
   (card_pos.mp (by simp only [C01,card_replicate];omega))
   (by intro heq;rw [heq,sub_self] at habs1;norm_num at habs1)
   (by rw [show (C01.sum : ℤ) - B01.sum = -((B01.sum : ℤ) - C01.sum) by ring,hdiff_pm1]
       clear * - hr_sum hb0_ge2;omega)
   (by rw [hdiff_pm1];clear * - hr_sum hcgl_ge2;omega)
   (by rw [habs1,_H (mem_cons_self 1 _),one_mul];exact hmax_ge)

private lemma _bu {d p q s m r b0 c0 c_gl : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0)
   (hb0_ge2:2≤ b0) (hc0_pos:1≤ c0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl)
   (hno_star_k0 : ¬ ((p - 2)+1≤ (C0.erase c_gl).card ∧
     _K ((C0.erase c_gl).sort (· ≤ ·)) ((p - 2)+1)≤ b0 - 1))
   (hno_star_kc0 : ¬ ((p - 2)+1≤ B0.card ∧
     _K (B0.sort (· ≤ ·)) ((p - 2)+1)≤ c_gl - 1))
   (hDlo:(_k B0 (_h (p - 2) B0 C0 c_gl) : ℤ) -
     (_g (p - 2) B0 C0 c_gl (_h (p - 2) B0 C0 c_gl) : ℤ)≤ (c_gl : ℤ) - 1)
   (hDhi : -(b0 : ℤ)+1≤ (_k B0 (_A (p - 2) B0 C0 c_gl) : ℤ) -
     (_g (p - 2) B0 C0 c_gl (_A (p - 2) B0 C0 c_gl) : ℤ)) :
   (∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z) ∨
   Nonempty (_aU (p - 2) b0 c0 c_gl B0 C0):=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hb0_pos:1≤ b0:=by clear * - hb0_ge2;omega
 rcases _aq hf2 hB3 hC3 hsum_card h1_mem hcgl_mem hcgl_ge2 with
   ⟨hr_sum,_,_,hlo_le_hi⟩
 let lo:=_h f B0 C0 c_gl;let hi:=_A f B0 C0 c_gl;let D : ℕ → ℤ := fun k => (_k B0 k : ℤ) - (_g f B0 C0 c_gl k : ℤ)
 have hD_mono : ∀ k1 k2,k1≤ k2→ D k1≤ D k2:=fun k1 k2 h12 => by
   have h1:_k B0 k1≤ _k B0 k2:=Nat.add_le_add_left (_bm _ h12) _
   have h2:_g f B0 C0 c_gl k2≤ _g f B0 C0 c_gl k1 :=
     Nat.add_le_add_left (_bm _ (by clear * - h12;omega)) _
   dsimp [D];clear * - h1 h2;omega
 rcases _b8 (fun k => -(b0 : ℤ)+1≤ D k) hlo_le_hi hDhi with
   ⟨k_lo,hlo_kle,hkle_hi,hDklo_ge,hklo_first⟩
 by_cases hhigh:(c_gl : ℤ)≤ D k_lo
 · left
   have hlo_lt_klo:lo < k_lo:=by
     by_contra hle;have heq:k_lo=lo:=by clear * - hlo_kle hle;omega
     rw [heq] at hhigh;change D lo≤ (c_gl : ℤ) - 1 at hDlo;clear * - hhigh hDlo;omega
   have hDklo_prev:D (k_lo - 1)≤ -(b0 : ℤ):=by
     have h:=hklo_first hlo_lt_klo;clear * - h;omega
   exact _bP hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hb0_ge2 hc0_pos hB3 hC3
     hBsum hCsum hcard hsum_card h1_mem hcgl_mem hcgl_max hcgl_ge2 hlo_lt_klo hkle_hi hDklo_prev hhigh
 · have hDklo_le:D k_lo≤ (c_gl : ℤ) - 1:=by clear * - hhigh;omega
   have hkhi_ex : ∃ k_hi,k_lo≤ k_hi∧k_hi≤ hi∧D k_hi≤ (c_gl : ℤ) - 1 ∧
       (k_hi < hi→ (c_gl : ℤ)≤ D (k_hi+1)):=by
     by_cases hDhi_le:D hi≤ (c_gl : ℤ) - 1
     · exact ⟨hi,hkle_hi,le_refl hi,hDhi_le,fun h => (lt_irrefl _ h).elim⟩
     · have hDhi_ge:(c_gl : ℤ)≤ D hi:=by clear * - hDhi_le;omega
       rcases _b8 (fun k => (c_gl : ℤ)≤ D k) hkle_hi hDhi_ge with
         ⟨k1,hklo_k1,hk1_hi,hDk1,hk1_first⟩
       have hklo_lt:k_lo < k1:=by
         by_contra hle;have heq:k1=k_lo:=by clear * - hklo_k1 hle;omega
         rw [heq] at hDk1;clear * - hDk1 hDklo_le;omega
       refine ⟨k1 - 1,by clear * - hklo_lt;omega,by clear * - hk1_hi;omega,?_,?_⟩
       · have h:=hk1_first hklo_lt;clear * - h;omega
       · intro _;rw [show k1 - 1+1=k1 by clear * - hklo_lt;omega];exact hDk1
   rcases hkhi_ex with ⟨k_hi,hklo_khi,khi_hi,hDkhi_le,hkhi_step⟩
   have hdiff_in : ∀ k,k_lo≤ k→ k≤ k_hi→ -(b0 : ℤ)+1≤ D k∧D k≤ (c_gl : ℤ) - 1 :=
     fun k h1 h2 => ⟨le_trans hDklo_ge (hD_mono k_lo k h1),le_trans (hD_mono k k_hi h2) hDkhi_le⟩
   by_cases hall : ∀ k ∈ Finset.Icc k_lo k_hi,
       _k B0 k≤ f∧_g f B0 C0 c_gl k≤ f ∧
         _k B0 k+_g f B0 C0 c_gl k≤ 2 * f - 1
   · right
     exact ⟨⟨hno_star_k0,hno_star_kc0,k_lo,k_hi,hlo_kle,hklo_khi,khi_hi,
       fun h => by have h1:=hklo_first h;dsimp [D] at h1;clear * - h1;omega,hkhi_step,
       fun k h1 h2 => hall k (Finset.mem_Icc.mpr ⟨h1,h2⟩),hdiff_in⟩⟩
   · left;push Not at hall;rcases hall with ⟨k,hk_mem,hnot_low⟩;rcases Finset.mem_Icc.mp hk_mem with ⟨hk1,hk2⟩;have hk_lo:_h f B0 C0 c_gl≤ k:=le_trans hlo_kle hk1;have hk_hi:k≤ _A f B0 C0 c_gl:=le_trans hk2 khi_hi;have hk_le_Bf:k≤ (_u B0).card:=le_trans hk_hi (Nat.min_le_left _ _)
     have hfk_le_Cf:f - k≤ (_j B0 C0 c_gl).card:=by
       have h1:f - (_j B0 C0 c_gl).card≤ _h f B0 C0 c_gl:=Nat.le_max_right _ _;clear * - h1 hk_lo;omega
     rcases _a3 hk_le_Bf with ⟨B_top,B_rest,hBf_sp,hBtop_c,hBtop_s⟩;rcases _a3 hfk_le_Cf with ⟨C_top,C_rest,hCf_sp,hCtop_c,hCtop_s⟩;let B01:=(if 1 ∈ B0 then {1} else 0)+B_top;let B02:=B_rest;let C01:=(if 1 ∈ B0 then 0 else {1})+C_top;let C02:=C_rest
     have hB_split:B0=B01+B02:=by
       dsimp [B01,B02];by_cases h1B:1 ∈ B0
       · rw [if_pos h1B];dsimp [_u] at hBf_sp;rw [if_pos h1B] at hBf_sp;rw [← cons_erase h1B,hBf_sp,← singleton_add];abel
       · rw [if_neg h1B,zero_add];dsimp [_u] at hBf_sp;rwa [if_neg h1B] at hBf_sp
     have hC_split:C0=c_gl::ₘ(C01+C02):=by
       dsimp [C01,C02];by_cases h1B:1 ∈ B0
       · rw [if_pos h1B,zero_add];dsimp [_j] at hCf_sp;rw [if_pos h1B] at hCf_sp;rw [← hCf_sp,cons_erase hcgl_mem]
       · rw [if_neg h1B];have h1C:1 ∈ C0:=h1_mem.resolve_left h1B
         have h1C_er:1 ∈ C0.erase c_gl :=
           (mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
         dsimp [_j] at hCf_sp;rw [if_neg h1B] at hCf_sp;rw [← cons_erase hcgl_mem,← cons_erase h1C_er,hCf_sp];simp only [← singleton_add];abel
     have h1_in:1 ∈ B01+C01:=by
       by_cases h1B:1 ∈ B0
       · dsimp [B01,C01];rw [if_pos h1B,if_pos h1B];simp
       · dsimp [B01,C01];rw [if_neg h1B,if_neg h1B];simp
     have hB01_c:B01.card=_v B0+k:=by
       by_cases h1B:1 ∈ B0
       · simp [B01,_v,h1B,hBtop_c];omega
       · simp [B01,_v,h1B,hBtop_c]
     have hC01_c:C01.card=_r B0+(f - k):=by
       by_cases h1B:1 ∈ B0
       · simp [C01,_r,_v,h1B,hCtop_c]
       · simp [C01,_r,_v,h1B,hCtop_c];omega
     have hB01_s:B01.sum=_k B0 k:=by
       by_cases h1B:1 ∈ B0 <;> simp [B01,_k,_v,h1B,hBtop_s]
     have hC01_s:C01.sum=_g f B0 C0 c_gl k:=by
       by_cases h1B:1 ∈ B0 <;> simp [C01,_g,_r,_v,h1B,hCtop_s]
     have hk_le_f:k≤ f:=by
       have:_A f B0 C0 c_gl≤ f - (1 - _r B0):=Nat.min_le_right _ _;clear * - hk_hi this;omega
     have hB01_ne:B01≠ 0:=card_pos.mp (by
       rw [hB01_c];have:1 - _v B0≤ _h f B0 C0 c_gl:=Nat.le_max_left _ _
       clear * - this hk_lo hr_sum;omega)
     have hC01_ne:C01≠ 0:=card_pos.mp (by
       rw [hC01_c];have:_A f B0 C0 c_gl≤ f - (1 - _r B0):=Nat.min_le_right _ _
       clear * - this hk_hi hr_sum hf2;omega)
     have hcard_f1:B01.card+C01.card+1=p:=by
       rw [hB01_c,hC01_c];dsimp [f];clear * - hr_sum hk_le_f hp4;omega
     have hdiff_k:=hdiff_in k hk1 hk2
     by_cases heq:B01.sum=C01.sum
     · have hs_ge_f:f≤ B01.sum:=by
         rw [hB01_s,hC01_s] at heq
         by_contra hlt
         have h1:_k B0 k≤ f:=by rw [← hB01_s];clear * - hlt;omega
         have h2:_g f B0 C0 c_gl k≤ f:=by rw [← heq];exact h1
         have h3:_k B0 k+_g f B0 C0 c_gl k≤ 2 * f - 1:=by
           rw [← heq,← hB01_s];clear * - hlt;omega
         have h4:=hnot_low h1 h2;clear * - h3 h4;omega
       have hmt1:_m B01.sum B01 C01:=by
         apply _a4 (B01.card+C01.card) rfl hB01_ne hC01_ne
         · intro x hx;have:=hB0_pos x (by rw [hB_split];exact mem_add.mpr (Or.inl hx));clear * - this;omega
         · intro y hy;have:=hC0_pos y (by rw [hC_split];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)));clear * - this;omega
         · rfl
         · exact heq.symm
         · rw [_H h1_in,one_mul];dsimp [f] at hs_ge_f;clear * - hcard_f1 hs_ge_f hp4;omega
       have hmtm:_m (m * B01.sum) (B01.map (m * ·)) (C01.map (m * ·)) :=
         _a6 (Nat.mul_comm _ _) (_bL (by clear * - hs_ge_f hf2;omega) (by clear * - hm;omega) hmt1)
       exact _bD hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
         hBsum hCsum hcard hB_split hC_split hcard_f1 hB01_ne heq h1_in
         (by clear * - hb0_ge2;omega) (by clear * - hcgl_ge2;omega) hmtm
     · have hmax_ge:B01.card+C01.card≤ max B01.sum C01.sum:=by
         have h1:f+1≤ max B01.sum C01.sum:=by
           rw [hB01_s,hC01_s]
           by_contra hlt
           have hA:_k B0 k≤ f:=by
             have:=le_max_left (_k B0 k) (_g f B0 C0 c_gl k);clear * - hlt this;omega
           have hB:_g f B0 C0 c_gl k≤ f:=by
             have:=le_max_right (_k B0 k) (_g f B0 C0 c_gl k);clear * - hlt this;omega
           have hC:_k B0 k+_g f B0 C0 c_gl k≤ 2 * f - 1:=by
             rw [hB01_s,hC01_s] at heq;clear * - hA hB heq;omega
           have h4:=hnot_low hA hB;clear * - h4 hC;omega
         dsimp [f] at h1;clear * - hcard_f1 h1 hp4;omega
       have hgcd1:((Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ)))::ₘ(B01+C01)).gcd=1 :=
         _H (mem_cons_of_mem h1_in)
       exact _af hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
         hBsum hCsum hcard hB_split hC_split hcard_f1 hB01_ne hC01_ne heq
         (by dsimp [D] at hdiff_k;rw [hB01_s,hC01_s];clear * - hdiff_k;omega)
         (by dsimp [D] at hdiff_k;rw [hB01_s,hC01_s];clear * - hdiff_k;omega)
         (by rw [hgcd1,one_mul];exact hmax_ge)

private lemma _bZ {d p q s m r b0 c0 c_gl : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hc0_pos:1≤ c0) (hcb:c0≤ b0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl)
   (hcgl_le_c0:c_gl≤ c0) :
   (∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z) ∨
   Nonempty (_aU (p - 2) b0 c0 c_gl B0 C0):=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hb0_ge2:2≤ b0:=by clear * - hcgl_ge2 hcgl_le_c0 hcb;omega
 have hb0_pos:1≤ b0:=by clear * - hb0_ge2;omega
 have hbal:b0+B0.sum=c0+C0.sum:=by
   have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by
     clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 by_cases hst1:f+1≤ (C0.erase c_gl).card ∧
     _K ((C0.erase c_gl).sort (· ≤ ·)) (f+1)≤ b0 - 1
 · left;rcases _ay hst1.1 with ⟨C01,C02,hCer,hC01_c,hC01_s⟩
   have hC_sp:C0=c_gl::ₘ(C01+C02):=by rw [← hCer,cons_erase hcgl_mem]
   exact _aR hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hC_sp (by rw [hC01_c];dsimp [f];clear * - hp4;omega) (by rw [hC01_s];exact hst1.2)
 by_cases hst2:f+1≤ B0.card∧_K (B0.sort (· ≤ ·)) (f+1)≤ c_gl - 1
 · left;rcases _ay hst2.1 with ⟨B01,B02,hB_sp,hB01_c,hB01_s⟩
   exact _bn hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
     hBsum hCsum hcard hB_sp (cons_erase hcgl_mem).symm
     (by rw [hB01_c];dsimp [f];clear * - hp4;omega) (by rw [hB01_s];exact hst2.2)
 rcases _aq hf2 hB3 hC3 hsum_card h1_mem hcgl_mem hcgl_ge2 with
   ⟨hr_sum,hBf_c,hCf_c,hlo_le_hi⟩

 have hDhi : -(b0 : ℤ)+1≤ (_k B0 (_A f B0 C0 c_gl) : ℤ) -
     (_g f B0 C0 c_gl (_A f B0 C0 c_gl) : ℤ):=by
   by_cases hhi_B:(_u B0).card≤ f - (1 - _r B0)
   · have hhi_eq:_A f B0 C0 c_gl=(_u B0).card:=Nat.min_eq_left hhi_B
     have hMB_eq:_k B0 (_A f B0 C0 c_gl)=B0.sum:=by
       rw [hhi_eq];dsimp [_k]
       rw [show (_u B0).card=((_u B0).sort (· ≤ ·)).length from (length_sort _).symm,
         _bl,_S]
       dsimp [_v,_u];by_cases h1B:1 ∈ B0
       · rw [if_pos h1B,if_pos h1B];have:=congrArg Multiset.sum (cons_erase h1B);simpa using this
       · rw [if_neg h1B,if_neg h1B,zero_add]
     have hMC_lt:_g f B0 C0 c_gl (_A f B0 C0 c_gl) < C0.sum:=by
       have hsum_cf:_r B0+(_j B0 C0 c_gl).sum=(C0.erase c_gl).sum:=by
         dsimp [_r,_v,_j];by_cases h1B:1 ∈ B0
         · rw [if_pos h1B,if_pos h1B];simp
         · rw [if_neg h1B,if_neg h1B];have h1C:1 ∈ C0:=h1_mem.resolve_left h1B
           have h1Cer:1 ∈ C0.erase c_gl:=(mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
           have:=congrArg Multiset.sum (cons_erase h1Cer);simpa using this
       have hle1:_w ((_j B0 C0 c_gl).sort (· ≤ ·)) (f - _A f B0 C0 c_gl) ≤
           (_j B0 C0 c_gl).sum:=by
         have hfk:f - _A f B0 C0 c_gl≤ ((_j B0 C0 c_gl).sort (· ≤ ·)).length:=by
           rw [length_sort];have:f - (_j B0 C0 c_gl).card≤ _h f B0 C0 c_gl:=Nat.le_max_right _ _;clear * - this hlo_le_hi;omega
         exact (_bO _ hfk).trans_eq (_S _)
       have hC_er:c_gl+(C0.erase c_gl).sum=C0.sum:=by
         have:=congrArg Multiset.sum (cons_erase hcgl_mem);simpa using this
       dsimp [_g];clear * - hsum_cf hle1 hC_er hcgl_ge2;omega
     rw [hMB_eq];clear * - hbal hMC_lt hc0_pos;omega
   · have hhi_eq:_A f B0 C0 c_gl=f - (1 - _r B0):=Nat.min_eq_right (by omega)
     have hMB_ge:f≤ _k B0 (_A f B0 C0 c_gl):=by
       dsimp [_k];rw [hhi_eq]
       have hpos_Bf : ∀ x ∈ (_u B0).sort (· ≤ ·),1≤ x:=fun x hx => by
         have hx':x ∈ _u B0:=(mem_sort (· ≤ ·)).mp hx
         dsimp [_u] at hx';split_ifs at hx'
         · exact hB0_pos x (mem_of_mem_erase hx')
         · exact hB0_pos x hx'
       have hge1:=_aV hpos_Bf (k:=f - (1 - _r B0))
         (by rw [length_sort];clear * - hhi_B;omega)
       clear * - hge1 hr_sum hf2;omega
     have hMC_le:_g f B0 C0 c_gl (_A f B0 C0 c_gl)≤ c_gl:=by
       dsimp [_g];rw [hhi_eq]
       by_cases h1B:1 ∈ B0
       · have hrb:_v B0=1:=if_pos h1B
         have hrc:_r B0=0:=by dsimp [_r];rw [hrb]
         rw [hrc,show f - (f - (1 - 0))=1 by clear * - hf2;omega,zero_add]
         have h1:=_b1 (L:=(_j B0 C0 c_gl).sort (· ≤ ·)) (M:=c_gl) (k:=1)
           (fun y hy => by
             have hy':y ∈ _j B0 C0 c_gl:=(mem_sort (· ≤ ·)).mp hy
             dsimp [_j] at hy';rw [if_pos h1B] at hy'
             exact hcgl_max y (mem_of_mem_erase hy'))
           (by rw [length_sort,hCf_c,hrc];clear * - hC3;omega)
         clear * - h1;omega
       · have hrb:_v B0=0:=if_neg h1B
         have hrc:_r B0=1:=by dsimp [_r];rw [hrb]
         rw [hrc,show f - (f - (1 - 1))=0 by omega,_ao]
         clear * - hcgl_ge2;omega
     clear * - hMB_ge hMC_le hcgl_le_c0 hcb hf2;omega
 by_cases hDlo:(_k B0 (_h f B0 C0 c_gl) : ℤ) -
     (_g f B0 C0 c_gl (_h f B0 C0 c_gl) : ℤ)≤ (c_gl : ℤ) - 1
 · exact _bu hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hb0_ge2 hc0_pos hB3 hC3
     hBsum hCsum hcard hsum_card h1_mem hcgl_mem hcgl_max hcgl_ge2 hst1 hst2 hDlo hDhi
 · left
   have hDlo_ge:(c_gl : ℤ)≤ (_k B0 (_h f B0 C0 c_gl) : ℤ) -
       (_g f B0 C0 c_gl (_h f B0 C0 c_gl) : ℤ):=by clear * - hDlo;omega
   by_cases hlo_C:1 - _v B0≤ f - (_j B0 C0 c_gl).card
   · exfalso;have hlo_eq:_h f B0 C0 c_gl=f - (_j B0 C0 c_gl).card:=Nat.max_eq_right hlo_C
     have hCf_lt:(_j B0 C0 c_gl).card≤ f:=by
       by_contra hgt;have h0:f - (_j B0 C0 c_gl).card=0:=by omega
       have hlo0:_h f B0 C0 c_gl=0:=by rw [hlo_eq,h0]
       have hrb1:_v B0=1:=by clear * - hlo_C h0 hr_sum;omega
       have hrc0:_r B0=0:=by clear * - hr_sum hrb1;omega
       have hMB0:_k B0 0=1:=by dsimp [_k];rw [hrb1,_ao]
       have hpos_Cf : ∀ y ∈ (_j B0 C0 c_gl).sort (· ≤ ·),1≤ y:=fun y hy => by
         have hy':y ∈ _j B0 C0 c_gl:=(mem_sort (· ≤ ·)).mp hy
         dsimp [_j] at hy';split_ifs at hy'
         · exact hC0_pos y (mem_of_mem_erase hy')
         · exact hC0_pos y (mem_of_mem_erase (mem_of_mem_erase hy'))
       have hMC0:f≤ _g f B0 C0 c_gl 0:=by
         dsimp [_g];rw [hrc0,zero_add]
         exact _aV hpos_Cf (by rw [length_sort];clear * - hgt;omega)
       rw [hlo0,hMB0] at hDlo_ge;clear * - hDlo_ge hMC0 hf2 hcgl_ge2;omega
     have hMC_eq:_g f B0 C0 c_gl (_h f B0 C0 c_gl)=(C0.erase c_gl).sum:=by
       dsimp [_g];rw [hlo_eq,show f - (f - (_j B0 C0 c_gl).card) =
         ((_j B0 C0 c_gl).sort (· ≤ ·)).length by rw [length_sort];clear * - hCf_lt;omega,
         _bl,_S]
       dsimp [_r,_v,_j];by_cases h1B:1 ∈ B0
       · rw [if_pos h1B,if_pos h1B];simp
       · rw [if_neg h1B,if_neg h1B];have h1C:1 ∈ C0:=h1_mem.resolve_left h1B
         have h1Cer:1 ∈ C0.erase c_gl:=(mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
         have:=congrArg Multiset.sum (cons_erase h1Cer);simpa using this
     have hC_er:c_gl+(C0.erase c_gl).sum=C0.sum:=by
       have:=congrArg Multiset.sum (cons_erase hcgl_mem);simpa using this
     have hMB_lt:_k B0 (_h f B0 C0 c_gl) < B0.sum:=by
       have hlo_lt_Bf:_h f B0 C0 c_gl < (_u B0).card:=by
         rw [hlo_eq,hBf_c,hCf_c];clear * - hsum_card hr_sum hCf_lt hf2 hB3 hC3;omega
       have hsum_bf:_v B0+(_u B0).sum=B0.sum:=by
         dsimp [_v,_u];by_cases h1B:1 ∈ B0
         · rw [if_pos h1B,if_pos h1B];have:=congrArg Multiset.sum (cons_erase h1B);simpa using this
         · rw [if_neg h1B,if_neg h1B,zero_add]
       set Lb:=(_u B0).sort (· ≤ ·)
       have hLb_len:Lb.length=(_u B0).card:=length_sort _;have h1:=_ab Lb (k:=Lb.length - _h f B0 C0 c_gl) (Nat.sub_le _ _)
       rw [show Lb.length - (Lb.length - _h f B0 C0 c_gl)=_h f B0 C0 c_gl by
         clear * - hlo_lt_Bf hLb_len;omega] at h1
       have hpos_Lb : ∀ x ∈ Lb,1≤ x:=fun x hx => by
         have hx':x ∈ _u B0:=(mem_sort (· ≤ ·)).mp hx
         dsimp [_u] at hx';split_ifs at hx'
         · exact hB0_pos x (mem_of_mem_erase hx')
         · exact hB0_pos x hx'
       have hmin1:=_ci hpos_Lb (k:=Lb.length - _h f B0 C0 c_gl) (Nat.sub_le _ _);have hLb_s:Lb.sum=(_u B0).sum:=_S _;dsimp [_k];change _v B0+_w Lb (_h f B0 C0 c_gl) < B0.sum;clear * - hsum_bf h1 hmin1 hLb_s hlo_lt_Bf hLb_len;omega
     rw [hMC_eq] at hDlo_ge;clear * - hDlo_ge hC_er hMB_lt hbal hcb;omega
   ·
     have hlo_eq:_h f B0 C0 c_gl=1 - _v B0:=Nat.max_eq_left (by omega)
     have h1B_not:1 ∉ B0:=by
       intro h1B;have hrb1:_v B0=1:=if_pos h1B
       have hrc0:_r B0=0:=by dsimp [_r];rw [hrb1]
       have hlo0:_h f B0 C0 c_gl=0:=by rw [hlo_eq,hrb1]
       have hMB0:_k B0 0=1:=by dsimp [_k];rw [hrb1,_ao]
       have hpos_Cf : ∀ y ∈ (_j B0 C0 c_gl).sort (· ≤ ·),1≤ y:=fun y hy => by
         have hy':y ∈ _j B0 C0 c_gl:=(mem_sort (· ≤ ·)).mp hy
         dsimp [_j] at hy';rw [if_pos h1B] at hy';exact hC0_pos y (mem_of_mem_erase hy')
       have hMC0:f≤ _g f B0 C0 c_gl 0:=by
         dsimp [_g];rw [hrc0,zero_add]
         exact _aV hpos_Cf (by rw [length_sort];clear * - hlo_C hrb1;omega)
       rw [hlo0,hMB0] at hDlo_ge;clear * - hDlo_ge hMC0 hf2 hcgl_ge2;omega
     have hrb0:_v B0=0:=if_neg h1B_not
     have hrc1:_r B0=1:=by dsimp [_r];rw [hrb0]
     have hlo1:_h f B0 C0 c_gl=1:=by rw [hlo_eq,hrb0]
     have hCf_ge_f:f≤ (_j B0 C0 c_gl).card:=by clear * - hlo_C hrb0;omega
     have h1C:1 ∈ C0:=h1_mem.resolve_left h1B_not
     have h1Cer:1 ∈ C0.erase c_gl:=(mem_erase_of_ne (by clear * - hcgl_ge2;omega)).mpr h1C
     have hCf_eq:_j B0 C0 c_gl=(C0.erase c_gl).erase 1:=if_neg h1B_not;have hBf_eq:_u B0=B0:=if_neg h1B_not
     have hCer_c:f+1≤ (C0.erase c_gl).card:=by
       rw [_p hcgl_mem];rw [hCf_c,hrc1] at hCf_ge_f;clear * - hCf_ge_f hC3;omega
     have hmin_ge_b0:b0≤ _K ((C0.erase c_gl).sort (· ≤ ·)) (f+1):=by
       by_contra hlt;exact hst1 ⟨hCer_c,by clear * - hlt hb0_ge2;omega⟩
     set Lc:=(_j B0 C0 c_gl).sort (· ≤ ·)
     have hLc_len:Lc.length=(_j B0 C0 c_gl).card:=length_sort _
     have hmin_step:_K ((C0.erase c_gl).sort (· ≤ ·)) (f+1)=1+_K Lc f:=by
       dsimp [Lc];rw [hCf_eq];exact _aN (fun y hy => hC0_pos y (mem_of_mem_erase hy)) h1Cer f
     have hCf_le : ∀ y ∈ Lc,y≤ c_gl:=fun y hy => by
       have hy':y ∈ (C0.erase c_gl).erase 1:=hCf_eq ▸ (mem_sort (· ≤ ·)).mp hy
       exact hcgl_max y (mem_of_mem_erase (mem_of_mem_erase hy'))
     have hmin_le_max:_K Lc f≤ _w Lc f :=
       _bc (L:=Lc) (pairwise_sort _ (· ≤ ·)) (by clear * - hCf_ge_f hLc_len;omega)
     have hmax_step:=_aC (L:=Lc) (k:=f - 1) (by clear * - hCf_ge_f hLc_len hf2;omega)
     rw [show f - 1+1=f by clear * - hf2;omega] at hmax_step
     have hLc_el_le:Lc[Lc.length - 1 - (f - 1)]'(by clear * - hCf_ge_f hLc_len hf2;omega)≤ c_gl :=
       hCf_le _ (getElem_mem _)
     have hMB1_le:_k B0 1≤ b0:=by
       dsimp [_k];rw [hrb0,zero_add,hBf_eq]
       have h1:=_b1 (L:=B0.sort (· ≤ ·)) (M:=b0) (k:=1)
         (fun x hx => hB0_le x ((mem_sort (· ≤ ·)).mp hx)) (by rw [length_sort];clear * - hB3;omega)
       clear * - h1;omega
     have hMC1_eq:_g f B0 C0 c_gl 1=1+_w Lc (f - 1):=by dsimp [_g,Lc];rw [hrc1]
     rw [hlo1,hMC1_eq] at hDlo_ge
     have hMB1_eq:_k B0 1=b0:=by
       rw [hmin_step] at hmin_ge_b0;clear * - hDlo_ge hMB1_le hmin_ge_b0 hmin_le_max hmax_step hLc_el_le;omega
     have hLc_el_eq:Lc[Lc.length - f]'(by clear * - hCf_ge_f hLc_len hf2;omega)=c_gl:=by
       have h0:Lc[Lc.length - 1 - (f - 1)]'(by clear * - hCf_ge_f hLc_len hf2;omega)=c_gl:=by
         rw [hmin_step] at hmin_ge_b0;clear * - hDlo_ge hMB1_le hmin_ge_b0 hmin_le_max hmax_step hLc_el_le;omega
       convert h0 using 2;omega
     have hmax_f_eq:_w Lc f=f * c_gl:=by
       have hrep:=_G (L:=Lc) (pairwise_sort _ (· ≤ ·))
         hCf_le (by clear * - hf2;omega) (by clear * - hCf_ge_f hLc_len;omega) hLc_el_eq
       have:=congrArg Multiset.sum hrep;simp only [sum_coe,sum_replicate,smul_eq_mul] at this;exact this
     have hb0_eq_fc:b0=1+f * c_gl:=by
       rw [← hmax_f_eq];rw [hmin_step] at hmin_ge_b0;clear * - hDlo_ge hMB1_eq hmin_ge_b0 hmin_le_max hmax_step hLc_el_le;omega
     rcases _a3 (M:=B0) (k:=1) (by clear * - hB3;omega) with ⟨B01,B02,hB_sp,hB01_c,hB01_s⟩
     rcases _a3 (M:=_j B0 C0 c_gl) (k:=f) hCf_ge_f with ⟨C01,C_rest,hCf_sp,hC01_c,hC01_s⟩
     have hB01_sum:B01.sum=b0:=by
       rw [hB01_s];dsimp [_k] at hMB1_eq;rw [hrb0,zero_add,hBf_eq] at hMB1_eq;exact hMB1_eq
     have hC01_sum:C01.sum=f * c_gl:=by rw [hC01_s];exact hmax_f_eq
     have hC_sp:C0=c_gl::ₘ(C01+(1::ₘC_rest)):=by
       rw [← cons_erase hcgl_mem,← cons_erase h1Cer,← hCf_eq,hCf_sp,add_cons]
     have habs1:Int.natAbs ((B01.sum : ℤ) - (C01.sum : ℤ))=1:=by
       rw [hB01_sum,hC01_sum,hb0_eq_fc];push_cast;omega
     exact _af hm hr hcop (by clear * - hp4;omega) hpqs hB0_pos hC0_pos hb0_pos hc0_pos
       hBsum hCsum hcard hB_sp hC_sp (by rw [hB01_c,hC01_c];dsimp [f];clear * - hp4;omega)
       (card_pos.mp (by omega)) (card_pos.mp (by clear * - hC01_c hf2;omega))
       (by rw [hB01_sum,hC01_sum,hb0_eq_fc];omega)
       (by rw [hB01_sum,hC01_sum,hb0_eq_fc];clear * - hb0_ge2;omega)
       (by rw [hB01_sum,hC01_sum,hb0_eq_fc];clear * - hcgl_ge2;omega)
       (by rw [habs1,_H (mem_cons_self 1 _),one_mul,
             hB01_c,hC01_c,hB01_sum,hC01_sum,hb0_eq_fc,max_eq_left (by omega)]
           nlinarith only [hf2,hcgl_ge2])

private lemma _bS {f b0 c0 b_gl c_gl : ℕ} {B0 C0:Multiset ℕ}
   (hf2:2≤ f) (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hcb:c0≤ b0) (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hbal:b0+B0.sum=c0+C0.sum) (hsum_card:2 * f+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hbgl_mem:b_gl ∈ B0) (hbgl_ge2:2≤ b_gl)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl) (hcgl_le_c0:c_gl≤ c0)
   (hS1:_aU f b0 c0 c_gl B0 C0)
   (hDlo2_ge:(b_gl : ℤ)≤ (_k C0 (_h f C0 B0 b_gl) : ℤ) -
     (_g f C0 B0 b_gl (_h f C0 B0 b_gl) : ℤ))
   (hlo2_B:1 - _v C0≤ f - (_j C0 B0 b_gl).card):False:=by
 have hc0_ge2:2≤ c0:=le_trans hcgl_ge2 hcgl_le_c0;have hb0_ge2:2≤ b0:=le_trans hc0_ge2 hcb
 rcases _aq hf2 hC3 hB3 (by clear * - hsum_card;omega) h1_mem.symm hbgl_mem hbgl_ge2 with
   ⟨hr2_sum,_,hBf2_c,_⟩
 have hlo2_eq:_h f C0 B0 b_gl=f - (_j C0 B0 b_gl).card:=Nat.max_eq_right hlo2_B
 have hBf2_le_f:(_j C0 B0 b_gl).card≤ f:=by
   by_contra hgt
   have h0:f - (_j C0 B0 b_gl).card=0:=by omega
   have hlo0:_h f C0 B0 b_gl=0:=by rw [hlo2_eq,h0]
   have hrc1:_v C0=1:=by clear * - hlo2_B h0 hr2_sum;omega
   have hrb0:_r C0=0:=by clear * - hr2_sum hrc1;omega
   have hMC0:_k C0 0=1:=by dsimp [_k];rw [hrc1,_ao]
   have hpos_Bf2 : ∀ x ∈ (_j C0 B0 b_gl).sort (· ≤ ·),1≤ x:=fun x hx => by
     have hx':x ∈ _j C0 B0 b_gl:=(mem_sort (· ≤ ·)).mp hx
     dsimp [_j] at hx';split_ifs at hx'
     · exact hB0_pos x (mem_of_mem_erase hx')
     · exact hB0_pos x (mem_of_mem_erase (mem_of_mem_erase hx'))
   have hMB0:f≤ _g f C0 B0 b_gl 0:=by
     dsimp [_g];rw [hrb0,zero_add]
     exact _aV hpos_Bf2 (by rw [length_sort];clear * - hgt;omega)
   rw [hlo0,hMC0] at hDlo2_ge;clear * - hDlo2_ge hMB0 hf2 hbgl_ge2;omega
 have hMB2_eq:_g f C0 B0 b_gl (_h f C0 B0 b_gl)=(B0.erase b_gl).sum:=by
   dsimp [_g];rw [hlo2_eq,show f - (f - (_j C0 B0 b_gl).card) =
     ((_j C0 B0 b_gl).sort (· ≤ ·)).length by rw [length_sort];clear * - hBf2_le_f;omega,
     _bl,_S]
   dsimp [_r,_v,_j];by_cases h1C:1 ∈ C0
   · rw [if_pos h1C,if_pos h1C];simp
   · rw [if_neg h1C,if_neg h1C];have h1B:1 ∈ B0:=h1_mem.resolve_right h1C
     have h1Ber:1 ∈ B0.erase b_gl:=(mem_erase_of_ne (by clear * - hbgl_ge2;omega)).mpr h1B
     have:=congrArg Multiset.sum (cons_erase h1Ber);simpa using this
 have hB_er:b_gl+(B0.erase b_gl).sum=B0.sum:=by
   have:=congrArg Multiset.sum (cons_erase hbgl_mem);simpa using this
 have hBsum_le:B0.sum≤ _k C0 (_h f C0 B0 b_gl):=by
   rw [hMB2_eq] at hDlo2_ge;clear * - hDlo2_ge hB_er;omega
 have hlo2_pos:1≤ _h f C0 B0 b_gl:=by
   by_contra h0;have h0':_h f C0 B0 b_gl=0:=by omega
   have hrc1:_v C0=1:=by clear * - hlo2_B hlo2_eq h0' hr2_sum;omega
   have hMC0:_k C0 0=1:=by dsimp [_k];rw [hrc1,_ao]
   rw [h0',hMC0] at hBsum_le
   have hBs:3≤ B0.sum:=le_trans hB3 (by have:=_b hB0_pos;simpa using this)
   clear * - hBsum_le hBs;omega
 by_cases h1C:1 ∈ C0
 · have hrc1:_v C0=1:=if_pos h1C
   have hrb0:_r C0=0:=by dsimp [_r];rw [hrc1]
   have ha_eq:B0.card=f - _h f C0 B0 b_gl+1:=by
     rw [hlo2_eq,hBf2_c,hrb0];clear * - hBf2_le_f hBf2_c hrb0 hB3;omega
   have hb_ge:f+_h f C0 B0 b_gl+1≤ C0.card:=by
     clear * - ha_eq hsum_card hlo2_pos hlo2_eq;omega
   have hCer_c:f+1≤ (C0.erase c_gl).card:=by
     rw [_p hcgl_mem];clear * - hb_ge hlo2_pos;omega
   have hmin_ge_b0:b0≤ _K ((C0.erase c_gl).sort (· ≤ ·)) (f+1):=by
     by_contra hlt;exact hS1.hno_star_k0 ⟨hCer_c,by clear * - hlt hb0_ge2;omega⟩
   set E:=(C0.erase c_gl).sort (· ≤ ·)
   have hE_len:E.length=C0.card - 1:=by rw [length_sort,_p hcgl_mem]
   have hE_s:E.sum=(C0.erase c_gl).sum:=_S _
   have hcomp:=_ab E (k:=f+1) (by rw [hE_len];clear * - hb_ge hlo2_pos;omega)
   have hmono:_w E (_h f C0 B0 b_gl - 1)≤ _w E (E.length - (f+1)) :=
     _bm E (by rw [hE_len];clear * - hb_ge;omega)
   have hMC2_eq:_k C0 (_h f C0 B0 b_gl) =
       1+c_gl+_w E (_h f C0 B0 b_gl - 1):=by
     dsimp [_k,_u];rw [hrc1,if_pos h1C]
     have hlo_lt_C:_h f C0 B0 b_gl < C0.card:=by clear * - hb_ge hf2;omega
     rw [_c9 hC0_pos h1C hlo_lt_C]
     have h1:=_aD hcgl_mem hcgl_max (k:=_h f C0 B0 b_gl - 1)
       (by clear * - hlo_lt_C hlo2_pos;omega)
     rw [show _h f C0 B0 b_gl - 1+1=_h f C0 B0 b_gl by clear * - hlo2_pos;omega] at h1
     dsimp [E];clear * - h1;omega
   have hC_er:c_gl+(C0.erase c_gl).sum=C0.sum:=by
     have:=congrArg Multiset.sum (cons_erase hcgl_mem);simpa using this
   clear * - hBsum_le hMC2_eq hcomp hmono hE_s hC_er hmin_ge_b0 hbal hc0_ge2;omega
 · have h1B:1 ∈ B0:=h1_mem.resolve_right h1C;have hrc0:_v C0=0:=if_neg h1C
   have hrb1:_r C0=1:=by dsimp [_r];rw [hrc0]
   have hC0_ge2 : ∀ y ∈ C0,2≤ y:=fun y hy => by
     have h1:=hC0_pos y hy;have hne:y≠ 1:=fun h => h1C (h ▸ hy);omega
   have ha_eq:B0.card=f - _h f C0 B0 b_gl+2:=by
     rw [hlo2_eq,hBf2_c,hrb1];clear * - hBf2_le_f hBf2_c hrb1 hB3;omega
   have hb_ge:f+_h f C0 B0 b_gl≤ C0.card:=by
     clear * - ha_eq hsum_card hlo2_pos hlo2_eq;omega
   have hMC2_eq:_k C0 (_h f C0 B0 b_gl) =
       c_gl+_w ((C0.erase c_gl).sort (· ≤ ·)) (_h f C0 B0 b_gl - 1):=by
     dsimp [_k,_u];rw [hrc0,zero_add,if_neg h1C]
     have h1:=_aD hcgl_mem hcgl_max (k:=_h f C0 B0 b_gl - 1)
       (by clear * - hb_ge hf2 hlo2_pos;omega)
     rwa [show _h f C0 B0 b_gl - 1+1=_h f C0 B0 b_gl by clear * - hlo2_pos;omega] at h1
   have hlo1_0:_h f B0 C0 c_gl=0:=by
     dsimp [_h,_v,_j];rw [if_pos h1B,if_pos h1B,_p hcgl_mem];clear * - hb_ge hlo2_pos;omega
   have hMC1_ge2 : ∀ k,k≤ f→ 2 * (f - k)≤ _g f B0 C0 c_gl k:=fun k hkf => by
     dsimp [_g,_r,_v,_j];rw [if_pos h1B,if_pos h1B]
     have h1:=_bK (L:=(C0.erase c_gl).sort (· ≤ ·)) (a:=2) (k:=f - k)
       (fun y hy => hC0_ge2 y (mem_of_mem_erase ((mem_sort (· ≤ ·)).mp hy)))
       (by rw [length_sort,_p hcgl_mem];clear * - hb_ge hlo2_pos;omega)
     clear * - h1;omega
   have hklo1_pos:1≤ hS1.k_lo:=by
     by_contra h0;have h0':hS1.k_lo=0:=by omega
     have hlow0:=hS1.hall_low 0 (by omega) (by rw [← h0'];exact hS1.hk_le)
     have hge:=hMC1_ge2 0 (Nat.zero_le f);clear * - hlow0 hge hf2;omega
   have hklo1_step:=hS1.hk_lo_step (by rw [hlo1_0];exact hklo1_pos)
   have hlow_klo1:=hS1.hall_low hS1.k_lo (le_refl _) hS1.hk_le
   have hMB1_pos:1≤ _k B0 (hS1.k_lo - 1):=by dsimp [_k,_v];rw [if_pos h1B];omega
   by_cases hlo2_1:_h f C0 B0 b_gl=1
   · have ha_f1:B0.card=f+1:=by rw [ha_eq,hlo2_1];clear * - hf2;omega
     have hminB_ge:c_gl≤ _K (B0.sort (· ≤ ·)) (f+1):=by
       by_contra hlt;exact hS1.hno_star_kc0 ⟨by omega,by clear * - hlt hcgl_ge2;omega⟩
     have hminB_eq:_K (B0.sort (· ≤ ·)) (f+1)=B0.sum:=by
       rw [show f+1=(B0.sort (· ≤ ·)).length by rw [length_sort];exact ha_f1.symm,
         _ch,_S]
     rw [hlo2_1,Nat.sub_self,_ao,add_zero] at hMC2_eq;rw [hlo2_1] at hBsum_le
     have hBs_eq:B0.sum=c_gl:=by rw [hMC2_eq] at hBsum_le;clear * - hBsum_le hminB_ge hminB_eq;omega
     have hC_er:c_gl+(C0.erase c_gl).sum=C0.sum:=by
       have:=congrArg Multiset.sum (cons_erase hcgl_mem);simpa using this
     have hb0_eq:b0=c0+(C0.erase c_gl).sum:=by clear * - hbal hBs_eq hC_er;omega
     have hMC1_le_er:_g f B0 C0 c_gl (hS1.k_lo - 1)≤ (C0.erase c_gl).sum:=by
       dsimp [_g,_r,_v,_j];rw [if_pos h1B,if_pos h1B,Nat.sub_self,zero_add]
       exact (_bO _ (by rw [length_sort,_p hcgl_mem];clear * - hb_ge hlo2_pos;omega)).trans_eq (_S _)
     clear * - hklo1_step hb0_eq hMC1_le_er hMB1_pos hc0_ge2;omega
   · have hlo2_ge2:2≤ _h f C0 B0 b_gl:=by clear * - hlo2_pos hlo2_1;omega
     have hCer_c:f+1≤ (C0.erase c_gl).card:=by
       rw [_p hcgl_mem];clear * - hb_ge hlo2_ge2;omega
     have hmin_ge_b0:b0≤ _K ((C0.erase c_gl).sort (· ≤ ·)) (f+1):=by
       by_contra hlt;exact hS1.hno_star_k0 ⟨hCer_c,by clear * - hlt hc0_ge2 hcb;omega⟩
     set E:=(C0.erase c_gl).sort (· ≤ ·)
     have hE_len:E.length=C0.card - 1:=by rw [length_sort,_p hcgl_mem]
     have hE_s:E.sum=(C0.erase c_gl).sum:=_S _
     have hcomp:=_ab E (k:=f+1) (by rw [hE_len];clear * - hb_ge hlo2_ge2;omega)
     have hmono:_w E (_h f C0 B0 b_gl - 2)≤ _w E (E.length - (f+1)) :=
       _bm E (by rw [hE_len];clear * - hb_ge;omega)
     have hC_er:c_gl+(C0.erase c_gl).sum=C0.sum:=by
       have:=congrArg Multiset.sum (cons_erase hcgl_mem);simpa using this
     have hstep_E:=_aC (L:=E) (k:=_h f C0 B0 b_gl - 2)
       (by rw [hE_len];clear * - hb_ge hf2 hlo2_ge2;omega)
     rw [show _h f C0 B0 b_gl - 2+1=_h f C0 B0 b_gl - 1 by clear * - hlo2_ge2;omega] at hstep_E
     have hE_elem_le:E[E.length - 1 - (_h f C0 B0 b_gl - 2)]'(by rw [hE_len];clear * - hb_ge hf2 hlo2_ge2;omega)≤ c_gl :=
       hcgl_max _ (mem_of_mem_erase ((mem_sort (· ≤ ·)).mp (getElem_mem _)))
     have hb0_eq_min:b0=_K E (f+1):=by
       rw [hMC2_eq] at hBsum_le;clear * - hBsum_le hmin_ge_b0 hcomp hmono hE_s hC_er hbal hcgl_le_c0 hstep_E hE_elem_le;omega
     have hE_elem_eq:E[E.length - 1 - (_h f C0 B0 b_gl - 2)]'(by rw [hE_len];clear * - hb_ge hf2 hlo2_ge2;omega)=c_gl:=by
       rw [hMC2_eq] at hBsum_le;clear * - hBsum_le hmin_ge_b0 hcomp hmono hE_s hC_er hbal hcgl_le_c0 hstep_E hE_elem_le;omega
     have hBsum_eq_MC2:B0.sum=c_gl+_w E (_h f C0 B0 b_gl - 1):=by
       rw [hMC2_eq] at hBsum_le;clear * - hBsum_le hmin_ge_b0 hcomp hmono hE_s hC_er hbal hcgl_le_c0 hstep_E hE_elem_le;omega
     have hb0_ge_2f2:2 * (f+1)≤ b0:=by
       rw [hb0_eq_min];dsimp [_K]
       have h1:=_al (L:=E.take (f+1)) (a:=2)
         (fun y hy => hC0_ge2 y (mem_of_mem_erase ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))))
       simp only [List.length_take,min_eq_left (by rw [hE_len];clear * - hb_ge hlo2_ge2;omega:f+1≤ E.length)] at h1
       clear * - h1;omega
     have hMC1_step:_g f B0 C0 c_gl (hS1.k_lo - 1)≤ _g f B0 C0 c_gl hS1.k_lo+c_gl:=by
       dsimp [_g,_r,_v,_j];rw [if_pos h1B,if_pos h1B]
       have hklo1_le_f:hS1.k_lo≤ f:=by
         have h1:=le_trans hS1.hk_le hS1.hhi_le;have h2:_A f B0 C0 c_gl≤ f - (1 - _r B0):=Nat.min_le_right _ _;clear * - h1 h2;omega
       rw [show f - (hS1.k_lo - 1)=(f - hS1.k_lo)+1 by clear * - hklo1_pos hklo1_le_f;omega]
       have h1:=_aC (L:=E) (k:=f - hS1.k_lo) (by rw [hE_len];clear * - hb_ge hlo2_ge2 hklo1_pos;omega)
       have h2:E[E.length - 1 - (f - hS1.k_lo)]'(by rw [hE_len];clear * - hb_ge hlo2_ge2 hklo1_pos;omega)≤ c_gl :=
         hcgl_max _ (mem_of_mem_erase ((mem_sort (· ≤ ·)).mp (getElem_mem _)))
       dsimp [E] at h1 h2;clear * - h1 h2;omega
     have hcgl_gt_f:f+3≤ c_gl:=by clear * - hklo1_step hMB1_pos hb0_ge_2f2 hMC1_step hlow_klo1;omega
     have hhi1_eq:_A f B0 C0 c_gl=f - _h f C0 B0 b_gl+1:=by
       dsimp [_A,_u,_r,_v];rw [if_pos h1B,if_pos h1B,_p h1B,ha_eq];clear * - hlo2_ge2 hf2 hlo2_eq;omega
     have hMB1_hi:_k B0 (_A f B0 C0 c_gl)=B0.sum:=by
       dsimp [_k,_v,_u];rw [if_pos h1B,if_pos h1B,hhi1_eq]
       have hlen:((B0.erase 1).sort (· ≤ ·)).length=f - _h f C0 B0 b_gl+1:=by
         rw [length_sort,_p h1B,ha_eq];clear * - hf2 hlo2_eq;omega
       rw [← hlen,_bl,_S];have h2:=congrArg Multiset.sum (cons_erase h1B);simpa using h2
     have hMC1_hi:_g f B0 C0 c_gl (_A f B0 C0 c_gl)=_w E (_h f C0 B0 b_gl - 1):=by
       dsimp [_g,_r,_v,_j,E];rw [if_pos h1B,if_pos h1B,hhi1_eq]
       have hlo2_le_f:_h f C0 B0 b_gl≤ f:=by rw [hlo2_eq];exact Nat.sub_le _ _
       rw [show f - (f - _h f C0 B0 b_gl+1)=_h f C0 B0 b_gl - 1 by clear * - hlo2_ge2 hlo2_le_f;omega]
       omega
     have hklo1_lt_hi1:hS1.k_lo < _A f B0 C0 c_gl:=by
       by_contra hge
       have heq:hS1.k_lo=_A f B0 C0 c_gl:=by
         have:=le_trans hS1.hk_le hS1.hhi_le;clear * - this hge;omega
       have hd:=(hS1.hdiff_in hS1.k_lo (le_refl _) hS1.hk_le).2;rw [heq,hMB1_hi,hMC1_hi,hBsum_eq_MC2] at hd;clear * - hd;omega
     have hfklo1_pos:1≤ f - hS1.k_lo:=by
       have hlo2_le_f:_h f C0 B0 b_gl≤ f:=by rw [hlo2_eq];exact Nat.sub_le _ _
       clear * - hklo1_lt_hi1 hhi1_eq hlo2_ge2 hlo2_le_f;omega
     have hcgl_le_MC1:c_gl≤ _g f B0 C0 c_gl hS1.k_lo:=by
       dsimp [_g,_r,_v,_j];rw [if_pos h1B,if_pos h1B];have h1:_w E 1≤ _w E (f - hS1.k_lo):=_bm E hfklo1_pos
       have h2:_w E 1=E[E.length - 1]'(by rw [hE_len];clear * - hC3;omega):=by
         have h:=_aC (L:=E) (k:=0) (by rw [hE_len];clear * - hC3;omega)
         rw [_ao,zero_add] at h;simpa using h
       have h3:c_gl≤ E[E.length - 1]'(by rw [hE_len];clear * - hC3;omega):=by
         rw [← hE_elem_eq]
         exact _aj (pairwise_sort _ (· ≤ ·))
           (by rw [hE_len];clear * - hb_ge hf2 hlo2_ge2;omega) (by rw [hE_len];clear * - hC3;omega)
       dsimp [E] at h1 h2 h3;clear * - h1 h2 h3;omega
     clear * - hcgl_gt_f hcgl_le_MC1 hlow_klo1;omega

private lemma _ca {d p q s m r b0 c0 b_gl : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hc0_ge2:2≤ c0) (hb0_pos:1≤ b0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hbgl_mem:b_gl ∈ B0) (hbgl_max : ∀ x ∈ B0,x≤ b_gl) (hbgl_ge2:2≤ b_gl)
   (hst2 : ¬ ((p - 2)+1≤ C0.card∧_K (C0.sort (· ≤ ·)) ((p - 2)+1)≤ b_gl - 1))
   (hDhi2_le:(_k C0 (_A (p - 2) C0 B0 b_gl) : ℤ) -
     (_g (p - 2) C0 B0 b_gl (_A (p - 2) C0 B0 b_gl) : ℤ)≤ -(c0 : ℤ)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hc0_pos:1≤ c0:=by clear * - hc0_ge2;omega
 have hbal:b0+B0.sum=c0+C0.sum:=by
   have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by
     clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 rcases _aq hf2 hC3 hB3 (by clear * - hsum_card;omega) h1_mem.symm hbgl_mem hbgl_ge2 with
   ⟨_,hCf2_c,_,hlo2_le_hi2⟩
 by_cases hhi2_C:(_u C0).card≤ f - (1 - _r C0)
 · exfalso;have hhi2_eq:_A f C0 B0 b_gl=(_u C0).card:=Nat.min_eq_left hhi2_C
   have hMC2_eq:_k C0 (_A f C0 B0 b_gl)=C0.sum:=by
     rw [hhi2_eq];dsimp [_k]
     rw [show (_u C0).card=((_u C0).sort (· ≤ ·)).length from (length_sort _).symm,
       _bl,_S]
     dsimp [_v,_u];by_cases h1C:1 ∈ C0
     · rw [if_pos h1C,if_pos h1C];have:=congrArg Multiset.sum (cons_erase h1C);simpa using this
     · rw [if_neg h1C,if_neg h1C,zero_add]
   have hMB2_lt:_g f C0 B0 b_gl (_A f C0 B0 b_gl) < B0.sum:=by
     have hsum_bf:_r C0+(_j C0 B0 b_gl).sum=(B0.erase b_gl).sum:=by
       dsimp [_r,_v,_j];by_cases h1C:1 ∈ C0
       · rw [if_pos h1C,if_pos h1C];simp
       · rw [if_neg h1C,if_neg h1C];have h1B:1 ∈ B0:=h1_mem.resolve_right h1C
         have h1Ber:1 ∈ B0.erase b_gl:=(mem_erase_of_ne (by clear * - hbgl_ge2;omega)).mpr h1B
         have:=congrArg Multiset.sum (cons_erase h1Ber);simpa using this
     have hle1:_w ((_j C0 B0 b_gl).sort (· ≤ ·)) (f - _A f C0 B0 b_gl) ≤
         (_j C0 B0 b_gl).sum:=by
       have hfk:f - _A f C0 B0 b_gl≤ ((_j C0 B0 b_gl).sort (· ≤ ·)).length:=by
         rw [length_sort];have:f - (_j C0 B0 b_gl).card≤ _h f C0 B0 b_gl:=Nat.le_max_right _ _;clear * - this hlo2_le_hi2;omega
       exact (_bO _ hfk).trans_eq (_S _)
     have hB_er:b_gl+(B0.erase b_gl).sum=B0.sum:=by
       have:=congrArg Multiset.sum (cons_erase hbgl_mem);simpa using this
     dsimp [_g];clear * - hsum_bf hle1 hB_er hbgl_ge2;omega
   rw [hMC2_eq] at hDhi2_le;clear * - hDhi2_le hMB2_lt hbal hb0_pos;omega
 · have hhi2_eq:_A f C0 B0 b_gl=f - (1 - _r C0):=Nat.min_eq_right (by omega)
   have h1C:1 ∈ C0:=by
     by_contra h1C_not
     have hrc0:_v C0=0:=if_neg h1C_not
     have hrb1:_r C0=1:=by dsimp [_r];rw [hrc0]
     have hhi_f:_A f C0 B0 b_gl=f:=by rw [hhi2_eq,hrb1];omega
     have hMB_f:_g f C0 B0 b_gl f=1:=by dsimp [_g];rw [hrb1,Nat.sub_self,_ao]
     have hMC_f:f≤ _k C0 f:=by
       dsimp [_k,_u];rw [hrc0,zero_add,if_neg h1C_not]
       exact _aV (fun y hy => hC0_pos y ((mem_sort (· ≤ ·)).mp hy))
         (by rw [length_sort];have:f < (_u C0).card:=by clear * - hhi2_C hrb1;omega
             dsimp [_u] at this;rw [if_neg h1C_not] at this;omega)
     rw [hhi_f,hMB_f] at hDhi2_le;clear * - hDhi2_le hMC_f hf2 hc0_ge2;omega
   have hrc1:_v C0=1:=if_pos h1C
   have hrb0:_r C0=0:=by dsimp [_r];rw [hrc1]
   have hhi_f1:_A f C0 B0 b_gl=f - 1:=by rw [hhi2_eq,hrb0]
   have hCf2_ge_f:f≤ (_u C0).card:=by clear * - hhi2_C hrb0;omega
   have hb_ge_f1:f+1≤ C0.card:=by rw [hCf2_c,hrc1] at hCf2_ge_f;clear * - hCf2_ge_f hC3;omega
   have hminC_ge:b_gl≤ _K (C0.sort (· ≤ ·)) (f+1):=by
     by_contra hlt;exact hst2 ⟨hb_ge_f1,by clear * - hlt hbgl_ge2;omega⟩
   set Lc2:=(_u C0).sort (· ≤ ·)
   have hLc2_len:Lc2.length=(_u C0).card:=length_sort _
   have hminC_step:_K (C0.sort (· ≤ ·)) (f+1)=1+_K Lc2 f:=by
     dsimp [Lc2,_u];rw [if_pos h1C];exact _aN hC0_pos h1C f
   have hCf2_le : ∀ y ∈ Lc2,y≤ c0:=fun y hy => by
     have hy':y ∈ C0.erase 1:=(if_pos h1C:_u C0=C0.erase 1) ▸ (mem_sort (· ≤ ·)).mp hy
     exact hC0_le y (mem_of_mem_erase hy')
   have hmin_le_max:_K Lc2 f≤ _w Lc2 f :=
     _bc (L:=Lc2) (pairwise_sort _ (· ≤ ·)) (by clear * - hCf2_ge_f hLc2_len;omega)
   have hmax_step:=_aC (L:=Lc2) (k:=f - 1) (by clear * - hCf2_ge_f hLc2_len hf2;omega)
   rw [show f - 1+1=f by clear * - hf2;omega] at hmax_step
   have hLc2_el_le:Lc2[Lc2.length - 1 - (f - 1)]'(by clear * - hCf2_ge_f hLc2_len hf2;omega)≤ c0 :=
     hCf2_le _ (getElem_mem _)
   have hMB2_le:_g f C0 B0 b_gl (f - 1)≤ b_gl:=by
     dsimp [_g,_j];rw [hrb0,zero_add,if_pos h1C,show f - (f - 1)=1 by clear * - hf2;omega]
     have h1:=_b1 (L:=(B0.erase b_gl).sort (· ≤ ·)) (M:=b_gl) (k:=1)
       (fun x hx => hbgl_max x (mem_of_mem_erase ((mem_sort (· ≤ ·)).mp hx)))
       (by rw [length_sort,_p hbgl_mem];clear * - hB3;omega)
     clear * - h1;omega
   have hMC2_f1:_k C0 (f - 1)=1+_w Lc2 (f - 1):=by dsimp [_k,Lc2];rw [hrc1]
   rw [hhi_f1,hMC2_f1] at hDhi2_le
   have hLc2_el_eq:Lc2[Lc2.length - f]'(by clear * - hCf2_ge_f hLc2_len hf2;omega)=c0:=by
     have h0:Lc2[Lc2.length - 1 - (f - 1)]'(by clear * - hCf2_ge_f hLc2_len hf2;omega)=c0:=by
       rw [hminC_step] at hminC_ge;clear * - hDhi2_le hMB2_le hminC_ge hmin_le_max hmax_step hLc2_el_le;omega
     convert h0 using 2;omega
   have hmax_f_eq:_w Lc2 f=f * c0:=by
     have hrep:=_G (L:=Lc2) (pairwise_sort _ (· ≤ ·))
       hCf2_le (by clear * - hf2;omega) (by clear * - hCf2_ge_f hLc2_len;omega) hLc2_el_eq
     have:=congrArg Multiset.sum hrep;simp only [sum_coe,sum_replicate,smul_eq_mul] at this;exact this
   have hbgl_eq_fc:b_gl=1+f * c0:=by
     rw [← hmax_f_eq];rw [hminC_step] at hminC_ge;clear * - hDhi2_le hMB2_le hminC_ge hmin_le_max hmax_step hLc2_el_le;omega
   have hMB2_eq_bgl:_g f C0 B0 b_gl (f - 1)=b_gl:=by
     rw [hminC_step] at hminC_ge;clear * - hDhi2_le hMB2_le hminC_ge hmin_le_max hmax_step hLc2_el_le;omega
   apply _a9;rcases _a3 (M:=_u C0) (k:=f) hCf2_ge_f with ⟨C01,C_rest,hCf2_sp,hC01_c,hC01_s⟩
   rcases _a3 (M:=B0.erase b_gl) (k:=1) (by rw [_p hbgl_mem];clear * - hB3;omega) with
     ⟨B01,B_rest,hBer_sp,hB01_c,hB01_s⟩
   have hC_sp:C0=C01+(1::ₘC_rest):=by
     dsimp [_u] at hCf2_sp;rw [if_pos h1C] at hCf2_sp;rw [← cons_erase h1C,hCf2_sp,add_cons]
   have hB_sp:B0=b_gl::ₘ(B01+B_rest):=by rw [← hBer_sp,cons_erase hbgl_mem]
   have hC01_sum:C01.sum=f * c0:=by rw [hC01_s];exact hmax_f_eq
   have hB01_sum:B01.sum=b_gl:=by
     rw [hB01_s];dsimp [_g,_j] at hMB2_eq_bgl
     rw [hrb0,zero_add,if_pos h1C,show f - (f - 1)=1 by clear * - hf2;omega] at hMB2_eq_bgl
     exact hMB2_eq_bgl
   have habs1:Int.natAbs ((C01.sum : ℤ) - (B01.sum : ℤ))=1:=by
     rw [hC01_sum,hB01_sum,hbgl_eq_fc];push_cast;omega
   exact _af hm hr hcop (by clear * - hp4;omega) hpqs hC0_pos hB0_pos hc0_pos hb0_pos
     hCsum hBsum (by clear * - hcard;omega) hC_sp hB_sp
     (by rw [hC01_c,hB01_c];dsimp [f];clear * - hp4;omega)
     (card_pos.mp (by clear * - hC01_c hf2;omega)) (card_pos.mp (by omega))
     (by rw [hC01_sum,hB01_sum,hbgl_eq_fc];omega)
     (by rw [hC01_sum,hB01_sum,hbgl_eq_fc];clear * - hc0_ge2;omega)
     (by rw [hC01_sum,hB01_sum,hbgl_eq_fc];clear * - hbgl_ge2;omega)
     (by rw [habs1,_H (mem_cons_self 1 _),one_mul,
           hC01_c,hB01_c,hC01_sum,hB01_sum,hbgl_eq_fc,max_eq_right (by omega)]
         nlinarith only [hf2,hc0_ge2])

private lemma _cm {d p q s m r b0 c0 b_gl c_gl : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hC0_le : ∀ y ∈ C0,y≤ c0) (hcb:c0≤ b0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (h1_mem:1 ∈ B0∨1 ∈ C0)
   (hbgl_mem:b_gl ∈ B0) (hbgl_max : ∀ x ∈ B0,x≤ b_gl) (hbgl_ge2:2≤ b_gl)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl)
   (hS1:_aU (p - 2) b0 c0 c_gl B0 C0) :
   (∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z) ∨
   Nonempty (_aU (p - 2) c0 b0 b_gl C0 B0):=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hcgl_le_c0:c_gl≤ c0:=hC0_le c_gl hcgl_mem;have hc0_ge2:2≤ c0:=le_trans hcgl_ge2 hcgl_le_c0;have hb0_ge2:2≤ b0:=le_trans hc0_ge2 hcb
 have hc0_pos:1≤ c0:=by clear * - hc0_ge2;omega
 have hb0_pos:1≤ b0:=by clear * - hc0_pos hcb;omega
 have hbal:b0+B0.sum=c0+C0.sum:=by
   have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by
     clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 by_cases hst1:f+1≤ (B0.erase b_gl).card ∧
     _K ((B0.erase b_gl).sort (· ≤ ·)) (f+1)≤ c0 - 1
 · left;apply _a9;rcases _ay hst1.1 with ⟨B01,B02,hBer,hB01_c,hB01_s⟩
   have hB_sp:B0=b_gl::ₘ(B01+B02):=by rw [← hBer,cons_erase hbgl_mem]
   exact _aR hm hr hcop (by clear * - hp4;omega) hpqs hC0_pos hB0_pos hc0_pos hb0_pos
     hCsum hBsum (by clear * - hcard;omega) hB_sp (by rw [hB01_c];dsimp [f];clear * - hp4;omega)
     (by rw [hB01_s];exact hst1.2)
 by_cases hst2:f+1≤ C0.card∧_K (C0.sort (· ≤ ·)) (f+1)≤ b_gl - 1
 · left;apply _a9;rcases _ay hst2.1 with ⟨C01,C02,hC_sp,hC01_c,hC01_s⟩
   exact _bn hm hr hcop (by clear * - hp4;omega) hpqs hC0_pos hB0_pos hc0_pos hb0_pos
     hCsum hBsum (by clear * - hcard;omega) hC_sp (cons_erase hbgl_mem).symm
     (by rw [hC01_c];dsimp [f];clear * - hp4;omega) (by rw [hC01_s];exact hst2.2)
 by_cases hDhi2 : -(c0 : ℤ)+1≤ (_k C0 (_A f C0 B0 b_gl) : ℤ) -
     (_g f C0 B0 b_gl (_A f C0 B0 b_gl) : ℤ)
 · by_cases hDlo2:(_k C0 (_h f C0 B0 b_gl) : ℤ) -
       (_g f C0 B0 b_gl (_h f C0 B0 b_gl) : ℤ)≤ (b_gl : ℤ) - 1
   · rcases _bu hm hr hcop hp4 hpqs hC0_pos hB0_pos hC0_le hc0_ge2 hb0_pos hC3 hB3
       hCsum hBsum (by clear * - hcard;omega) (by clear * - hsum_card;omega) h1_mem.symm
       hbgl_mem hbgl_max hbgl_ge2 hst1 hst2 hDlo2 hDhi2 with hreal | hS2
     · exact Or.inl (_a9 hreal)
     · exact Or.inr hS2
   · have hDlo2_ge:(b_gl : ℤ)≤ (_k C0 (_h f C0 B0 b_gl) : ℤ) -
         (_g f C0 B0 b_gl (_h f C0 B0 b_gl) : ℤ):=by clear * - hDlo2;omega
     by_cases hlo2_B:1 - _v C0≤ f - (_j C0 B0 b_gl).card
     · exact (_bS hf2 hB0_pos hC0_pos hcb hB3 hC3 hbal hsum_card h1_mem
         hbgl_mem hbgl_ge2 hcgl_mem hcgl_max hcgl_ge2 hcgl_le_c0 hS1 hDlo2_ge hlo2_B).elim
     · left
       rcases _aq hf2 hC3 hB3 (by clear * - hsum_card;omega) h1_mem.symm hbgl_mem hbgl_ge2 with
         ⟨_,_,hBf2_c,_⟩
       have hlo2_eq:_h f C0 B0 b_gl=1 - _v C0:=Nat.max_eq_left (by omega)
       have h1C_not:1 ∉ C0:=by
         intro h1C;have hrc1:_v C0=1:=if_pos h1C
         have hrb0:_r C0=0:=by dsimp [_r];rw [hrc1]
         have hlo0:_h f C0 B0 b_gl=0:=by rw [hlo2_eq,hrc1]
         have hMC0:_k C0 0=1:=by dsimp [_k];rw [hrc1,_ao]
         have hpos_Bf2 : ∀ x ∈ (_j C0 B0 b_gl).sort (· ≤ ·),1≤ x:=fun x hx => by
           have hx':x ∈ _j C0 B0 b_gl:=(mem_sort (· ≤ ·)).mp hx
           dsimp [_j] at hx';rw [if_pos h1C] at hx';exact hB0_pos x (mem_of_mem_erase hx')
         have hMB0:f≤ _g f C0 B0 b_gl 0:=by
           dsimp [_g];rw [hrb0,zero_add]
           exact _aV hpos_Bf2 (by rw [length_sort];clear * - hlo2_B hrc1;omega)
         rw [hlo0,hMC0] at hDlo2_ge;clear * - hDlo2_ge hMB0 hf2 hbgl_ge2;omega
       have h1B:1 ∈ B0:=h1_mem.resolve_right h1C_not;have hrc0:_v C0=0:=if_neg h1C_not
       have hrb1:_r C0=1:=by dsimp [_r];rw [hrc0]
       have hlo1:_h f C0 B0 b_gl=1:=by rw [hlo2_eq,hrc0]
       have hBf2_ge_f:f≤ (_j C0 B0 b_gl).card:=by clear * - hlo2_B hrc0;omega
       have h1Ber:1 ∈ B0.erase b_gl:=(mem_erase_of_ne (by clear * - hbgl_ge2;omega)).mpr h1B
       have hBf2_eq:_j C0 B0 b_gl=(B0.erase b_gl).erase 1:=if_neg h1C_not
       have ha_ge_f2:f+2≤ B0.card:=by rw [hBf2_c,hrb1] at hBf2_ge_f;clear * - hBf2_ge_f hB3;omega
       have hminB_ge_cgl:c_gl≤ _K (B0.sort (· ≤ ·)) (f+1):=by
         by_contra hlt;exact hS1.hno_star_kc0 ⟨by clear * - ha_ge_f2;omega,by clear * - hlt hcgl_ge2;omega⟩
       set Lb2:=(_j C0 B0 b_gl).sort (· ≤ ·)
       have hLb2_len:Lb2.length=(_j C0 B0 b_gl).card:=length_sort _
       have hBf2_le : ∀ x ∈ Lb2,x≤ b_gl:=fun x hx => by
         have hx':x ∈ (B0.erase b_gl).erase 1:=hBf2_eq ▸ (mem_sort (· ≤ ·)).mp hx
         exact hbgl_max x (mem_of_mem_erase (mem_of_mem_erase hx'))
       have hminB_le_Bf2:_K (B0.sort (· ≤ ·)) (f+1)≤ 1+_K Lb2 f:=by
         rw [_aN hB0_pos h1B f]
         have hbgl_in:b_gl ∈ B0.erase 1:=(mem_erase_of_ne (by clear * - hbgl_ge2;omega)).mpr hbgl_mem
         have hsort_er:=_bE hbgl_in (fun x hx => hbgl_max x (mem_of_mem_erase hx));rw [Multiset.erase_comm,← hBf2_eq] at hsort_er
         dsimp [_K,Lb2];rw [hsort_er,List.take_append_of_le_length (by rw [length_sort];exact hBf2_ge_f)]
       have hmin_le_max:_K Lb2 f≤ _w Lb2 f :=
         _bc (L:=Lb2) (pairwise_sort _ (· ≤ ·)) (by clear * - hBf2_ge_f hLb2_len;omega)
       have hmax_step:=_aC (L:=Lb2) (k:=f - 1) (by clear * - hBf2_ge_f hLb2_len hf2;omega)
       rw [show f - 1+1=f by clear * - hf2;omega] at hmax_step
       have hLb2_el_le:Lb2[Lb2.length - 1 - (f - 1)]'(by clear * - hBf2_ge_f hLb2_len hf2;omega)≤ b_gl :=
         hBf2_le _ (getElem_mem _)
       have hMC2_1:_k C0 1=c_gl:=by
         dsimp [_k,_u];rw [hrc0,zero_add,if_neg h1C_not]
         have h1:=_aD hcgl_mem hcgl_max (k:=0) (by clear * - hC3;omega)
         rw [_ao,add_zero] at h1;exact h1
       have hMB2_1:_g f C0 B0 b_gl 1=1+_w Lb2 (f - 1):=by dsimp [_g,Lb2];rw [hrb1]
       rw [hlo1,hMC2_1,hMB2_1] at hDlo2_ge
       have hLb2_el_eq:Lb2[Lb2.length - f]'(by clear * - hBf2_ge_f hLb2_len hf2;omega)=b_gl:=by
         have h0:Lb2[Lb2.length - 1 - (f - 1)]'(by clear * - hBf2_ge_f hLb2_len hf2;omega)=b_gl:=by
           clear * - hDlo2_ge hminB_ge_cgl hminB_le_Bf2 hmin_le_max hmax_step hLb2_el_le;omega
         convert h0 using 2;omega
       have hmax_f_eq:_w Lb2 f=f * b_gl:=by
         have hrep:=_G (L:=Lb2) (pairwise_sort _ (· ≤ ·))
           hBf2_le (by clear * - hf2;omega) (by clear * - hBf2_ge_f hLb2_len;omega) hLb2_el_eq
         have:=congrArg Multiset.sum hrep;simp only [sum_coe,sum_replicate,smul_eq_mul] at this;exact this
       have hcgl_eq_fb:c_gl=1+f * b_gl:=by
         rw [← hmax_f_eq];clear * - hDlo2_ge hminB_ge_cgl hminB_le_Bf2 hmin_le_max hmax_step hLb2_el_le;omega
       apply _a9;rcases _a3 (M:=_j C0 B0 b_gl) (k:=f) hBf2_ge_f with ⟨B01,B_rest,hBf2_sp,hB01_c,hB01_s⟩
       have hC_sp:C0=({c_gl}:Multiset ℕ)+C0.erase c_gl:=by
         rw [singleton_add,cons_erase hcgl_mem]
       have hB_sp:B0=b_gl::ₘ(B01+(1::ₘB_rest)):=by
         rw [← cons_erase hbgl_mem,← cons_erase h1Ber,← hBf2_eq,hBf2_sp,add_cons]
       have hB01_sum:B01.sum=f * b_gl:=by rw [hB01_s];exact hmax_f_eq
       have habs1:Int.natAbs ((({c_gl}:Multiset ℕ).sum : ℤ) - (B01.sum : ℤ))=1:=by
         simp only [sum_singleton];rw [hB01_sum,hcgl_eq_fb];push_cast;omega
       exact _af hm hr hcop (by clear * - hp4;omega) hpqs hC0_pos hB0_pos hc0_pos hb0_pos
         hCsum hBsum (by clear * - hcard;omega) hC_sp hB_sp
         (by simp only [card_singleton];rw [hB01_c];dsimp [f];clear * - hp4;omega)
         (by simp) (card_pos.mp (by clear * - hB01_c hf2;omega))
         (by simp only [sum_singleton];rw [hB01_sum,hcgl_eq_fb];omega)
         (by simp only [sum_singleton];rw [hB01_sum,hcgl_eq_fb];clear * - hc0_ge2;omega)
         (by simp only [sum_singleton];rw [hB01_sum,hcgl_eq_fb];clear * - hbgl_ge2;omega)
         (by rw [habs1,_H (mem_cons_self 1 _),one_mul,
               card_singleton,hB01_c,sum_singleton,hB01_sum,hcgl_eq_fb,max_eq_left (by omega)]
             nlinarith only [hf2,hbgl_ge2])
 · exact Or.inl (_ca hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hc0_ge2 hb0_pos hB3 hC3
     hBsum hCsum hcard hsum_card h1_mem hbgl_mem hbgl_max hbgl_ge2 hst2
     (by dsimp [f] at hDhi2;clear * - hDhi2;omega))

private lemma _cb {d p q s m r b0 c0 c_gl : ℕ} {B0 C0:Multiset ℕ}
   (hm:2≤ m) (hr:r < m) (hcop:Nat.Coprime r m)
   (hp4:4≤ p) (hpqs:p+q+s=d)
   (hB0_pos : ∀ x ∈ B0,1≤ x) (hC0_pos : ∀ y ∈ C0,1≤ y)
   (hB0_le : ∀ x ∈ B0,x≤ b0) (hC0_le : ∀ y ∈ C0,y≤ c0)
   (hc0_pos:1≤ c0) (hcb:c0≤ b0)
   (hB3:3≤ B0.card) (hC3:3≤ C0.card)
   (hBsum:(r+m * b0)+m * B0.sum=d) (hCsum:(r+m * c0)+m * C0.sum=d)
   (hcard:B0.card+C0.card+2=p+q)
   (hsum_card:2 * (p - 2)+2≤ B0.card+C0.card)
   (hcgl_mem:c_gl ∈ C0) (hcgl_max : ∀ y ∈ C0,y≤ c_gl) (hcgl_ge2:2≤ c_gl)
   (hBgt0:B0.filter (2≤ ·)=0)
   (ha_le:B0.card≤ p - 1)
   (hCgt_gt:B0.card < (C0.filter (2≤ ·)).sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
 set f:=p - 2
 have hf2:2≤ f:=by dsimp [f];clear * - hp4;omega
 have hB0_all1 : ∀ x ∈ B0,x=1:=fun x hx => by
   have h1:=hB0_pos x hx
   by_contra hne
   have hmem:x ∈ B0.filter (2≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
   rw [hBgt0] at hmem;simp at hmem
 have hB0_rep:B0=Multiset.replicate B0.card 1:=_O hB0_all1
 have h1B:1 ∈ B0:=by rw [hB0_rep];exact mem_replicate.mpr ⟨by clear * - hB3;omega,rfl⟩
 have hB0_sum:B0.sum=B0.card:=by conv_lhs => rw [hB0_rep];simp
 have hcgl_le_c0:c_gl≤ c0:=hC0_le c_gl hcgl_mem
 have hbal:b0+B0.sum=c0+C0.sum:=by
   have h1:m * (b0+B0.sum)=m * (c0+C0.sum):=by
     clear * - hBsum hCsum;nlinarith only [hBsum,hCsum]
   exact Nat.eq_of_mul_eq_mul_left (by clear * - hm;omega) h1
 rcases _bZ hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hc0_pos hcb hB3 hC3
   hBsum hCsum hcard hsum_card (Or.inl h1B) hcgl_mem hcgl_max hcgl_ge2 hcgl_le_c0 with hreal | hS1_ne
 · exact hreal
 exfalso;rcases hS1_ne with ⟨hS1⟩;change _aU f b0 c0 c_gl B0 C0 at hS1;have hrb1:_v B0=1:=if_pos h1B
 have hrc0:_r B0=0:=by dsimp [_r];rw [hrb1]
 have hBf_eq:_u B0=Multiset.replicate (B0.card - 1) 1:=by
   dsimp [_u];rw [if_pos h1B]
   conv_lhs => rw [hB0_rep]
   ext a;by_cases ha:a=1
   · subst ha;simp
   · simp [Multiset.count_erase_of_ne ha,count_replicate,Ne.symm ha]
 have hCf_eq:_j B0 C0 c_gl=C0.erase c_gl:=if_pos h1B
 have hMB_val : ∀ k,k≤ B0.card - 1→ _k B0 k=1+k:=fun k hk => by
   dsimp [_k];rw [hrb1,hBf_eq]
   have hsort:(Multiset.replicate (B0.card - 1) 1).sort (· ≤ ·)=List.replicate (B0.card - 1) 1:=by
     apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
       (pairwise_sort _ (· ≤ ·)) (List.pairwise_replicate.mpr (Or.inr (le_refl 1)))
     rw [← coe_eq_coe,sort_eq];rfl
   rw [hsort];dsimp [_w];rw [List.length_replicate,List.drop_replicate,List.sum_replicate,smul_eq_mul,mul_one];clear * - hk;omega
 have hb_ge_f1:f+1≤ C0.card:=by dsimp [f];clear * - hsum_card ha_le hp4;omega
 have hlo1_0:_h f B0 C0 c_gl=0:=by
   dsimp [_h];rw [hrb1,hCf_eq,_p hcgl_mem];clear * - hb_ge_f1;omega
 set Cgt:=C0.filter (2≤ ·)
 set Cer:=C0.erase c_gl
 set Cer_gt:=Cer.filter (2≤ ·)
 have hCgt_split:Cgt=c_gl::ₘCer_gt:=by
   dsimp [Cgt,Cer_gt,Cer]
   conv_lhs => rw [← cons_erase hcgl_mem]
   rw [Multiset.filter_cons_of_pos _ hcgl_ge2]
 have hCgt_sum_eq:Cgt.sum=c_gl+Cer_gt.sum:=by rw [hCgt_split,sum_cons]
 have hCgt_card_eq:Cgt.card=1+Cer_gt.card:=by rw [hCgt_split,card_cons];omega
 have hC0_sum_eq:C0.sum=Cgt.sum+(C0.card - Cgt.card):=by
   have h2:C0.card=C0.count 1+Cgt.card:=by
     have h:=congrArg List.length (_a2 hC0_pos);simp only [length_sort,length_append,List.length_replicate] at h;exact h
   have h3:C0.sum=C0.count 1+Cgt.sum:=by
     have:=congrArg List.sum (_a2 hC0_pos);rw [_S,sum_append,List.sum_replicate,smul_eq_mul,mul_one,_S] at this;exact this
   clear * - h2 h3;omega
 have hCer_pos : ∀ y ∈ Cer,1≤ y:=fun y hy => hC0_pos y (mem_of_mem_erase hy)
 by_cases hklo0:hS1.k_lo=0
 · have hlow0:=hS1.hall_low 0 (by omega) (by rw [← hklo0];exact hS1.hk_le)
   have hCer_gt0:Cer_gt.card=0:=by
     by_contra hpos
     have h1:1≤ Cer_gt.card:=by omega
     have h2:f+1≤ _w (Cer.sort (· ≤ ·)) f:=by
       by_cases hle:Cer_gt.card≤ f
       · have hle':(Cer.filter (2≤ ·)).card≤ f:=hle
         rw [_ar hCer_pos hle' (by rw [_p hcgl_mem];clear * - hb_ge_f1;omega)]
         have hgs:2 * Cer_gt.card≤ Cer_gt.sum:=by
           have:=_b (s:=Cer_gt) (m:=2) (fun y hy => (Multiset.mem_filter.mp hy).2);clear * - this;omega
         change f+1≤ Cer_gt.sum+(f - Cer_gt.card);clear * - hgs h1 hle;omega
       · have hge:=_aM hCer_pos (k:=f) (by change f≤ Cer_gt.card;clear * - hle;omega)
         clear * - hge hf2;omega
     have hMC0:_g f B0 C0 c_gl 0=_w (Cer.sort (· ≤ ·)) f:=by
       dsimp [_g,Cer];rw [hrc0,zero_add,hCf_eq]
     rw [hMC0] at hlow0;clear * - hlow0 h2;omega
   have hCer_gt_sum0:Cer_gt.sum=0:=by rw [Multiset.card_eq_zero.mp hCer_gt0];simp
   have hcgl_gt_a:B0.card < c_gl:=by clear * - hCgt_gt hCgt_sum_eq hCer_gt_sum0;omega
   by_cases hb_ge_f2:f+2≤ C0.card
   · have hCer_all1 : ∀ y ∈ Cer,y=1:=fun y hy => by
       have h1:=hCer_pos y hy;by_contra hne
       have hmem:y ∈ Cer_gt:=Multiset.mem_filter.mpr ⟨hy,by omega⟩
       rw [Multiset.card_eq_zero.mp hCer_gt0] at hmem;simp at hmem
     have hCer_rep:Cer=Multiset.replicate (C0.card - 1) 1:=by
       rw [_O hCer_all1,_p hcgl_mem]
     have hmin_Cer:_K (Cer.sort (· ≤ ·)) (f+1)=f+1:=by
       have hsort:Cer.sort (· ≤ ·)=List.replicate (C0.card - 1) 1:=by
         apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
           (pairwise_sort _ (· ≤ ·)) (List.pairwise_replicate.mpr (Or.inr (le_refl 1)))
         rw [← coe_eq_coe,sort_eq,hCer_rep];rfl
       rw [hsort];dsimp [_K];rw [List.take_replicate,min_eq_left (by clear * - hb_ge_f2;omega),
         List.sum_replicate,smul_eq_mul,mul_one]
     have hb0_ge:f+2≤ b0:=by
       have hCs:C0.sum=c_gl+(C0.card - 1):=by
         rw [hC0_sum_eq,hCgt_sum_eq,hCgt_card_eq,hCer_gt0,hCer_gt_sum0];clear * - hC3;omega
       clear * - hbal hB0_sum hCs hcgl_gt_a hcgl_le_c0 hb_ge_f2 hcgl_ge2;omega
     exact hS1.hno_star_k0 ⟨by rw [_p hcgl_mem];clear * - hb_ge_f2;omega,
       by rw [hmin_Cer];clear * - hb0_ge;omega⟩
   · have ha_eq_f1:B0.card=f+1:=by dsimp [f];clear * - hsum_card hb_ge_f2 ha_le hp4;omega
     have hmin_B0:_K (B0.sort (· ≤ ·)) (f+1)=f+1:=by
       have hlen:(B0.sort (· ≤ ·)).length=f+1:=by rw [length_sort,ha_eq_f1]
       conv_lhs => rw [← hlen]
       rw [_ch,_S,hB0_sum,ha_eq_f1]
     exact hS1.hno_star_kc0 ⟨by omega,by rw [hmin_B0];clear * - hcgl_gt_a ha_eq_f1;omega⟩
 · have hklo_pos:1≤ hS1.k_lo:=by omega
   have hklo_le_a1:hS1.k_lo≤ B0.card - 1:=by
     have h1:=le_trans hS1.hk_le hS1.hhi_le;have h2:_A f B0 C0 c_gl≤ (_u B0).card:=Nat.min_le_left _ _;rw [hBf_eq,card_replicate] at h2;clear * - h1 h2;omega
   have hklo_le_f:hS1.k_lo≤ f:=by
     have h1:=le_trans hS1.hk_le hS1.hhi_le;have h2:_A f B0 C0 c_gl≤ f - (1 - _r B0):=Nat.min_le_right _ _;clear * - h1 h2;omega
   have hlow:=hS1.hall_low hS1.k_lo (le_refl _) hS1.hk_le
   have hstep:=hS1.hk_lo_step (by rw [hlo1_0];exact hklo_pos)
   have hMC_eq : ∀ k,_g f B0 C0 c_gl k=_w (Cer.sort (· ≤ ·)) (f - k):=fun k => by
     dsimp [_g,Cer];rw [hrc0,zero_add,hCf_eq]
   have hMB_prev:_k B0 (hS1.k_lo - 1)=hS1.k_lo:=by
     rw [hMB_val (hS1.k_lo - 1) (by clear * - hklo_le_a1;omega)];clear * - hklo_pos;omega
   have hfk_ge_Cgt:Cer_gt.card≤ f - hS1.k_lo:=by
     by_contra hlt
     have hge1:=_aM hCer_pos (k:=f - hS1.k_lo) (by change f - hS1.k_lo≤ Cer_gt.card;clear * - hlt;omega)
     rw [hMC_eq] at hlow
     have h2k_ge_f:f≤ 2 * hS1.k_lo:=by clear * - hlow hge1 hklo_le_f;omega
     have hMC_prev_le:_g f B0 C0 c_gl (hS1.k_lo - 1) ≤
         C0.sum - c_gl - (C0.card - 1 - (f - hS1.k_lo+1)):=by
       rw [hMC_eq,show f - (hS1.k_lo - 1)=f - hS1.k_lo+1 by clear * - hklo_pos hklo_le_f;omega]
       set E:=Cer.sort (· ≤ ·)
       have hE_len:E.length=C0.card - 1:=by rw [length_sort,_p hcgl_mem]
       have hE_s:E.sum=C0.sum - c_gl:=by
         have h1:E.sum=(C0.erase c_gl).sum:=_S _;have h2:=congrArg Multiset.sum (cons_erase hcgl_mem);simp only [sum_cons] at h2;clear * - h1 h2;omega
       have hcomp:=_ab E (k:=E.length - (f - hS1.k_lo+1)) (Nat.sub_le _ _)
       rw [show E.length - (E.length - (f - hS1.k_lo+1))=f - hS1.k_lo+1 by
         rw [hE_len];clear * - hb_ge_f1 hklo_pos hf2;omega] at hcomp
       have hmin1:=_ci (L:=E) (fun y hy => hCer_pos y ((mem_sort (· ≤ ·)).mp hy))
         (k:=E.length - (f - hS1.k_lo+1)) (Nat.sub_le _ _)
       clear * - hcomp hmin1 hE_len hE_s;omega
     rw [hMB_prev] at hstep
     have hbad:c0+c_gl+(C0.card - B0.card)+2 * hS1.k_lo≤ f+2:=by
       have h1:b0+hS1.k_lo≤ C0.sum - c_gl - (C0.card - 1 - (f - hS1.k_lo+1)):=by
         clear * - hstep hMC_prev_le;omega
       have h2:c_gl≤ C0.sum:=le_sum_of_mem hcgl_mem
       have h3:C0.card - 1 - (f - hS1.k_lo+1)≤ C0.sum - c_gl:=by
         have h4:C0.card - 1≤ (C0.erase c_gl).sum:=by
           rw [← _p hcgl_mem];have:=_b hCer_pos;simpa using this
         have hce:=congrArg Multiset.sum (cons_erase hcgl_mem);simp only [sum_cons] at hce;clear * - h4 hce;omega
       clear * - h1 h2 h3 hbal hB0_sum hb_ge_f1 hklo_pos hklo_le_f ha_le;omega
     have hba:B0.card≤ C0.card:=by dsimp [f] at ha_le hb_ge_f1;clear * - ha_le hb_ge_f1;omega
     clear * - hbad h2k_ge_f hc0_pos hcgl_ge2 hcgl_le_c0 hba;omega
   have hMC_klo:_g f B0 C0 c_gl hS1.k_lo=Cer_gt.sum+(f - hS1.k_lo - Cer_gt.card):=by
     rw [hMC_eq]
     exact _ar hCer_pos hfk_ge_Cgt (by rw [_p hcgl_mem];clear * - hb_ge_f1;omega)
   have hMC_prev:_g f B0 C0 c_gl (hS1.k_lo - 1)=_g f B0 C0 c_gl hS1.k_lo+1:=by
     rw [hMC_eq,hMC_eq,show f - (hS1.k_lo - 1)=(f - hS1.k_lo)+1 by clear * - hklo_pos hklo_le_f;omega]
     exact _b7 hCer_pos hfk_ge_Cgt
       (by rw [_p hcgl_mem];clear * - hb_ge_f1 hklo_pos hf2;omega)
   have hCer_gt_ge2:2 * Cer_gt.card≤ Cer_gt.sum:=by
     have:=_b (s:=Cer_gt) (m:=2) (fun y hy => (Multiset.mem_filter.mp hy).2);clear * - this;omega
   have hlow_MC:Cer_gt.sum+(f - hS1.k_lo - Cer_gt.card)≤ f:=by rw [← hMC_klo];exact hlow.2.1
   have hCgt_le:Cgt.sum≤ c_gl+2 * hS1.k_lo:=by
     clear * - hCgt_sum_eq hlow_MC hCer_gt_ge2 hfk_ge_Cgt hklo_le_f;omega
   have hineq:c0+c_gl+(C0.card - B0.card)+2 * hS1.k_lo≤ f+2:=by
     rw [hMB_prev,hMC_prev,hMC_klo] at hstep
     have hba:B0.card≤ C0.card:=by dsimp [f] at ha_le hb_ge_f1;clear * - ha_le hb_ge_f1;omega
     have hCgt_c_le:Cgt.card≤ C0.card:=Multiset.card_le_card (Multiset.filter_le _ _);clear * - hstep hbal hB0_sum hC0_sum_eq hCgt_sum_eq hCgt_card_eq hfk_ge_Cgt hklo_le_f hba hCgt_c_le;omega
   have hba:B0.card≤ C0.card:=by dsimp [f] at ha_le hb_ge_f1;clear * - ha_le hb_ge_f1;omega
   clear * - hineq hCgt_le hCgt_gt hsum_card hcgl_le_c0 hcgl_ge2 hba;omega

private lemma _ce {M:Multiset ℕ} (hpos : ∀ x ∈ M,1≤ x) :
   M=M.filter (2≤ ·)+Multiset.replicate (M.count 1) 1 ∧
   M.card=(M.filter (2≤ ·)).card+M.count 1 ∧
   M.sum=(M.filter (2≤ ·)).sum+M.count 1:=by
 have h1:M=M.filter (2≤ ·)+Multiset.replicate (M.count 1) 1:=by
   have h:=congrArg (fun l:List ℕ => (l:Multiset ℕ)) (_a2 hpos);rw [sort_eq,← coe_add,sort_eq] at h;exact h.trans (add_comm _ _)
 refine ⟨h1,?_,?_⟩
 · have:=congrArg Multiset.card h1;simpa using this
 · have:=congrArg Multiset.sum h1;simpa using this

def H1 : Prop :=
 ∀ (d p q s w v : ℕ) (B C:Multiset ℕ),
   10≤ d→ 3≤ p→ p≤ q→ 2≤ s→ p+q+s=d →
   Branch d B→ Branch d C →
   4≤ B.card→ 4≤ C.card→ B.card+C.card=p+q →
   B.card+6≤ d→ C.card+6≤ d→ s+8≤ d →
   (B.card≤ s+2∨C.card≤ s+2) →
   (∀ x ∈ B,2≤ x)→ (∀ y ∈ C,2≤ y) →
   w ∈ B→ (∀ x ∈ B,x≤ w)→ v ∈ C→ (∀ y ∈ C,y≤ v) →
   3≤ v→ v≤ w →
   (w=3∨(2≤ ((B.erase w)+(C.erase v)).gcd∧p=3)) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z

def H2 : Prop :=
 ∀ (d p q s m r b0 c0 : ℕ) (B0 C0:Multiset ℕ),
   2≤ m→ r < m→ Nat.Coprime r m →
   4≤ p→ p≤ q→ p+q+s=d →
   (∀ x ∈ B0,2≤ x)→ (∀ y ∈ C0,2≤ y) →
   (∀ x ∈ B0,x≤ b0)→ (∀ y ∈ C0,y≤ c0) →
   c0≤ b0→ 3≤ B0.card→ 3≤ C0.card →
   (r+m * b0)+m * B0.sum=d→ (r+m * c0)+m * C0.sum=d →
   B0.card+C0.card+2=p+q→ (B0+C0).gcd=1 →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z

def H3 : Prop :=
 let sl (f b g : ℕ) (X Y:Multiset ℕ):Prop :=
   let rX:=if 1 ∈ X then 1 else 0;
   let rY:=1 - rX;
   let Xf:=if 1 ∈ X then X.erase 1 else X;
   let Yf:=if 1 ∈ X then Y.erase g else (Y.erase g).erase 1;
   let lo:=max (1 - rX) (f - Yf.card);
   let hi:=min Xf.card (f - (1 - rY));
   let mB k:=rX+((Xf.sort (· ≤ ·)).drop ((Xf.sort (· ≤ ·)).length - k)).sum;
   let mC k:=rY+((Yf.sort (· ≤ ·)).drop ((Yf.sort (· ≤ ·)).length - (f - k))).sum;
   ¬ (f+1≤ (Y.erase g).card∧(((Y.erase g).sort (· ≤ ·)).take (f+1)).sum≤ b - 1) ∧
   ¬ (f+1≤ X.card∧((X.sort (· ≤ ·)).take (f+1)).sum≤ g - 1) ∧
   ∃ kl kh,lo≤ kl∧kl≤ kh∧kh≤ hi ∧
     (lo < kl→ (mB (kl - 1) : ℤ) - (mC (kl - 1) : ℤ)≤ -(b : ℤ)) ∧
     (kh < hi→ (g : ℤ)≤ (mB (kh+1) : ℤ) - (mC (kh+1) : ℤ)) ∧
     ∀ k,kl≤ k→ k≤ kh →
       mB k≤ f∧mC k≤ f∧mB k+mC k≤ 2 * f - 1 ∧
       -(b : ℤ)+1≤ (mB k : ℤ) - (mC k : ℤ)∧(mB k : ℤ) - (mC k : ℤ)≤ (g : ℤ) - 1;
 ∀ (d p q s m r b0 c0 bg cg : ℕ) (B0 C0:Multiset ℕ),
   2≤ m→ r < m→ Nat.Coprime r m→ 4≤ p→ p≤ q→ p+q+s=d →
   (∀ x ∈ B0,1≤ x)→ (∀ y ∈ C0,1≤ y) →
   (∀ x ∈ B0,x≤ b0)→ (∀ y ∈ C0,y≤ c0) →
   1≤ b0→ 1≤ c0→ c0≤ b0→ 3≤ B0.card→ 3≤ C0.card →
   (r+m * b0)+m * B0.sum=d→ (r+m * c0)+m * C0.sum=d →
   B0.card+C0.card+2=p+q→ (1 ∈ B0∨1 ∈ C0)→ ¬ (B0=C0∧b0=c0) →
   B0.count 1 < p→ C0.count 1 < p →
   bg ∈ B0→ (∀ x ∈ B0,x≤ bg)→ 2≤ bg →
   cg ∈ C0→ (∀ y ∈ C0,y≤ cg)→ 2≤ cg →
   sl (p - 2) b0 cg B0 C0→ sl (p - 2) c0 bg C0 B0 →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z

theorem main :
   H1→ H2→ H3 →
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1:=by
 intro h1 h2 h3 d p q s w v B C hd10 hp3 hpq hs2 hpqs hB hC hB4 hC4 hcard hB6 hC6 hs8 hsb
   hB2 hC2 hwB hBmax hvC hCmax hv3 hvw hw_or
 rcases hw_or with hw3 | hm2
 · exact h1 d p q s w v B C hd10 hp3 hpq hs2 hpqs hB hC hB4 hC4 hcard hB6 hC6 hs8 hsb
     hB2 hC2 hwB hBmax hvC hCmax hv3 hvw (Or.inl hw3)
 by_cases hp3_eq:p=3
 · exact h1 d p q s w v B C hd10 hp3 hpq hs2 hpqs hB hC hB4 hC4 hcard hB6 hC6 hs8 hsb
     hB2 hC2 hwB hBmax hvC hCmax hv3 hvw (Or.inr ⟨hm2,hp3_eq⟩)
 have hp4:4≤ p:=by clear * - hp3 hp3_eq;omega
 rcases _cf hB hC hB4 hC4 hwB hBmax hvC hCmax hvw hm2 with
   ⟨B0,C0,r,b0,c0,hm,_hr1,hr,hcop,hc0_1,hcb,_hw_eq,_hv_eq,hB_eq,hC_eq,
    hB0_3,hC0_3,hB0_b,hC0_b,hBsum,hCsum,hgcd0⟩
 have hcard0:B0.card+C0.card+2=p+q:=by
   have ha:=congrArg Multiset.card hB_eq;have hb:=congrArg Multiset.card hC_eq;simp only [card_cons,card_map] at ha hb;clear * - hcard ha hb;omega
 have hB0_pos : ∀ x ∈ B0,1≤ x:=fun x hx => (hB0_b x hx).1;have hC0_pos : ∀ y ∈ C0,1≤ y:=fun y hy => (hC0_b y hy).1;have hB0_le : ∀ x ∈ B0,x≤ b0:=fun x hx => (hB0_b x hx).2;have hC0_le : ∀ y ∈ C0,y≤ c0:=fun y hy => (hC0_b y hy).2;have hb0_pos:1≤ b0:=le_trans hc0_1 hcb;set m:=((B.erase w)+(C.erase v)).gcd
 have hmain : ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=(r+m * b0)::ₘB0.map (m * ·) ∧
     fullCycleType z=(r+m * c0)::ₘC0.map (m * ·) ∧
     x * y * z=1∧Transitive x y z:=by
   by_cases h1_mem:1 ∈ B0∨1 ∈ C0
   · by_cases heq_bc:B0=C0∧b0=c0
     · rcases heq_bc with ⟨hBC,hbc⟩;subst hBC;subst hbc;exact _cu hm hr hcop hp4 hpq hpqs hB0_pos hB0_le hb0_pos hBsum hcard0
     by_cases hn1C:p≤ C0.count 1
     · exact _bC hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hb0_pos hc0_1 hB0_3
         hBsum hCsum hcard0 hn1C
     by_cases hn1B:p≤ B0.count 1
     · exact _a9 (_bC hm hr hcop hp4 hpqs hC0_pos hB0_pos hC0_le
         hc0_1 hb0_pos hC0_3 hCsum hBsum (by clear * - hcard0;omega) hn1B)
     have hn1B_lt:B0.count 1 < p:=by clear * - hn1B;omega
     have hn1C_lt:C0.count 1 < p:=by clear * - hn1C;omega
     by_cases hCgt_le:(C0.filter (2≤ ·)).sum≤ B0.count 1
     · exact _c8 hm hr hcop hp4 hpq hpqs hB0_pos hC0_pos hC0_le hb0_pos hc0_1 hcb
         hB0_3 hBsum hCsum hcard0 hn1C_lt hCgt_le
     have hCgt_gt:B0.count 1 < (C0.filter (2≤ ·)).sum:=by clear * - hCgt_le;omega
     have hCgt_ne:C0.filter (2≤ ·)≠ 0:=by
       intro h0;rw [h0,sum_zero] at hCgt_gt;omega
     have hC0_ne:C0≠ 0:=card_pos.mp (by clear * - hC0_3;omega)
     rcases _ad hC0_ne with ⟨c_gl,hcgl_mem,hcgl_max⟩
     have hcgl_ge2:2≤ c_gl:=by
       rcases exists_mem_of_ne_zero hCgt_ne with ⟨z,hz⟩;exact le_trans (Multiset.mem_filter.mp hz).2 (hcgl_max z (Multiset.mem_filter.mp hz).1)
     have hsum_card:2 * (p - 2)+2≤ B0.card+C0.card:=by clear * - hcard0 hpq hp4;omega
     by_cases hBgt0:B0.filter (2≤ ·)=0
     · have hB_cnt_eq:B0.count 1=B0.card:=by
         rcases _ce hB0_pos with ⟨_,hBc,_⟩;rw [hBgt0,card_zero,zero_add] at hBc;exact hBc.symm
       exact _cb hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hC0_le hc0_1 hcb hB0_3 hC0_3
         hBsum hCsum hcard0 hsum_card hcgl_mem hcgl_max hcgl_ge2 hBgt0
         (by clear * - hn1B_lt hB_cnt_eq;omega) (by rw [← hB_cnt_eq];exact hCgt_gt)
     have hB0_ne:B0≠ 0:=card_pos.mp (by clear * - hB0_3;omega)
     rcases _ad hB0_ne with ⟨b_gl,hbgl_mem,hbgl_max⟩
     have hbgl_ge2:2≤ b_gl:=by
       rcases exists_mem_of_ne_zero hBgt0 with ⟨x,hx⟩;exact le_trans (Multiset.mem_filter.mp hx).2 (hbgl_max x (Multiset.mem_filter.mp hx).1)
     rcases _bZ hm hr hcop hp4 hpqs hB0_pos hC0_pos hB0_le hc0_1 hcb hB0_3 hC0_3
       hBsum hCsum hcard0 hsum_card h1_mem hcgl_mem hcgl_max hcgl_ge2 (hC0_le c_gl hcgl_mem) with
       hreal1 | hS1_ne
     · exact hreal1
     rcases hS1_ne with ⟨hS1⟩
     rcases _cm hm hr hcop hp4 hpqs hB0_pos hC0_pos hC0_le hcb hB0_3 hC0_3
       hBsum hCsum hcard0 hsum_card h1_mem hbgl_mem hbgl_max hbgl_ge2 hcgl_mem hcgl_max hcgl_ge2 hS1 with
       hreal2 | hS2_ne
     · exact hreal2
     rcases hS2_ne with ⟨hS2⟩
     exact h3 d p q s m r b0 c0 b_gl c_gl B0 C0 hm hr hcop hp4 hpq hpqs
       hB0_pos hC0_pos hB0_le hC0_le hb0_pos hc0_1 hcb hB0_3 hC0_3 hBsum hCsum hcard0 h1_mem heq_bc
       hn1B_lt hn1C_lt hbgl_mem hbgl_max hbgl_ge2 hcgl_mem hcgl_max hcgl_ge2
       ⟨hS1.hno_star_k0,hS1.hno_star_kc0,hS1.k_lo,hS1.k_hi,hS1.hlo_le,hS1.hk_le,hS1.hhi_le,
         hS1.hk_lo_step,hS1.hk_hi_step,fun k hk1 hk2 =>
         ⟨(hS1.hall_low k hk1 hk2).1,(hS1.hall_low k hk1 hk2).2.1,(hS1.hall_low k hk1 hk2).2.2,
          (hS1.hdiff_in k hk1 hk2).1,(hS1.hdiff_in k hk1 hk2).2⟩⟩
       ⟨hS2.hno_star_k0,hS2.hno_star_kc0,hS2.k_lo,hS2.k_hi,hS2.hlo_le,hS2.hk_le,hS2.hhi_le,
         hS2.hk_lo_step,hS2.hk_hi_step,fun k hk1 hk2 =>
         ⟨(hS2.hall_low k hk1 hk2).1,(hS2.hall_low k hk1 hk2).2.1,(hS2.hall_low k hk1 hk2).2.2,
          (hS2.hdiff_in k hk1 hk2).1,(hS2.hdiff_in k hk1 hk2).2⟩⟩
   · have hB0_ge2 : ∀ x ∈ B0,2≤ x:=fun x hx => by
       have h1:=hB0_pos x hx;have hne:x≠ 1:=fun h => h1_mem (Or.inl (h ▸ hx));omega
     have hC0_ge2 : ∀ y ∈ C0,2≤ y:=fun y hy => by
       have h1:=hC0_pos y hy;have hne:y≠ 1:=fun h => h1_mem (Or.inr (h ▸ hy));omega
     exact h2 d p q s m r b0 c0 B0 C0 hm hr hcop hp4 hpq hpqs hB0_ge2 hC0_ge2 hB0_le hC0_le
       hcb hB0_3 hC0_3 hBsum hCsum hcard0 hgcd0
 rcases hmain with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩;exact ⟨x,y,z,hx,hy.trans hB_eq.symm,hz.trans hC_eq.symm,hxyz,htr⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
