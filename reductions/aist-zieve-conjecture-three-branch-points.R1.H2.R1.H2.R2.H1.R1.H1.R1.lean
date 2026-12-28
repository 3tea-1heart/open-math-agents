import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1 of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1
-- Credit: @pokemonlover1234
--
-- Unconditionally discharges the TWOS_ONES infinite family ((forall x in b, x <= 2) or
-- (forall y in c, y <= 2)) of the higher-genus branch H1 (2 <= h, 11 <= d, 7 + 2*h <= d,
-- r(a) = 2, 2 notin a, r(b), r(c) >= 2) in-place, and splits the remaining triples
-- (both b and c have a cycle >= 3) losslessly into three terminal leaves:
-- 1. TWOS_ONES: WLOG c = (2^k, 1^m) and b = B2 + (1^r) with sum_{x in B2} (x - 2) =
-- m + r + 2s + 4h (1 <= s, 1 <= h). Proves full-interval [2, cur - 2] HasR2Corners
-- coverage (with hpp = true for q <= 3 and hqq = true for cur - 3 <= q) by induction on
-- h + |B2|: base h = 1 via h2_twos_ones_interval; inductive step peels single cycles via
-- block_M2m_mrg (block_M2m lifted by add4_22, opW, opWB), zero-s genus blocks
-- ({4+4g1, 4+4g2}, {5+4g1, 3+4g2}, four 3+4g_i, four 5+4g_i via corners_glue_gap2_block),
-- and small odd pairs ({3, 3} via block_Mo1o2 or lifted s0_family_53), reducing any
-- irreducible terminal configuration (|B2| <= 5) directly to lifted s0_family_{6,44,53,3333}
-- using conjugation-based 4-dart handles (add4_22_{P,PQ,Q}, add22_22_{P,PQ,Q}) plus at most
-- one attached block_M2m_mrg(u = 2) or block_Mo1o2(3, 3).
-- 2. H1 (q = 3): 3 in a, both b and c have a cycle >= 3.
-- 3. H2 (q >= 4, general): 3 notin a, neither b nor c is ONE_1M, and not BOTH_SPREAD_1.
-- 4. H3 (q >= 4, ONE_1M or BOTH_SPREAD_1): 3 notin a, ONE_1M(b) or ONE_1M(c) or BOTH_SPREAD_1.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (coe_add coe_eq_coe coe_nil count_add count_eq_zero eq_replicate insert_eq_cons mem_add mem_coe mem_filter pairwise_sort replicate_add replicate_one replicate_zero singleton_add sort_eq sum_replicate)
open List (cons_append getElem_map getElem_range length_cons length_nil map_cons mem_append mem_cons mem_cons_of_mem mem_cons_self mem_map mem_toFinset ofFn ofFn_succ pairwise_cons sum_cons sum_nil)
open Finset (mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure)

private noncomputable def _J {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_J p a).card

private lemma _z {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _J p a↔p.SameCycle a x:=by
 classical
 simp [_J]

private lemma _ct {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _J p a :=
 _z.mpr (SameCycle.refl p a)

private lemma _aP {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_J p a=_J p b:=by
 ext x
 simp only [_z];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bb {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_J p a) (_J p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_z.mp ha).trans (_z.mp hb).symm)

private lemma _bS {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_J p a={a}:=by
 ext x
 simp only [_z,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ay {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_J p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_z,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _dw {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_ct p a⟩

private lemma _ak {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ay hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bS h]

private lemma _bg {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ay h]

private lemma _j {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_aP h]

private lemma _cs {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_J p⁻¹ a=_J p a:=by
   ext x
   simp only [_z]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _b1 {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _t {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _C {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _P {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _x {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _R {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_C p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_C p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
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
       exact _P h1
   exact _P (by rw [hstep a n hr,hn])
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
       exact (_P h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_t p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _P (by rw [hstep b n hr,hn])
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

private lemma _aF {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_P rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _P hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _P (by rw [hpow n,hn])

private lemma _r {α : Type*} [Fintype α] [DecidableEq α]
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
   (_R p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_R p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _w {α : Type*} [Fintype α] [DecidableEq α]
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
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aF p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _d5 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_J (swap a b * p) a=_J p a ∪ _J p b:=by
   ext x
   simp only [_z,mem_union];exact _R p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bb hab)]

private lemma _O {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_J (p * swap a b) a=_J p a ∪ _J p b:=by
   ext x
   simp only [_z,mem_union];exact _r p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bb hab)]

private lemma _d1 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_J (swap a b * p) x=_J p x:=by
   ext y
   simp only [_z];exact _aF p ha hb
 simp [oL,horb]

private lemma _K {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_J (p * swap a b) x=_J p x:=by
   ext y
   simp only [_z];exact _w p ha hb
 simp [oL,horb]

private def _n {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _E {m : ℕ} (p:Perm (Fin m)):_n p 0=0:=rfl

private lemma _k {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _n p i.succ=(p i).succ:=rfl

private lemma _du {m : ℕ} (p:Perm (Fin m)):(_n p)⁻¹ = _n p⁻¹ := rfl

private lemma _cW {m : ℕ}:_n (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bY {m : ℕ} (p q:Perm (Fin m)):_n (p * q)=_n p * _n q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _dr {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _n (p ^ k)=(_n p) ^ k:=by
 induction k with
 | zero => exact _cW
 | succ k ih => rw [pow_succ,pow_succ,_bY,ih]

private lemma _q {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_n p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _dr,_k] at hk;exact _P (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _P (by rw [← _dr,_k,hk])

private lemma _i {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_n p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_E p);exact Fin.succ_ne_zero i this.symm

private lemma _V {m : ℕ} (p:Perm (Fin m)):oL (_n p) 0=1 :=
 (_ak (_n p) 0).mpr (_E p)

private lemma _A {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_n p) i.succ=oL p i:=by
 have hbij:_J (_n p) i.succ=(_J p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_z,_i]
   · simp only [_z,mem_image,_q,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _df {m : ℕ} (p:Perm (Fin m)) :
   (_n p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_n p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_E]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_k]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _d {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_n p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_n p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_k]
 have hqu:q u.succ=0:=by simp [q,t,_E]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_k]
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

private def _D {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _T {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _D p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_D]

private lemma _bk {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _D p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_D]

private lemma _d7 {d₁ d₂ : ℕ} :
   _D (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_D]

private lemma _cG {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _D (p₁ * q₁) (p₂ * q₂)=_D p₁ p₂ * _D q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_D]

private lemma _d6 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_D p₁ p₂)⁻¹ = _D p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _cG,mul_inv_cancel,mul_inv_cancel,_d7])).symm

private lemma _bC {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_D p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_T,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _d6,_T,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _ck {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_D p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_bk,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _d6,_bk,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _U {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_D p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bC] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bC p₁ p₂ k a⟩

private lemma _af {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_D p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_ck] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_ck p₁ p₂ k a⟩

private lemma _p {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_D p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_bC] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _at {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_D p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_J (_D p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_J p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_z,mem_image,_U];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_z,mem_image];constructor
     · intro hsc;exact absurd hsc (_p p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _au {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_D p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_J (_D p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_J p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_z,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_p p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_z,mem_image,_af];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _ax {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _cK {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma:m≤ a
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _cj {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _g {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private lemma _a1 {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _a5 {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _aS {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _L {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _cS {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_a5,hx],by rw [_a5,hz],
   by rw [_a5,hy],?_,?_⟩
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

private lemma _aM {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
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
 have horb_q:_J q a=_J p a ∪ _J p b:=by
   ext x
   simp only [_z,mem_union];exact _R p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_R p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _ay hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bb hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_R p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_R p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_R p hab (p x)).mp h with h1 | h2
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_ak p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_bg hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_b1 q;have hple:=_b1 p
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

private lemma _H {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_a1];exact _aM p hab

private lemma _a0 {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_n p)=fullCycleType p+{1}:=by
 have hle:=_b1 p;simp only [fullCycleType,_df]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,replicate_one,add_assoc]

private lemma _X {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_dw p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_ak,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_ax];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_ak p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _bg hu_ne];exact ho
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
       rw [_bg hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _be {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _X];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _bN {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_X p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _aw {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_D p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_X,_X,_X]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_D p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_at]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_au]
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

private lemma _aY {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_n x * ty;let y':=_n y * t;let z':=_n z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_n y * t=ty * _n y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_E,_k]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_E,_k]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_k,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_n x * ty * (_n y * t) * _n z:=rfl
     _=_n x * ty * (ty * _n y) * _n z:=by rw [hty_conj]
     _=_n x * (ty * ty) * _n y * _n z:=by group
     _=_n x * _n y * _n z:=by simp [ty]
     _=_n (x * y * z):=by rw [← _bY,← _bY]
     _=1:=by rw [hxyz,_cW]
 have htr':Transitive x' y' z':=by
   rw [_aS hmul];have htr_yz:=(_aS hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_k]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_E,_k]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_k]⟩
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
       rw [← h',_C g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_n x).SameCycle (y u).succ 0:=_i x (y u);have hny : ¬ (_n y).SameCycle u.succ 0:=_i y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_H (_n x) hnx;rw [_a0,_A,_V] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_H (_n y) hny;rw [_a0,_A,_V] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_a0 z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_r (_n y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _j hy_sc0,_O (_n y) hny,_A,_V]
 have hoL_z0:oL z' 0=1:=_V z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_n y).SameCycle u.succ e.succ:=fun h =>
     hne ((_q y u e).mp h)
   have h2 : ¬ (_n y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _i y e h.symm
   refine ⟨by rw [_K (_n y) h1 h2,_A],fun hsc => ?_⟩
   rcases (_r (_n y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_n y).SameCycle u.succ e.succ:=(_q y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_r (_n y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_O (_n y) hny,_A,_V,
     _j hse]
 · intro e;exact ⟨_A z e,fun f => _q z e f⟩

private lemma _dv {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _n x * t;let y':=t * _n y;let z':=_n z * t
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
   calc x' * y' * z'=t * _n x * (t * t) * _n y * _n z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_n x * _n y * _n z) * t:=by simp [t,mul_assoc]
     _=t * _n (x * y * z) * t:=by rw [← _bY,← _bY]
     _=1:=by rw [hxyz,_cW,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_aS hmul];have htr_yz:=(_aS hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_E]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_k,_E,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_k,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_E,_k]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_k]⟩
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
       rw [← h',_C g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_n y).SameCycle u.succ 0:=_i y u;have hnz : ¬ (_n z).SameCycle u.succ 0:=_i z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _n x * t⁻¹ by rw [← htinv],_a1,_a0]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_aM (_n y) hny;rw [_a0,_A,_V] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_H (_n z) hnz;rw [_a0,_A,_V] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_n y).SameCycle u.succ e.succ:=fun h =>
     hne ((_q y u e).mp h)
   have h2 : ¬ (_n y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _i y e h.symm
   refine ⟨by rw [_d1 (_n y) h1 h2,_A],fun hsc => ?_⟩
   rcases (_R (_n y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_n y).SameCycle u.succ e.succ:=(_q y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_R (_n y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_d5 (_n y) hny,_A,_V,
     _j hse]
 · intro e hne
   have h1 : ¬ (_n z).SameCycle u.succ e.succ:=fun h =>
     hne ((_q z u e).mp h)
   have h2 : ¬ (_n z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _i z e h.symm
   refine ⟨by rw [_K (_n z) h1 h2,_A],fun hsc => ?_⟩
   rcases (_r (_n z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_n z).SameCycle u.succ e.succ:=(_q z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_r (_n z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_O (_n z) hnz,_A,_V,
     _j hse]

private def _bi {d : ℕ} (y z:Perm (Fin d)):List Bool→ Perm (Fin d)
 | [] => 1
 | false :: ps => y * _bi y z ps
 | true :: ps => z * _bi y z ps

private def _cB {d : ℕ} (y z:Perm (Fin d)):List Bool→ Fin d→ Fin d
 | [],v => v
 | false :: ps,v => y (_cB y z ps v)
 | true :: ps,v => z (_cB y z ps v)

private lemma _bp {d : ℕ} (y z:Perm (Fin d)) (ps:List Bool) (v:Fin d) :
   _bi y z ps v=_cB y z ps v:=by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [_bi,_cB,ih]

private lemma _cN {d : ℕ} (y z:Perm (Fin d)) (ps:List Bool) :
   _bi y z ps ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
 induction ps with
 | nil => exact Subgroup.one_mem _
 | cons b ps ih =>
   cases b
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih

private lemma _aA {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 have hle:=_b1 p;simp only [fullCycleType,Multiset.sum_add,sum_replicate,smul_eq_mul,mul_one];omega

private lemma _cX {d : ℕ} (p:Perm (Fin d)) : ∀ m ∈ fullCycleType p,0 < m:=by
 intro m hm;simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,rfl⟩
 · have:=two_le_of_mem_cycleType h;omega
 · omega

private lemma _s {d : ℕ} [NeZero d] {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1)
   (hreach : ∀ v:Fin d,∃ ps:List Bool,_cB x y ps 0=v) :
   Transitive x y z:=by
 rw [_L hxyz];intro i j;rcases hreach i with ⟨pi,hpi⟩;rcases hreach j with ⟨pj,hpj⟩
 refine ⟨_bi x y pj * (_bi x y pi)⁻¹,
   Subgroup.mul_mem _ (_cN x y pj) (Subgroup.inv_mem _ (_cN x y pi)),?_⟩
 rw [Perm.mul_apply]
 have hi:(_bi x y pi)⁻¹ i=0:=by
   rw [← hpi,← _bp,_C]
 rw [hi,_bp,hpj]

private lemma _c8 {α : Type*} [Fintype α] [DecidableEq α] (p q:Perm α) (a : α) :
   oL (q * p * q⁻¹) (q a)=oL p a:=by
 unfold oL
 have himg:_J (q * p * q⁻¹) (q a)=(_J p a).map q.toEmbedding:=by
   ext y
   simp only [_z,Finset.mem_map,Equiv.coe_toEmbedding];constructor
   · rintro ⟨m,hm⟩
     refine ⟨q⁻¹ y,⟨m,?_⟩,q.apply_symm_apply y⟩;rw [conj_zpow] at hm;have h1:=congrArg (fun x => q⁻¹ x) hm;simpa [Perm.mul_apply] using h1
   · rintro ⟨z,⟨m,hm⟩,rfl⟩
     exact ⟨m,by rw [conj_zpow];simp [Perm.mul_apply,hm]⟩
 rw [himg,Finset.card_map]

private lemma _Z {α : Type*} (p q:Perm α) (a b : α) :
   (q * p * q⁻¹).SameCycle (q a) (q b)↔p.SameCycle a b:=by
 constructor
 · rintro ⟨m,hm⟩
   refine ⟨m,?_⟩;rw [conj_zpow] at hm;have h1:=congrArg (fun x => q⁻¹ x) hm;simpa [Perm.mul_apply] using h1
 · rintro ⟨m,hm⟩
   exact ⟨m,by rw [conj_zpow];simp [Perm.mul_apply,hm]⟩

private lemma _aC {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   _J (p * swap a b) a=_J p a ∪ _J p b:=by
 ext x
 simp only [_z,mem_union];exact _r p hab x

private lemma _aD {α : Type*} {p:Perm α} {a b : α}
   (ha:p a=a) (hne:a≠ b) : ¬ p.SameCycle a b:=by
 rintro ⟨m,hm⟩
 have hfix : ∀ n : ℤ,(p ^ n) a=a:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih => rw [zpow_add_one,Perm.mul_apply,ha,ih]
   | pred n ih =>
     rw [zpow_sub_one,Perm.mul_apply];have hinv:p⁻¹ a=a:=p.symm_apply_eq.mpr ha.symm;rw [hinv,ih]
 exact hne ((hfix m).symm.trans hm)

private lemma _cA {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (hab:p a=b) (hba:p b=a) :
   _J p a={a,b}:=by
 ext v
 simp only [_z,Finset.mem_insert,Finset.mem_singleton];constructor
 · rintro ⟨m,rfl⟩
   have h2 : ∀ n : ℤ,(p ^ n) a=a∨(p ^ n) a=b:=by
     intro n
     induction n using Int.induction_on with
     | zero => exact Or.inl rfl
     | succ n ih =>
       rw [add_comm,zpow_add,zpow_one,Perm.mul_apply]
       rcases ih with h | h <;> rw [h]
       · exact Or.inr hab
       · exact Or.inl hba
     | pred n ih =>
       rw [sub_eq_neg_add,zpow_add,zpow_neg_one,Perm.mul_apply]
       rcases ih with h | h <;> rw [h]
       · exact Or.inr (p.symm_apply_eq.mpr hba.symm)
       · exact Or.inl (p.symm_apply_eq.mpr hab.symm)
   exact h2 m
 · rintro (rfl | rfl)
   · exact ⟨0,rfl⟩
   · exact ⟨1,by simp [hab]⟩

private lemma _aT {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p=(Finset.univ.image (_J p)).val.map Finset.card:=by
 ext k
 by_cases hk:k=0
 · subst hk
   have h1:(fullCycleType p).count 0=0 :=
     count_eq_zero.mpr (fun h => Nat.ne_of_gt (_cX p 0 h) rfl)
   have h2:((Finset.univ.image (_J p)).val.map Finset.card).count 0=0:=by
     rw [count_eq_zero,Multiset.mem_map]
     rintro ⟨S,hS,hcard⟩
     rw [Finset.mem_val,mem_image] at hS;rcases hS with ⟨a,_,rfl⟩;exact Nat.ne_of_gt (_dw p a) hcard
   rw [h1,h2]
 · have hkpos:0 < k:=Nat.pos_of_ne_zero hk;apply Nat.eq_of_mul_eq_mul_left hkpos;rw [_X p k,_ax];set O:=(Finset.univ.image (_J p)).filter (fun S => S.card=k)
   have hcard_eq :
       (Multiset.filter (fun a => a.card=k) (Finset.univ.image (_J p)).val).card=O.card :=
     congrArg Multiset.card (Finset.filter_val (fun S:Finset (Fin d) => S.card=k) _).symm
   rw [hcard_eq]
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=O.biUnion id:=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,id_eq,O,
       mem_image]
     constructor
     · intro hu;exact ⟨_J p u,⟨⟨u,rfl⟩,hu⟩,_ct p u⟩
     · rintro ⟨S,⟨⟨a,rfl⟩,hS⟩,hu⟩
       rw [← hS];exact (_j (_z.mp hu)).symm
   have hdisj:(O:Set (Finset (Fin d))).PairwiseDisjoint id:=by
     intro S1 hS1 S2 hS2 hne
     simp only [Finset.mem_coe,O,Finset.mem_filter,mem_image,mem_univ,
       true_and] at hS1 hS2
     rcases hS1 with ⟨⟨a,rfl⟩,_⟩;rcases hS2 with ⟨⟨b,rfl⟩,_⟩;exact _bb (fun hsc => hne (_aP hsc))
   rw [hbi,Finset.card_biUnion hdisj]
   have hsum : ∑ S ∈ O,(id S).card = ∑ _S ∈ O,k:=by
     refine Finset.sum_congr rfl fun S hS => ?_;simp only [O,Finset.mem_filter] at hS;exact hS.2
   rw [hsum,Finset.sum_const,smul_eq_mul,mul_comm]

private lemma _dn {G:Type*} [Group G] {a b c:G} (h:a * b * c=1) :
   a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹)=1:=by
 have h1:a⁻¹ * c⁻¹ * b⁻¹ = 1:=by
   have hbc:b * c=a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
   have h2:b * c * a=1:=by rw [hbc,inv_mul_cancel]
   have h3:(b * c * a)⁻¹ = 1:=by rw [h2,inv_one]
   simpa [mul_inv_rev,mul_assoc] using h3
 calc a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹)=a⁻¹ * c⁻¹ * b⁻¹ := by group
   _=1:=h1

private def _b (d p q : ℕ) (b c:Multiset ℕ) (hpp hqq hpq:Bool):Prop :=
 ∃ (x y z:Perm (Fin d)) (g₁ g₂ : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate (d - p - q) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL x g₁ = p∧oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
   (hpp=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₁ (y u)) ∧
   (hqq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₂ u∧x.SameCycle g₂ (y u)) ∧
   (hpq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₂ (y u))

private lemma _c5 {d p q : ℕ} {b c:Multiset ℕ} {hpp hqq hpq:Bool}
   (h:_b d p q b c hpp hqq hpq) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate (d - p - q) 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,_,hxyz,htr,hfx,hfy,hfz,_⟩;exact ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩

private lemma _a {d d' p p' q q' : ℕ} {b b' c c':Multiset ℕ}
   {hpp hqq hpq:Bool} (hd:d=d') (hp:p=p') (hq:q=q')
   (hb:b=b') (hc:c=c') (h:_b d p q b c hpp hqq hpq) :
   _b d' p' q' b' c' hpp hqq hpq:=by
 subst hd;subst hp;subst hq;subst hb;subst hc;exact h

private lemma _f {d p q : ℕ} {b c:Multiset ℕ} {hpp hqq hpq:Bool}
   (h:_b d p q b c hpp hqq hpq) :
   _b d q p b c hqq hpp hpq:=by
 rcases h with ⟨x,y,z,g₁,g₂,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,h1,h2,h3⟩;have hxyz':x⁻¹ * y⁻¹ * (y * z⁻¹ * y⁻¹)=1:=_dn hxyz
 have htr':Transitive x⁻¹ y⁻¹ (y * z⁻¹ * y⁻¹):=by
   rw [_L hxyz'];rw [_L hxyz] at htr
   have hle:Subgroup.closure ({x,y}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;rcases hs with hs | hs
     · rw [hs,← inv_inv x];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [hs,← inv_inv y];exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hle hg,hgi⟩
 have hfx':fullCycleType x⁻¹ = q::ₘp::ₘMultiset.replicate (d - q - p) 1:=by
   rw [_a5,hfx,Multiset.cons_swap,show d - q - p=d - p - q by omega]
 have hfy':fullCycleType y⁻¹ = b:=by rw [_a5,hfy]
 have hfz':fullCycleType (y * z⁻¹ * y⁻¹)=c:=by rw [_a1,_a5,hfz]
 refine ⟨x⁻¹,y⁻¹,y * z⁻¹ * y⁻¹,g₂,g₁,hxyz',htr',hfx',hfy',hfz',
   by rw [_cs];exact hg₂,by rw [_cs];exact hg₁,
   fun hc => hns ((_x x g₂ g₁).mp hc).symm,?_,?_,?_⟩
 · intro hq';rcases h2 hq' with ⟨u,hne,hu1,hu2⟩
   refine ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₂ (y u)).mpr hu2,
     by rw [_C];exact (_x x g₂ u).mpr hu1⟩
 · intro hp';rcases h1 hp' with ⟨u,hne,hu1,hu2⟩
   refine ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₁ (y u)).mpr hu2,
     by rw [_C];exact (_x x g₁ u).mpr hu1⟩
 · intro hpq';rcases h3 hpq' with ⟨u,hne,hu1,hu2⟩
   refine ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₂ (y u)).mpr hu2,
     by rw [_C];exact (_x x g₁ u).mpr hu1⟩

private lemma _aQ {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {s t i j : α} (hst : ¬ p.SameCycle s t) (hij:p.SameCycle i j) :
   (p * swap s t).SameCycle i j:=by
 by_cases hs:p.SameCycle s i
 · exact ((_r p hst i).mpr (Or.inl hs)).symm.trans
     ((_r p hst j).mpr (Or.inl (hs.trans hij)))
 · by_cases ht:p.SameCycle t i
   · exact ((_r p hst i).mpr (Or.inr ht)).symm.trans
       ((_r p hst j).mpr (Or.inr (ht.trans hij)))
   · exact (_w p hs ht).mpr hij

private lemma _bL {d m : ℕ}
   {x y z:Perm (Fin d)} {x₀ y₀ z₀ : Perm (Fin m)}
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hxyz₀ : x₀ * y₀ * z₀ = 1) (htr₀ : Transitive x₀ y₀ z₀)
   (u:Fin d) (hu:y u≠ u)
   (a₀ : Fin m) (ha₀ : y₀ a₀ ≠ a₀) (hnx₀ : ¬ x₀.SameCycle a₀ (y₀ a₀)) :
   let u':Fin (d+m):=finSumFinEquiv (Sum.inl u);let v':Fin (d+m):=finSumFinEquiv (Sum.inl (y u));let a:Fin (d+m):=finSumFinEquiv (Sum.inr a₀);let b:Fin (d+m):=finSumFinEquiv (Sum.inr (y₀ a₀));let x':=swap u' a * _D x x₀ * swap v' b;let y':=_D y y₀;let z':=swap u' a * _D z z₀ * swap u' a
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType y'=fullCycleType y+fullCycleType y₀ ∧
   fullCycleType z'=fullCycleType z+fullCycleType z₀ ∧
   (∀ w₁ w₂ : Fin d,x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔
     x.SameCycle w₁ w₂) ∧
   (∀ w:Fin d,oL x' (finSumFinEquiv (Sum.inl w)) =
     oL (_D x x₀ * swap u' a * swap v' b) (finSumFinEquiv (Sum.inl w))) ∧
   fullCycleType x'=fullCycleType (_D x x₀ * swap u' a * swap v' b):=by
 intro u' v' a b x' y' z'
 have huv':u'≠ v':=fun h => hu (by
   have:=finSumFinEquiv.injective h;simp only [Sum.inl.injEq] at this;exact this.symm)
 have hab:a≠ b:=fun h => ha₀ (by
   have:=finSumFinEquiv.injective h;simp only [Sum.inr.injEq] at this;exact this.symm)
 have hua:u'≠ a:=fun h => by have:=finSumFinEquiv.injective h;simp at this
 have hub:u'≠ b:=fun h => by have:=finSumFinEquiv.injective h;simp at this
 have hva:v'≠ a:=fun h => by have:=finSumFinEquiv.injective h;simp at this
 have hcomm:swap v' b * swap u' a=swap u' a * swap v' b :=
   Equiv.Perm.Disjoint.commute (by
     rw [Equiv.Perm.disjoint_iff_eq_or_eq];intro w
     by_cases h1:w=v'
     · subst h1;right;exact swap_apply_of_ne_of_ne huv'.symm hva
     · by_cases h2:w=b
       · subst h2;right;exact swap_apply_of_ne_of_ne hub.symm hab.symm
       · left;exact swap_apply_of_ne_of_ne h1 h2)
 have hy_conj:swap v' b * y'=y' * swap u' a:=by
   apply Equiv.ext;intro w;obtain ⟨w,rfl⟩:=finSumFinEquiv.surjective w
   cases w with
   | inl i =>
     simp only [Perm.mul_apply,y',_T]
     by_cases hi:i=u
     · subst hi;change swap v' b v'=_D y y₀ (swap u' a u');rw [swap_apply_left,swap_apply_left];exact (_bk y y₀ a₀).symm
     · have hne_u:finSumFinEquiv (Sum.inl i)≠ u':=fun h => hi (by
         have:=finSumFinEquiv.injective h;simp only [Sum.inl.injEq] at this;exact this)
       have hne_a:finSumFinEquiv (Sum.inl i)≠ a:=fun h => by
         have:=finSumFinEquiv.injective h;simp at this
       have hne_v:finSumFinEquiv (Sum.inl (y i))≠ v':=fun h => hi (y.injective (by
         have:=finSumFinEquiv.injective h;simp only [Sum.inl.injEq] at this;exact this))
       have hne_b:finSumFinEquiv (Sum.inl (y i))≠ b:=fun h => by
         have:=finSumFinEquiv.injective h;simp at this
       rw [swap_apply_of_ne_of_ne hne_v hne_b,swap_apply_of_ne_of_ne hne_u hne_a,_T]
   | inr j =>
     simp only [Perm.mul_apply,y',_bk]
     by_cases hj:j=a₀
     · subst hj;change swap v' b b=_D y y₀ (swap u' a a);rw [swap_apply_right,swap_apply_right];exact (_T y y₀ u).symm
     · have hne_a:finSumFinEquiv (Sum.inr j)≠ a:=fun h => hj (by
         have:=finSumFinEquiv.injective h;simp only [Sum.inr.injEq] at this;exact this)
       have hne_u:finSumFinEquiv (Sum.inr j)≠ u':=fun h => by
         have:=finSumFinEquiv.injective h;simp at this
       have hne_b:finSumFinEquiv (Sum.inr (y₀ j))≠ b:=fun h => hj (y₀.injective (by
         have:=finSumFinEquiv.injective h;simp only [Sum.inr.injEq] at this;exact this))
       have hne_v:finSumFinEquiv (Sum.inr (y₀ j))≠ v':=fun h => by
         have:=finSumFinEquiv.injective h;simp at this
       rw [swap_apply_of_ne_of_ne hne_v hne_b,swap_apply_of_ne_of_ne hne_u hne_a,_bk]
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'
       = swap u' a * _D x x₀ * (swap v' b * y') * (swap u' a * _D z z₀ * swap u' a):=by
         dsimp only [x',z'];group
     _=swap u' a * _D x x₀ * (y' * swap u' a) * (swap u' a * _D z z₀ * swap u' a):=by
         rw [hy_conj]
     _=swap u' a * _D x x₀ * y' * (swap u' a * swap u' a) * _D z z₀ * swap u' a:=by
         group
     _=swap u' a * (_D x x₀ * _D y y₀ * _D z z₀) * swap u' a:=by
         rw [swap_mul_self,mul_one];dsimp only [y'];group
     _=swap u' a * _D (x * y * z) (x₀ * y₀ * z₀) * swap u' a:=by
         rw [_cG,_cG]
     _=1:=by rw [hxyz,hxyz₀,_d7,mul_one,swap_mul_self]
 set X0:=_D x x₀;set X1:=X0 * swap u' a;set X2:=X1 * swap v' b
 have hx'_conj:x'=swap u' a * X2 * (swap u' a)⁻¹ := by
   simp only [x',X2,X1,X0,swap_inv]
   calc swap u' a * _D x x₀ * swap v' b
       = swap u' a * _D x x₀ * swap v' b * (swap u' a * swap u' a):=by
         rw [swap_mul_self,mul_one]
     _=swap u' a * _D x x₀ * (swap v' b * swap u' a) * swap u' a:=by group
     _=swap u' a * (_D x x₀ * swap u' a * swap v' b) * swap u' a:=by
         rw [hcomm];group
 have hns_ua : ¬ X0.SameCycle u' a:=_p x x₀ u a₀;have hnb_u : ¬ X0.SameCycle u' b:=_p x x₀ u (y₀ a₀);have hnb_a : ¬ X0.SameCycle a b:=fun h => hnx₀ ((_af x x₀ a₀ (y₀ a₀)).mp h)
 have hns_X1_vb : ¬ X1.SameCycle v' b:=by
   intro hsc;have hsc0:=(_w X0 hnb_u hnb_a (y:=v')).mp hsc.symm;exact _p x x₀ (y u) (y₀ a₀) hsc0.symm
 have hsc_X2_ua:X2.SameCycle u' a :=
   _aQ X1 hns_X1_vb ((_r X0 hns_ua a).mpr (Or.inr (Perm.SameCycle.refl _ a)))
 have hsc_X2_inl : ∀ w₁ w₂ : Fin d,
     X2.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂))↔x.SameCycle w₁ w₂ := by
   intro w₁ w₂
   have hX1_inl : ∀ i j:Fin d,
       X1.SameCycle (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))↔x.SameCycle i j:=by
     intro i j
     by_cases hi:X0.SameCycle u' (finSumFinEquiv (Sum.inl i))
     · have hi1:X1.SameCycle u' (finSumFinEquiv (Sum.inl i)) :=
         (_r X0 hns_ua _).mpr (Or.inl hi)
       constructor
       · intro h;rcases (_r X0 hns_ua _).mp (hi1.trans h) with hj | hja
         · exact ((_U x x₀ u i).mp hi).symm.trans ((_U x x₀ u j).mp hj)
         · exact False.elim (_p x x₀ j a₀ hja.symm)
       · intro hij;exact hi1.symm.trans ((_r X0 hns_ua _).mpr (Or.inl (hi.trans ((_U x x₀ i j).mpr hij))))
     · have hna : ¬ X0.SameCycle a (finSumFinEquiv (Sum.inl i)) :=
         fun h => _p x x₀ i a₀ h.symm
       rw [_w X0 hi hna,_U]
   by_cases hv:X1.SameCycle v' (finSumFinEquiv (Sum.inl w₁))
   · have hv2:X2.SameCycle v' (finSumFinEquiv (Sum.inl w₁)) :=
       (_r X1 hns_X1_vb _).mpr (Or.inl hv)
     constructor
     · intro h;rcases (_r X1 hns_X1_vb _).mp (hv2.trans h) with h2 | h2b
       · exact ((hX1_inl (y u) w₁).mp hv).symm.trans ((hX1_inl (y u) w₂).mp h2)
       · exact False.elim (_p x x₀ w₂ (y₀ a₀)
           ((_w X0 hnb_u hnb_a).mp h2b).symm)
     · intro h12;exact hv2.symm.trans ((_r X1 hns_X1_vb _).mpr (Or.inl (hv.trans ((hX1_inl w₁ w₂).mpr h12))))
   · have hnb : ¬ X1.SameCycle b (finSumFinEquiv (Sum.inl w₁)):=fun h =>
       _p x x₀ w₁ (y₀ a₀) ((_w X0 hnb_u hnb_a).mp h).symm
     rw [_w X1 hv hnb,hX1_inl]
 have hconj_iff : ∀ p q:Fin (d+m),x'.SameCycle p q↔X2.SameCycle (swap u' a p) (swap u' a q):=by
   intro p q;rw [hx'_conj];simpa only [swap_apply_self] using _Z X2 (swap u' a) (swap u' a p) (swap u' a q)
 have hrew_inl : ∀ w:Fin d,
     X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inl w))) (finSumFinEquiv (Sum.inl w)):=by
   intro w
   by_cases hw:w=u
   · subst hw;change X2.SameCycle (swap u' a u') u';rw [swap_apply_left];exact hsc_X2_ua.symm
   · have h1:finSumFinEquiv (Sum.inl w)≠ u':=fun h => hw (by
       have:=finSumFinEquiv.injective h;simp only [Sum.inl.injEq] at this;exact this)
     have h2:finSumFinEquiv (Sum.inl w)≠ a:=fun h => by
       have:=finSumFinEquiv.injective h;simp at this
     rw [swap_apply_of_ne_of_ne h1 h2]
 have hrew_inr : ∀ w:Fin m,
     X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inr w))) (finSumFinEquiv (Sum.inr w)):=by
   intro w
   by_cases hw:w=a₀
   · subst hw;change X2.SameCycle (swap u' a a) a;rw [swap_apply_right];exact hsc_X2_ua
   · have h1:finSumFinEquiv (Sum.inr w)≠ u':=fun h => by
       have:=finSumFinEquiv.injective h;simp at this
     have h2:finSumFinEquiv (Sum.inr w)≠ a:=fun h => hw (by
       have:=finSumFinEquiv.injective h;simp only [Sum.inr.injEq] at this;exact this)
     rw [swap_apply_of_ne_of_ne h1 h2]
 have hsc_inl : ∀ w₁ w₂ : Fin d,
     x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂))↔x.SameCycle w₁ w₂ := by
   intro w₁ w₂;rw [hconj_iff];constructor
   · intro h;exact (hsc_X2_inl w₁ w₂).mp ((hrew_inl w₁).symm.trans (h.trans (hrew_inl w₂)))
   · intro h;exact (hrew_inl w₁).trans (((hsc_X2_inl w₁ w₂).mpr h).trans (hrew_inl w₂).symm)
 have hoL_inl : ∀ w:Fin d,
     oL x' (finSumFinEquiv (Sum.inl w))=oL X2 (finSumFinEquiv (Sum.inl w)):=by
   intro w;have h1:=_c8 X2 (swap u' a) (swap u' a (finSumFinEquiv (Sum.inl w)));rw [swap_apply_self,← hx'_conj] at h1;rw [h1];exact _j (hrew_inl w)
 have htr':Transitive x' y' z':=by
   rw [_L hxyz'];set H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d+m))))
   have hxH:x' ∈ H:=subset_closure (by simp)
   have hyH:y' ∈ H:=subset_closure (by simp)
   have hpow_x : ∀ (p q:Fin (d+m)),x'.SameCycle p q→ ∃ g ∈ H,g p=q:=by
     rintro p q ⟨k,rfl⟩;exact ⟨x' ^ k,H.zpow_mem hxH k,rfl⟩
   have hreach_inl : ∀ i:Fin d,∃ g ∈ H,g u'=finSumFinEquiv (Sum.inl i):=by
     have hsub : ∀ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),
         ∀ i:Fin d,∃ h ∈ H,h (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (g i)):=by
       intro g hg;refine closure_induction ?_ ?_ ?_ ?_ hg
       · intro s hs i;rcases hs with hs | hs
         · rw [hs];exact hpow_x _ _ ((hsc_inl i (x i)).mpr ⟨1,by simp⟩)
         · rw [hs];exact ⟨y',hyH,_T y y₀ i⟩
       · intro i;exact ⟨1,H.one_mem,rfl⟩
       · intro g₁ g₂ _ _ ih1 ih2 i;rcases ih2 i with ⟨h2,hh2,eh2⟩;rcases ih1 (g₂ i) with ⟨h1,hh1,eh1⟩
         exact ⟨h1 * h2,H.mul_mem hh1 hh2,by simp only [Perm.mul_apply,eh2,eh1]⟩
       · intro g₁ _ ih i;rcases ih (g₁⁻¹ i) with ⟨h1,hh1,eh1⟩
         exact ⟨h1⁻¹,H.inv_mem hh1,by
           have e:h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i)))=finSumFinEquiv (Sum.inl i):=by
             rw [eh1,_t]
           calc h1⁻¹ (finSumFinEquiv (Sum.inl i))
               = h1⁻¹ (h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i)))):=by rw [e]
             _=finSumFinEquiv (Sum.inl (g₁⁻¹ i)):=_C h1 _⟩
     intro i;rw [_L hxyz] at htr;rcases htr u i with ⟨g,hg,rfl⟩;exact hsub g hg u
   have hreach_inr : ∀ j:Fin m,∃ g ∈ H,g a=finSumFinEquiv (Sum.inr j):=by
     have hsc_inr_imp : ∀ j₁ j₂ : Fin m,x₀.SameCycle j₁ j₂ →
         x'.SameCycle (finSumFinEquiv (Sum.inr j₁)) (finSumFinEquiv (Sum.inr j₂)):=by
       intro j₁ j₂ hj;rw [hconj_iff];have h0:=(_af x x₀ j₁ j₂).mpr hj;have h2:=_aQ X1 hns_X1_vb (_aQ X0 hns_ua h0);exact (hrew_inr j₁).trans (h2.trans (hrew_inr j₂).symm)
     have hsub : ∀ g ∈ Subgroup.closure ({x₀,y₀}:Set (Perm (Fin m))),
         ∀ j:Fin m,∃ h ∈ H,h (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (g j)):=by
       intro g hg;refine closure_induction ?_ ?_ ?_ ?_ hg
       · intro s hs j;rcases hs with hs | hs
         · rw [hs];exact hpow_x _ _ (hsc_inr_imp j (x₀ j) ⟨1,by simp⟩)
         · rw [hs];exact ⟨y',hyH,_bk y y₀ j⟩
       · intro j;exact ⟨1,H.one_mem,rfl⟩
       · intro g₁ g₂ _ _ ih1 ih2 j;rcases ih2 j with ⟨h2,hh2,eh2⟩;rcases ih1 (g₂ j) with ⟨h1,hh1,eh1⟩
         exact ⟨h1 * h2,H.mul_mem hh1 hh2,by simp only [Perm.mul_apply,eh2,eh1]⟩
       · intro g₁ _ ih j;rcases ih (g₁⁻¹ j) with ⟨h1,hh1,eh1⟩
         exact ⟨h1⁻¹,H.inv_mem hh1,by
           have e:h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j)))=finSumFinEquiv (Sum.inr j):=by
             rw [eh1,_t]
           calc h1⁻¹ (finSumFinEquiv (Sum.inr j))
               = h1⁻¹ (h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j)))):=by rw [e]
             _=finSumFinEquiv (Sum.inr (g₁⁻¹ j)):=_C h1 _⟩
     intro j;rw [_L hxyz₀] at htr₀;rcases htr₀ a₀ j with ⟨g,hg,rfl⟩;exact hsub g hg a₀
   have hua_x' : ∃ g ∈ H,g u'=a :=
     hpow_x u' a ((hconj_iff u' a).mpr (by rw [swap_apply_left,swap_apply_right];exact hsc_X2_ua.symm))
   have hfrom_u' : ∀ w:Fin (d+m),∃ g ∈ H,g u'=w:=by
     intro w;obtain ⟨w,rfl⟩:=finSumFinEquiv.surjective w
     cases w with
     | inl i => exact hreach_inl i
     | inr j =>
       rcases hua_x' with ⟨g1,hg1,eg1⟩;rcases hreach_inr j with ⟨g2,hg2,eg2⟩
       exact ⟨g2 * g1,H.mul_mem hg2 hg1,by simp only [Perm.mul_apply,eg1,eg2]⟩
   intro p q;rcases hfrom_u' p with ⟨g1,hg1,eg1⟩;rcases hfrom_u' q with ⟨g2,hg2,eg2⟩
   exact ⟨g2 * g1⁻¹,H.mul_mem hg2 (H.inv_mem hg1),by
     simp only [Perm.mul_apply];rw [← eg1,_C,eg2]⟩
 exact ⟨hxyz',htr',_aw y y₀,
   by rw [show z'=swap u' a * _D z z₀ * (swap u' a)⁻¹ by simp [z'],
     _a1,_aw],
   hsc_inl,hoL_inl,by rw [hx'_conj,_a1]⟩

private lemma _h {d m p q r₁ r₂ : ℕ}
   {b c b₀ c₀ : Multiset ℕ} {hpp hqq:Bool}
   (hbase:_b d p q b c hpp hqq true)
   (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
     fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀)=r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
   _b (d+m) (p+r₁) (q+r₂) (b+b₀) (c+c₀) hpp hqq true:=by
 rcases hbase with ⟨x,y,z,g₁,g₂,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,h1,h2,h3⟩;rcases h3 rfl with ⟨u,hu,hu1,hu2⟩;rcases hblk with ⟨x₀,y₀,z₀,a₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,ha₀,hr₁,hr₂,hnx₀⟩
 have hpq:p+q≤ d:=by
   have h:=_aA x;rw [hfx] at h;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h;omega
 have hr:r₁ + r₂ ≤ m:=by
   have h:=_aA x₀;rw [hfx₀] at h;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h;omega
 rcases _bL hxyz htr hxyz₀ htr₀ u hu a₀ ha₀ hnx₀ with
   ⟨hxyz',htr',hfy',hfz',hsc_inl,hoL_inl,hfx'_eq⟩
 set u':Fin (d+m):=finSumFinEquiv (Sum.inl u);set v':Fin (d+m):=finSumFinEquiv (Sum.inl (y u));set a:Fin (d+m):=finSumFinEquiv (Sum.inr a₀);set b':Fin (d+m):=finSumFinEquiv (Sum.inr (y₀ a₀));set X0:=_D x x₀;set X1:=X0 * swap u' a;set X2:=X1 * swap v' b';have hns_ua : ¬ X0.SameCycle u' a:=_p x x₀ u a₀;have hnv_u : ¬ X0.SameCycle u' v':=fun h => hns (hu1.trans (((_U x x₀ u (y u)).mp h).trans hu2.symm));have hnv_a : ¬ X0.SameCycle a v':=fun h => _p x x₀ (y u) a₀ h.symm;have hnb_u : ¬ X0.SameCycle u' b':=_p x x₀ u (y₀ a₀);have hnb_a : ¬ X0.SameCycle a b':=fun h => hnx₀ ((_af x x₀ a₀ (y₀ a₀)).mp h)
 have hns_X1_vb : ¬ X1.SameCycle v' b':=fun h =>
   _p x x₀ (y u) (y₀ a₀) ((_w X0 hnb_u hnb_a).mp h.symm).symm
 have hou:oL x u=p:=(_j hu1).symm.trans hg₁;have hov:oL x (y u)=q:=(_j hu2).symm.trans hg₂
 have hX1_v:oL X1 v'=q:=by rw [_K X0 hnv_u hnv_a,_at,hov]
 have hX1_b:oL X1 b'=r₂ := by rw [_K X0 hnb_u hnb_a,_au,hr₂]
 have hX1_u:oL X1 u'=p+r₁ := by rw [_O X0 hns_ua,_at,_au,hou,hr₁]
 have hX1_nuv : ¬ X1.SameCycle v' u':=fun h =>
   hnv_u ((_w X0 hnv_u hnv_a).mp h).symm
 have hX1_nbu : ¬ X1.SameCycle b' u':=fun h =>
   hnb_u ((_w X0 hnb_u hnb_a).mp h).symm
 have hfx1:=_H X0 hns_ua;rw [_aw,_at,_au,hou,hr₁,hfx,hfx₀] at hfx1;have hfx2:=_H X1 hns_X1_vb;rw [hX1_v,hX1_b] at hfx2
 have hfx':fullCycleType (swap u' a * _D x x₀ * swap v' b') =
     (p+r₁)::ₘ(q+r₂)::ₘMultiset.replicate (d+m - (p+r₁) - (q+r₂)) 1:=by
   rw [hfx'_eq]
   have hrep:Multiset.replicate (d - p - q) 1+Multiset.replicate (m - r₁ - r₂) 1 =
       Multiset.replicate (d+m - (p+r₁) - (q+r₂)) 1:=by
     rw [← replicate_add];congr 1;clear * - hpq hr;omega
   have hpair1:({p,r₁}:Multiset ℕ)={p}+{r₁}:=rfl;have hpair2:({q,r₂}:Multiset ℕ)={q}+{r₂}:=rfl;rw [hpair1] at hfx1;rw [hpair2] at hfx2
   have hsum:fullCycleType X2+{p}+{r₁}+{q}+{r₂} =
       ((p+r₁)::ₘ(q+r₂)::ₘMultiset.replicate (d+m - (p+r₁) - (q+r₂)) 1) +
       {p}+{r₁}+{q}+{r₂}:=by
     calc fullCycleType X2+{p}+{r₁}+{q}+{r₂}
         = (fullCycleType X2+{q}+{r₂})+({p}+{r₁}):=by abel
       _=(fullCycleType X1+{q+r₂})+({p}+{r₁}):=by
           rw [show fullCycleType X2+{q}+{r₂}=fullCycleType X2+({q}+{r₂}) by abel,hfx2]
       _=(fullCycleType X1+({p}+{r₁}))+{q+r₂}:=by abel
       _=(p::ₘq::ₘMultiset.replicate (d - p - q) 1 +
           (r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1)+{p+r₁})+{q+r₂}:=by rw [hfx1]
       _=((p+r₁)::ₘ(q+r₂)::ₘ(Multiset.replicate (d - p - q) 1 +
           Multiset.replicate (m - r₁ - r₂) 1))+{p}+{r₁}+{q}+{r₂}:=by
           simp only [← singleton_add];abel
       _=_:=by rw [hrep]
   exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hsum)))
 have hoL_g1:oL (swap u' a * _D x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₁))=p+r₁ := by
   rw [_j ((hsc_inl g₁ u).mpr hu1),hoL_inl u];rw [_K X1 hX1_nuv hX1_nbu,hX1_u]
 have hoL_g2:oL (swap u' a * _D x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₂))=q+r₂ := by
   rw [_j ((hsc_inl g₂ (y u)).mpr hu2),hoL_inl (y u)];rw [_O X1 hns_X1_vb,hX1_v,hX1_b]
 refine ⟨_,_,_,finSumFinEquiv (Sum.inl g₁),finSumFinEquiv (Sum.inl g₂),
   hxyz',htr',hfx',by rw [hfy',hfy,hfy₀],by rw [hfz',hfz,hfz₀],
   hoL_g1,hoL_g2,fun hc => hns ((hsc_inl g₁ g₂).mp hc),?_,?_,?_⟩
 · intro hp';rcases h1 hp' with ⟨w,hw,hw1,hw2⟩
   refine ⟨finSumFinEquiv (Sum.inl w),fun heq => hw (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₁ w).mpr hw1,by rw [_T];exact (hsc_inl g₁ (y w)).mpr hw2⟩
 · intro hq';rcases h2 hq' with ⟨w,hw,hw1,hw2⟩
   refine ⟨finSumFinEquiv (Sum.inl w),fun heq => hw (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₂ w).mpr hw1,by rw [_T];exact (hsc_inl g₂ (y w)).mpr hw2⟩
 · intro _
   refine ⟨u',fun heq => hu (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₁ u).mpr hu1,by rw [_T];exact (hsc_inl g₂ (y u)).mpr hu2⟩

private lemma _B {d m p q r₁ r₂ : ℕ}
   {b c b₀ c₀ : Multiset ℕ} {hqq hpq:Bool}
   (hbase:_b d p q b c true hqq hpq)
   (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
     fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀)=r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
   _b (d+m) (p+r₁ + r₂) q (b+b₀) (c+c₀) true hqq hpq:=by
 rcases hbase with ⟨x,y,z,g₁,g₂,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,h1,h2,h3⟩;rcases h1 rfl with ⟨u,hu,hu1,hu2⟩;rcases hblk with ⟨x₀,y₀,z₀,a₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,ha₀,hr₁,hr₂,hnx₀⟩
 have hpq_le:p+q≤ d:=by
   have h:=_aA x;rw [hfx] at h;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h;omega
 have hr:r₁ + r₂ ≤ m:=by
   have h:=_aA x₀;rw [hfx₀] at h;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h;omega
 rcases _bL hxyz htr hxyz₀ htr₀ u hu a₀ ha₀ hnx₀ with
   ⟨hxyz',htr',hfy',hfz',hsc_inl,hoL_inl,hfx'_eq⟩
 set u':Fin (d+m):=finSumFinEquiv (Sum.inl u);set v':Fin (d+m):=finSumFinEquiv (Sum.inl (y u));set a:Fin (d+m):=finSumFinEquiv (Sum.inr a₀);set b':Fin (d+m):=finSumFinEquiv (Sum.inr (y₀ a₀));set X0:=_D x x₀;set X1:=X0 * swap u' a;set X2:=X1 * swap v' b';have hns_ua : ¬ X0.SameCycle u' a:=_p x x₀ u a₀;have hnb_u : ¬ X0.SameCycle u' b':=_p x x₀ u (y₀ a₀);have hnb_a : ¬ X0.SameCycle a b':=fun h => hnx₀ ((_af x x₀ a₀ (y₀ a₀)).mp h)
 have hns_X1_vb : ¬ X1.SameCycle v' b':=fun h =>
   _p x x₀ (y u) (y₀ a₀) ((_w X0 hnb_u hnb_a).mp h.symm).symm
 have hou:oL x u=p:=(_j hu1).symm.trans hg₁;have hsc_uv:X0.SameCycle u' v':=(_U x x₀ u (y u)).mpr (hu1.symm.trans hu2);have hX1_uv:X1.SameCycle u' v':=(_r X0 hns_ua v').mpr (Or.inl hsc_uv)
 have hX1_v:oL X1 v'=p+r₁ := by
   rw [← _j hX1_uv,_O X0 hns_ua,_at,_au,hou,hr₁]
 have hX1_b:oL X1 b'=r₂ := by rw [_K X0 hnb_u hnb_a,_au,hr₂]
 have hng2_u : ¬ X0.SameCycle u' (finSumFinEquiv (Sum.inl g₂)):=fun h =>
   hns (hu1.trans ((_U x x₀ u g₂).mp h))
 have hng2_a : ¬ X0.SameCycle a (finSumFinEquiv (Sum.inl g₂)):=fun h =>
   _p x x₀ g₂ a₀ h.symm
 have hX1_ng2_v : ¬ X1.SameCycle v' (finSumFinEquiv (Sum.inl g₂)):=fun h =>
   hng2_u ((_w X0 hng2_u hng2_a).mp (hX1_uv.trans h).symm).symm
 have hX1_ng2_b : ¬ X1.SameCycle b' (finSumFinEquiv (Sum.inl g₂)):=fun h =>
   _p x x₀ g₂ (y₀ a₀) ((_w X0 hnb_u hnb_a).mp h).symm
 have hfx1:=_H X0 hns_ua;rw [_aw,_at,_au,hou,hr₁,hfx,hfx₀] at hfx1;have hfx2:=_H X1 hns_X1_vb;rw [hX1_v,hX1_b] at hfx2
 have hfx':fullCycleType (swap u' a * _D x x₀ * swap v' b') =
     (p+r₁ + r₂)::ₘq::ₘMultiset.replicate (d+m - (p+r₁ + r₂) - q) 1:=by
   rw [hfx'_eq]
   have hrep:Multiset.replicate (d - p - q) 1+Multiset.replicate (m - r₁ - r₂) 1 =
       Multiset.replicate (d+m - (p+r₁ + r₂) - q) 1:=by
     rw [← replicate_add];congr 1;clear * - hpq_le hr;omega
   have hpair1:({p,r₁}:Multiset ℕ)={p}+{r₁}:=rfl;have hpair2:({p+r₁,r₂}:Multiset ℕ)={p+r₁}+{r₂}:=rfl;rw [hpair1] at hfx1;rw [hpair2] at hfx2
   have hsum:fullCycleType X2+{p+r₁}+{r₂}+{p}+{r₁} =
       ((p+r₁ + r₂)::ₘq::ₘMultiset.replicate (d+m - (p+r₁ + r₂) - q) 1) +
       {p+r₁}+{r₂}+{p}+{r₁}:=by
     calc fullCycleType X2+{p+r₁}+{r₂}+{p}+{r₁}
         = (fullCycleType X2+({p+r₁}+{r₂}))+({p}+{r₁}):=by abel
       _=(fullCycleType X1+{p+r₁ + r₂})+({p}+{r₁}):=by rw [hfx2]
       _=(fullCycleType X1+({p}+{r₁}))+{p+r₁ + r₂}:=by abel
       _=(p::ₘq::ₘMultiset.replicate (d - p - q) 1 +
           (r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1)+{p+r₁})+{p+r₁ + r₂}:=by rw [hfx1]
       _=((p+r₁ + r₂)::ₘq::ₘ(Multiset.replicate (d - p - q) 1 +
           Multiset.replicate (m - r₁ - r₂) 1))+{p+r₁}+{r₂}+{p}+{r₁}:=by
           simp only [← singleton_add];abel
       _=_:=by rw [hrep]
   exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hsum)))
 have hoL_g1:oL (swap u' a * _D x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₁))=p+r₁ + r₂ := by
   rw [_j ((hsc_inl g₁ (y u)).mpr hu2),hoL_inl (y u)];rw [_O X1 hns_X1_vb,hX1_v,hX1_b]
 have hoL_g2:oL (swap u' a * _D x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₂))=q:=by
   rw [hoL_inl g₂,_K X1 hX1_ng2_v hX1_ng2_b,
     _K X0 hng2_u hng2_a,_at,hg₂]
 refine ⟨_,_,_,finSumFinEquiv (Sum.inl g₁),finSumFinEquiv (Sum.inl g₂),
   hxyz',htr',hfx',by rw [hfy',hfy,hfy₀],by rw [hfz',hfz,hfz₀],
   hoL_g1,hoL_g2,fun hc => hns ((hsc_inl g₁ g₂).mp hc),?_,?_,?_⟩
 · intro _
   refine ⟨u',fun heq => hu (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₁ u).mpr hu1,by rw [_T];exact (hsc_inl g₁ (y u)).mpr hu2⟩
 · intro hq';rcases h2 hq' with ⟨w,hw,hw1,hw2⟩
   refine ⟨finSumFinEquiv (Sum.inl w),fun heq => hw (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₂ w).mpr hw1,by rw [_T];exact (hsc_inl g₂ (y w)).mpr hw2⟩
 · intro hpq';rcases h3 hpq' with ⟨w,hw,hw1,hw2⟩
   refine ⟨finSumFinEquiv (Sum.inl w),fun heq => hw (by
     rw [_T] at heq;have:=finSumFinEquiv.injective heq;simpa using this),
     (hsc_inl g₁ w).mpr hw1,by rw [_T];exact (hsc_inl g₂ (y w)).mpr hw2⟩

private lemma _Q {d m p q r₁ r₂ : ℕ}
   {b c b₀ c₀ : Multiset ℕ} {hpp hpq:Bool}
   (hbase:_b d p q b c hpp true hpq)
   (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
     fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀)=r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
   _b (d+m) p (q+r₁ + r₂) (b+b₀) (c+c₀) hpp true hpq :=
 _f (_B (_f hbase) hblk)

private lemma _e {d : ℕ} (p:Perm (Fin d)) (cs:List (List (Fin d)))
   (hstep : ∀ c ∈ cs,c≠ [] ∧ ∀ i:Fin c.length,
     p (c.get i)=c.get ⟨(i.val+1) % c.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)
   (hnodup:cs.flatten.Nodup) (hlen:cs.flatten.length=d) :
   fullCycleType p=(cs.map List.length:Multiset ℕ) ∧
   (∀ c ∈ cs,∀ a ∈ c,oL p a=c.length) ∧
   (∀ c ∈ cs,∀ a b:Fin d,a ∈ c→ b ∈ c→ p.SameCycle a b) ∧
   (∀ c₁ c₂ : List (Fin d),c₁ ∈ cs→ c₂ ∈ cs→ c₁ ≠ c₂ →
     ∀ a b:Fin d,a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b):=by
 have hmem_flat : ∀ a:Fin d,a ∈ cs.flatten:=by
   intro a
   have hcard:cs.flatten.toFinset.card=d:=by
     rw [List.toFinset_card_of_nodup hnodup,hlen]
   have huniv:cs.flatten.toFinset=Finset.univ :=
     Finset.eq_univ_of_card _ (by rw [hcard,Fintype.card_fin])
   exact mem_toFinset.mp (huniv ▸ mem_univ a)
 have hc_nodup : ∀ c ∈ cs,c.Nodup:=fun c hc =>
   (List.nodup_flatten.mp hnodup).1 c hc
 have hpow : ∀ c ∈ cs,∀ (i:Fin c.length) (k : ℕ),
     (p ^ k) (c.get i)=c.get ⟨(i.val+k) % c.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩:=by
   intro c hc i k;have hpos:0 < c.length:=Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0)
   induction k with
   | zero =>
     simp only [pow_zero,Perm.coe_one,id_eq,Nat.add_zero]
     congr 1;exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
   | succ k ih =>
     rw [pow_succ',Perm.mul_apply,ih,(hstep c hc).2]
     congr 1;exact Fin.ext (by
       dsimp only
       rw [Nat.add_mod ((i.val+k) % c.length),Nat.mod_mod,← Nat.add_mod,Nat.add_assoc])
 have hsc_in : ∀ c ∈ cs,∀ a b:Fin d,a ∈ c→ b ∈ c→ p.SameCycle a b:=by
   intro c hc a b ha hb;rcases List.mem_iff_get.mp ha with ⟨ia,rfl⟩;rcases List.mem_iff_get.mp hb with ⟨ib,rfl⟩;refine ⟨((ib.val+c.length - ia.val) : ℕ),?_⟩;rw [zpow_natCast,hpow c hc ia]
   congr 1;apply Fin.ext;dsimp only
   have h1:ia.val+(ib.val+c.length - ia.val)=ib.val+c.length:=by omega
   rw [h1,Nat.add_mod_right,Nat.mod_eq_of_lt ib.isLt]
 have horb : ∀ c ∈ cs,∀ a ∈ c,_J p a=c.toFinset:=by
   intro c hc a ha;have hpos:0 < c.length:=Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0);refine Finset.ext fun b => ?_;simp only [_z,mem_toFinset];constructor
   · intro hsc;rcases hsc.exists_nat_pow_eq with ⟨k,rfl⟩;rcases List.mem_iff_get.mp ha with ⟨ia,rfl⟩;rw [hpow c hc ia k];exact List.get_mem _ _
   · intro hb;exact hsc_in c hc a b ha hb
 have hoL_c : ∀ c ∈ cs,∀ a ∈ c,oL p a=c.length:=by
   intro c hc a ha;rw [oL,horb c hc a ha,List.toFinset_card_of_nodup (hc_nodup c hc)]
 have hdisj : ∀ c₁ c₂ : List (Fin d),c₁ ∈ cs→ c₂ ∈ cs→ c₁ ≠ c₂ →
     ∀ a b:Fin d,a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b:=by
   intro c₁ c₂ hc1 hc2 hne a b ha hb hsc;have hb1:b ∈ c₁ := mem_toFinset.mp (horb c₁ hc1 a ha ▸ _z.mpr hsc);have hpw:=(List.nodup_flatten.mp hnodup).2
   have hdisj12:List.Disjoint c₁ c₂ := by
     rcases List.mem_iff_get.mp hc1 with ⟨i1,rfl⟩;rcases List.mem_iff_get.mp hc2 with ⟨i2,rfl⟩
     have hi:i1≠ i2:=fun h => hne (by rw [h])
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
     · exact List.pairwise_iff_get.mp hpw i1 i2 hlt
     · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt).symm
   exact hdisj12 hb1 hb
 have hfc:fullCycleType p=(cs.map List.length:Multiset ℕ):=by
   rw [_aT]
   have hnd_cs:cs.Nodup:=by
     rw [List.nodup_iff_injective_get];intro i1 i2 heq
     by_contra hne
     have hc1:cs.get i1 ∈ cs:=List.get_mem _ _;rcases List.exists_mem_of_ne_nil _ (hstep _ hc1).1 with ⟨a,ha⟩;have hpw:=(List.nodup_flatten.mp hnodup).2;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
     · exact (List.pairwise_iff_get.mp hpw i1 i2 hlt) ha (heq ▸ ha)
     · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt) (heq ▸ ha) ha
   have hnd_fs:(cs.map List.toFinset).Nodup:=by
     rw [List.nodup_map_iff_inj_on hnd_cs];intro c1 hc1 c2 hc2 heq
     by_contra hne
     rcases List.exists_mem_of_ne_nil _ (hstep c1 hc1).1 with ⟨a,ha⟩;have ha2:a ∈ c2:=mem_toFinset.mp (heq ▸ mem_toFinset.mpr ha);exact hdisj c1 c2 hc1 hc2 hne a a ha ha2 (Perm.SameCycle.refl p a)
   have himg:Finset.univ.image (_J p)=(cs.map List.toFinset).toFinset:=by
     refine Finset.ext fun S => ?_;simp only [mem_image,mem_univ,true_and,mem_toFinset,mem_map];constructor
     · rintro ⟨a,rfl⟩
       rcases List.mem_flatten.mp (hmem_flat a) with ⟨c,hc,ha⟩;exact ⟨c,hc,(horb c hc a ha).symm⟩
     · rintro ⟨c,hc,rfl⟩
       rcases List.exists_mem_of_ne_nil _ (hstep c hc).1 with ⟨a,ha⟩;exact ⟨a,horb c hc a ha⟩
   rw [himg,List.toFinset_val,List.dedup_eq_self.mpr hnd_fs,
     Multiset.map_coe,List.map_map]
   congr 1
   refine List.map_congr_left fun c hc => ?_;exact List.toFinset_card_of_nodup (hc_nodup c hc)
 exact ⟨hfc,hoL_c,hsc_in,hdisj⟩

private def _u (m a : ℕ) (ha1:1≤ a) (ham:a≤ m) (i:Fin (2 * m)):Fin (2 * m) :=
 if _:i.val < 2 * a - 2 then
   if i.val % 2=0 then ⟨i.val+1,by omega⟩ else ⟨i.val - 1,by omega⟩
 else if _:i.val=2 * a - 2 then ⟨2 * m - 1,by omega⟩
 else if _:i.val=2 * m - 1 then ⟨2 * a - 2,by omega⟩
 else
   if i.val % 2=1 then ⟨i.val+1,by omega⟩ else ⟨i.val - 1,by omega⟩

private lemma _b0 {m a : ℕ} (ha1:1≤ a) (ham:a≤ m) (i:Fin (2 * m)) :
   _u m a ha1 ham (_u m a ha1 ham i)=i:=by
 have hi:=i.isLt;apply Fin.ext
 by_cases h1:i.val < 2 * a - 2
 · by_cases hp:i.val % 2=0
   · have hstep:_u m a ha1 ham i=⟨i.val+1,by omega⟩:=by
       simp only [_u,dif_pos h1,if_pos hp]
     rw [hstep];simp only [_u,dif_pos (show i.val+1 < 2 * a - 2 by omega),
       if_neg (show (i.val+1) % 2≠ 0 by omega)];omega
   · have hstep:_u m a ha1 ham i=⟨i.val - 1,by omega⟩:=by
       simp only [_u,dif_pos h1,if_neg hp]
     rw [hstep];simp only [_u,dif_pos (show i.val - 1 < 2 * a - 2 by omega),
       if_pos (show (i.val - 1) % 2=0 by omega)];omega
 · by_cases h2:i.val=2 * a - 2
   · have hstep:_u m a ha1 ham i=⟨2 * m - 1,by omega⟩:=by
       simp only [_u,dif_neg h1,dif_pos h2]
     rw [hstep];dsimp only [_u]
     rw [dif_neg (show ¬ 2 * m - 1 < 2 * a - 2 by omega),
       dif_neg (show 2 * m - 1≠ 2 * a - 2 by omega),dif_pos rfl]
     dsimp only;omega
   · by_cases h3:i.val=2 * m - 1
     · have hstep:_u m a ha1 ham i=⟨2 * a - 2,by omega⟩:=by
         simp only [_u,dif_neg h1,dif_neg h2,dif_pos h3]
       rw [hstep];dsimp only [_u]
       rw [dif_neg (show ¬ 2 * a - 2 < 2 * a - 2 by omega),dif_pos rfl]
       dsimp only;omega
     · by_cases hp:i.val % 2=1
       · have hstep:_u m a ha1 ham i=⟨i.val+1,by omega⟩:=by
           simp only [_u,dif_neg h1,dif_neg h2,dif_neg h3,if_pos hp]
         rw [hstep];simp only [_u,dif_neg (show ¬ i.val+1 < 2 * a - 2 by omega),
           dif_neg (show i.val+1≠ 2 * a - 2 by omega),
           dif_neg (show i.val+1≠ 2 * m - 1 by omega),
           if_neg (show (i.val+1) % 2≠ 1 by omega)];omega
       · have hstep:_u m a ha1 ham i=⟨i.val - 1,by omega⟩:=by
           simp only [_u,dif_neg h1,dif_neg h2,dif_neg h3,if_neg hp]
         rw [hstep];simp only [_u,dif_neg (show ¬ i.val - 1 < 2 * a - 2 by omega),
           dif_neg (show i.val - 1≠ 2 * a - 2 by omega),
           dif_neg (show i.val - 1≠ 2 * m - 1 by omega),
           if_pos (show (i.val - 1) % 2=1 by omega)];omega

private lemma _cV {m a : ℕ} (ha1:1≤ a) (ham:a≤ m)
   (x₀ : Perm (Fin (2 * m)))
   (hx0 : ∀ i:Fin (2 * m),x₀ i=_u m a ha1 ham ⟨(i.val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩) :
   let n:=2 * m;let b:=m+1 - a
   let cA:List (Fin n):=(List.range a).map (fun k => ⟨2 * (a - 1 - k),by clear * - ha1 ham k;omega⟩)
   let cB:List (Fin n):=⟨2 * a - 1,by clear * - ha1 ham;omega⟩ ::
     (List.range (b - 1)).map (fun k => ⟨n - 1 - 2 * k,by clear * - ha1 ham k;omega⟩)
   let cF1:List (List (Fin n)):=(List.finRange (a - 1)).map (fun k => [⟨2 * k.val+1,by have:=k.isLt;clear * - ha1 ham this;omega⟩])
   let cF2:List (List (Fin n)):=(List.finRange (b - 1)).map (fun k => [⟨2 * a+2 * k.val,by have:=k.isLt;clear * - ha1 ham this;omega⟩])
   let cs:List (List (Fin n)):=cA :: cB :: (cF1 ++ cF2)
   ∀ c ∈ cs,c≠ [] ∧ ∀ i:Fin c.length,
     x₀ (c.get i)=c.get ⟨(i.val+1) % c.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩:=by
 intro n b cA cB cF1 cF2 cs c hc;simp only [cs,cF1,cF2,mem_cons,mem_append,mem_map,List.mem_finRange,true_and] at hc;rcases hc with rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
 · refine ⟨by simp [cA];omega,fun i => ?_⟩
   apply Fin.ext
   have hlenA:cA.length=a:=by simp [cA]
   rcases i with ⟨iv,hiv⟩;have hi:iv < a:=hlenA ▸ hiv;simp only [List.get_eq_getElem];rw [hx0]
   by_cases hlast:iv+1=a
   · have hmod:(iv+1) % cA.length=0:=by rw [hlenA,hlast,Nat.mod_self]
     have harg:(⟨((cA[iv]'hiv).val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
         ⟨2 * m - 1,by clear * - ha1 ham;omega⟩:=by
       apply Fin.ext;simp only [cA,getElem_map,getElem_range]
       rw [show 2 * (a - 1 - iv)=0 by clear * - hi hlast;omega,zero_add,
         Nat.mod_eq_of_lt (by clear * - ha1 ham;omega)]
     rw [harg];simp only [hmod,cA,getElem_map,getElem_range,_u]
     split_ifs <;> (dsimp only;omega)
   · have hmod:(iv+1) % cA.length=iv+1:=Nat.mod_eq_of_lt (by clear * - hlenA hi hlast;omega)
     have harg:(⟨((cA[iv]'hiv).val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
         ⟨2 * (a - 1 - iv) - 1,by clear * - ha1 ham hi hlast;omega⟩:=by
       apply Fin.ext;simp only [cA,getElem_map,getElem_range]
       rw [show 2 * (a - 1 - iv)+2 * m - 1=(2 * (a - 1 - iv) - 1)+2 * m by clear * - ha1 ham hi hlast;omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - ha1 ham hi hlast;omega)]
     rw [harg];simp only [hmod,cA,getElem_map,getElem_range,_u]
     split_ifs <;> (dsimp only;omega)
 · refine ⟨List.cons_ne_nil _ _,fun i => ?_⟩;apply Fin.ext
   have hlenB:cB.length=b:=by simp [cB];clear * - ha1 ham;omega
   rcases i with ⟨iv,hiv⟩;have hi:iv < b:=hlenB ▸ hiv;simp only [List.get_eq_getElem]
   cases iv with
   | zero =>
     rw [hx0]
     have harg:(⟨((cB[0]'hiv).val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
         ⟨2 * a - 2,by clear * - ha1 ham;omega⟩:=by
       apply Fin.ext;simp only [cB,List.getElem_cons_zero]
       rw [show 2 * a - 1+2 * m - 1=(2 * a - 2)+2 * m by clear * - ha1 ham;omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - ha1 ham;omega)]
     rw [harg]
     by_cases hb1:b=1
     · have hmod:(0+1) % cB.length=0:=by rw [hlenB,hb1]
       simp only [hmod,cB,List.getElem_cons_zero,_u]
       split_ifs <;> (dsimp only;omega)
     · have hmod:(0+1) % cB.length=1:=Nat.mod_eq_of_lt (by clear * - hlenB ha1 ham hb1;omega)
       simp only [hmod,cB,List.getElem_cons_succ,getElem_map,getElem_range,_u]
       split_ifs <;> (dsimp only;omega)
   | succ j =>
     rw [hx0]
     have harg:(⟨((cB[j+1]'hiv).val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
         ⟨2 * m - 2 - 2 * j,by clear * - ha1 ham hi;omega⟩:=by
       apply Fin.ext;simp only [cB,List.getElem_cons_succ,getElem_map,getElem_range]
       rw [show n - 1 - 2 * j+2 * m - 1=(2 * m - 2 - 2 * j)+2 * m by clear * - ha1 ham hi;omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - ha1 ham hi;omega)]
     rw [harg]
     by_cases hlast:j+2=b
     · have hmod:(j+1+1) % cB.length=0:=by rw [hlenB,hlast,Nat.mod_self]
       simp only [hmod,cB,List.getElem_cons_zero,_u]
       split_ifs <;> (dsimp only;omega)
     · have hmod:(j+1+1) % cB.length=j+2:=Nat.mod_eq_of_lt (by clear * - hlenB hi hlast;omega)
       simp only [hmod,cB,List.getElem_cons_succ,getElem_map,getElem_range,_u]
       split_ifs <;> (dsimp only;omega)
 · refine ⟨List.cons_ne_nil _ _,fun i => ?_⟩;have hk:=k.isLt
   have hi0:i.val=0:=by have h:i.val < 1:=i.isLt;omega
   apply Fin.ext;simp only [List.get_eq_getElem,hi0,List.length_singleton,Nat.mod_one,List.getElem_cons_zero];rw [hx0]
   have harg:(⟨(2 * k.val+1+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
       ⟨2 * k.val,by clear * - ha1 ham hk;omega⟩:=by
     apply Fin.ext;dsimp only
     rw [show 2 * k.val+1+2 * m - 1=(2 * k.val)+2 * m by clear * - ha1 ham hk;omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - ha1 ham hk;omega)]
   rw [harg];dsimp only [_u];split_ifs <;> (dsimp only;try omega)
 · refine ⟨List.cons_ne_nil _ _,fun i => ?_⟩;have hk:=k.isLt
   have hi0:i.val=0:=by have h:i.val < 1:=i.isLt;omega
   apply Fin.ext;simp only [List.get_eq_getElem,hi0,List.length_singleton,Nat.mod_one,List.getElem_cons_zero];rw [hx0]
   have harg:(⟨(2 * a+2 * k.val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩:Fin (2 * m)) =
       ⟨2 * a+2 * k.val - 1,by clear * - ha1 ham hk;omega⟩:=by
     apply Fin.ext;dsimp only
     rw [show 2 * a+2 * k.val+2 * m - 1=(2 * a+2 * k.val - 1)+2 * m by clear * - ha1 ham hk;omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by clear * - ha1 ham hk;omega)]
   rw [harg];dsimp only [_u];split_ifs <;> (dsimp only;try omega)

private lemma _cU {m a : ℕ} (ha1:1≤ a) (ham:a≤ m)
   (x₀ : Perm (Fin (2 * m)))
   (hx0 : ∀ i:Fin (2 * m),x₀ i=_u m a ha1 ham ⟨(i.val+2 * m - 1) % (2 * m),Nat.mod_lt _ (by omega)⟩) :
   fullCycleType x₀ = a::ₘ(m+1 - a)::ₘMultiset.replicate (m - 1) 1 ∧
   oL x₀ ⟨2 * a - 2,by omega⟩=a ∧
   oL x₀ ⟨2 * a - 1,by omega⟩=m+1 - a ∧
   ¬ x₀.SameCycle ⟨2 * a - 2,by omega⟩ ⟨2 * a - 1,by omega⟩:=by
 let n:=2 * m;let b:=m+1 - a
 let cA:List (Fin n):=(List.range a).map (fun k => ⟨2 * (a - 1 - k),by clear * - ha1 ham k;omega⟩)
 let cB:List (Fin n):=⟨2 * a - 1,by clear * - ha1 ham;omega⟩ ::
   (List.range (b - 1)).map (fun k => ⟨n - 1 - 2 * k,by clear * - ha1 ham k;omega⟩)
 let cF1:List (List (Fin n)):=(List.finRange (a - 1)).map (fun k => [⟨2 * k.val+1,by have:=k.isLt;clear * - ha1 ham this;omega⟩])
 let cF2:List (List (Fin n)):=(List.finRange (b - 1)).map (fun k => [⟨2 * a+2 * k.val,by have:=k.isLt;clear * - ha1 ham this;omega⟩])
 let cs:List (List (Fin n)):=cA :: cB :: (cF1 ++ cF2);have hstep:=_cV ha1 ham x₀ hx0
 have hflat_len:cs.flatten.length=n:=by
   have hA:cA.length=a:=by simp [cA]
   have hB:cB.length=b:=by simp [cB];clear * - ha1 ham;omega
   have h1:(cF1.map List.length).sum=a - 1:=by simp [cF1,List.map_map,Function.comp_def]
   have h2:(cF2.map List.length).sum=b - 1:=by simp [cF2,List.map_map,Function.comp_def]
   simp only [cs,List.flatten_cons,List.flatten_append,List.length_append,List.length_flatten];clear * - ha1 ham hA hB h1 h2;omega
 have hflat_mem : ∀ v:Fin n,v ∈ cs.flatten:=by
   intro v;have hv:=v.isLt
   simp only [cs,List.flatten_cons,List.flatten_append,mem_append,List.mem_flatten,
     cA,cB,cF1,cF2,mem_cons,mem_map,List.mem_range,List.mem_finRange,true_and]
   by_cases h1:v.val < 2 * a - 1
   · by_cases hev:v.val % 2=0
     · left;exact ⟨a - 1 - v.val / 2,by clear * - ha1 ham h1 hev;omega,Fin.ext (by dsimp only;clear * - ha1 ham h1 hev;omega)⟩
     · right;right;left
       exact ⟨[v],⟨⟨v.val / 2,by clear * - ha1 ham h1 hev;omega⟩,
         by congr 1;exact Fin.ext (by dsimp only;clear * - h1 hev;omega)⟩,
         List.mem_singleton_self v⟩
   · by_cases h2:v.val=2 * a - 1
     · right;left;left;exact Fin.ext h2
     · by_cases hod:v.val % 2=1
       · right;left;right
         exact ⟨(n - 1 - v.val) / 2,by clear * - ha1 ham h1 h2 hod hv;omega,
           Fin.ext (by dsimp only;clear * - ha1 ham h1 h2 hod hv;omega)⟩
       · right;right;right
         exact ⟨[v],⟨⟨(v.val - 2 * a) / 2,by clear * - ha1 ham h1 h2 hod hv;omega⟩,
           by congr 1;exact Fin.ext (by dsimp only;clear * - ha1 ham h1 h2 hod hv;omega)⟩,List.mem_singleton_self v⟩
 have hnodup:cs.flatten.Nodup:=by
   have huniv:cs.flatten.toFinset=Finset.univ:=Finset.eq_univ_iff_forall.mpr fun v => mem_toFinset.mpr (hflat_mem v)
   have hcard_dedup:cs.flatten.dedup.length=cs.flatten.toFinset.card:=by
     rw [← Multiset.coe_card,← List.toFinset_val];rfl
   have hlen_dedup:cs.flatten.dedup.length=cs.flatten.length:=by
     rw [hcard_dedup,huniv,Finset.card_univ,Fintype.card_fin,hflat_len]
   exact List.dedup_eq_self.mp ((List.dedup_sublist cs.flatten).eq_of_length hlen_dedup)
 rcases _e x₀ cs hstep hnodup hflat_len with ⟨hfc,hoL_c,_,hdisj⟩
 have hfx₀ : fullCycleType x₀ = a::ₘb::ₘMultiset.replicate (m - 1) 1:=by
   rw [hfc]
   have hmap:cs.map List.length=a :: b :: List.replicate (m - 1) 1:=by
     have hA:cA.length=a:=by simp [cA]
     have hB:cB.length=b:=by simp [cB];clear * - ha1 ham;omega
     have hf1:cF1.map List.length=List.replicate (a - 1) 1:=by
       apply List.eq_replicate_iff.mpr;refine ⟨by simp [cF1],fun x hx => ?_⟩
       simp only [cF1,mem_map] at hx;rcases hx with ⟨_,⟨_,_,rfl⟩,rfl⟩;rfl
     have hf2:cF2.map List.length=List.replicate (b - 1) 1:=by
       apply List.eq_replicate_iff.mpr;refine ⟨by simp [cF2],fun x hx => ?_⟩
       simp only [cF2,mem_map] at hx;rcases hx with ⟨_,⟨_,_,rfl⟩,rfl⟩;rfl
     simp only [cs,map_cons,List.map_append,hA,hB,hf1,hf2,← List.replicate_add]
     rw [show a - 1+(b - 1)=m - 1 by clear * - ha1 ham;omega]
   rw [hmap];rfl
 let a₀ : Fin n:=⟨2 * a - 2,by clear * - ha1 ham;omega⟩
 let b₀ : Fin n:=⟨2 * a - 1,by clear * - ha1 ham;omega⟩
 have ha₀_mem:a₀ ∈ cA:=by
   simp only [cA,mem_map,List.mem_range];exact ⟨0,by clear * - ha1;omega,Fin.ext (by dsimp only [a₀];clear * - ha1;omega)⟩
 have hb₀_mem:b₀ ∈ cB:=mem_cons_self
 have hcAB_ne:cA≠ cB:=fun heq => by
   have hmem:b₀ ∈ cA:=heq ▸ hb₀_mem;simp only [cA,b₀,mem_map,List.mem_range] at hmem;rcases hmem with ⟨k,_,hk⟩;have:=congrArg Fin.val hk;dsimp at this;clear * - this ha1;omega
 exact ⟨hfx₀,
   (hoL_c cA (by simp [cs]) a₀ ha₀_mem).trans (by simp [cA]),
   (hoL_c cB (by simp [cs]) b₀ hb₀_mem).trans (by simp [cB];clear * - ha1 ham;omega),
   hdisj cA cB (by simp [cs]) (by simp [cs]) hcAB_ne a₀ b₀ ha₀_mem hb₀_mem⟩

private lemma _aa {m a : ℕ} (ha1:1≤ a) (ham:a≤ m) :
   ∃ (x₀ y₀ z₀ : Perm (Fin (2 * m))) (a₀ : Fin (2 * m)),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = a::ₘ(m+1 - a)::ₘMultiset.replicate (2 * m - a - (m+1 - a)) 1 ∧
     fullCycleType y₀ = {2 * m}∧fullCycleType z₀ = Multiset.replicate m 2 ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = a∧oL x₀ (y₀ a₀)=m+1 - a ∧ ¬ x₀.SameCycle a₀ (y₀ a₀):=by
 have:NeZero (2 * m):=⟨by omega⟩
 let n:=2 * m
 let y₀ : Perm (Fin n) :=
   ⟨fun i => ⟨(i.val+1) % n,Nat.mod_lt _ (by omega)⟩,
    fun i => ⟨(i.val+n - 1) % n,Nat.mod_lt _ (by omega)⟩,
    fun i => Fin.ext (by
      dsimp only
      by_cases hi:i.val+1 < n
      · rw [Nat.mod_eq_of_lt hi,show i.val+1+n - 1=i.val+n by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      · have h1:i.val+1=n:=by omega
        rw [h1,Nat.mod_self,show 0+n - 1=n - 1 by omega,Nat.mod_eq_of_lt (by omega)];omega),
    fun i => Fin.ext (by
      dsimp only
      by_cases hi:i.val=0
      · rw [hi,show 0+n - 1=n - 1 by omega,Nat.mod_eq_of_lt (show n - 1 < n by omega),
          show n - 1+1=n by omega,Nat.mod_self]
      · rw [show i.val+n - 1=(i.val - 1)+n by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i.val - 1 < n by omega),show i.val - 1+1=i.val by omega,
          Nat.mod_eq_of_lt i.isLt])⟩
 let z₀ : Perm (Fin n):=⟨_u m a ha1 ham,_u m a ha1 ham,
   _b0 ha1 ham,_b0 ha1 ham⟩
 let x₀ : Perm (Fin n):=z₀ * y₀⁻¹
 have hxyz₀ : x₀ * y₀ * z₀ = 1:=by
   have hzsq:z₀ * z₀ = 1:=by apply Equiv.ext;intro i;exact _b0 ha1 ham i
   calc x₀ * y₀ * z₀ = z₀ * (y₀⁻¹ * y₀) * z₀ := by dsimp only [x₀];group
     _=z₀ * z₀ := by simp
     _=1:=hzsq
 have hy_pow : ∀ k : ℕ,(y₀ ^ k) 0=⟨k % n,Nat.mod_lt _ (by omega)⟩:=by
   intro k;induction k with
   | zero => exact Fin.ext (by simp)
   | succ k ih => rw [pow_succ',Perm.mul_apply,ih];exact Fin.ext (by simp [y₀,Nat.add_mod])
 have htr₀ : Transitive x₀ y₀ z₀ := by
   rw [_L hxyz₀];intro i j
   have h0 : ∀ v:Fin n,∃ k : ℕ,(y₀ ^ k) 0=v:=fun v =>
     ⟨v.val,by rw [hy_pow];exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
   rcases h0 i with ⟨k1,hk1⟩;rcases h0 j with ⟨k2,hk2⟩
   refine ⟨y₀ ^ (k2 : ℤ) * (y₀ ^ (k1 : ℤ))⁻¹,
     Subgroup.mul_mem _ (Subgroup.zpow_mem _ (subset_closure (by simp)) _)
       (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (subset_closure (by simp)) _)),?_⟩
   simp only [Perm.mul_apply,zpow_natCast];rw [← hk1,_C,hk2]
 have hfy₀ : fullCycleType y₀ = {n}:=by
   have hy_orb:_J y₀ 0=Finset.univ:=by
     refine Finset.ext fun v => ?_;simp only [_z,mem_univ,iff_true]
     exact ⟨(v.val : ℤ),by rw [zpow_natCast,hy_pow];exact Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
   rw [_aT]
   have himg:Finset.univ.image (_J y₀)={Finset.univ}:=by
     refine Finset.ext fun S => ?_;simp only [mem_image,mem_univ,true_and,Finset.mem_singleton];constructor
     · rintro ⟨w,rfl⟩
       rw [← _aP (_z.mp (hy_orb ▸ mem_univ w)),hy_orb]
     · rintro rfl;exact ⟨0,hy_orb⟩
   rw [himg];simp [Fintype.card_fin]
 have hfz₀ : fullCycleType z₀ = Multiset.replicate m 2:=by
   have hz_ne : ∀ i:Fin n,z₀ i≠ i:=fun i heq => by
     have hi:=i.isLt;have hv:=congrArg Fin.val heq;dsimp only [z₀,Equiv.coe_fn_mk,_u] at hv
     split_ifs at hv <;> (dsimp only at hv;omega)
   have hz_oL : ∀ i:Fin n,oL z₀ i=2:=fun i => by
     have horb:_J z₀ i={i,z₀ i}:=_cA rfl (_b0 ha1 ham i);rw [oL,horb,Finset.card_pair (hz_ne i).symm]
   ext k
   by_cases hk2:k=2
   · subst hk2;have hmul:=_X z₀ 2
     have hflt:(Finset.univ.filter (fun u:Fin n => oL z₀ u=2)).card=n:=by
       rw [Finset.filter_true_of_mem (fun u _ => hz_oL u),Finset.card_univ,Fintype.card_fin]
     rw [hflt] at hmul;rw [Multiset.count_replicate_self];omega
   · rw [count_eq_zero.mpr (by
       intro hm';rcases _be hm' with ⟨u,hu⟩
       exact hk2 (hu.symm.trans (hz_oL u))),
       Multiset.count_replicate,if_neg (Ne.symm hk2)]
 rcases _cU ha1 ham x₀ (fun _ => rfl) with ⟨hfx₀,hoL_a,hoL_b,hns⟩
 have hfx₀':fullCycleType x₀ = a::ₘ(m+1 - a)::ₘMultiset.replicate (2 * m - a - (m+1 - a)) 1:=by
   rw [show 2 * m - a - (m+1 - a)=m - 1 by omega];exact hfx₀
 let a₀ : Fin n:=⟨2 * a - 2,by omega⟩
 have hya₀ : y₀ a₀ = ⟨2 * a - 1,by omega⟩:=Fin.ext (by
   simp only [y₀,a₀,Equiv.coe_fn_mk]
   rw [show 2 * a - 2+1=2 * a - 1 by omega,Nat.mod_eq_of_lt (by omega)])
 exact ⟨x₀,y₀,z₀,a₀,hxyz₀,htr₀,hfx₀',hfy₀,hfz₀,
   fun heq => by have:=congrArg Fin.val (hya₀.symm.trans heq);dsimp [a₀] at this;omega,
   hoL_a,by rw [hya₀];exact hoL_b,by rw [hya₀];exact hns⟩

private def _l (n d p q : ℕ) (ws:Fin n→ ℕ) (br c:Multiset ℕ)
   (hpp hqq hpq withQ:Bool):Prop :=
 ∃ (x y z:Perm (Fin d)) (g₁ g₂ : Fin d) (uP uQ:Fin n→ Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate (d - p - q) 1 ∧
   fullCycleType y=(ofFn ws:Multiset ℕ)+br ∧
   fullCycleType z=c ∧
   oL x g₁ = p∧oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
   (hpp=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₁ (y u)) ∧
   (hqq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₂ u∧x.SameCycle g₂ (y u)) ∧
   (hpq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₂ (y u)) ∧
   (∀ i:Fin n,oL y (uP i)=ws i∧x.SameCycle g₁ (y (uP i))) ∧
   (∀ i j:Fin n,i≠ j→ ¬ y.SameCycle (uP i) (uP j)) ∧
   (withQ=true→ ∀ i:Fin n,y.SameCycle (uP i) (uQ i)∧x.SameCycle g₂ (y (uQ i)))

private lemma _o {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _b d p q ((ofFn ws:Multiset ℕ)+br) c hpp hqq hpq:=by
 rcases h with ⟨x,y,z,g₁,g₂,_,_,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,h1,h2,h3,_⟩;exact ⟨x,y,z,g₁,g₂,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,h1,h2,h3⟩

private lemma _dk {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+2) (p+1) q (Function.update ws i₀ (ws i₀ + 2)) br (2::ₘc)
     hpp hqq hpq withQ:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,
   h1,h2,h3,huP,hdisj,huQ⟩
 set u:=uP i₀;have hu_y:oL y u=ws i₀ := (huP i₀).1;have hu_x:x.SameCycle g₁ (y u):=(huP i₀).2;have hxu_oL:oL x (y u)=p:=(_j hu_x).symm.trans hg₁;have hW:=_aY hxyz htr u;set t1:=swap u.succ (0:Fin (d+1));set ty1:=swap (y u).succ (0:Fin (d+1));set x1:=_n x * ty1;set y1:=_n y * t1;set z1:=_n z;rcases hW with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy1_0,hz1_0,hy1_sc0,hy1_other,hy1_same,hz1_all⟩;have hA:=_dv hxyz1 htr1 (0:Fin (d+1));set t2:=swap (0:Fin (d+1)).succ (0:Fin (d+2));set x2:=t2 * _n x1 * t2;set y2:=t2 * _n y1;set z2:=_n z1 * t2;rcases hA with ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hy2_other,hy2_same,hz2_other,hz2_same⟩
 have hfx1_eq:fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate (d - p - q) 1:=by
   rw [hxu_oL,hfx] at hfx1
   exact add_right_cancel (b:={p}) (by rw [hfx1];simp only [← singleton_add];abel)
 have hfx2_eq:fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (d+2 - (p+1) - q) 1:=by
   rw [hfx2,hfx1_eq,show d+2 - (p+1) - q=(d - p - q)+1 by omega,
     replicate_add,replicate_one]
   simp only [← singleton_add];abel
 have hupd_ms:(ofFn (Function.update ws i₀ (ws i₀ + 2)):Multiset ℕ)+{ws i₀} =
     (ofFn ws:Multiset ℕ)+{ws i₀ + 2}:=by
   have hsum : ∀ (f:Fin n→ ℕ),(ofFn f:Multiset ℕ)=Finset.univ.val.map f:=fun f => by
     have h1:(Finset.univ:Finset (Fin n)).val=(List.finRange n:Multiset (Fin n)):=by
       simp [Fin.univ_def]
     rw [h1,Multiset.map_coe]
     congr 1
     exact (List.ext_getElem (by simp) (fun i _ _ => by simp)).symm
   rw [hsum,hsum]
   have hsplit:Finset.univ.val=i₀ ::ₘ (Finset.univ.erase i₀).val:=by
     have:=Finset.insert_erase (mem_univ i₀)
     conv_lhs => rw [← this]
     exact Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ)
   rw [hsplit,Multiset.map_cons,Multiset.map_cons,Function.update_self]
   have hrest:(Finset.univ.erase i₀).val.map (Function.update ws i₀ (ws i₀ + 2)) =
       (Finset.univ.erase i₀).val.map ws :=
     Multiset.map_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.mpr hj)) _ _
   rw [hrest];simp only [← singleton_add];abel
 have hfy1_eq:fullCycleType y1+{ws i₀}=(ofFn ws:Multiset ℕ)+br+{ws i₀ + 1}:=by
   rw [hu_y,hfy] at hfy1;exact hfy1
 have hfy2_eq:fullCycleType y2=(ofFn (Function.update ws i₀ (ws i₀ + 2)):Multiset ℕ)+br:=by
   rw [hy1_0,hu_y] at hfy2
   have h1:fullCycleType y2+{ws i₀ + 1}+{ws i₀} =
       ((ofFn (Function.update ws i₀ (ws i₀ + 2)):Multiset ℕ)+br)+{ws i₀ + 1}+{ws i₀}:=by
     calc fullCycleType y2+{ws i₀ + 1}+{ws i₀}
         = (fullCycleType y1+{ws i₀ + 1+1})+{ws i₀}:=by rw [hfy2]
       _=(fullCycleType y1+{ws i₀})+{ws i₀ + 2}:=by abel
       _=((ofFn ws:Multiset ℕ)+{ws i₀ + 2})+br+{ws i₀ + 1}:=by rw [hfy1_eq];abel
       _=_:=by rw [← hupd_ms];abel
   exact add_right_cancel (add_right_cancel h1)
 have hfz2_eq:fullCycleType z2=2::ₘc:=by
   rw [hz1_0,hfz1,hfz] at hfz2
   exact add_right_cancel (b:={1}) (by rw [hfz2];simp only [← singleton_add];abel)

 have hsc_x1 : ∀ a b:Fin d,x1.SameCycle a.succ b.succ↔x.SameCycle a b :=
   fun a b => _d x (y u) a b
 have hsc_x1_0:x1.SameCycle g₁.succ 0:=by
   have h1:x1.SameCycle (y u).succ 0 :=
     (_r (_n x) (_i x (y u)) 0).mpr (Or.inr (Perm.SameCycle.refl _ 0))
   exact ((hsc_x1 g₁ (y u)).mpr hu_x).trans h1
 have hx2_conj:x2=t2 * _n x1 * t2⁻¹ := by simp [x2,t2]
 have ht2_ss : ∀ a:Fin d,t2 a.succ.succ=a.succ.succ:=fun a =>
   swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero a)) (Fin.succ_ne_zero _)
 have hsc_x2_ss : ∀ a b:Fin d,x2.SameCycle a.succ.succ b.succ.succ↔x.SameCycle a b:=by
   intro a b;rw [hx2_conj,← ht2_ss a,← ht2_ss b,_Z,_q,hsc_x1]
 have hsc_x2_g10:x2.SameCycle g₁.succ.succ 0:=by
   rw [hx2_conj,← ht2_ss g₁,show (0:Fin (d+2))=t2 (0:Fin (d+1)).succ by simp [t2],
     _Z,_q]
   exact hsc_x1_0
 have hoL_x2_g1:oL x2 g₁.succ.succ=p+1:=by
   rw [hx2_conj,← ht2_ss g₁,_c8,_A]
   rw [_j ((hsc_x1 g₁ (y u)).mpr hu_x),
     _O (_n x) (_i x (y u)),_A,_V,hxu_oL]
 have hoL_x2_g2:oL x2 g₂.succ.succ=q:=by
   rw [hx2_conj,← ht2_ss g₂,_c8,_A]
   have h1 : ¬ (_n x).SameCycle (y u).succ g₂.succ:=fun hc =>
     hns (hu_x.trans ((_q x (y u) g₂).mp hc))
   have h2' : ¬ (_n x).SameCycle (0:Fin (d+1)) g₂.succ:=fun hc =>
     _i x g₂ hc.symm
   rw [_K (_n x) h1 h2',_A,hg₂]
 have hy2_ne_u : ∀ e:Fin d,e≠ u→ y2 e.succ.succ=(y e).succ.succ:=by
   intro e he
   have ht1e:t1 e.succ=e.succ :=
     swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _)
   have hy1e:y1 e.succ=(y e).succ:=by simp only [y1,Perm.mul_apply,ht1e,_k]
   simp only [y2,Perm.mul_apply,_k,hy1e,ht2_ss]
 have hy2_u:y2 u.succ.succ=0:=by
   have hy1u:y1 u.succ=0:=by simp only [y1,Perm.mul_apply,t1,swap_apply_left,_E]
   simp only [y2,Perm.mul_apply,_k,hy1u,t2,swap_apply_left]

 have hy2_sc_u : ∀ e:Fin d,y.SameCycle u e→ oL y2 e.succ.succ=oL y e+2∧y2.SameCycle u.succ.succ e.succ.succ:=by
   intro e he;have h1:=hy1_same e he;have hsc0:y1.SameCycle 0 e.succ:=hy1_sc0.symm.trans h1.2;have h2:=hy2_same e.succ hsc0;have h2u:=hy2_same u.succ hy1_sc0.symm
   exact ⟨by rw [h2.1,h1.1],h2u.2.symm.trans h2.2⟩
 have hy2_sc_other : ∀ e:Fin d,¬ y.SameCycle u e →
     oL y2 e.succ.succ=oL y e ∧ ¬ y2.SameCycle u.succ.succ e.succ.succ:=by
   intro e hne;have h1:=hy1_other e hne;have hne0 : ¬ y1.SameCycle 0 e.succ:=fun hc => h1.2 (hy1_sc0.trans hc);have h2:=hy2_other e.succ hne0;have h2u:=hy2_same u.succ hy1_sc0.symm;exact ⟨h2.1.trans h1.1,fun hc => h2.2 (h2u.2.trans hc)⟩
 have hy2_sc_iff_other : ∀ e₁ e₂ : Fin d,¬ y.SameCycle u e₁ →
     (y2.SameCycle e₁.succ.succ e₂.succ.succ↔y.SameCycle e₁ e₂):=by
   intro e₁ e₂ hne1;have h1 : ¬ (_n y).SameCycle u.succ e₁.succ:=fun hc => hne1 ((_q y u e₁).mp hc);have h2' : ¬ (_n y).SameCycle (0:Fin (d+1)) e₁.succ:=fun hc => _i y e₁ hc.symm;have hy1_e1 : ¬ y1.SameCycle 0 e₁.succ:=fun hc => (hy1_other e₁ hne1).2 (hy1_sc0.trans hc)
   have hy2_e1 : ¬ (_n y1).SameCycle (0:Fin (d+1)).succ e₁.succ.succ:=fun hc =>
     hy1_e1 ((_q y1 0 e₁.succ).mp hc)
   have hy2_e1z : ¬ (_n y1).SameCycle (0:Fin (d+2)) e₁.succ.succ:=fun hc =>
     _i y1 e₁.succ hc.symm
   rw [show y2=t2 * _n y1 from rfl,_aF (_n y1) hy2_e1 hy2_e1z,
     _q,show y1=_n y * t1 from rfl,_w (_n y) h1 h2',
     _q]
 refine ⟨x2,y2,z2,g₁.succ.succ,g₂.succ.succ,fun i => (uP i).succ.succ,fun i => (uQ i).succ.succ,
   hxyz2,htr2,hfx2_eq,hfy2_eq,hfz2_eq,hoL_x2_g1,hoL_x2_g2,
   fun hc => hns ((hsc_x2_ss g₁ g₂).mp hc),?_,?_,?_,?_,?_,?_⟩
 · intro hp';rcases h1 hp' with ⟨e,he_ne,he1,he2⟩
   by_cases heu:e=u
   · subst heu
     exact ⟨u.succ.succ,by rw [hy2_u];exact (Fin.succ_ne_zero _).symm,
       (hsc_x2_ss g₁ u).mpr he1,by rw [hy2_u];exact hsc_x2_g10⟩
   · exact ⟨e.succ.succ,by rw [hy2_ne_u e heu];exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
       (hsc_x2_ss g₁ e).mpr he1,by rw [hy2_ne_u e heu];exact (hsc_x2_ss g₁ (y e)).mpr he2⟩
 · intro hq';rcases h2 hq' with ⟨e,he_ne,he1,he2⟩;have heu:e≠ u:=fun h => hns (hu_x.trans (h ▸ he2.symm))
   exact ⟨e.succ.succ,by rw [hy2_ne_u e heu];exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
     (hsc_x2_ss g₂ e).mpr he1,by rw [hy2_ne_u e heu];exact (hsc_x2_ss g₂ (y e)).mpr he2⟩
 · intro hpq';rcases h3 hpq' with ⟨e,he_ne,he1,he2⟩;have heu:e≠ u:=fun h => hns (hu_x.trans (h ▸ he2.symm))
   exact ⟨e.succ.succ,by rw [hy2_ne_u e heu];exact Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne he_ne),
     (hsc_x2_ss g₁ e).mpr he1,by rw [hy2_ne_u e heu];exact (hsc_x2_ss g₂ (y e)).mpr he2⟩
 · intro i
   by_cases hi:i=i₀
   · subst hi;rw [Function.update_self,hy2_u]
     exact ⟨(hy2_sc_u u (Perm.SameCycle.refl y u)).1.trans (by rw [hu_y]),hsc_x2_g10⟩
   · rw [Function.update_of_ne hi];have hne_sc : ¬ y.SameCycle u (uP i):=hdisj i₀ i (Ne.symm hi);have hne_u:uP i≠ u:=fun h => hne_sc (h ▸ Perm.SameCycle.refl y u);rw [hy2_ne_u (uP i) hne_u];exact ⟨(hy2_sc_other (uP i) hne_sc).1.trans (huP i).1,(hsc_x2_ss g₁ (y (uP i))).mpr (huP i).2⟩
 · intro i j hij
   by_cases hi:i=i₀
   · subst i;exact (hy2_sc_other (uP j) (hdisj i₀ j hij)).2
   · exact fun hc => hdisj i j hij ((hy2_sc_iff_other (uP i) (uP j) (hdisj i₀ i (Ne.symm hi))).mp hc)
 · intro hQ i;have hQi:=huQ hQ i;have hne_u:uQ i≠ u:=fun h => hns (hu_x.trans (h ▸ hQi.2.symm));rw [hy2_ne_u (uQ i) hne_u];refine ⟨?_,(hsc_x2_ss g₂ (y (uQ i))).mpr hQi.2⟩
   by_cases hi:i=i₀
   · subst i;exact (hy2_sc_u (uQ i₀) hQi.1).2
   · exact (hy2_sc_iff_other (uP i) (uQ i) (hdisj i₀ i (Ne.symm hi))).mpr hQi.1

private lemma _al {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n d q p ws br c hqq hpp hpq true:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,
   h1,h2,h3,huP,hdisj,huQ⟩
 have hxyz':x⁻¹ * y⁻¹ * (y * z⁻¹ * y⁻¹)=1:=_dn hxyz
 have htr':Transitive x⁻¹ y⁻¹ (y * z⁻¹ * y⁻¹):=by
   rw [_L hxyz'];rw [_L hxyz] at htr
   have hle:Subgroup.closure ({x,y}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;rcases hs with hs | hs
     · rw [hs,← inv_inv x];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [hs,← inv_inv y];exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hle hg,hgi⟩
 have hfx':fullCycleType x⁻¹ = q::ₘp::ₘMultiset.replicate (d - q - p) 1:=by
   rw [_a5,hfx,Multiset.cons_swap,show d - q - p=d - p - q by omega]
 refine ⟨x⁻¹,y⁻¹,y * z⁻¹ * y⁻¹,g₂,g₁,fun i => y (y (uQ i)),fun i => y (y (uP i)),
   hxyz',htr',hfx',by rw [_a5,hfy],by rw [_a1,_a5,hfz],
   by rw [_cs];exact hg₂,by rw [_cs];exact hg₁,
   fun hc => hns ((_x x g₂ g₁).mp hc).symm,?_,?_,?_,?_,?_,?_⟩
 · intro hq';rcases h2 hq' with ⟨u,hne,hu1,hu2⟩
   exact ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₂ (y u)).mpr hu2,by rw [_C];exact (_x x g₂ u).mpr hu1⟩
 · intro hp';rcases h1 hp' with ⟨u,hne,hu1,hu2⟩
   exact ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₁ (y u)).mpr hu2,by rw [_C];exact (_x x g₁ u).mpr hu1⟩
 · intro hpq';rcases h3 hpq' with ⟨u,hne,hu1,hu2⟩
   exact ⟨y u,fun heq => hne (by simpa [_C] using heq.symm),
     (_x x g₂ (y u)).mpr hu2,by rw [_C];exact (_x x g₁ u).mpr hu1⟩
 · intro i;have hQi:=huQ rfl i
   have hsc:y.SameCycle (uP i) (y (y (uQ i))):=hQi.1.trans ⟨2,by simp [pow_two]⟩
   refine ⟨?_,?_⟩
   · rw [_cs,← _j hsc];exact (huP i).1
   · rw [_C];exact (_x x g₂ (y (uQ i))).mpr hQi.2
 · intro i j hij hc;rw [_x] at hc
   have hi:y.SameCycle (uP i) (y (y (uQ i))):=(huQ rfl i).1.trans ⟨2,by simp [pow_two]⟩
   have hj:y.SameCycle (uP j) (y (y (uQ j))):=(huQ rfl j).1.trans ⟨2,by simp [pow_two]⟩
   exact hdisj i j hij (hi.trans (hc.trans hj.symm))
 · intro _ i;have hQi:=huQ rfl i;refine ⟨(_x y _ _).mpr ?_,?_⟩
   · exact (hQi.1.trans ⟨2,by simp [pow_two]⟩).symm.trans ⟨2,by simp [pow_two]⟩
   · rw [_C];exact (_x x g₁ (y (uP i))).mpr (huP i).2

private lemma _m (t : ℕ) :
   ∀ {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq withQ:Bool},
   p+q≤ d→ ∀ (i₀ : Fin n),
   _l n d p q ws br c hpp hqq hpq withQ →
   _l n (d+2 * t) (p+t) q (Function.update ws i₀ (ws i₀ + 2 * t)) br
     (Multiset.replicate t 2+c) hpp hqq hpq withQ:=by
 induction t with
 | zero =>
   intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
   have hu:Function.update ws i₀ (ws i₀ + 2 * 0)=ws:=by
     ext j;by_cases hj:j=i₀ <;> simp [hj]
   simpa [hu] using h
 | succ t ih =>
   intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
   have h1:=_dk (by omega) i₀ (ih hpq_le i₀ h)
   have hu:Function.update (Function.update ws i₀ (ws i₀ + 2 * t)) i₀
       (Function.update ws i₀ (ws i₀ + 2 * t) i₀ + 2)=Function.update ws i₀ (ws i₀ + 2 * (t+1)):=by
     ext j;by_cases hj:j=i₀
     · subst hj;simp;omega
     · simp [hj]
   have hc:2::ₘ(Multiset.replicate t 2+c)=Multiset.replicate (t+1) 2+c:=by
     rw [replicate_add,replicate_one,← singleton_add];abel
   rw [hu,hc] at h1
   have hd:d+2 * t+2=d+2 * (t+1):=by omega
   have hp:p+t+1=p+(t+1):=by omega
   rw [hd,hp] at h1;exact h1

private lemma _y (t : ℕ) {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+2 * t) p (q+t) (Function.update ws i₀ (ws i₀ + 2 * t)) br
     (Multiset.replicate t 2+c) hpp hqq hpq true :=
 _al (_m t (by omega) i₀ (_al h))

private lemma _aK {o₁ o₂ r : ℕ} (ho1:3≤ o₁) (ho2:3≤ o₂)
   (hodd1:o₁ % 2=1) (hsum:o₁ + o₂ = 2 * r) :
   ∃ (x₀ y₀ z₀ : Perm (Fin (2 * r))) (a₀ : Fin (2 * r)),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = (r+1)::ₘ1::ₘMultiset.replicate (2 * r - (r+1) - 1) 1 ∧
     fullCycleType y₀ = {o₁,o₂}∧fullCycleType z₀ = Multiset.replicate r 2 ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r+1∧oL x₀ (y₀ a₀)=1 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀):=by
 have hseed6:_l 2 6 4 1 ![3,3] 0 (Multiset.replicate 3 2) false false true false:=by
   let x:Perm (Fin 6):=⟨![3,1,0,4,2,5],![2,1,4,0,3,5],by decide,by decide⟩
   let y:Perm (Fin 6):=⟨![1,2,0,4,5,3],![2,0,1,5,3,4],by decide,by decide⟩
   let z:Perm (Fin 6):=⟨![1,0,3,2,5,4],![1,0,3,2,5,4],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[true,true],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[false,false],by decide⟩
     · exact ⟨[true,false,false],by decide⟩)
   have hcx:=_e x ([[0,3,4,2],[1],[5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2],[3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,1],[2,3],[4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   refine ⟨x,y,z,0,1,![1,3],![1,3],hxyz,htr,
     by rw [hcx.1];decide,by rw [hcy.1];decide,by rw [hcz.1];decide,
     hcx.2.1 [0,3,4,2] (by decide) 0 (by decide),
     hcx.2.1 [1] (by decide) 1 (by decide),
     hcx.2.2.2 [0,3,4,2] [1] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
     fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,
     fun _ => ⟨0,by decide,hcx.2.2.1 [0,3,4,2] (by decide) 0 0 (by decide) (by decide),
       hcx.2.2.1 [1] (by decide) 1 (y 0) (by decide) (by decide)⟩,?_,?_,fun h => Bool.noConfusion h⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2] (by decide) 1 (by decide),
         hcx.2.2.1 [0,3,4,2] (by decide) 0 (y 1) (by decide) (by decide)⟩
     · exact ⟨hcy.2.1 [3,4,5] (by decide) 3 (by decide),
         hcx.2.2.1 [0,3,4,2] (by decide) 0 (y 3) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i <;> fin_cases j
     · exact absurd rfl hij
     · exact hcy.2.2.2 [0,1,2] [3,4,5] (by decide) (by decide) (by decide) 1 3 (by decide) (by decide)
     · exact hcy.2.2.2 [3,4,5] [0,1,2] (by decide) (by decide) (by decide) 3 1 (by decide) (by decide)
     · exact absurd rfl hij
 set k₁ := (o₁ - 3) / 2;set k₂ := (o₂ - 3) / 2
 have hk1:3+2 * k₁ = o₁ := by dsimp only [k₁];omega
 have hk2:3+2 * k₂ = o₂ := by dsimp only [k₂];omega
 have h1:=_m k₁ (by omega) 0 hseed6
 have h2:=_m k₂ (by omega) 1 h1
 have hws:Function.update (Function.update ![3,3] 0 (![3,3] 0+2 * k₁)) 1
     (Function.update ![3,3] 0 (![3,3] 0+2 * k₁) 1+2 * k₂) = ![o₁,o₂]:=by
   ext i;fin_cases i <;> simp [hk1,hk2]
 have hd:6+2 * k₁ + 2 * k₂ = 2 * r:=by omega
 have hp:4+k₁ + k₂ = r+1:=by omega
 have hc_eq:Multiset.replicate k₂ 2+(Multiset.replicate k₁ 2+Multiset.replicate 3 2) =
     Multiset.replicate r 2:=by
   rw [← add_assoc,← replicate_add,← replicate_add];congr 1;omega
 have hcast : ∀ {d' p' : ℕ} {ws':Fin 2→ ℕ} {c':Multiset ℕ},
     d'=2 * r→ p'=r+1→ ws' = ![o₁,o₂]→ c'=Multiset.replicate r 2 →
     _l 2 d' p' 1 ws' 0 c' false false true false →
     _l 2 (2 * r) (r+1) 1 ![o₁,o₂] 0 (Multiset.replicate r 2) false false true false:=by
   rintro _ _ _ _ rfl rfl rfl rfl h;exact h
 rcases hcast hd hp hws hc_eq h2 with
   ⟨x₀,y₀,z₀,g₁,g₂,_,_,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hg₁,hg₂,hns_g,_,_,hcpq,_⟩
 rcases hcpq rfl with ⟨a₀,hya₀,hsc1,hsc2⟩
 refine ⟨x₀,y₀,z₀,a₀,hxyz₀,htr₀,hfx₀,?_,hfz₀,hya₀,
   (_j hsc1).symm.trans hg₁,(_j hsc2).symm.trans hg₂,
   fun hc => hns_g (hsc1.trans (hc.trans hsc2.symm))⟩
 rw [hfy₀,add_zero];simp [ofFn_succ,_g]

private lemma _d8 :
   _l 1 6 4 2 ![6] 0 (Multiset.replicate 3 2) true false true true ∧
   _l 1 6 3 3 ![6] 0 (Multiset.replicate 3 2) false false true true:=by
 constructor
 ·
   let x:Perm (Fin 6):=⟨![3,2,4,0,5,1],![3,5,1,0,2,4],by decide,by decide⟩
   let y:Perm (Fin 6):=⟨![1,2,3,4,5,0],![5,0,1,2,3,4],by decide,by decide⟩
   let z:Perm (Fin 6):=⟨![2,4,0,5,1,3],![2,4,0,5,1,3],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[true,false],by decide⟩
     · exact ⟨[false,true,false],by decide⟩
   )
   have hcx:=_e x ([[1,2,4,5],[0,3]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,4],[3,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=4::ₘ2::ₘMultiset.replicate (6 - 4 - 2) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![6]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 3 2:=by rw [hcz.1];decide
   have hg1:oL x 1=4:=hcx.2.1 [1,2,4,5] (by decide) 1 (by decide)
   have hg2:oL x 0=2:=hcx.2.1 [0,3] (by decide) 0 (by decide)
   have hns : ¬ x.SameCycle 1 0:=hcx.2.2.2 [1,2,4,5] [0,3] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
   refine ⟨x,y,z,1,0,![0],![2],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun _ => ⟨1,by decide,hcx.2.2.1 [1,2,4,5] (by decide) 1 1 (by decide) (by decide),hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 1) (by decide) (by decide)⟩,fun h => Bool.noConfusion h,fun _ => ⟨2,by decide,hcx.2.2.1 [1,2,4,5] (by decide) 1 2 (by decide) (by decide),hcx.2.2.1 [0,3] (by decide) 0 (y 2) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3,4,5] (by decide) 0 (by decide),hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 0) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i;fin_cases j;exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3,4,5] (by decide) 0 2 (by decide) (by decide),hcx.2.2.1 [0,3] (by decide) 0 (y 2) (by decide) (by decide)⟩
 ·
   let x:Perm (Fin 6):=⟨![2,3,4,5,0,1],![4,5,0,1,2,3],by decide,by decide⟩
   let y:Perm (Fin 6):=⟨![1,2,3,4,5,0],![5,0,1,2,3,4],by decide,by decide⟩
   let z:Perm (Fin 6):=⟨![3,4,5,0,1,2],![3,4,5,0,1,2],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[true,false],by decide⟩
     · exact ⟨[false,false],by decide⟩
     · exact ⟨[true,false,false],by decide⟩
   )
   have hcx:=_e x ([[0,2,4],[1,3,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,3],[1,4],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=3::ₘ3::ₘMultiset.replicate (6 - 3 - 3) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![6]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 3 2:=by rw [hcz.1];decide
   have hg1:oL x 0=3:=hcx.2.1 [0,2,4] (by decide) 0 (by decide)
   have hg2:oL x 1=3:=hcx.2.1 [1,3,5] (by decide) 1 (by decide)
   have hns : ¬ x.SameCycle 0 1:=hcx.2.2.2 [0,2,4] [1,3,5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
   refine ⟨x,y,z,0,1,![1],![0],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,fun _ => ⟨0,by decide,hcx.2.2.1 [0,2,4] (by decide) 0 0 (by decide) (by decide),hcx.2.2.1 [1,3,5] (by decide) 1 (y 0) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3,4,5] (by decide) 1 (by decide),hcx.2.2.1 [0,2,4] (by decide) 0 (y 1) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i;fin_cases j;exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3,4,5] (by decide) 1 0 (by decide) (by decide),hcx.2.2.1 [1,3,5] (by decide) 1 (y 0) (by decide) (by decide)⟩

private lemma _dq :
   _b 8 6 2 {4,4} (Multiset.replicate 4 2) true false true ∧
   _b 8 4 4 {4,4} (Multiset.replicate 4 2) true true true:=by
 constructor
 ·
   let x:Perm (Fin 8):=⟨![6,4,5,7,2,0,1,3],![5,6,4,7,1,2,0,3],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,0,5,6,7,4],![3,0,1,2,7,4,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![4,5,7,6,0,1,3,2],![4,5,7,6,0,1,3,2],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[true,true],by decide⟩
     · exact ⟨[false,true,false],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[true,false,true],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[true,false],by decide⟩
   )
   have hcx:=_e x ([[0,6,1,4,2,5],[3,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3],[4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,4],[1,5],[2,7],[3,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=6::ₘ2::ₘMultiset.replicate (8 - 6 - 2) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y={4,4}:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 0=6:=hcx.2.1 [0,6,1,4,2,5] (by decide) 0 (by decide)
   have hg2:oL x 3=2:=hcx.2.1 [3,7] (by decide) 3 (by decide)
   have hns : ¬ x.SameCycle 0 3:=hcx.2.2.2 [0,6,1,4,2,5] [3,7] (by decide) (by decide) (by decide) 0 3 (by decide) (by decide)
   exact ⟨x,y,z,0,3,hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun _ => ⟨0,by decide,hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 0 (by decide) (by decide),hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 (y 0) (by decide) (by decide)⟩,fun h => Bool.noConfusion h,fun _ => ⟨2,by decide,hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 2 (by decide) (by decide),hcx.2.2.1 [3,7] (by decide) 3 (y 2) (by decide) (by decide)⟩⟩
 ·
   let x:Perm (Fin 8):=⟨![6,2,4,0,5,1,7,3],![3,5,1,7,2,4,0,6],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,0,5,6,7,4],![3,0,1,2,7,4,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![2,4,0,6,1,7,3,5],![2,4,0,6,1,7,3,5],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[false,false,false],by decide⟩
     · exact ⟨[true,false,false],by decide⟩
     · exact ⟨[false,true,false,false],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[false,false],by decide⟩
   )
   have hcx:=_e x ([[0,6,7,3],[1,2,4,5]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3],[4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,4],[3,6],[5,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=4::ₘ4::ₘMultiset.replicate (8 - 4 - 4) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y={4,4}:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 0=4:=hcx.2.1 [0,6,7,3] (by decide) 0 (by decide)
   have hg2:oL x 1=4:=hcx.2.1 [1,2,4,5] (by decide) 1 (by decide)
   have hns : ¬ x.SameCycle 0 1:=hcx.2.2.2 [0,6,7,3] [1,2,4,5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
   exact ⟨x,y,z,0,1,hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun _ => ⟨3,by decide,hcx.2.2.1 [0,6,7,3] (by decide) 0 3 (by decide) (by decide),hcx.2.2.1 [0,6,7,3] (by decide) 0 (y 3) (by decide) (by decide)⟩,fun _ => ⟨1,by decide,hcx.2.2.1 [1,2,4,5] (by decide) 1 1 (by decide) (by decide),hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 1) (by decide) (by decide)⟩,fun _ => ⟨0,by decide,hcx.2.2.1 [0,6,7,3] (by decide) 0 0 (by decide) (by decide),hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 0) (by decide) (by decide)⟩⟩

private lemma _b3 :
   _l 2 8 6 2 ![5,3] 0 (Multiset.replicate 4 2) true false true true ∧
   _l 2 8 5 3 ![5,3] 0 (Multiset.replicate 4 2) true false true true:=by
 constructor
 ·
   let x:Perm (Fin 8):=⟨![6,2,5,0,7,3,1,4],![3,6,1,5,7,2,0,4],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,4,0,6,7,5],![4,0,1,2,3,7,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![2,5,0,7,6,1,4,3],![2,5,0,7,6,1,4,3],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[true,false,true],by decide⟩
     · exact ⟨[false,true,false],by decide⟩
     · exact ⟨[true,true,false],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[true,false],by decide⟩
   )
   have hcx:=_e x ([[0,6,1,2,5,3],[4,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3,4],[5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,5],[3,7],[4,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=6::ₘ2::ₘMultiset.replicate (8 - 6 - 2) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![5,3]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 0=6:=hcx.2.1 [0,6,1,2,5,3] (by decide) 0 (by decide)
   have hg2:oL x 4=2:=hcx.2.1 [4,7] (by decide) 4 (by decide)
   have hns : ¬ x.SameCycle 0 4:=hcx.2.2.2 [0,6,1,2,5,3] [4,7] (by decide) (by decide) (by decide) 0 4 (by decide) (by decide)
   refine ⟨x,y,z,0,4,![0,5],![3,6],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun _ => ⟨0,by decide,hcx.2.2.1 [0,6,1,2,5,3] (by decide) 0 0 (by decide) (by decide),hcx.2.2.1 [0,6,1,2,5,3] (by decide) 0 (y 0) (by decide) (by decide)⟩,fun h => Bool.noConfusion h,fun _ => ⟨3,by decide,hcx.2.2.1 [0,6,1,2,5,3] (by decide) 0 3 (by decide) (by decide),hcx.2.2.1 [4,7] (by decide) 4 (y 3) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3,4] (by decide) 0 (by decide),hcx.2.2.1 [0,6,1,2,5,3] (by decide) 0 (y 0) (by decide) (by decide)⟩
     · exact ⟨hcy.2.1 [5,6,7] (by decide) 5 (by decide),hcx.2.2.1 [0,6,1,2,5,3] (by decide) 0 (y 5) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i <;> fin_cases j
     · exact absurd rfl hij
     · exact hcy.2.2.2 [0,1,2,3,4] [5,6,7] (by decide) (by decide) (by decide) 0 5 (by decide) (by decide)
     · exact hcy.2.2.2 [5,6,7] [0,1,2,3,4] (by decide) (by decide) (by decide) 5 0 (by decide) (by decide)
     · exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3,4] (by decide) 0 3 (by decide) (by decide),hcx.2.2.1 [4,7] (by decide) 4 (y 3) (by decide) (by decide)⟩
     · exact ⟨hcy.2.2.1 [5,6,7] (by decide) 5 6 (by decide) (by decide),hcx.2.2.1 [4,7] (by decide) 4 (y 6) (by decide) (by decide)⟩
 ·
   let x:Perm (Fin 8):=⟨![7,2,5,0,6,4,1,3],![3,6,1,7,5,2,4,0],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,4,0,6,7,5],![4,0,1,2,3,7,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![2,5,0,6,7,1,3,4],![2,5,0,6,7,1,3,4],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[false,false],by decide⟩
     · exact ⟨[true,false,false],by decide⟩
     · exact ⟨[true,false],by decide⟩
     · exact ⟨[true,true,false],by decide⟩
     · exact ⟨[false],by decide⟩
   )
   have hcx:=_e x ([[1,2,5,4,6],[0,7,3]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3,4],[5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,5],[3,6],[4,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=5::ₘ3::ₘMultiset.replicate (8 - 5 - 3) 1:=by
     rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![5,3]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 1=5:=hcx.2.1 [1,2,5,4,6] (by decide) 1 (by decide)
   have hg2:oL x 0=3:=hcx.2.1 [0,7,3] (by decide) 0 (by decide)
   have hns : ¬ x.SameCycle 1 0:=hcx.2.2.2 [1,2,5,4,6] [0,7,3] (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)
   refine ⟨x,y,z,1,0,![0,5],![2,6],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,fun _ => ⟨1,by decide,hcx.2.2.1 [1,2,5,4,6] (by decide) 1 1 (by decide) (by decide),hcx.2.2.1 [1,2,5,4,6] (by decide) 1 (y 1) (by decide) (by decide)⟩,fun h => Bool.noConfusion h,fun _ => ⟨2,by decide,hcx.2.2.1 [1,2,5,4,6] (by decide) 1 2 (by decide) (by decide),hcx.2.2.1 [0,7,3] (by decide) 0 (y 2) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3,4] (by decide) 0 (by decide),hcx.2.2.1 [1,2,5,4,6] (by decide) 1 (y 0) (by decide) (by decide)⟩
     · exact ⟨hcy.2.1 [5,6,7] (by decide) 5 (by decide),hcx.2.2.1 [1,2,5,4,6] (by decide) 1 (y 5) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i <;> fin_cases j
     · exact absurd rfl hij
     · exact hcy.2.2.2 [0,1,2,3,4] [5,6,7] (by decide) (by decide) (by decide) 0 5 (by decide) (by decide)
     · exact hcy.2.2.2 [5,6,7] [0,1,2,3,4] (by decide) (by decide) (by decide) 5 0 (by decide) (by decide)
     · exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3,4] (by decide) 0 2 (by decide) (by decide),hcx.2.2.1 [0,7,3] (by decide) 0 (y 2) (by decide) (by decide)⟩
     · exact ⟨hcy.2.2.1 [5,6,7] (by decide) 5 6 (by decide) (by decide),hcx.2.2.1 [0,7,3] (by decide) 0 (y 6) (by decide) (by decide)⟩

private lemma _dp :
   _l 1 10 8 2 ![4] {3,3} (Multiset.replicate 5 2) true false true false ∧
   _l 1 10 7 3 ![4] {3,3} (Multiset.replicate 5 2) true false true true ∧
   _l 1 10 6 4 ![4] {3,3} (Multiset.replicate 5 2) true false true true ∧
   _l 1 10 5 5 ![4] {3,3} (Multiset.replicate 5 2) true true true true:=by
 let y:Perm (Fin 10):=⟨![1,2,3,0,5,6,4,8,9,7],![3,0,1,2,6,4,5,9,7,8],by decide,by decide⟩
 have hcy:=_e y ([[0,1,2,3],[4,5,6],[7,8,9]]:List (List (Fin 10))) (by decide) (by decide) (by decide)
 have hfy:fullCycleType y=(ofFn ![4]:Multiset ℕ)+{3,3}:=by rw [hcy.1];decide
 have hy4 : ∀ u:Fin 10,u ∈ ([0,1,2,3]:List (Fin 10))→ oL y u=4:=hcy.2.1 [0,1,2,3] (by decide)
 have hysc : ∀ u v:Fin 10,u ∈ ([0,1,2,3]:List (Fin 10))→ v ∈ ([0,1,2,3]:List (Fin 10))→ y.SameCycle u v :=
   hcy.2.2.1 [0,1,2,3] (by decide)
 refine ⟨?_,?_,?_,?_⟩
 · let x:Perm (Fin 10):=⟨![9,4,5,7,8,0,1,3,2,6],![5,6,8,7,1,2,9,3,4,0],by decide,by decide⟩
   let z:Perm (Fin 10):=⟨![4,5,7,9,0,1,8,2,6,3],![4,5,7,9,0,1,8,2,6,3],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 10→ List Bool := ![[],[true],[true,true],[false,true,false],[false,true],
     [true,false,true],[false,false],[true,false],[true,true,false],[false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 10):=[0,9,6,1,4,8,2,5];let cQ:List (Fin 10):=[3,7]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,4],[1,5],[2,7],[3,9],[6,8]]:List (List (Fin 10))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 3 u:=fun u hu => hcx.2.2.1 cQ (by decide) 3 u (by decide) hu
   refine ⟨x,y,z,0,3,![0],![0],hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 3 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 3 (by decide) (by decide),
     fun _ => ⟨0,by decide,hP 0 (by decide),hP (y 0) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨2,by decide,hP 2 (by decide),hQ (y 2) (by decide)⟩,
     fun i => by fin_cases i;exact ⟨hy4 0 (by decide),hP (y 0) (by decide)⟩,
     fun i j hij => by fin_cases i;fin_cases j;exact absurd rfl hij,fun h => Bool.noConfusion h⟩
 · let x:Perm (Fin 10):=⟨![8,4,7,5,9,0,2,6,1,3],![5,8,6,9,1,3,7,2,0,4],by decide,by decide⟩
   let z:Perm (Fin 10):=⟨![4,7,5,8,0,2,9,1,3,6],![4,7,5,8,0,2,9,1,3,6],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 10→ List Bool := ![[],[true],[true,true],[false,true,false],[false,true],
     [true,false,true],[false,true,true,false],[true,true,false],[false],[true,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 10):=[0,8,1,4,9,3,5];let cQ:List (Fin 10):=[2,7,6]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,4],[1,7],[2,5],[3,8],[6,9]]:List (List (Fin 10))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 2 u:=fun u hu => hcx.2.2.1 cQ (by decide) 2 u (by decide) hu
   refine ⟨x,y,z,0,2,![0],![1],hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 2 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 2 (by decide) (by decide),
     fun _ => ⟨0,by decide,hP 0 (by decide),hP (y 0) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨1,by decide,hP 1 (by decide),hQ (y 1) (by decide)⟩,
     fun i => by fin_cases i;exact ⟨hy4 0 (by decide),hP (y 0) (by decide)⟩,
     fun i j hij => by fin_cases i;fin_cases j;exact absurd rfl hij,
     fun _ i => by fin_cases i;exact ⟨hysc 0 1 (by decide) (by decide),hQ (y 1) (by decide)⟩⟩
 · let x:Perm (Fin 10):=⟨![8,4,5,7,9,0,1,6,2,3],![5,6,8,9,1,2,7,3,0,4],by decide,by decide⟩
   let z:Perm (Fin 10):=⟨![4,5,7,8,0,1,9,2,3,6],![4,5,7,8,0,1,9,2,3,6],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 10→ List Bool := ![[],[true],[false,false],[true,false,false],[false,true],
     [false,false,false],[true,false,false,false],[true,true,false],[false],[true,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 10):=[1,4,9,3,7,6];let cQ:List (Fin 10):=[0,8,2,5]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,4],[1,5],[2,7],[3,8],[6,9]]:List (List (Fin 10))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 1 u:=fun u hu => hcx.2.2.1 cP (by decide) 1 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cQ (by decide) 0 u (by decide) hu
   refine ⟨x,y,z,1,0,![0],![1],hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 1 (by decide),hcx.2.1 cQ (by decide) 0 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 1 0 (by decide) (by decide),
     fun _ => ⟨6,by decide,hP 6 (by decide),hP (y 6) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨1,by decide,hP 1 (by decide),hQ (y 1) (by decide)⟩,
     fun i => by fin_cases i;exact ⟨hy4 0 (by decide),hP (y 0) (by decide)⟩,
     fun i j hij => by fin_cases i;fin_cases j;exact absurd rfl hij,
     fun _ i => by fin_cases i;exact ⟨hysc 0 1 (by decide) (by decide),hQ (y 1) (by decide)⟩⟩
 · let x:Perm (Fin 10):=⟨![7,2,4,0,9,1,8,6,3,5],![3,5,1,8,2,9,7,0,6,4],by decide,by decide⟩
   let z:Perm (Fin 10):=⟨![2,4,0,7,1,8,9,3,5,6],![2,4,0,7,1,8,9,3,5,6],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 10→ List Bool := ![[],[true],[false,true],[false,true,false],[true,false,false],
     [true,true,false,false],[false,false],[false],[true,false],[true,true,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 10):=[0,7,6,8,3];let cQ:List (Fin 10):=[1,2,4,9,5]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,4],[3,7],[5,8],[6,9]]:List (List (Fin 10))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 1 u:=fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
   refine ⟨x,y,z,0,1,![2],![0],hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 1 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
     fun _ => ⟨3,by decide,hP 3 (by decide),hP (y 3) (by decide)⟩,
     fun _ => ⟨1,by decide,hQ 1 (by decide),hQ (y 1) (by decide)⟩,
     fun _ => ⟨0,by decide,hP 0 (by decide),hQ (y 0) (by decide)⟩,
     fun i => by fin_cases i;exact ⟨hy4 2 (by decide),hP (y 2) (by decide)⟩,
     fun i j hij => by fin_cases i;fin_cases j;exact absurd rfl hij,
     fun _ i => by fin_cases i;exact ⟨hysc 2 0 (by decide) (by decide),hQ (y 0) (by decide)⟩⟩

private lemma _aZ :
   _l 4 12 10 2 ![3,3,3,3] 0 (Multiset.replicate 6 2) true false true false ∧
   _l 4 12 9 3 ![3,3,3,3] 0 (Multiset.replicate 6 2) true false true false ∧
   _l 4 12 8 4 ![3,3,3,3] 0 (Multiset.replicate 6 2) true false true true ∧
   _l 4 12 6 6 ![3,3,3,3] 0 (Multiset.replicate 6 2) true true true true:=by
 let y:Perm (Fin 12):=⟨![1,2,0,4,5,3,7,8,6,10,11,9],![2,0,1,5,3,4,8,6,7,11,9,10],by decide,by decide⟩
 let yc:Fin 4→ List (Fin 12) := ![[0,1,2],[3,4,5],[6,7,8],[9,10,11]]
 have hcy:=_e y ([[0,1,2],[3,4,5],[6,7,8],[9,10,11]]:List (List (Fin 12))) (by decide) (by decide) (by decide)
 have hfy:fullCycleType y=(ofFn ![3,3,3,3]:Multiset ℕ)+0:=by rw [hcy.1];decide
 have hy3 : ∀ (i:Fin 4) (u:Fin 12),u ∈ yc i→ oL y u = ![3,3,3,3] i:=fun i u hu => by
   have h:=hcy.2.1 (yc i) (by fin_cases i <;> decide) u hu
   fin_cases i <;> exact h
 have hysc : ∀ (i:Fin 4) (u v:Fin 12),u ∈ yc i→ v ∈ yc i→ y.SameCycle u v:=fun i u v hu hv =>
   hcy.2.2.1 (yc i) (by fin_cases i <;> decide) u v hu hv
 have hydisj : ∀ (i j:Fin 4),i≠ j→ ∀ (u v:Fin 12),u ∈ yc i→ v ∈ yc j→ ¬ y.SameCycle u v :=
   fun i j hij u v hu hv => hcy.2.2.2 (yc i) (yc j) (by fin_cases i <;> decide) (by fin_cases j <;> decide)
     (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) u v hu hv
 refine ⟨?_,?_,?_,?_⟩
 · let x:Perm (Fin 12):=⟨![6,3,5,1,0,9,11,2,10,8,4,7],![4,3,7,1,10,2,0,11,9,5,8,6],by decide,by decide⟩
   let z:Perm (Fin 12):=⟨![3,5,6,0,9,1,2,10,11,4,7,8],![3,5,6,0,9,1,2,10,11,4,7,8],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 12→ List Bool := ![[],[true],[true,true],[false,true],[true,false,true],[false,true,true],
     [false],[true,false],[true,true,false],[true,false,false],[true,true,false,false],[false,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 12):=[0,6,11,7,2,5,9,8,10,4];let cQ:List (Fin 12):=[1,3]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,3],[1,5],[2,6],[4,9],[7,10],[8,11]]:List (List (Fin 12))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 1 u:=fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
   let uP:Fin 4→ Fin 12 := ![1,3,6,9]
   refine ⟨x,y,z,0,1,uP,uP,hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 1 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
     fun _ => ⟨2,by decide,hP 2 (by decide),hP (y 2) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨0,by decide,hP 0 (by decide),hQ (y 0) (by decide)⟩,
     fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide),hP (y (uP i)) (by fin_cases i <;> decide)⟩,
     fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
     fun h => Bool.noConfusion h⟩
 · let x:Perm (Fin 12):=⟨![9,3,6,11,0,7,10,1,4,5,2,8],![4,7,10,1,8,9,2,5,11,0,6,3],by decide,by decide⟩
   let z:Perm (Fin 12):=⟨![3,6,9,0,7,11,1,4,10,2,8,5],![3,6,9,0,7,11,1,4,10,2,8,5],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 12→ List Bool := ![[],[true],[true,true],[false,true],[true,false,true],[false,false],
     [false,true,true],[false,false,false],[true,false,false,false],[false],[true,false],[true,true,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 12):=[0,9,5,7,1,3,11,8,4];let cQ:List (Fin 12):=[2,6,10]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,3],[1,6],[2,9],[4,7],[5,11],[8,10]]:List (List (Fin 12))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 2 u:=fun u hu => hcx.2.2.1 cQ (by decide) 2 u (by decide) hu
   let uP:Fin 4→ Fin 12 := ![0,3,6,10]
   refine ⟨x,y,z,0,2,uP,uP,hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 2 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 2 (by decide) (by decide),
     fun _ => ⟨0,by decide,hP 0 (by decide),hP (y 0) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨1,by decide,hP 1 (by decide),hQ (y 1) (by decide)⟩,
     fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide),hP (y (uP i)) (by fin_cases i <;> decide)⟩,
     fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
     fun h => Bool.noConfusion h⟩
 · let x:Perm (Fin 12):=⟨![9,3,6,10,0,7,11,1,4,8,2,5],![4,7,10,1,8,11,2,5,9,0,3,6],by decide,by decide⟩
   let z:Perm (Fin 12):=⟨![3,6,9,0,7,10,1,4,11,2,5,8],![3,6,9,0,7,10,1,4,11,2,5,8],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 12→ List Bool := ![[],[true],[true,true],[false,true],[false,false,false],[true,false,false,false],
     [true,false,false],[true,true,false,false],[false,false],[false],[true,false],[true,true,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 12):=[1,3,10,2,6,11,5,7];let cQ:List (Fin 12):=[0,9,8,4]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,3],[1,6],[2,9],[4,7],[5,10],[8,11]]:List (List (Fin 12))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 1 u:=fun u hu => hcx.2.2.1 cP (by decide) 1 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cQ (by decide) 0 u (by decide) hu
   let uP:Fin 4→ Fin 12 := ![0,4,6,9];let uQ:Fin 4→ Fin 12 := ![2,3,7,11]
   refine ⟨x,y,z,1,0,uP,uQ,hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 1 (by decide),hcx.2.1 cQ (by decide) 0 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 1 0 (by decide) (by decide),
     fun _ => ⟨1,by decide,hP 1 (by decide),hP (y 1) (by decide)⟩,fun h => Bool.noConfusion h,
     fun _ => ⟨2,by decide,hP 2 (by decide),hQ (y 2) (by decide)⟩,
     fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide),hP (y (uP i)) (by fin_cases i <;> decide)⟩,
     fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
     fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
       hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩
 · let x:Perm (Fin 12):=⟨![6,3,4,9,0,1,11,2,10,8,5,7],![4,5,7,1,2,10,0,11,9,3,8,6],by decide,by decide⟩
   let z:Perm (Fin 12):=⟨![3,4,6,0,1,9,2,10,11,5,7,8],![3,4,6,0,1,9,2,10,11,5,7,8],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   let ps:Fin 12→ List Bool := ![[],[true],[true,true],[false,true],[true,false,true],[true,true,false,true],
     [false],[true,false],[true,true,false],[true,false,false],[true,true,false,false],[false,false]]
   have htr:Transitive x y z:=_s hxyz (fun v => ⟨ps v,by fin_cases v <;> decide⟩)
   let cP:List (Fin 12):=[0,6,11,7,2,4];let cQ:List (Fin 12):=[1,3,9,8,10,5]
   have hcx:=_e x [cP,cQ] (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,3],[1,4],[2,6],[5,9],[7,10],[8,11]]:List (List (Fin 12))) (by decide) (by decide) (by decide)
   have hP : ∀ u,u ∈ cP→ x.SameCycle 0 u:=fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
   have hQ : ∀ u,u ∈ cQ→ x.SameCycle 1 u:=fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
   let uP:Fin 4→ Fin 12 := ![1,3,6,10];let uQ:Fin 4→ Fin 12 := ![0,4,7,9]
   refine ⟨x,y,z,0,1,uP,uQ,hxyz,htr,by rw [hcx.1];decide,hfy,by rw [hcz.1];decide,
     hcx.2.1 cP (by decide) 0 (by decide),hcx.2.1 cQ (by decide) 1 (by decide),
     hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
     fun _ => ⟨2,by decide,hP 2 (by decide),hP (y 2) (by decide)⟩,
     fun _ => ⟨5,by decide,hQ 5 (by decide),hQ (y 5) (by decide)⟩,
     fun _ => ⟨0,by decide,hP 0 (by decide),hQ (y 0) (by decide)⟩,
     fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide),hP (y (uP i)) (by fin_cases i <;> decide)⟩,
     fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
     fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
       hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩

private def _a7:List ℕ → List (ℕ × ℕ)
 | a :: b :: rest => (a,b) :: _a7 rest
 | _ => []

private lemma _bc (M:List ℕ) (hlen:M.length % 2=0) :
   (_a7 M).flatMap (fun pr => [pr.1,pr.2])=M ∧
   ((_a7 M).map (fun pr => pr.1+pr.2)).sum=M.sum ∧
   (∀ pr ∈ _a7 M,pr.1 ∈ M∧pr.2 ∈ M) ∧
   ((∀ v ∈ M,v % 2=1)→ ((_a7 M).map (fun pr => (pr.1+pr.2) / 2)).sum * 2=M.sum) ∧
   (_a7 M).length * 2=M.length:=by
 induction M using _a7.induct with
 | case1 a1 a2 rest ih =>
   have hrl:rest.length % 2=0:=by simp at hlen;omega
   rcases ih hrl with ⟨h1,h2,h3,h4,h5⟩
   refine ⟨by simp [_a7,h1],by simp [_a7,h2];omega,?_,?_,by simp [_a7];omega⟩
   · intro pr hpr;simp only [_a7,mem_cons] at hpr;rcases hpr with rfl | hr
     · exact ⟨mem_cons_self,mem_cons_of_mem _ (mem_cons_self)⟩
     · rcases h3 pr hr with ⟨m1,m2⟩;exact ⟨mem_cons_of_mem _ (mem_cons_of_mem _ m1),mem_cons_of_mem _ (mem_cons_of_mem _ m2)⟩
   · intro hodd;have h1':=hodd a1 (mem_cons_self);have h2':=hodd a2 (mem_cons_of_mem _ (mem_cons_self));have hrest:=h4 (fun v hv => hodd v (mem_cons_of_mem _ (mem_cons_of_mem _ hv)));simp only [_a7,map_cons,sum_cons] at hrest ⊢;omega
 | case2 x hx =>
   rcases x with _ | ⟨a,_ | ⟨b,rest⟩⟩
   · simp [_a7]
   · simp at hlen
   · exact absurd rfl (hx a b rest)

private lemma _F (es:List ℕ) (hes : ∀ x ∈ es,2≤ x∧x % 2=0) :
   2 * (es.map (· / 2)).sum=es.sum:=by
 induction es with
 | nil => simp
 | cons x xs ih =>
   have hx:=hes x (mem_cons_self);have hxs:=ih (fun y hy => hes y (mem_cons_of_mem _ hy));simp only [map_cons,sum_cons] at hxs ⊢;omega

private lemma _ar {d0 p0 q0 w0 k0 : ℕ} {br0:Multiset ℕ} {hpp hqq:Bool}
   (tP tQ : ℕ) (hpq0:p0+q0≤ d0)
   (h0:_l 1 d0 p0 q0 ![w0] br0 (Multiset.replicate k0 2) hpp hqq true true) :
   _b (d0+2 * (tP+tQ)) (p0+tP) (q0+tQ) ((w0+2 * (tP+tQ))::ₘbr0)
     (Multiset.replicate (k0+tP+tQ) 2) hpp hqq true:=by
 have h1:=_m tP hpq0 0 h0
 have h2:=_y tQ (by omega) 0 h1
 have h3:=_o h2
 refine _a (by omega) rfl rfl ?_ ?_ h3
 · have hu:ofFn (Function.update (Function.update ![w0] 0 (![w0] 0+2 * tP)) 0
       (Function.update ![w0] 0 (![w0] 0+2 * tP) 0+2 * tQ))=[w0+2 * (tP+tQ)]:=by
     simp [ofFn_succ];omega
   rw [hu];simp
 · rw [← replicate_add,← replicate_add];congr 1;omega

private lemma _ai {α : Type*} (p:Perm α) (n : ℤ) (a : α) :
   (p ^ (n+1)) a=p ((p ^ n) a):=by
 rw [add_comm,zpow_add,zpow_one,Perm.mul_apply]

private lemma _a4 {α : Type*} (p:Perm α) (n : ℤ) (a : α) :
   (p ^ (n - 1)) a=p⁻¹ ((p ^ n) a):=by
 rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _ad {n : ℕ} (ws:Fin n→ ℕ) (i₀ : Fin n) (Δ : ℕ) :
   (ofFn (Function.update ws i₀ (ws i₀ + Δ)):Multiset ℕ)+{ws i₀} =
     (ofFn ws:Multiset ℕ)+{ws i₀ + Δ}:=by
 have hof : ∀ f:Fin n→ ℕ,(ofFn f:Multiset ℕ)=Finset.univ.val.map f:=fun f => by
   rw [List.ofFn_eq_map,← Multiset.map_coe,Fin.univ_def]
 rw [hof,hof]
 have hu_er:Finset.univ.val=i₀ ::ₘ (Finset.univ.erase i₀).val:=by
   have:=Finset.insert_erase (mem_univ i₀);rw [← Finset.val_inj] at this;rw [Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _)] at this;exact this.symm
 rw [hu_er,Multiset.map_cons,Multiset.map_cons,Function.update_self]
 have hmap_eq:(Finset.univ.erase i₀).val.map (Function.update ws i₀ (ws i₀ + Δ)) =
     (Finset.univ.erase i₀).val.map ws :=
   Multiset.map_congr rfl fun j hj => by
     have hne:j≠ i₀ := (Finset.mem_erase.mp (Finset.mem_def.mpr hj)).1;exact Function.update_of_ne hne _ _
 rw [hmap_eq];simp only [← singleton_add];ac_rfl

private lemma _do {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+1) (p+1) q (Function.update ws i₀ (ws i₀ + 1)) br (1::ₘc) hpp hqq hpq withQ:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns_g,
   hcpp,hcqq,hcpq,huP,hdisj,huQ⟩
 rcases _aY hxyz htr (uP i₀) with
   ⟨hxyz',htr',hfx',hfy',hfz',hoLy0,_,hscy0,hy_other,hy_same,_⟩
 set t:=swap (uP i₀).succ (0:Fin (d+1));set ty:=swap (y (uP i₀)).succ (0:Fin (d+1));set x':=_n x * ty;set y':=_n y * t;set z':=_n z;have hsc_x_yu:x.SameCycle g₁ (y (uP i₀)):=(huP i₀).2;have hox_yu:oL x (y (uP i₀))=p:=(_j hsc_x_yu).symm.trans hg₁
 have hfx'_eq:fullCycleType x'=(p+1)::ₘq::ₘMultiset.replicate (d+1 - (p+1) - q) 1:=by
   rw [hox_yu,hfx] at hfx'
   rw [show d+1 - (p+1) - q=d - p - q by omega]
   exact add_right_cancel (b:={p}) (by
     dsimp only [x',ty];simp only [← singleton_add] at hfx' ⊢;rw [hfx'];ac_rfl)
 have hfy'_eq:fullCycleType y'=(ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+br:=by
   have h1:=_ad ws i₀ 1;rw [(huP i₀).1,hfy] at hfy'
   exact add_right_cancel (b:={ws i₀}) (by
     dsimp only [y',t];rw [hfy']
     rw [show (ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+br+{ws i₀} =
       ((ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+{ws i₀})+br by ac_rfl,h1]
     ac_rfl)
 have hfz'_eq:fullCycleType z'=1::ₘc:=by
   rw [hfz',hfz];simp only [← singleton_add];ac_rfl

 have hns_x0 : ¬ (_n x).SameCycle (y (uP i₀)).succ (0:Fin (d+1)) :=
   _i x (y (uP i₀))
 have hx'_sc : ∀ e:Fin d,x'.SameCycle (y (uP i₀)).succ e.succ↔x.SameCycle (y (uP i₀)) e:=by
   intro e;constructor
   · intro hsc;have horb:=_aC (_n x) hns_x0;have he_mem:e.succ ∈ _J x' (y (uP i₀)).succ:=_z.mpr hsc;rw [show x'=_n x * swap (y (uP i₀)).succ 0 from rfl,horb,mem_union] at he_mem;rcases he_mem with h1 | h2
     · exact (_q x _ _).mp (_z.mp h1)
     · exfalso;have h0:(_n x).SameCycle 0 e.succ:=_z.mp h2;exact (_aD (_E x) (Fin.succ_ne_zero e).symm) h0
   · intro hsc;have horb:=_aC (_n x) hns_x0
     have h1:e.succ ∈ _J (_n x) (y (uP i₀)).succ :=
       _z.mpr ((_q x _ _).mpr hsc)
     exact _z.mp (by rw [show x'=_n x * swap (y (uP i₀)).succ 0 from rfl,horb];exact Finset.mem_union_left _ h1)
 have hx'_sc_0:x'.SameCycle (y (uP i₀)).succ 0:=by
   have horb:=_aC (_n x) hns_x0
   exact _z.mp (by
     rw [show x'=_n x * swap (y (uP i₀)).succ 0 from rfl,horb]
     exact Finset.mem_union_right _ (_z.mpr (Perm.SameCycle.refl _ 0)))
 have hx'_sc_other : ∀ e₁ e₂ : Fin d,¬ x.SameCycle (y (uP i₀)) e₁ →
     (x'.SameCycle e₁.succ e₂.succ↔x.SameCycle e₁ e₂):=by
   intro e₁ e₂ hne
   have hpow : ∀ m : ℤ,(x' ^ m) e₁.succ=((x ^ m) e₁).succ:=by
     intro m;induction m using Int.induction_on with
     | zero => rfl
     | succ m ih =>
       rw [_ai,ih,_ai];have hne':(x ^ (m : ℤ)) e₁ ≠ y (uP i₀):=fun h => hne (Perm.SameCycle.symm ⟨m,h⟩)
       dsimp only [x',ty];rw [Perm.mul_apply,
         swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne') (Fin.succ_ne_zero _),_k]
     | pred m ih =>
       rw [_a4,ih,_a4]
       have hne':x⁻¹ ((x ^ (-(m : ℤ))) e₁)≠ y (uP i₀):=fun h =>
         hne (Perm.SameCycle.symm ⟨-(m : ℤ) - 1,by rw [_a4];exact h⟩)
       apply x'.injective;rw [_t]
       dsimp only [x',ty];rw [Perm.mul_apply,
         swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne') (Fin.succ_ne_zero _),_k,_t]
   constructor
   · rintro ⟨m,hm⟩;exact ⟨m,Fin.succ_injective _ ((hpow m).symm.trans hm)⟩
   · rintro ⟨m,hm⟩;exact ⟨m,(hpow m).trans (congrArg Fin.succ hm)⟩
 have hx'_sc_g1 : ∀ e:Fin d,x'.SameCycle g₁.succ e.succ↔x.SameCycle g₁ e:=fun e => by
   have h1:x'.SameCycle (y (uP i₀)).succ g₁.succ:=(hx'_sc g₁).mpr hsc_x_yu.symm;constructor
   · intro h;exact hsc_x_yu.trans ((hx'_sc e).mp (h1.trans h))
   · intro h;exact h1.symm.trans ((hx'_sc e).mpr (hsc_x_yu.symm.trans h))
 have hx'_sc_g2 : ∀ e:Fin d,x'.SameCycle g₂.succ e.succ↔x.SameCycle g₂ e:=fun e =>
   hx'_sc_other g₂ e (fun h => hns_g (hsc_x_yu.trans h))
 have hoL_g1:oL x' g₁.succ=p+1:=by
   have h1:x'.SameCycle (y (uP i₀)).succ g₁.succ:=(hx'_sc g₁).mpr hsc_x_yu.symm;rw [← _j h1];have horb:=_aC (_n x) hns_x0;rw [oL,show x'=_n x * swap (y (uP i₀)).succ 0 from rfl,horb,Finset.card_union_of_disjoint]
   · have h0:_J (_n x) (0:Fin (d+1))={0}:=_bS (_E x);rw [h0,Finset.card_singleton];change oL (_n x) (y (uP i₀)).succ+1=p+1;rw [_A,hox_yu]
   · rw [Finset.disjoint_left];intro w hw1 hw2;exact hns_x0 ((_z.mp hw1).trans (_z.mp hw2).symm)
 have hoL_g2:oL x' g₂.succ=q:=by
   have hne : ¬ x.SameCycle (y (uP i₀)) g₂ := fun h => hns_g (hsc_x_yu.trans h)
   have horb:_J x' g₂.succ=(_J x g₂).image Fin.succ:=by
     refine Finset.ext fun w => ?_;simp only [_z,mem_image]
     refine Fin.cases ?_ ?_ w
     · constructor
       · intro hsc;have h1:=((hx'_sc g₂).mp (hx'_sc_0.trans hsc.symm));exact absurd h1 hne
       · rintro ⟨e,_,heq⟩;exact absurd heq (Fin.succ_ne_zero e)
     · intro e;constructor
       · intro hsc;exact ⟨e,(hx'_sc_g2 e).mp hsc,rfl⟩
       · rintro ⟨e',he',heq⟩;rw [← Fin.succ_injective _ heq];exact (hx'_sc_g2 e').mpr he'
   rw [oL,horb,Finset.card_image_of_injective _ (Fin.succ_injective _)];exact hg₂
 have hns_g' : ¬ x'.SameCycle g₁.succ g₂.succ:=fun h => hns_g ((hx'_sc_g1 g₂).mp h)
 have hy'_0:y' 0=(y (uP i₀)).succ:=by
   dsimp only [y',t];rw [Perm.mul_apply,swap_apply_right,_k]
 have hy'_ui0:y' (uP i₀).succ=0:=by
   dsimp only [y',t];rw [Perm.mul_apply,swap_apply_left,_E]
 have hy'_ne : ∀ e:Fin d,e≠ uP i₀ → y' e.succ=(y e).succ:=fun e he => by
   dsimp only [y',t];rw [Perm.mul_apply,swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _),_k]

 let uP':Fin n→ Fin (d+1):=fun i => if i=i₀ then 0 else (uP i).succ
 let uQ':Fin n→ Fin (d+1):=fun i =>
   if uQ i=uP i₀ then (uP i₀).succ else (uQ i).succ
 refine ⟨x',y',z',g₁.succ,g₂.succ,uP',uQ',hxyz',htr',hfx'_eq,hfy'_eq,hfz'_eq,
   hoL_g1,hoL_g2,hns_g',?_,?_,?_,?_,?_,?_⟩
 · intro hpp_t;rcases hcpp hpp_t with ⟨u,hyu_ne,hsc1,hsc2⟩
   by_cases hu:u=uP i₀
   · subst hu;refine ⟨0,?_,(hx'_sc_g1 (y (uP i₀))).mpr hsc_x_yu |>.trans hx'_sc_0,?_⟩
     · rw [hy'_0];exact Fin.succ_ne_zero _
     · rw [hy'_0];exact (hx'_sc_g1 _).mpr hsc_x_yu
   · exact ⟨u.succ,by rw [hy'_ne u hu];exact Fin.succ_injective _ |>.ne hyu_ne,
       (hx'_sc_g1 u).mpr hsc1,by rw [hy'_ne u hu];exact (hx'_sc_g1 _).mpr hsc2⟩
 · intro hqq_t;rcases hcqq hqq_t with ⟨u,hyu_ne,hsc1,hsc2⟩
   have hu:u≠ uP i₀ := fun h => by subst h;exact hns_g (hsc_x_yu.trans hsc2.symm)
   exact ⟨u.succ,by rw [hy'_ne u hu];exact Fin.succ_injective _ |>.ne hyu_ne,
     (hx'_sc_g2 u).mpr hsc1,by rw [hy'_ne u hu];exact (hx'_sc_g2 _).mpr hsc2⟩
 · intro hpq_t;rcases hcpq hpq_t with ⟨u,hyu_ne,hsc1,hsc2⟩
   have hu:u≠ uP i₀ := fun h => by subst h;exact hns_g (hsc_x_yu.trans hsc2.symm)
   exact ⟨u.succ,by rw [hy'_ne u hu];exact Fin.succ_injective _ |>.ne hyu_ne,
     (hx'_sc_g1 u).mpr hsc1,by rw [hy'_ne u hu];exact (hx'_sc_g2 _).mpr hsc2⟩
 · intro i
   by_cases hi:i=i₀
   · subst hi;simp only [uP',↓reduceIte,Function.update_self]
     exact ⟨hoLy0.trans (congrArg (· + 1) (huP i).1),by rw [hy'_0];exact (hx'_sc_g1 _).mpr hsc_x_yu⟩
   · simp only [uP',hi,↓reduceIte,Function.update_of_ne hi];have hns_i:=hdisj i₀ i (Ne.symm hi);have hne_i:uP i≠ uP i₀ := fun h => hns_i (h ▸ Perm.SameCycle.refl y _)
     exact ⟨(hy_other (uP i) hns_i).1.trans (huP i).1,
       by rw [hy'_ne _ hne_i];exact (hx'_sc_g1 _).mpr (huP i).2⟩
 · intro i j hij
   by_cases hi:i=i₀
   · subst hi;simp only [uP',↓reduceIte,show j≠ i from Ne.symm hij];exact fun h => (hy_other (uP j) (hdisj i j hij)).2 (hscy0.trans h)
   · by_cases hj:j=i₀
     · subst hj;simp only [uP',hi,↓reduceIte];exact fun h => (hy_other (uP i) (hdisj j i (Ne.symm hij))).2 (hscy0.trans h.symm)
     · simp only [uP',hi,hj,↓reduceIte];have hns_i:=hdisj i₀ i (Ne.symm hi);have hns_j:=hdisj i₀ j (Ne.symm hj);intro hsc

       have hpow : ∀ m : ℤ,(y' ^ m) (uP i).succ=((y ^ m) (uP i)).succ:=by
         intro m;induction m using Int.induction_on with
         | zero => rfl
         | succ m ih =>
           rw [_ai,ih,_ai];have hne':(y ^ (m : ℤ)) (uP i)≠ uP i₀ := fun h => hns_i (Perm.SameCycle.symm ⟨m,h⟩);exact hy'_ne _ hne'
         | pred m ih =>
           rw [_a4,ih,_a4]
           have hne':y⁻¹ ((y ^ (-(m : ℤ))) (uP i))≠ uP i₀ := fun h =>
             hns_i (Perm.SameCycle.symm ⟨-(m : ℤ) - 1,by rw [_a4];exact h⟩)
           apply y'.injective;rw [_t,hy'_ne _ hne',_t]
       rcases hsc with ⟨m,hm⟩;exact hdisj i j hij ⟨m,Fin.succ_injective _ ((hpow m).symm.trans hm)⟩
 · intro hwq i;rcases huQ hwq i with ⟨hsc_q,hxq⟩
   have hne_q:uQ i≠ uP i₀ := fun h => by
     rw [h] at hxq;exact hns_g (hsc_x_yu.trans hxq.symm)
   simp only [uQ',hne_q,↓reduceIte]
   refine ⟨?_,by rw [hy'_ne _ hne_q];exact (hx'_sc_g2 _).mpr hxq⟩
   by_cases hi:i=i₀
   · subst hi;simp only [uP',↓reduceIte];exact hscy0.symm.trans (hy_same (uQ i) hsc_q).2
   · simp only [uP',hi,↓reduceIte];have hns_i:=hdisj i₀ i (Ne.symm hi)
     have hpow : ∀ m : ℤ,(y' ^ m) (uP i).succ=((y ^ m) (uP i)).succ:=by
       intro m;induction m using Int.induction_on with
       | zero => rfl
       | succ m ih =>
         rw [_ai,ih,_ai];exact hy'_ne _ (fun h => hns_i (Perm.SameCycle.symm ⟨m,h⟩))
       | pred m ih =>
         rw [_a4,ih,_a4]
         apply y'.injective;rw [_t,
           hy'_ne _ (fun h => hns_i (Perm.SameCycle.symm ⟨-(m : ℤ) - 1,by rw [_a4];exact h⟩)),
           _t]
     rcases hsc_q with ⟨m,hm⟩;exact ⟨m,(hpow m).trans (congrArg Fin.succ hm)⟩

private lemma _cl {d : ℕ} {x4 y4 z4:Perm (Fin (d+4))} {cz:Multiset ℕ}
   (hxyz4:x4 * y4 * z4=1) (htr4:Transitive x4 y4 z4)
   (hx4_0:x4 ⟨0,by omega⟩=⟨1,by omega⟩) (hx4_2:x4 ⟨2,by omega⟩=⟨3,by omega⟩)
   (hy4_1:y4 ⟨1,by omega⟩=⟨0,by omega⟩) (hy4_3:y4 ⟨3,by omega⟩=⟨2,by omega⟩)
   (hz4_0:z4 ⟨0,by omega⟩=⟨0,by omega⟩) (hz4_1:z4 ⟨1,by omega⟩=⟨1,by omega⟩)
   (hz4_2:z4 ⟨2,by omega⟩=⟨2,by omega⟩) (hz4_3:z4 ⟨3,by omega⟩=⟨3,by omega⟩)
   (hfz4:fullCycleType z4=1::ₘ1::ₘ1::ₘ1::ₘcz) :
   let v0:Fin (d+4):=⟨0,by omega⟩
   let v1:Fin (d+4):=⟨1,by omega⟩
   let v2:Fin (d+4):=⟨2,by omega⟩
   let v3:Fin (d+4):=⟨3,by omega⟩
   let s02:Perm (Fin (d+4)):=swap v0 v2;let t:Perm (Fin (d+4)):=s02 * swap v1 v3;let x5:Perm (Fin (d+4)):=t * x4;let z5:Perm (Fin (d+4)):=z4 * t
   x5 * y4 * z5=1∧Transitive x5 y4 z5 ∧
   x5=s02 * x4 * s02⁻¹ ∧
   fullCycleType x5=fullCycleType x4 ∧
   fullCycleType z5=2::ₘ2::ₘcz ∧
   (∀ e:Fin d,s02 e.succ.succ.succ.succ=e.succ.succ.succ.succ) ∧
   s02 v1=v1∧s02 v3=v3 ∧
   (∀ e:Fin d,oL x5 e.succ.succ.succ.succ=oL x4 e.succ.succ.succ.succ) ∧
   (∀ e₁ e₂ : Fin d,x5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ ↔
     x4.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ):=by
 set v0:Fin (d+4):=⟨0,by omega⟩
 set v1:Fin (d+4):=⟨1,by omega⟩
 set v2:Fin (d+4):=⟨2,by omega⟩
 set v3:Fin (d+4):=⟨3,by omega⟩
 set s02:Perm (Fin (d+4)):=swap v0 v2;set s13:Perm (Fin (d+4)):=swap v1 v3;set t:Perm (Fin (d+4)):=s02 * s13;set x5:Perm (Fin (d+4)):=t * x4;set z5:Perm (Fin (d+4)):=z4 * t
 have hs02_ge4 : ∀ e:Fin d,s02 e.succ.succ.succ.succ=e.succ.succ.succ.succ:=fun e =>
   swap_apply_of_ne_of_ne
     (fun h => by have:=congrArg Fin.val h;simp only [Fin.val_succ,v0] at this;omega)
     (fun h => by have:=congrArg Fin.val h;simp only [Fin.val_succ,v2] at this;omega)
 have hs02_v1:s02 v1=v1:=swap_apply_of_ne_of_ne
   (by simp [v0,v1]) (by simp [v1,v2])
 have hs02_v3:s02 v3=v3:=swap_apply_of_ne_of_ne
   (by simp [v0,v3]) (by simp [v2,v3])
 have ht_inv:t * t=1:=by
   have hcomm:s02 * s13=s13 * s02:=by
     apply Perm.Disjoint.commute;intro a
     by_cases h0:a=v0
     · subst h0;right;apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff,v0,v1,v3]
     · by_cases h2:a=v2
       · subst h2;right;apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff,v2,v1,v3]
       · left;exact swap_apply_of_ne_of_ne h0 h2
   calc t * t=s02 * (s13 * s02) * s13:=by dsimp only [t];group
     _=s02 * (s02 * s13) * s13:=by rw [← hcomm]
     _=(s02 * s02) * (s13 * s13):=by group
     _=1:=by simp [s02,s13]
 have hxyz5:x5 * y4 * z5=1:=by
   calc x5 * y4 * z5=t * (x4 * y4 * z4) * t:=by dsimp only [x5,z5];group
     _=1:=by rw [hxyz4,mul_one];exact ht_inv
 have hx5_conj:x5=s02 * x4 * s02⁻¹ := by
   have hconj:x4 * s02 * x4⁻¹ = s13:=by
     apply Equiv.ext;intro a;simp only [Perm.mul_apply,s02,s13]
     by_cases ha1:a=v1
     · have hinv:x4⁻¹ v1=v0:=x4.injective (by rw [_t,hx4_0])
       rw [ha1,hinv,swap_apply_left,hx4_2,swap_apply_left]
     · by_cases ha3:a=v3
       · have hinv:x4⁻¹ v3=v2:=x4.injective (by rw [_t,hx4_2])
         rw [ha3,hinv,swap_apply_right,hx4_0,swap_apply_right]
       · have hne0:x4⁻¹ a≠ v0:=fun h => ha1 (by rw [← hx4_0,← h,_t])
         have hne2:x4⁻¹ a≠ v2:=fun h => ha3 (by rw [← hx4_2,← h,_t])
         rw [swap_apply_of_ne_of_ne hne0 hne2,_t,swap_apply_of_ne_of_ne ha1 ha3]
   have hs13_x4:s13 * x4=x4 * s02:=by rw [← hconj];group
   rw [show s02⁻¹ = s02 from swap_inv v0 v2]
   calc x5=s02 * (s13 * x4):=by dsimp only [x5,t];group
     _=s02 * (x4 * s02):=by rw [hs13_x4]
     _=s02 * x4 * s02:=by group
 have htr5:Transitive x5 y4 z5:=by
   rw [_L hxyz5];rw [_L hxyz4] at htr4;set H:=Subgroup.closure ({x5,y4}:Set (Perm (Fin (d+4))))
   have hx5H:x5 ∈ H:=subset_closure (by simp)
   have hy4H:y4 ∈ H:=subset_closure (by simp)
   have hx5_v0:x5 v0=v3:=by
     rw [hx5_conj,show s02⁻¹ = s02 from swap_inv _ _];simp [Perm.mul_apply,s02,hx4_2,hs02_v3]
   have hx5_v2:x5 v2=v1:=by
     rw [hx5_conj,show s02⁻¹ = s02 from swap_inv _ _];simp [Perm.mul_apply,s02,hx4_0,hs02_v1]
   have hs02_reach : ∀ a:Fin (d+4),∃ g ∈ H,g a=s02 a:=by
     intro a
     by_cases h0:a=v0
     · subst h0;exact ⟨y4 * x5,H.mul_mem hy4H hx5H,by simp [Perm.mul_apply,hx5_v0,hy4_3,s02]⟩
     · by_cases h2:a=v2
       · subst h2;exact ⟨y4 * x5,H.mul_mem hy4H hx5H,by simp [Perm.mul_apply,hx5_v2,hy4_1,s02]⟩
       · exact ⟨1,H.one_mem,(swap_apply_of_ne_of_ne h0 h2).symm⟩
   have hx4_reach : ∀ a:Fin (d+4),∃ g ∈ H,g a=x4 a:=by
     intro a
     have hx4_eq:x4=s02 * x5 * s02:=by
       rw [hx5_conj,show s02⁻¹ = s02 from swap_inv _ _];group;simp [s02]
     rcases hs02_reach a with ⟨g1,hg1,h1⟩;rcases hs02_reach (x5 (s02 a)) with ⟨g2,hg2,h2⟩
     exact ⟨g2 * x5 * g1,H.mul_mem (H.mul_mem hg2 hx5H) hg1,by simp [Perm.mul_apply,h1,h2,hx4_eq]⟩
   intro a b;rcases htr4 a b with ⟨g0,hg0,rfl⟩
   refine closure_induction
     (p:=fun g _ => ∀ e:Fin (d+4),∃ h ∈ H,h e=g e) ?_ ?_ ?_ ?_ hg0 a
   · intro s hs e;rcases hs with hs | hs
     · rw [hs];exact hx4_reach e
     · rw [hs];exact ⟨y4,hy4H,rfl⟩
   · intro e;exact ⟨1,H.one_mem,rfl⟩
   · intro g1 g2 _ _ ih1 ih2 e;rcases ih2 e with ⟨h2,hh2,h2e⟩;rcases ih1 (g2 e) with ⟨h1,hh1,h1e⟩
     exact ⟨h1 * h2,H.mul_mem hh1 hh2,by simp [Perm.mul_apply,h2e,h1e]⟩
   · intro g1 _ ih e;rcases ih (g1⁻¹ e) with ⟨h1,hh1,h1e⟩;rw [_t] at h1e
     exact ⟨h1⁻¹,H.inv_mem hh1,h1.injective (by rw [_t];exact h1e.symm)⟩
 have hfz5:fullCycleType z5=2::ₘ2::ₘcz:=by
   have hns02 : ¬ z4.SameCycle v0 v2:=_aD hz4_0 (by simp [Fin.ext_iff,v0,v2])
   have hm1:=_H z4 hns02;rw [(_ak z4 v0).mpr hz4_0,(_ak z4 v2).mpr hz4_2,hfz4] at hm1
   have hfz4a:fullCycleType (z4 * s02)=2::ₘ1::ₘ1::ₘcz :=
     add_right_cancel (b:={1,1}) (by
       rw [hm1];simp only [insert_eq_cons,← singleton_add];ac_rfl)
   have hza_v1:(z4 * s02) v1=v1:=by simp [Perm.mul_apply,hs02_v1,hz4_1]
   have hza_v3:(z4 * s02) v3=v3:=by simp [Perm.mul_apply,hs02_v3,hz4_3]
   have hns13 : ¬ (z4 * s02).SameCycle v1 v3 :=
     _aD hza_v1 (by simp [Fin.ext_iff,v1,v3])
   have hm2:=_H (z4 * s02) hns13;rw [(_ak _ v1).mpr hza_v1,(_ak _ v3).mpr hza_v3,hfz4a] at hm2
   exact add_right_cancel (b:={1,1}) (by
     rw [show z5=(z4 * s02) * s13 by dsimp only [z5,t];group,hm2]
     simp only [insert_eq_cons,← singleton_add];ac_rfl)
 have hfx5_eq:fullCycleType x5=fullCycleType x4:=by rw [hx5_conj,_a1]
 have hoL_x5 : ∀ e:Fin d,oL x5 e.succ.succ.succ.succ=oL x4 e.succ.succ.succ.succ:=fun e => by
   rw [hx5_conj];have h:=_c8 x4 s02 e.succ.succ.succ.succ;rwa [hs02_ge4 e] at h
 have hx5_sc4 : ∀ e₁ e₂ : Fin d,x5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ ↔
     x4.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ:=fun e₁ e₂ => by
   have h:=_Z x4 s02 e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ
   rwa [← hx5_conj,hs02_ge4 e₁,hs02_ge4 e₂] at h
 exact ⟨hxyz5,htr5,hx5_conj,hfx5_eq,hfz5,hs02_ge4,hs02_v1,hs02_v3,hoL_x5,hx5_sc4⟩

private lemma _d2 {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+4) (p+4) q (Function.update ws i₀ (ws i₀ + 4)) br (2::ₘ2::ₘc) hpp hqq hpq withQ:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns_g,
   hcpp,hcqq,hcpq,huP,hdisj,huQ⟩
 set u:=uP i₀

 set x1:=_n x * swap (y u).succ (0:Fin (d+1));set y1:=_n y * swap u.succ (0:Fin (d+1));set z1:=_n z;have hW1:=_aY hxyz htr u
 have hy1_0:y1 (0:Fin (d+1))=(y u).succ:=by
   rw [show y1 0=_n y (swap u.succ 0 0) from rfl,swap_apply_right,_k]
 have hy1_u:y1 u.succ=0:=by
   rw [show y1 u.succ=_n y (swap u.succ 0 u.succ) from rfl,swap_apply_left,_E]
 have hx1_yu:x1 (y u).succ=0:=by
   rw [show x1 (y u).succ=_n x (swap (y u).succ 0 (y u).succ) from rfl,swap_apply_left,_E]
 set x2:=_n x1 * swap (y1 0).succ (0:Fin (d+2));set y2:=_n y1 * swap (0:Fin (d+1)).succ (0:Fin (d+2));set z2:=_n z1;have hW2:=_aY hW1.1 hW1.2.1 (0:Fin (d+1))
 have hy2_0:y2 (0:Fin (d+2))=(y u).succ.succ:=by
   rw [show y2 0=_n y1 (swap (0:Fin (d+1)).succ 0 0) from rfl,swap_apply_right,_k,hy1_0]
 have hy2_1:y2 (0:Fin (d+1)).succ=0:=by
   rw [show y2 (0:Fin (d+1)).succ=_n y1 (swap (0:Fin (d+1)).succ 0 (0:Fin (d+1)).succ) from rfl,
     swap_apply_left,_E]
 have hx2_0:x2 (0:Fin (d+2))=(0:Fin (d+1)).succ:=by
   rw [show x2 0=_n x1 (swap (y1 0).succ 0 0) from rfl,swap_apply_right,_k,hy1_0,hx1_yu]
 have hx2_yu:x2 (y u).succ.succ=0:=by
   rw [show x2 (y u).succ.succ=_n x1 (swap (y1 0).succ 0 (y u).succ.succ) from rfl,
     hy1_0,swap_apply_left,_E]
 set x3:=_n x2 * swap (y2 0).succ (0:Fin (d+3));set y3:=_n y2 * swap (0:Fin (d+2)).succ (0:Fin (d+3));set z3:=_n z2;have hW3:=_aY hW2.1 hW2.2.1 (0:Fin (d+2))
 have hy3_0:y3 (0:Fin (d+3))=(y u).succ.succ.succ:=by
   rw [show y3 0=_n y2 (swap (0:Fin (d+2)).succ 0 0) from rfl,swap_apply_right,_k,hy2_0]
 have hy3_1:y3 (0:Fin (d+2)).succ=0:=by
   rw [show y3 (0:Fin (d+2)).succ=_n y2 (swap (0:Fin (d+2)).succ 0 (0:Fin (d+2)).succ) from rfl,
     swap_apply_left,_E]
 have hy3_2:y3 (0:Fin (d+1)).succ.succ=(0:Fin (d+2)).succ:=by
   have hne:(0:Fin (d+1)).succ.succ≠ (0:Fin (d+2)).succ:=by
     intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
   rw [show y3 (0:Fin (d+1)).succ.succ=_n y2 (swap (0:Fin (d+2)).succ 0 (0:Fin (d+1)).succ.succ) from rfl,
     swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero _),_k,hy2_1]
 have hx3_0:x3 (0:Fin (d+3))=(0:Fin (d+2)).succ:=by
   rw [show x3 0=_n x2 (swap (y2 0).succ 0 0) from rfl,swap_apply_right,_k,hy2_0,hx2_yu]
 have hx3_1:x3 (0:Fin (d+2)).succ=(0:Fin (d+1)).succ.succ:=by
   have hne:(0:Fin (d+2)).succ≠ (y2 0).succ:=by
     rw [hy2_0];intro h;have:=congrArg Fin.val h;simp at this
   rw [show x3 (0:Fin (d+2)).succ=_n x2 (swap (y2 0).succ 0 (0:Fin (d+2)).succ) from rfl,
     swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero _),_k,hx2_0]
 have hx3_yu:x3 (y u).succ.succ.succ=0:=by
   rw [show x3 (y u).succ.succ.succ=_n x2 (swap (y2 0).succ 0 (y u).succ.succ.succ) from rfl,
     hy2_0,swap_apply_left,_E]
 set x4:=_n x3 * swap (y3 0).succ (0:Fin (d+4));set y4:=_n y3 * swap (0:Fin (d+3)).succ (0:Fin (d+4));set z4:=_n z3;have hW4:=_aY hW3.1 hW3.2.1 (0:Fin (d+3))
 set v0:Fin (d+4):=⟨0,by omega⟩
 set v1:Fin (d+4):=⟨1,by omega⟩
 set v2:Fin (d+4):=⟨2,by omega⟩
 set v3:Fin (d+4):=⟨3,by omega⟩
 have hv0:v0=(0:Fin (d+4)):=rfl;have hv1:v1=(0:Fin (d+3)).succ:=rfl;have hv2:v2=(0:Fin (d+2)).succ.succ:=rfl;have hv3:v3=(0:Fin (d+1)).succ.succ.succ:=rfl
 have hx4_0:x4 v0=v1:=by
   rw [hv0,hv1,show x4 0=_n x3 (swap (y3 0).succ 0 0) from rfl,swap_apply_right,_k,hy3_0,hx3_yu]
 have hx4_1:x4 v1=v2:=by
   have hne:v1≠ (y3 0).succ:=by rw [hy3_0];intro h;have:=congrArg Fin.val h;simp [v1] at this
   rw [show x4 v1=_n x3 (swap (y3 0).succ 0 v1) from rfl,
     swap_apply_of_ne_of_ne hne (by simp [v1]),hv1,_k,hx3_0,hv2]
 have hx4_2:x4 v2=v3:=by
   have hne:v2≠ (y3 0).succ:=by rw [hy3_0];intro h;have:=congrArg Fin.val h;simp [v2] at this
   rw [show x4 v2=_n x3 (swap (y3 0).succ 0 v2) from rfl,
     swap_apply_of_ne_of_ne hne (by simp [v2]),hv2,_k,hx3_1,hv3]
 have hx4_yu:x4 (y u).succ.succ.succ.succ=v0:=by
   rw [hv0,show x4 (y u).succ.succ.succ.succ=_n x3 (swap (y3 0).succ 0 (y u).succ.succ.succ.succ) from rfl,
     hy3_0,swap_apply_left,_E]
 have hy4_1:y4 v1=v0:=by
   rw [hv1,hv0,show y4 (0:Fin (d+3)).succ=_n y3 (swap (0:Fin (d+3)).succ 0 (0:Fin (d+3)).succ) from rfl,
     swap_apply_left,_E]
 have hy4_3:y4 v3=v2:=by
   have hne1:v3≠ (0:Fin (d+3)).succ:=by intro h;have:=congrArg Fin.val h;simp [v3] at this
   rw [show y4 v3=_n y3 (swap (0:Fin (d+3)).succ 0 v3) from rfl,
     swap_apply_of_ne_of_ne hne1 (by simp [v3]),hv3,_k,hy3_2,hv2]
 have hy4_u:y4 u.succ.succ.succ.succ=v3:=by
   have h2u:y2 u.succ.succ=(0:Fin (d+1)).succ:=by
     rw [show y2 u.succ.succ=_n y1 (swap (0:Fin (d+1)).succ 0 u.succ.succ) from rfl,
       swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _)) (Fin.succ_ne_zero _),
       _k,hy1_u]
   have h3u:y3 u.succ.succ.succ=(0:Fin (d+1)).succ.succ:=by
     rw [show y3 u.succ.succ.succ=_n y2 (swap (0:Fin (d+2)).succ 0 u.succ.succ.succ) from rfl,
       swap_apply_of_ne_of_ne (by intro h;have:=congrArg Fin.val h;simp at this) (Fin.succ_ne_zero _),
       _k,h2u]
   rw [show y4 u.succ.succ.succ.succ=_n y3 (swap (0:Fin (d+3)).succ 0 u.succ.succ.succ.succ) from rfl,
     swap_apply_of_ne_of_ne (by intro h;have:=congrArg Fin.val h;simp at this) (Fin.succ_ne_zero _),
     _k,h3u,hv3]
 have hy4_other : ∀ e:Fin d,e≠ u→ y4 e.succ.succ.succ.succ=(y e).succ.succ.succ.succ:=by
   intro e he
   have h1:y1 e.succ=(y e).succ:=by
     rw [show y1 e.succ=_n y (swap u.succ 0 e.succ) from rfl,
       swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne he) (Fin.succ_ne_zero _),_k]
   have h2:y2 e.succ.succ=(y e).succ.succ:=by
     rw [show y2 e.succ.succ=_n y1 (swap (0:Fin (d+1)).succ 0 e.succ.succ) from rfl,
       swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _)) (Fin.succ_ne_zero _),
       _k,h1]
   have h3:y3 e.succ.succ.succ=(y e).succ.succ.succ:=by
     rw [show y3 e.succ.succ.succ=_n y2 (swap (0:Fin (d+2)).succ 0 e.succ.succ.succ) from rfl,
       swap_apply_of_ne_of_ne (by intro h;have:=congrArg Fin.val h;simp at this) (Fin.succ_ne_zero _),
       _k,h2]
   rw [show y4 e.succ.succ.succ.succ=_n y3 (swap (0:Fin (d+3)).succ 0 e.succ.succ.succ.succ) from rfl,
     swap_apply_of_ne_of_ne (by intro h;have:=congrArg Fin.val h;simp at this) (Fin.succ_ne_zero _),
     _k,h3]
 have hfz4:fullCycleType z4=1::ₘ1::ₘ1::ₘ1::ₘc:=by
   rw [hW4.2.2.2.2.1,hW3.2.2.2.2.1,hW2.2.2.2.2.1,hW1.2.2.2.2.1,hfz];simp only [← singleton_add];ac_rfl
 have hz4_0:z4 v0=v0:=by rw [hv0,show z4=_n z3 from rfl,_E]
 have hz4_1:z4 v1=v1:=by rw [hv1,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_E]
 have hz4_2:z4 v2=v2:=by
   rw [hv2,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_k,show z2=_n z1 from rfl,_E]
 have hz4_3:z4 v3=v3:=by
   rw [hv3,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_k,
     show z2=_n z1 from rfl,_k,show z1=_n z from rfl,_E]
 rcases _cl hW4.1 hW4.2.1 hx4_0 hx4_2 hy4_1 hy4_3 hz4_0 hz4_1 hz4_2 hz4_3 hfz4 with
   ⟨hxyz5,htr5,hx5_conj,hfx5_eq4,hfz5,hs02_ge4,_,hs02_v3,hoL_x5,hx5_sc4⟩
 set s02:Perm (Fin (d+4)):=swap v0 v2;set t:Perm (Fin (d+4)):=s02 * swap v1 v3;set x5:Perm (Fin (d+4)):=t * x4;set z5:Perm (Fin (d+4)):=z4 * t;change s02 v3=v3 at hs02_v3

 have hoL_step : ∀ {m : ℕ} (pr:Perm (Fin m)) (a e:Fin m),
     oL (_n pr * swap a.succ (0:Fin (m+1))) e.succ =
       if pr.SameCycle a e then oL pr e+1 else oL pr e:=by
   intro m pr a e
   by_cases hsc:pr.SameCycle a e
   · simp only [hsc,↓reduceIte]
     have hsc':(_n pr * swap a.succ 0).SameCycle a.succ e.succ :=
       (_d pr a a e).mpr hsc
     rw [← _j hsc',_O (_n pr) (_i pr a),
       _A,_V,_j hsc]
   · simp only [hsc,↓reduceIte];have h1 : ¬ (_n pr).SameCycle a.succ e.succ:=fun hc => hsc ((_q pr a e).mp hc);have h2 : ¬ (_n pr).SameCycle (0:Fin (m+1)) e.succ:=fun hc => _i pr e hc.symm;rw [_K (_n pr) h1 h2,_A]
 have hx1_oL : ∀ e:Fin d,oL x1 e.succ=if x.SameCycle (y u) e then oL x e+1 else oL x e :=
   fun e => hoL_step x (y u) e
 have hx2_oL : ∀ e:Fin d,oL x2 e.succ.succ=if x.SameCycle (y u) e then oL x e+2 else oL x e:=by
   intro e;have h:=hoL_step x1 (y1 0) e.succ
   have hsc:x1.SameCycle (y1 0) e.succ↔x.SameCycle (y u) e:=by
     rw [hy1_0];exact _d x (y u) (y u) e
   rw [h,hx1_oL e];simp only [hsc];split_ifs <;> omega
 have hx3_oL : ∀ e:Fin d,oL x3 e.succ.succ.succ=if x.SameCycle (y u) e then oL x e+3 else oL x e:=by
   intro e;have h:=hoL_step x2 (y2 0) e.succ.succ
   have hsc:x2.SameCycle (y2 0) e.succ.succ↔x.SameCycle (y u) e:=by
     rw [hy2_0,_d x1,_d x]
   rw [h,hx2_oL e];simp only [hsc];split_ifs <;> omega
 have hx4_oL : ∀ e:Fin d,oL x4 e.succ.succ.succ.succ=if x.SameCycle (y u) e then oL x e+4 else oL x e:=by
   intro e;have h:=hoL_step x3 (y3 0) e.succ.succ.succ
   have hsc:x3.SameCycle (y3 0) e.succ.succ.succ↔x.SameCycle (y u) e:=by
     rw [hy3_0,_d x2,_d x1,_d x]
   rw [h,hx3_oL e];simp only [hsc];split_ifs <;> omega
 have hy1_oL : ∀ e:Fin d,oL y1 e.succ=if y.SameCycle u e then oL y e+1 else oL y e :=
   fun e => hoL_step y u e
 have hsc_y1_0 : ∀ e:Fin d,y1.SameCycle (0:Fin (d+1)) e.succ↔y.SameCycle u e:=fun e =>
   ⟨fun hc => (_d y u u e).mp (hW1.2.2.2.2.2.2.2.1.trans hc),
    fun hc => hW1.2.2.2.2.2.2.2.1.symm.trans ((_d y u u e).mpr hc)⟩
 have hy2_oL : ∀ e:Fin d,oL y2 e.succ.succ=if y.SameCycle u e then oL y e+2 else oL y e:=by
   intro e;have h:=hoL_step y1 0 e.succ
   rw [h,hy1_oL e];simp only [hsc_y1_0];split_ifs <;> omega
 have hsc_y2_0 : ∀ e:Fin d,y2.SameCycle (0:Fin (d+2)) e.succ.succ↔y.SameCycle u e:=fun e =>
   ⟨fun hc => (hsc_y1_0 e).mp ((_d y1 0 0 e.succ).mp (hW2.2.2.2.2.2.2.2.1.trans hc)),
    fun hc => hW2.2.2.2.2.2.2.2.1.symm.trans ((_d y1 0 0 e.succ).mpr ((hsc_y1_0 e).mpr hc))⟩
 have hy3_oL : ∀ e:Fin d,oL y3 e.succ.succ.succ=if y.SameCycle u e then oL y e+3 else oL y e:=by
   intro e;have h:=hoL_step y2 0 e.succ.succ
   rw [h,hy2_oL e];simp only [hsc_y2_0];split_ifs <;> omega
 have hsc_y3_0 : ∀ e:Fin d,y3.SameCycle (0:Fin (d+3)) e.succ.succ.succ↔y.SameCycle u e:=fun e =>
   ⟨fun hc => (hsc_y2_0 e).mp ((_d y2 0 0 e.succ.succ).mp (hW3.2.2.2.2.2.2.2.1.trans hc)),
    fun hc => hW3.2.2.2.2.2.2.2.1.symm.trans ((_d y2 0 0 e.succ.succ).mpr ((hsc_y2_0 e).mpr hc))⟩
 have hy4_oL : ∀ e:Fin d,oL y4 e.succ.succ.succ.succ=if y.SameCycle u e then oL y e+4 else oL y e:=by
   intro e;have h:=hoL_step y3 0 e.succ.succ.succ
   rw [h,hy3_oL e];simp only [hsc_y3_0];split_ifs <;> omega
 have hchain : ∀ {A B C D E:Multiset ℕ} {k : ℕ},
     B+{k}=A+{k+1}→ C+{k+1}=B+{k+2} →
     D+{k+2}=C+{k+3}→ E+{k+3}=D+{k+4}→ E+{k}=A+{k+4}:=by
   intro A B C D E k h1 h2 h3 h4
   have h12:C+{k}=A+{k+2}:=add_right_cancel (b:={k+1}) (by
     calc C+{k}+{k+1}=(C+{k+1})+{k}:=by ac_rfl
       _=(B+{k})+{k+2}:=by rw [h2];ac_rfl
       _=A+{k+2}+{k+1}:=by rw [h1];ac_rfl)
   have h34:E+{k+2}=C+{k+4}:=add_right_cancel (b:={k+3}) (by
     calc E+{k+2}+{k+3}=(E+{k+3})+{k+2}:=by ac_rfl
       _=(D+{k+2})+{k+4}:=by rw [h4];ac_rfl
       _=C+{k+4}+{k+3}:=by rw [h3];ac_rfl)
   exact add_right_cancel (b:={k+2}) (by
     calc E+{k}+{k+2}=(E+{k+2})+{k}:=by ac_rfl
       _=(C+{k})+{k+4}:=by rw [h34];ac_rfl
       _=A+{k+4}+{k+2}:=by rw [h12];ac_rfl)
 have hox_yu:oL x (y u)=p:=(_j (huP i₀).2).symm.trans hg₁
 have hfx4:fullCycleType x4+{p}=fullCycleType x+{p+4}:=by
   refine hchain (B:=fullCycleType x1) (C:=fullCycleType x2) (D:=fullCycleType x3) (k:=p) ?_ ?_ ?_ ?_
   · simpa [hox_yu] using hW1.2.2.1
   · have h0:=hW2.2.2.1;rw [hy1_0,hx1_oL (y u),if_pos (Perm.SameCycle.refl _ _),hox_yu] at h0;exact h0
   · have h0:=hW3.2.2.1;rw [hy2_0,hx2_oL (y u),if_pos (Perm.SameCycle.refl _ _),hox_yu] at h0;exact h0
   · have h0:=hW4.2.2.1;rw [hy3_0,hx3_oL (y u),if_pos (Perm.SameCycle.refl _ _),hox_yu] at h0;exact h0
 have hfx5:fullCycleType x5=(p+4)::ₘq::ₘMultiset.replicate (d+4 - (p+4) - q) 1:=by
   rw [hfx5_eq4,show d+4 - (p+4) - q=d - p - q by omega]
   exact add_right_cancel (b:={p}) (by rw [hfx4,hfx];simp only [← singleton_add];ac_rfl)
 have hoy_u:oL y u=ws i₀ := (huP i₀).1
 have hfy4:fullCycleType y4+{ws i₀}=fullCycleType y+{ws i₀ + 4}:=by
   refine hchain (B:=fullCycleType y1) (C:=fullCycleType y2) (D:=fullCycleType y3) (k:=ws i₀) ?_ ?_ ?_ ?_
   · simpa [hoy_u] using hW1.2.2.2.1
   · have h0:=hW2.2.2.2.1;rw [hW1.2.2.2.2.2.1,hoy_u] at h0;exact h0
   · have h0:=hW3.2.2.2.1;rw [hW2.2.2.2.2.2.1,hW1.2.2.2.2.2.1,hoy_u] at h0;exact h0
   · have h0:=hW4.2.2.2.1;rw [hW3.2.2.2.2.2.1,hW2.2.2.2.2.2.1,hW1.2.2.2.2.2.1,hoy_u] at h0;exact h0
 have hfy5:fullCycleType y4=(ofFn (Function.update ws i₀ (ws i₀ + 4)):Multiset ℕ)+br :=
   add_right_cancel (b:={ws i₀}) (by
     rw [hfy4,hfy,show (ofFn (Function.update ws i₀ (ws i₀ + 4)):Multiset ℕ)+br+{ws i₀} =
       ((ofFn (Function.update ws i₀ (ws i₀ + 4)):Multiset ℕ)+{ws i₀})+br by ac_rfl,
       _ad ws i₀ 4];ac_rfl)
 have hx5_sc : ∀ e₁ e₂ : Fin d,x5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔x.SameCycle e₁ e₂ := by
   intro e₁ e₂
   rw [hx5_sc4,_d x3,_d x2,
       _d x1,_d x]
 have hy4_sc : ∀ e₁ e₂ : Fin d,y4.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔y.SameCycle e₁ e₂ := by
   intro e₁ e₂
   rw [_d y3,_d y2,
       _d y1,_d y]
 have hx5_y4 : ∀ e:Fin d,x5.SameCycle (y4 e.succ.succ.succ.succ) (y e).succ.succ.succ.succ:=by
   intro e
   by_cases he:e=u
   · rw [he,hy4_u,hx5_conj,← hs02_v3,← hs02_ge4 (y u),_Z];refine Perm.SameCycle.symm ⟨4,?_⟩;rw [show (4 : ℤ)=(4 : ℕ) from rfl,zpow_natCast]
     calc (x4 ^ 4) (y u).succ.succ.succ.succ
         = x4 (x4 (x4 (x4 (y u).succ.succ.succ.succ))):=by simp [pow_succ',Perm.mul_apply]
       _=v3:=by rw [hx4_yu,hx4_0,hx4_1,hx4_2]
   · rw [hy4_other e he]
 have hy4_ne : ∀ e:Fin d,y e≠ e→ y4 e.succ.succ.succ.succ≠ e.succ.succ.succ.succ:=by
   intro e hne
   by_cases he:e=u
   · rw [he,hy4_u];intro h;have:=congrArg Fin.val h;simp [v3] at this
   · rw [hy4_other e he];intro h;apply hne;apply Fin.ext;have:=congrArg Fin.val h;simp at this;exact this
 refine ⟨x5,y4,z5,g₁.succ.succ.succ.succ,g₂.succ.succ.succ.succ,
   fun i => (uP i).succ.succ.succ.succ,fun i => (uQ i).succ.succ.succ.succ,
   hxyz5,htr5,hfx5,hfy5,hfz5,
   by rw [hoL_x5,hx4_oL,if_pos (huP i₀).2.symm,hg₁],
   by rw [hoL_x5,hx4_oL,if_neg (fun hc => hns_g ((huP i₀).2.trans hc)),hg₂],
   fun hc => hns_g ((hx5_sc g₁ g₂).mp hc),
   fun hpp_t => let ⟨e,he,h1,h2⟩:=hcpp hpp_t
     ⟨e.succ.succ.succ.succ,hy4_ne e he,(hx5_sc g₁ e).mpr h1,((hx5_sc g₁ (y e)).mpr h2).trans (hx5_y4 e).symm⟩,
   fun hqq_t => let ⟨e,he,h1,h2⟩:=hcqq hqq_t
     ⟨e.succ.succ.succ.succ,hy4_ne e he,(hx5_sc g₂ e).mpr h1,((hx5_sc g₂ (y e)).mpr h2).trans (hx5_y4 e).symm⟩,
   fun hpq_t => let ⟨e,he,h1,h2⟩:=hcpq hpq_t
     ⟨e.succ.succ.succ.succ,hy4_ne e he,(hx5_sc g₁ e).mpr h1,((hx5_sc g₂ (y e)).mpr h2).trans (hx5_y4 e).symm⟩,
   fun i => by
     by_cases hi:i=i₀
     · subst hi;simp only [Function.update_self]
       exact ⟨by rw [hy4_oL,if_pos (Perm.SameCycle.refl _ _),(huP i).1],
         ((hx5_sc g₁ (y (uP i))).mpr (huP i).2).trans (hx5_y4 (uP i)).symm⟩
     · simp only [Function.update_of_ne hi]
       exact ⟨by rw [hy4_oL,if_neg (hdisj i₀ i (Ne.symm hi)),(huP i).1],
         ((hx5_sc g₁ (y (uP i))).mpr (huP i).2).trans (hx5_y4 (uP i)).symm⟩,
   fun i j hij hc => hdisj i j hij ((hy4_sc (uP i) (uP j)).mp hc),
   fun hwq i => let ⟨h1,h2⟩:=huQ hwq i
     ⟨(hy4_sc (uP i) (uQ i)).mpr h1,((hx5_sc g₂ (y (uQ i))).mpr h2).trans (hx5_y4 (uQ i)).symm⟩⟩

private lemma _ca :
   _l 2 8 6 2 ![4,4] 0 (Multiset.replicate 4 2) true false true true ∧
   _l 2 8 4 4 ![4,4] 0 (Multiset.replicate 4 2) true true true true:=by
 constructor
 · let x:Perm (Fin 8):=⟨![6,4,5,7,2,0,1,3],![5,6,4,7,1,2,0,3],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,0,5,6,7,4],![3,0,1,2,7,4,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![4,5,7,6,0,1,3,2],![4,5,7,6,0,1,3,2],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[true,true],by decide⟩
     · exact ⟨[false,true,false],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[true,false,true],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[true,false],by decide⟩)
   have hcx:=_e x ([[0,6,1,4,2,5],[3,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3],[4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,4],[1,5],[2,7],[3,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=6::ₘ2::ₘMultiset.replicate (8 - 6 - 2) 1:=by rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![4,4]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 0=6:=hcx.2.1 [0,6,1,4,2,5] (by decide) 0 (by decide)
   have hg2:oL x 3=2:=hcx.2.1 [3,7] (by decide) 3 (by decide)
   have hns : ¬ x.SameCycle 0 3:=hcx.2.2.2 [0,6,1,4,2,5] [3,7] (by decide) (by decide) (by decide) 0 3 (by decide) (by decide)
   refine ⟨x,y,z,0,3,![0,4],![2,6],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,
     fun _ => ⟨0,by decide,hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 0 (by decide) (by decide),
       hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 (y 0) (by decide) (by decide)⟩,
     fun h => Bool.noConfusion h,
     fun _ => ⟨2,by decide,hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 2 (by decide) (by decide),
       hcx.2.2.1 [3,7] (by decide) 3 (y 2) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3] (by decide) 0 (by decide),
         hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 (y 0) (by decide) (by decide)⟩
     · exact ⟨hcy.2.1 [4,5,6,7] (by decide) 4 (by decide),
         hcx.2.2.1 [0,6,1,4,2,5] (by decide) 0 (y 4) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i <;> fin_cases j
     · exact absurd rfl hij
     · exact hcy.2.2.2 [0,1,2,3] [4,5,6,7] (by decide) (by decide) (by decide) 0 4 (by decide) (by decide)
     · exact hcy.2.2.2 [4,5,6,7] [0,1,2,3] (by decide) (by decide) (by decide) 4 0 (by decide) (by decide)
     · exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3] (by decide) 0 2 (by decide) (by decide),
         hcx.2.2.1 [3,7] (by decide) 3 (y 2) (by decide) (by decide)⟩
     · exact ⟨hcy.2.2.1 [4,5,6,7] (by decide) 4 6 (by decide) (by decide),
         hcx.2.2.1 [3,7] (by decide) 3 (y 6) (by decide) (by decide)⟩
 · let x:Perm (Fin 8):=⟨![6,2,4,0,5,1,7,3],![3,5,1,7,2,4,0,6],by decide,by decide⟩
   let y:Perm (Fin 8):=⟨![1,2,3,0,5,6,7,4],![3,0,1,2,7,4,5,6],by decide,by decide⟩
   let z:Perm (Fin 8):=⟨![2,4,0,6,1,7,3,5],![2,4,0,6,1,7,3,5],by decide,by decide⟩
   have hxyz:x * y * z=1:=by decide
   have htr:Transitive x y z:=_s hxyz (fun v => by
     fin_cases v
     · exact ⟨[],by decide⟩
     · exact ⟨[true],by decide⟩
     · exact ⟨[false,true],by decide⟩
     · exact ⟨[false,false,false],by decide⟩
     · exact ⟨[true,false,false],by decide⟩
     · exact ⟨[false,true,false,false],by decide⟩
     · exact ⟨[false],by decide⟩
     · exact ⟨[false,false],by decide⟩)
   have hcx:=_e x ([[0,6,7,3],[1,2,4,5]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcy:=_e y ([[0,1,2,3],[4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hcz:=_e z ([[0,2],[1,4],[3,6],[5,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   have hfx:fullCycleType x=4::ₘ4::ₘMultiset.replicate (8 - 4 - 4) 1:=by rw [hcx.1];decide
   have hfy:fullCycleType y=(ofFn ![4,4]:Multiset ℕ)+0:=by rw [hcy.1];decide
   have hfz:fullCycleType z=Multiset.replicate 4 2:=by rw [hcz.1];decide
   have hg1:oL x 0=4:=hcx.2.1 [0,6,7,3] (by decide) 0 (by decide)
   have hg2:oL x 1=4:=hcx.2.1 [1,2,4,5] (by decide) 1 (by decide)
   have hns : ¬ x.SameCycle 0 1:=hcx.2.2.2 [0,6,7,3] [1,2,4,5] (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
   refine ⟨x,y,z,0,1,![2,5],![0,4],hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,
     fun _ => ⟨6,by decide,hcx.2.2.1 [0,6,7,3] (by decide) 0 6 (by decide) (by decide),
       hcx.2.2.1 [0,6,7,3] (by decide) 0 (y 6) (by decide) (by decide)⟩,
     fun _ => ⟨1,by decide,hcx.2.2.1 [1,2,4,5] (by decide) 1 1 (by decide) (by decide),
       hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 1) (by decide) (by decide)⟩,
     fun _ => ⟨0,by decide,hcx.2.2.1 [0,6,7,3] (by decide) 0 0 (by decide) (by decide),
       hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 0) (by decide) (by decide)⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     · exact ⟨hcy.2.1 [0,1,2,3] (by decide) 2 (by decide),
         hcx.2.2.1 [0,6,7,3] (by decide) 0 (y 2) (by decide) (by decide)⟩
     · exact ⟨hcy.2.1 [4,5,6,7] (by decide) 5 (by decide),
         hcx.2.2.1 [0,6,7,3] (by decide) 0 (y 5) (by decide) (by decide)⟩
   · intro i j hij;fin_cases i <;> fin_cases j
     · exact absurd rfl hij
     · exact hcy.2.2.2 [0,1,2,3] [4,5,6,7] (by decide) (by decide) (by decide) 2 5 (by decide) (by decide)
     · exact hcy.2.2.2 [4,5,6,7] [0,1,2,3] (by decide) (by decide) (by decide) 5 2 (by decide) (by decide)
     · exact absurd rfl hij
   · intro _ i;fin_cases i
     · exact ⟨hcy.2.2.1 [0,1,2,3] (by decide) 2 0 (by decide) (by decide),
         hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 0) (by decide) (by decide)⟩
     · exact ⟨hcy.2.2.1 [4,5,6,7] (by decide) 5 4 (by decide) (by decide),
         hcx.2.2.1 [1,2,4,5] (by decide) 1 (y 4) (by decide) (by decide)⟩

private lemma _bT {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z) {u1 u2:Fin d} (hne:u1≠ u2) :
   ∃ (x5 y5 z5:Perm (Fin (d+4))),
     x5 * y5 * z5=1∧Transitive x5 y5 z5 ∧
     (x.SameCycle (y u1) (y u2) →
       fullCycleType x5+{oL x (y u1)}=fullCycleType x+{oL x (y u1)+4} ∧
       (∀ e:Fin d,x.SameCycle (y u1) e→ oL x5 e.succ.succ.succ.succ=oL x e+4) ∧
       (∀ e:Fin d,¬ x.SameCycle (y u1) e→ oL x5 e.succ.succ.succ.succ=oL x e)) ∧
     (¬ x.SameCycle (y u1) (y u2) →
       fullCycleType x5+{oL x (y u1),oL x (y u2)} =
         fullCycleType x+{oL x (y u1)+2,oL x (y u2)+2} ∧
       (∀ e:Fin d,x.SameCycle (y u1) e→ oL x5 e.succ.succ.succ.succ=oL x e+2) ∧
       (∀ e:Fin d,x.SameCycle (y u2) e→ oL x5 e.succ.succ.succ.succ=oL x e+2)) ∧
     (y.SameCycle u1 u2 →
       fullCycleType y5+{oL y u1}=fullCycleType y+{oL y u1+4} ∧
       (∀ e:Fin d,y.SameCycle u1 e→ oL y5 e.succ.succ.succ.succ=oL y e+4) ∧
       (∀ e:Fin d,¬ y.SameCycle u1 e→ oL y5 e.succ.succ.succ.succ=oL y e)) ∧
     (¬ y.SameCycle u1 u2 →
       fullCycleType y5+{oL y u1,oL y u2}=fullCycleType y+{oL y u1+2,oL y u2+2} ∧
       (∀ e:Fin d,y.SameCycle u1 e→ oL y5 e.succ.succ.succ.succ=oL y e+2) ∧
       (∀ e:Fin d,y.SameCycle u2 e→ oL y5 e.succ.succ.succ.succ=oL y e+2) ∧
       (∀ e:Fin d,¬ y.SameCycle u1 e→ ¬ y.SameCycle u2 e→ oL y5 e.succ.succ.succ.succ=oL y e)) ∧
     fullCycleType z5=2::ₘ2::ₘfullCycleType z ∧
     (∀ e₁ e₂ : Fin d,x5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔x.SameCycle e₁ e₂) ∧
     (∀ e₁ e₂ : Fin d,y5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔y.SameCycle e₁ e₂) ∧
     (∀ e:Fin d,x5.SameCycle (y5 e.succ.succ.succ.succ) (y e).succ.succ.succ.succ) ∧
     (∀ e:Fin d,y e≠ e→ y5 e.succ.succ.succ.succ≠ e.succ.succ.succ.succ):=by

 set x1:=_n x * swap (y u1).succ (0:Fin (d+1));set y1:=_n y * swap u1.succ (0:Fin (d+1));set z1:=_n z;have hW1:=_aY hxyz htr u1;have hxyz1:x1 * y1 * z1=1:=hW1.1;have htr1:Transitive x1 y1 z1:=hW1.2.1
 have hy1_0:y1 (0:Fin (d+1))=(y u1).succ:=by
   rw [show y1 0=_n y (swap u1.succ 0 0) from rfl,swap_apply_right,_k]
 have hy1_u1:y1 u1.succ=0:=by
   rw [show y1 u1.succ=_n y (swap u1.succ 0 u1.succ) from rfl,swap_apply_left,_E]
 have hx1_yu1:x1 (y u1).succ=0:=by
   rw [show x1 (y u1).succ=_n x (swap (y u1).succ 0 (y u1).succ) from rfl,swap_apply_left,_E]

 set x2:=_n x1 * swap (y1 0).succ (0:Fin (d+2));set y2:=_n y1 * swap (0:Fin (d+1)).succ (0:Fin (d+2));set z2:=_n z1;have hW2:=_aY hxyz1 htr1 (0:Fin (d+1));have hxyz2:x2 * y2 * z2=1:=hW2.1;have htr2:Transitive x2 y2 z2:=hW2.2.1
 have hy2_0:y2 (0:Fin (d+2))=(y u1).succ.succ:=by
   rw [show y2 0=_n y1 (swap (0:Fin (d+1)).succ 0 0) from rfl,
     swap_apply_right,_k,hy1_0]
 have hy2_1:y2 (0:Fin (d+1)).succ=0:=by
   rw [show y2 (0:Fin (d+1)).succ=_n y1 (swap (0:Fin (d+1)).succ 0 (0:Fin (d+1)).succ) from rfl,
     swap_apply_left,_E]
 have hy2_u1:y2 u1.succ.succ=(0:Fin (d+1)).succ:=by
   have hne1:u1.succ.succ≠ (0:Fin (d+1)).succ:=(Fin.succ_injective _).ne (Fin.succ_ne_zero _)
   rw [show y2 u1.succ.succ=_n y1 (swap (0:Fin (d+1)).succ 0 u1.succ.succ) from rfl,
     swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_k,hy1_u1]
 have hy2_u2:y2 u2.succ.succ=(y u2).succ.succ:=by
   have h1:u2.succ≠ u1.succ:=(Fin.succ_injective _).ne hne.symm;have h2:u2.succ.succ≠ (0:Fin (d+1)).succ:=(Fin.succ_injective _).ne (Fin.succ_ne_zero _)
   have hy1_u2:y1 u2.succ=(y u2).succ:=by
     rw [show y1 u2.succ=_n y (swap u1.succ 0 u2.succ) from rfl,
       swap_apply_of_ne_of_ne h1 (Fin.succ_ne_zero _),_k]
   rw [show y2 u2.succ.succ=_n y1 (swap (0:Fin (d+1)).succ 0 u2.succ.succ) from rfl,
     swap_apply_of_ne_of_ne h2 (Fin.succ_ne_zero _),_k,hy1_u2]
 have hx2_0:x2 (0:Fin (d+2))=(0:Fin (d+1)).succ:=by
   rw [show x2 0=_n x1 (swap (y1 0).succ 0 0) from rfl,
     swap_apply_right,_k,hy1_0,hx1_yu1]

 set x3:=_n x2 * swap (y2 u2.succ.succ).succ (0:Fin (d+3));set y3:=_n y2 * swap u2.succ.succ.succ (0:Fin (d+3));set z3:=_n z2;have hW3:=_aY hxyz2 htr2 u2.succ.succ;have hxyz3:x3 * y3 * z3=1:=hW3.1;have htr3:Transitive x3 y3 z3:=hW3.2.1
 have hy3_0:y3 (0:Fin (d+3))=(y u2).succ.succ.succ:=by
   rw [show y3 0=_n y2 (swap u2.succ.succ.succ 0 0) from rfl,
     swap_apply_right,_k,hy2_u2]
 have hy3_u2:y3 u2.succ.succ.succ=0:=by
   rw [show y3 u2.succ.succ.succ=_n y2 (swap u2.succ.succ.succ 0 u2.succ.succ.succ) from rfl,
     swap_apply_left,_E]
 have hx3_yu2:x3 (y u2).succ.succ.succ=0:=by
   rw [show x3 (y u2).succ.succ.succ=_n x2 (swap (y2 u2.succ.succ).succ 0 (y u2).succ.succ.succ) from rfl,
     hy2_u2,swap_apply_left,_E]

 set x4:=_n x3 * swap (y3 0).succ (0:Fin (d+4));set y4:=_n y3 * swap (0:Fin (d+3)).succ (0:Fin (d+4));set z4:=_n z3;have hW4:=_aY hxyz3 htr3 (0:Fin (d+3));have hxyz4:x4 * y4 * z4=1:=hW4.1;have htr4:Transitive x4 y4 z4:=hW4.2.1

 set v0:Fin (d+4):=⟨0,by omega⟩
 set v1:Fin (d+4):=⟨1,by omega⟩
 set v2:Fin (d+4):=⟨2,by omega⟩
 set v3:Fin (d+4):=⟨3,by omega⟩
 have hv0_eq:v0=(0:Fin (d+4)):=rfl;have hv1_eq:v1=(0:Fin (d+3)).succ:=rfl;have hv2_eq:v2=(0:Fin (d+2)).succ.succ:=rfl;have hv3_eq:v3=(0:Fin (d+1)).succ.succ.succ:=rfl
 have hs4_ge4 : ∀ e:Fin d,4≤ e.succ.succ.succ.succ.val:=fun e => by
   simp only [Fin.val_succ];omega

 have hx4_v0:x4 v0=v1:=by
   rw [hv0_eq,hv1_eq,show x4 0=_n x3 (swap (y3 0).succ 0 0) from rfl,
     swap_apply_right,_k,hy3_0,hx3_yu2]
 have hx4_v2:x4 v2=v3:=by
   have h3_1:x3 (0:Fin (d+2)).succ=(0:Fin (d+1)).succ.succ:=by
     have hne_a:(0:Fin (d+2)).succ≠ (y2 u2.succ.succ).succ:=by
       rw [hy2_u2];intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
     rw [show x3 (0:Fin (d+2)).succ=_n x2 (swap (y2 u2.succ.succ).succ 0 (0:Fin (d+2)).succ) from rfl,
       swap_apply_of_ne_of_ne hne_a (Fin.succ_ne_zero _),_k,hx2_0]
   have hne_b:v2≠ (y3 0).succ:=by
     rw [hy3_0];intro h;have:=congrArg Fin.val h;simp only [v2,Fin.val_succ] at this;omega
   have hne_c:v2≠ (0:Fin (d+4)):=by
     intro h;have:=congrArg Fin.val h;simp only [v2,Fin.val_zero] at this;omega
   rw [show x4 v2=_n x3 (swap (y3 0).succ 0 v2) from rfl,
     swap_apply_of_ne_of_ne hne_b hne_c,hv2_eq,_k,h3_1,hv3_eq]
 have hy4_v1:y4 v1=v0:=by
   rw [hv1_eq,hv0_eq,
     show y4 (0:Fin (d+3)).succ=_n y3 (swap (0:Fin (d+3)).succ 0 (0:Fin (d+3)).succ) from rfl,
     swap_apply_left,_E]
 have hy4_v3:y4 v3=v2:=by
   have h3_2:y3 (0:Fin (d+1)).succ.succ=(0:Fin (d+2)).succ:=by
     have hne_a:(0:Fin (d+1)).succ.succ≠ u2.succ.succ.succ:=by
       intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
     rw [show y3 (0:Fin (d+1)).succ.succ=_n y2 (swap u2.succ.succ.succ 0 (0:Fin (d+1)).succ.succ) from rfl,
       swap_apply_of_ne_of_ne hne_a (Fin.succ_ne_zero _),_k,hy2_1]
   have hne_b:v3≠ (0:Fin (d+3)).succ:=by
     intro h;have:=congrArg Fin.val h;simp only [v3,Fin.val_succ,Fin.val_zero] at this;omega
   have hne_c:v3≠ (0:Fin (d+4)):=by
     intro h;have:=congrArg Fin.val h;simp only [v3,Fin.val_zero] at this;omega
   rw [show y4 v3=_n y3 (swap (0:Fin (d+3)).succ 0 v3) from rfl,
     swap_apply_of_ne_of_ne hne_b hne_c,hv3_eq,_k,h3_2,hv2_eq]
 have hy4_u1:y4 u1.succ.succ.succ.succ=v3:=by
   have h3_u1:y3 u1.succ.succ.succ=(0:Fin (d+1)).succ.succ:=by
     have hne_a:u1.succ.succ.succ≠ u2.succ.succ.succ:=fun h => hne (by
       have:=congrArg Fin.val h;simp only [Fin.val_succ] at this;exact Fin.ext (by omega))
     rw [show y3 u1.succ.succ.succ=_n y2 (swap u2.succ.succ.succ 0 u1.succ.succ.succ) from rfl,
       swap_apply_of_ne_of_ne hne_a (Fin.succ_ne_zero _),_k,hy2_u1]
   have hne_b:u1.succ.succ.succ.succ≠ (0:Fin (d+3)).succ:=by
     intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
   rw [show y4 u1.succ.succ.succ.succ=_n y3 (swap (0:Fin (d+3)).succ 0 u1.succ.succ.succ.succ) from rfl,
     swap_apply_of_ne_of_ne hne_b (Fin.succ_ne_zero _),_k,h3_u1,hv3_eq]
 have hy4_u2:y4 u2.succ.succ.succ.succ=v1:=by
   have hne_b:u2.succ.succ.succ.succ≠ (0:Fin (d+3)).succ:=by
     intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
   rw [show y4 u2.succ.succ.succ.succ=_n y3 (swap (0:Fin (d+3)).succ 0 u2.succ.succ.succ.succ) from rfl,
     swap_apply_of_ne_of_ne hne_b (Fin.succ_ne_zero _),_k,hy3_u2,hv1_eq]
 have hy4_other : ∀ e:Fin d,e≠ u1→ e≠ u2 →
     y4 e.succ.succ.succ.succ=(y e).succ.succ.succ.succ:=by
   intro e he1 he2
   have h1:y1 e.succ=(y e).succ:=by
     rw [show y1 e.succ=_n y (swap u1.succ 0 e.succ) from rfl,
       swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne he1) (Fin.succ_ne_zero _),_k]
   have h2:y2 e.succ.succ=(y e).succ.succ:=by
     rw [show y2 e.succ.succ=_n y1 (swap (0:Fin (d+1)).succ 0 e.succ.succ) from rfl,
       swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _)) (Fin.succ_ne_zero _),
       _k,h1]
   have h3:y3 e.succ.succ.succ=(y e).succ.succ.succ:=by
     have hne_a:e.succ.succ.succ≠ u2.succ.succ.succ:=fun h => he2 (by
       have:=congrArg Fin.val h;simp only [Fin.val_succ] at this;exact Fin.ext (by omega))
     rw [show y3 e.succ.succ.succ=_n y2 (swap u2.succ.succ.succ 0 e.succ.succ.succ) from rfl,
       swap_apply_of_ne_of_ne hne_a (Fin.succ_ne_zero _),_k,h2]
   have hne_b:e.succ.succ.succ.succ≠ (0:Fin (d+3)).succ:=by
     intro h;have:=congrArg Fin.val h;simp only [Fin.val_succ,Fin.val_zero] at this;omega
   rw [show y4 e.succ.succ.succ.succ=_n y3 (swap (0:Fin (d+3)).succ 0 e.succ.succ.succ.succ) from rfl,
     swap_apply_of_ne_of_ne hne_b (Fin.succ_ne_zero _),_k,h3]
 have hz4_v0:z4 v0=v0:=by rw [hv0_eq,show z4=_n z3 from rfl,_E]
 have hz4_v1:z4 v1=v1:=by
   rw [hv1_eq,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_E]
 have hz4_v2:z4 v2=v2:=by
   rw [hv2_eq,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_k,
     show z2=_n z1 from rfl,_E]
 have hz4_v3:z4 v3=v3:=by
   rw [hv3_eq,show z4=_n z3 from rfl,_k,show z3=_n z2 from rfl,_k,
     show z2=_n z1 from rfl,_k,show z1=_n z from rfl,_E]

 have hfz4:fullCycleType z4=1::ₘ1::ₘ1::ₘ1::ₘfullCycleType z:=by
   rw [hW4.2.2.2.2.1,hW3.2.2.2.2.1,hW2.2.2.2.2.1,hW1.2.2.2.2.1];simp only [← singleton_add];ac_rfl
 rcases _cl hxyz4 htr4 hx4_v0 hx4_v2 hy4_v1 hy4_v3 hz4_v0 hz4_v1 hz4_v2 hz4_v3 hfz4 with
   ⟨hxyz5,htr5,hx5_conj,_,hfz5,hs02_ge4,hs02_v1,hs02_v3,hoL_x5,hx5_sc4⟩
 set s02:Perm (Fin (d+4)):=swap v0 v2;set s13:Perm (Fin (d+4)):=swap v1 v3;set t:Perm (Fin (d+4)):=s02 * s13;set x5:Perm (Fin (d+4)):=t * x4;set y5:Perm (Fin (d+4)):=y4;set z5:Perm (Fin (d+4)):=z4 * t;change s02 v1=v1 at hs02_v1;change s02 v3=v3 at hs02_v3

 have hx4_sc : ∀ e₁ e₂ : Fin d,x4.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔x.SameCycle e₁ e₂ := by
   intro e₁ e₂
   rw [_d x3,_d x2,
       _d x1,_d x]
 have hy4_sc : ∀ e₁ e₂ : Fin d,y4.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔y.SameCycle e₁ e₂ := by
   intro e₁ e₂
   rw [_d y3,_d y2,
       _d y1,_d y]
 have hx5_sc : ∀ e₁ e₂ : Fin d,x5.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ↔x.SameCycle e₁ e₂ :=
   fun e₁ e₂ => (hx5_sc4 e₁ e₂).trans (hx4_sc e₁ e₂)

 have hoL_step : ∀ {m : ℕ} (p:Perm (Fin m)) (u e:Fin m),
     oL (_n p * swap u.succ (0:Fin (m+1))) e.succ =
       if p.SameCycle u e then oL p e+1 else oL p e:=by
   intro m p u e
   by_cases hsc:p.SameCycle u e
   · simp only [hsc,↓reduceIte]
     have hsc':(_n p * swap u.succ 0).SameCycle u.succ e.succ :=
       (_d p u u e).mpr hsc
     rw [← _j hsc',_O (_n p) (_i p u),
       _A,_V,_j hsc]
   · simp only [hsc,↓reduceIte];have h1 : ¬ (_n p).SameCycle u.succ e.succ:=fun hc => hsc ((_q p u e).mp hc);have h2 : ¬ (_n p).SameCycle (0:Fin (m+1)) e.succ:=fun hc => _i p e hc.symm;rw [_K (_n p) h1 h2,_A]
 have hx1_oL : ∀ e:Fin d,oL x1 e.succ=if x.SameCycle (y u1) e then oL x e+1 else oL x e :=
   fun e => hoL_step x (y u1) e
 have hx2_oL : ∀ e:Fin d,oL x2 e.succ.succ=if x.SameCycle (y u1) e then oL x e+2 else oL x e:=by
   intro e
   have h:oL x2 e.succ.succ=if x1.SameCycle (y1 0) e.succ then oL x1 e.succ+1 else oL x1 e.succ :=
     hoL_step x1 (y1 0) e.succ
   have hsc:x1.SameCycle (y1 0) e.succ↔x.SameCycle (y u1) e:=by
     rw [hy1_0];exact _d x (y u1) (y u1) e
   rw [h,hx1_oL e];simp only [hsc];split_ifs <;> omega
 have hx3_oL : ∀ e:Fin d,oL x3 e.succ.succ.succ =
     (if x.SameCycle (y u1) e then oL x e+2 else oL x e) +
     (if x.SameCycle (y u2) e then 1 else 0):=by
   intro e
   have h:oL x3 e.succ.succ.succ =
       if x2.SameCycle (y2 u2.succ.succ) e.succ.succ then oL x2 e.succ.succ+1 else oL x2 e.succ.succ :=
     hoL_step x2 (y2 u2.succ.succ) e.succ.succ
   have hsc:x2.SameCycle (y2 u2.succ.succ) e.succ.succ↔x.SameCycle (y u2) e:=by
     rw [hy2_u2,_d x1,_d x]
   rw [h,hx2_oL e];simp only [hsc];split_ifs <;> omega
 have hx4_oL : ∀ e:Fin d,oL x4 e.succ.succ.succ.succ =
     oL x e+(if x.SameCycle (y u1) e then 2 else 0)+(if x.SameCycle (y u2) e then 2 else 0):=by
   intro e
   have h:oL x4 e.succ.succ.succ.succ =
       if x3.SameCycle (y3 0) e.succ.succ.succ then oL x3 e.succ.succ.succ+1 else oL x3 e.succ.succ.succ :=
     hoL_step x3 (y3 0) e.succ.succ.succ
   have hsc:x3.SameCycle (y3 0) e.succ.succ.succ↔x.SameCycle (y u2) e:=by
     rw [hy3_0,_d x2,_d x1,_d x]
   rw [h,hx3_oL e];simp only [hsc];split_ifs <;> omega
 have hy1_oL : ∀ e:Fin d,oL y1 e.succ=if y.SameCycle u1 e then oL y e+1 else oL y e :=
   fun e => hoL_step y u1 e
 have hy2_oL : ∀ e:Fin d,oL y2 e.succ.succ=if y.SameCycle u1 e then oL y e+2 else oL y e:=by
   intro e
   have hsc0:y1.SameCycle (0:Fin (d+1)) e.succ↔y.SameCycle u1 e:=by
     have h0:=hW1.2.2.2.2.2.2.2.1;constructor
     · intro hc;exact (_d y u1 u1 e).mp (h0.trans hc)
     · intro hc;exact h0.symm.trans ((_d y u1 u1 e).mpr hc)
   have h:oL y2 e.succ.succ=if y1.SameCycle (0:Fin (d+1)) e.succ then oL y1 e.succ+1 else oL y1 e.succ :=
     hoL_step y1 (0:Fin (d+1)) e.succ
   rw [h,hy1_oL e];simp only [hsc0];split_ifs <;> omega
 have hy3_oL : ∀ e:Fin d,oL y3 e.succ.succ.succ =
     (if y.SameCycle u1 e then oL y e+2 else oL y e)+(if y.SameCycle u2 e then 1 else 0):=by
   intro e
   have h:oL y3 e.succ.succ.succ =
       if y2.SameCycle u2.succ.succ e.succ.succ then oL y2 e.succ.succ+1 else oL y2 e.succ.succ :=
     hoL_step y2 u2.succ.succ e.succ.succ
   have hsc:y2.SameCycle u2.succ.succ e.succ.succ↔y.SameCycle u2 e:=by
     rw [_d y1,_d y]
   rw [h,hy2_oL e];simp only [hsc];split_ifs <;> omega
 have hy4_oL : ∀ e:Fin d,oL y4 e.succ.succ.succ.succ =
     oL y e+(if y.SameCycle u1 e then 2 else 0)+(if y.SameCycle u2 e then 2 else 0):=by
   intro e
   have hsc0:y3.SameCycle (0:Fin (d+3)) e.succ.succ.succ↔y.SameCycle u2 e:=by
     have h0:=hW3.2.2.2.2.2.2.2.1;constructor
     · intro hc;have:=h0.trans hc
       rw [_d y2,_d y1,
           _d y] at this
       exact this
     · intro hc;refine h0.symm.trans ?_
       rw [_d y2,_d y1,
           _d y]
       exact hc
   have h:oL y4 e.succ.succ.succ.succ =
       if y3.SameCycle (0:Fin (d+3)) e.succ.succ.succ then oL y3 e.succ.succ.succ+1 else oL y3 e.succ.succ.succ :=
     hoL_step y3 (0:Fin (d+3)) e.succ.succ.succ
   rw [h,hy3_oL e];simp only [hsc0];split_ifs <;> omega

 have hfx1:fullCycleType x1+{oL x (y u1)}=fullCycleType x+{oL x (y u1)+1}:=hW1.2.2.1
 have hfx2:fullCycleType x2+{oL x (y u1)+1}=fullCycleType x1+{oL x (y u1)+2}:=by
   have h:fullCycleType x2+{oL x1 (y1 0)}=fullCycleType x1+{oL x1 (y1 0)+1}:=hW2.2.2.1;rw [hy1_0,hx1_oL (y u1)] at h;simp only [Perm.SameCycle.refl,↓reduceIte] at h;exact h
 have hfx3:fullCycleType x3+{if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2)} =
     fullCycleType x2+{(if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2))+1}:=by
   have h:fullCycleType x3+{oL x2 (y2 u2.succ.succ)}=fullCycleType x2+{oL x2 (y2 u2.succ.succ)+1}:=hW3.2.2.1
   rwa [hy2_u2,hx2_oL (y u2)] at h
 have hfx4:fullCycleType x4+{(if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2))+1} =
     fullCycleType x3+{(if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2))+2}:=by
   have h:fullCycleType x4+{oL x3 (y3 0)}=fullCycleType x3+{oL x3 (y3 0)+1}:=hW4.2.2.1;rw [hy3_0,hx3_oL (y u2)] at h;simp only [Perm.SameCycle.refl,↓reduceIte] at h
   rwa [show ((if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2))+1)+1 =
     (if x.SameCycle (y u1) (y u2) then oL x (y u2)+2 else oL x (y u2))+2 by omega] at h
 have hfy1:fullCycleType y1+{oL y u1}=fullCycleType y+{oL y u1+1}:=hW1.2.2.2.1
 have hfy2:fullCycleType y2+{oL y u1+1}=fullCycleType y1+{oL y u1+2}:=by
   have h:fullCycleType y2+{oL y1 0}=fullCycleType y1+{oL y1 0+1}:=hW2.2.2.2.1
   rw [hW1.2.2.2.2.2.1] at h;rwa [show oL y u1+1+1=oL y u1+2 by omega] at h
 have hfy3:fullCycleType y3+{if y.SameCycle u1 u2 then oL y u2+2 else oL y u2} =
     fullCycleType y2+{(if y.SameCycle u1 u2 then oL y u2+2 else oL y u2)+1}:=by
   have h:fullCycleType y3+{oL y2 u2.succ.succ}=fullCycleType y2+{oL y2 u2.succ.succ+1}:=hW3.2.2.2.1
   rwa [hy2_oL u2] at h
 have hfy4:fullCycleType y4+{(if y.SameCycle u1 u2 then oL y u2+2 else oL y u2)+1} =
     fullCycleType y3+{(if y.SameCycle u1 u2 then oL y u2+2 else oL y u2)+2}:=by
   have h:fullCycleType y4+{oL y3 0}=fullCycleType y3+{oL y3 0+1}:=hW4.2.2.2.1;rw [hW3.2.2.2.2.2.1,hy2_oL u2] at h
   rwa [show (if y.SameCycle u1 u2 then oL y u2+2 else oL y u2)+1+1 =
     (if y.SameCycle u1 u2 then oL y u2+2 else oL y u2)+2 by omega] at h

 have hx5_y5 : ∀ e:Fin d,x5.SameCycle (y5 e.succ.succ.succ.succ) (y e).succ.succ.succ.succ:=by
   intro e
   by_cases he1:e=u1
   · rw [he1,show y5 u1.succ.succ.succ.succ=v3 from hy4_u1];rw [hx5_conj,← hs02_v3,← hs02_ge4 (y u1),_Z]

     have hsc_x1:x1.SameCycle (y u1).succ (0:Fin (d+1)) :=
       (_r (_n x) (_i x (y u1)) 0).mpr (Or.inr (Perm.SameCycle.refl _ 0))
     have hsc_x2:x2.SameCycle (y u1).succ.succ (0:Fin (d+1)).succ:=by
       rw [show x2=_n x1 * swap (y u1).succ.succ 0 by rw [← hy1_0]]
       exact (_d x1 (y u1).succ (y u1).succ 0).mpr hsc_x1
     have hsc_x4:x4.SameCycle (y u1).succ.succ.succ.succ v3:=by
       rw [hv3_eq,_d x3,_d x2];exact hsc_x2
     exact hsc_x4.symm
   · by_cases he2:e=u2
     · rw [he2,show y5 u2.succ.succ.succ.succ=v1 from hy4_u2];rw [hx5_conj,← hs02_v1,← hs02_ge4 (y u2),_Z]
       have hsc_x3:x3.SameCycle (y u2).succ.succ.succ (0:Fin (d+3)):=by
         rw [show x3=_n x2 * swap (y u2).succ.succ.succ 0 by rw [← hy2_u2]]
         exact (_r (_n x2) (_i x2 (y u2).succ.succ) 0).mpr
           (Or.inr (Perm.SameCycle.refl _ 0))
       have hsc_x4:x4.SameCycle (y u2).succ.succ.succ.succ v1:=by
         rw [hv1_eq,show x4=_n x3 * swap (y u2).succ.succ.succ.succ 0 by rw [← hy3_0]]
         exact (_d x3 (y u2).succ.succ.succ (y u2).succ.succ.succ 0).mpr hsc_x3
       exact hsc_x4.symm
     · rw [show y5 e.succ.succ.succ.succ=(y e).succ.succ.succ.succ from hy4_other e he1 he2]
 have hy5_ne : ∀ e:Fin d,y e≠ e→ y5 e.succ.succ.succ.succ≠ e.succ.succ.succ.succ:=by
   intro e hne_e
   by_cases he1:e=u1
   · rw [he1,show y5 u1.succ.succ.succ.succ=v3 from hy4_u1];intro h;have h1:=congrArg Fin.val h;have h2:=hs4_ge4 u1;dsimp only [v3] at h1;omega
   · by_cases he2:e=u2
     · rw [he2,show y5 u2.succ.succ.succ.succ=v1 from hy4_u2];intro h;have h1:=congrArg Fin.val h;have h2:=hs4_ge4 u2;dsimp only [v1] at h1;omega
     · rw [show y5 e.succ.succ.succ.succ=(y e).succ.succ.succ.succ from hy4_other e he1 he2];intro h;apply hne_e;apply Fin.ext;have:=congrArg Fin.val h;simp at this;exact this
 refine ⟨x5,y5,z5,hxyz5,htr5,?_,?_,?_,?_,hfz5,hx5_sc,hy4_sc,hx5_y5,hy5_ne⟩
 · intro hscx;have ho_eq:oL x (y u2)=oL x (y u1):=(_j hscx).symm;simp only [hscx,↓reduceIte,ho_eq] at hfx3 hfx4
   refine ⟨?_,fun e he => by
     rw [hoL_x5,hx4_oL,if_pos he,if_pos (hscx.symm.trans he)],
     fun e he => by
     rw [hoL_x5,hx4_oL,if_neg he,if_neg (fun h => he (hscx.trans h))];omega⟩
   rw [hx5_conj,_a1]
   have h12:fullCycleType x2+{oL x (y u1)}=fullCycleType x+{oL x (y u1)+2} :=
     add_right_cancel (b:={oL x (y u1)+1}) (by
       have ha:fullCycleType x2+{oL x (y u1)+1}+{oL x (y u1)} =
           fullCycleType x1+{oL x (y u1)+2}+{oL x (y u1)}:=by rw [hfx2]
       have hb:fullCycleType x1+{oL x (y u1)}+{oL x (y u1)+2} =
           fullCycleType x+{oL x (y u1)+1}+{oL x (y u1)+2}:=by rw [hfx1]
       have hc:fullCycleType x2+{oL x (y u1)}+{oL x (y u1)+1} =
           fullCycleType x+{oL x (y u1)+2}+{oL x (y u1)+1}:=by
         calc fullCycleType x2+{oL x (y u1)}+{oL x (y u1)+1}
             = fullCycleType x2+{oL x (y u1)+1}+{oL x (y u1)}:=by ac_rfl
           _=fullCycleType x1+{oL x (y u1)}+{oL x (y u1)+2}:=by rw [ha];ac_rfl
           _=fullCycleType x+{oL x (y u1)+2}+{oL x (y u1)+1}:=by rw [hb];ac_rfl
       exact hc)
   have h34:fullCycleType x4+{oL x (y u1)+2}=fullCycleType x2+{oL x (y u1)+4} :=
     add_right_cancel (b:={oL x (y u1)+3}) (by
       have ha:fullCycleType x4+{oL x (y u1)+3}+{oL x (y u1)+2} =
           fullCycleType x3+{oL x (y u1)+4}+{oL x (y u1)+2}:=by
         rw [show oL x (y u1)+2+2=oL x (y u1)+4 by omega,
             show oL x (y u1)+2+1=oL x (y u1)+3 by omega] at hfx4;rw [hfx4]
       have hb:fullCycleType x3+{oL x (y u1)+2}+{oL x (y u1)+4} =
           fullCycleType x2+{oL x (y u1)+3}+{oL x (y u1)+4}:=by
         rw [show oL x (y u1)+2+1=oL x (y u1)+3 by omega] at hfx3;rw [hfx3]
       calc fullCycleType x4+{oL x (y u1)+2}+{oL x (y u1)+3}
           = fullCycleType x4+{oL x (y u1)+3}+{oL x (y u1)+2}:=by ac_rfl
         _=fullCycleType x3+{oL x (y u1)+2}+{oL x (y u1)+4}:=by rw [ha];ac_rfl
         _=fullCycleType x2+{oL x (y u1)+4}+{oL x (y u1)+3}:=by rw [hb];ac_rfl)
   exact add_right_cancel (b:={oL x (y u1)+2}) (by
     calc fullCycleType x4+{oL x (y u1)}+{oL x (y u1)+2}
         = fullCycleType x4+{oL x (y u1)+2}+{oL x (y u1)}:=by ac_rfl
       _=fullCycleType x2+{oL x (y u1)}+{oL x (y u1)+4}:=by rw [h34];ac_rfl
       _=fullCycleType x+{oL x (y u1)+4}+{oL x (y u1)+2}:=by rw [h12];ac_rfl)
 · intro hnsx;simp only [hnsx,↓reduceIte] at hfx3 hfx4
   refine ⟨?_,fun e he => by
     rw [hoL_x5,hx4_oL,if_pos he,if_neg (fun h => hnsx (he.trans h.symm))],
     fun e he => by
     rw [hoL_x5,hx4_oL,if_neg (fun h => hnsx (h.trans he.symm)),if_pos he]⟩
   rw [hx5_conj,_a1]
   have h12:fullCycleType x2+{oL x (y u1)}=fullCycleType x+{oL x (y u1)+2} :=
     add_right_cancel (b:={oL x (y u1)+1}) (by
       calc fullCycleType x2+{oL x (y u1)}+{oL x (y u1)+1}
           = fullCycleType x2+{oL x (y u1)+1}+{oL x (y u1)}:=by ac_rfl
         _=fullCycleType x1+{oL x (y u1)}+{oL x (y u1)+2}:=by rw [hfx2];ac_rfl
         _=fullCycleType x+{oL x (y u1)+2}+{oL x (y u1)+1}:=by rw [hfx1];ac_rfl)
   have h34:fullCycleType x4+{oL x (y u2)}=fullCycleType x2+{oL x (y u2)+2} :=
     add_right_cancel (b:={oL x (y u2)+1}) (by
       calc fullCycleType x4+{oL x (y u2)}+{oL x (y u2)+1}
           = fullCycleType x4+{oL x (y u2)+1}+{oL x (y u2)}:=by ac_rfl
         _=fullCycleType x3+{oL x (y u2)}+{oL x (y u2)+2}:=by rw [hfx4];ac_rfl
         _=fullCycleType x2+{oL x (y u2)+2}+{oL x (y u2)+1}:=by rw [hfx3];ac_rfl)
   calc fullCycleType x4+{oL x (y u1),oL x (y u2)}
       = fullCycleType x4+{oL x (y u2)}+{oL x (y u1)}:=by
         simp only [insert_eq_cons,← singleton_add];ac_rfl
     _=fullCycleType x2+{oL x (y u1)}+{oL x (y u2)+2}:=by rw [h34];ac_rfl
     _=fullCycleType x+{oL x (y u1)+2,oL x (y u2)+2}:=by
         rw [h12];simp only [insert_eq_cons,← singleton_add];ac_rfl
 · intro hscy;have ho_eq:oL y u2=oL y u1:=(_j hscy).symm;simp only [hscy,↓reduceIte,ho_eq] at hfy3 hfy4
   refine ⟨?_,fun e he => by
     rw [show y5=y4 from rfl,hy4_oL,if_pos he,if_pos (hscy.symm.trans he)],
     fun e he => by
     rw [show y5=y4 from rfl,hy4_oL,if_neg he,if_neg (fun h => he (hscy.trans h))];omega⟩
   dsimp only [y5]
   have h12:fullCycleType y2+{oL y u1}=fullCycleType y+{oL y u1+2} :=
     add_right_cancel (b:={oL y u1+1}) (by
       calc fullCycleType y2+{oL y u1}+{oL y u1+1}
           = fullCycleType y2+{oL y u1+1}+{oL y u1}:=by ac_rfl
         _=fullCycleType y1+{oL y u1}+{oL y u1+2}:=by rw [hfy2];ac_rfl
         _=fullCycleType y+{oL y u1+2}+{oL y u1+1}:=by rw [hfy1];ac_rfl)
   have h34:fullCycleType y4+{oL y u1+2}=fullCycleType y2+{oL y u1+4} :=
     add_right_cancel (b:={oL y u1+3}) (by
       rw [show oL y u1+2+2=oL y u1+4 by omega,
           show oL y u1+2+1=oL y u1+3 by omega] at hfy4
       rw [show oL y u1+2+1=oL y u1+3 by omega] at hfy3
       calc fullCycleType y4+{oL y u1+2}+{oL y u1+3}
           = fullCycleType y4+{oL y u1+3}+{oL y u1+2}:=by ac_rfl
         _=fullCycleType y3+{oL y u1+2}+{oL y u1+4}:=by rw [hfy4];ac_rfl
         _=fullCycleType y2+{oL y u1+4}+{oL y u1+3}:=by rw [hfy3];ac_rfl)
   exact add_right_cancel (b:={oL y u1+2}) (by
     calc fullCycleType y4+{oL y u1}+{oL y u1+2}
         = fullCycleType y4+{oL y u1+2}+{oL y u1}:=by ac_rfl
       _=fullCycleType y2+{oL y u1}+{oL y u1+4}:=by rw [h34];ac_rfl
       _=fullCycleType y+{oL y u1+4}+{oL y u1+2}:=by rw [h12];ac_rfl)
 · intro hnsy;simp only [hnsy,↓reduceIte] at hfy3 hfy4
   refine ⟨?_,
     fun e he => by rw [show y5=y4 from rfl,hy4_oL,if_pos he,if_neg (fun h => hnsy (he.trans h.symm))],
     fun e he => by rw [show y5=y4 from rfl,hy4_oL,if_neg (fun h => hnsy (h.trans he.symm)),if_pos he],
     fun e h1 h2 => by rw [show y5=y4 from rfl,hy4_oL,if_neg h1,if_neg h2];omega⟩
   dsimp only [y5]
   have h12:fullCycleType y2+{oL y u1}=fullCycleType y+{oL y u1+2} :=
     add_right_cancel (b:={oL y u1+1}) (by
       calc fullCycleType y2+{oL y u1}+{oL y u1+1}
           = fullCycleType y2+{oL y u1+1}+{oL y u1}:=by ac_rfl
         _=fullCycleType y1+{oL y u1}+{oL y u1+2}:=by rw [hfy2];ac_rfl
         _=fullCycleType y+{oL y u1+2}+{oL y u1+1}:=by rw [hfy1];ac_rfl)
   have h34:fullCycleType y4+{oL y u2}=fullCycleType y2+{oL y u2+2} :=
     add_right_cancel (b:={oL y u2+1}) (by
       calc fullCycleType y4+{oL y u2}+{oL y u2+1}
           = fullCycleType y4+{oL y u2+1}+{oL y u2}:=by ac_rfl
         _=fullCycleType y3+{oL y u2}+{oL y u2+2}:=by rw [hfy4];ac_rfl
         _=fullCycleType y2+{oL y u2+2}+{oL y u2+1}:=by rw [hfy3];ac_rfl)
   calc fullCycleType y4+{oL y u1,oL y u2}
       = fullCycleType y4+{oL y u2}+{oL y u1}:=by
         simp only [insert_eq_cons,← singleton_add];ac_rfl
     _=fullCycleType y2+{oL y u1}+{oL y u2+2}:=by rw [h34];ac_rfl
     _=fullCycleType y+{oL y u1+2,oL y u2+2}:=by
         rw [h12];simp only [insert_eq_cons,← singleton_add];ac_rfl

private lemma _bh {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d) {i₁ i₂ : Fin n} (hij:i₁ ≠ i₂)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+4) (p+4) q
     (Function.update (Function.update ws i₁ (ws i₁ + 2)) i₂ (ws i₂ + 2)) br (2::ₘ2::ₘc)
     hpp hqq hpq withQ:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns_g,
   hcpp,hcqq,hcpq,huP,hdisj,huQ⟩
 have hnsy : ¬ y.SameCycle (uP i₁) (uP i₂):=hdisj i₁ i₂ hij;have hne:uP i₁ ≠ uP i₂ := fun h => hnsy (h ▸ Perm.SameCycle.refl y _)
 rcases _bT hxyz htr hne with
   ⟨x5,y5,z5,hxyz5,htr5,hxs,_,_,hyn,hfz5,hx5_sc,hy5_sc,hx5_y5,hy5_ne⟩
 have hscx:x.SameCycle (y (uP i₁)) (y (uP i₂)):=(huP i₁).2.symm.trans (huP i₂).2;rcases hxs hscx with ⟨hfx5,hox_same,hox_other⟩;rcases hyn hnsy with ⟨hfy5,hoy1,hoy2,hoy_other⟩;have hox1:oL x (y (uP i₁))=p:=(_j (huP i₁).2).symm.trans hg₁
 have hfx5_eq:fullCycleType x5=(p+4)::ₘq::ₘMultiset.replicate (d+4 - (p+4) - q) 1:=by
   rw [hox1,hfx] at hfx5;rw [show d+4 - (p+4) - q=d - p - q by omega]
   exact add_right_cancel (b:={p}) (by rw [hfx5];simp only [← singleton_add];ac_rfl)
 set ws1:=Function.update ws i₁ (ws i₁ + 2);set ws2:=Function.update ws1 i₂ (ws i₂ + 2);have hws1_i2:ws1 i₂ = ws i₂ := Function.update_of_ne hij.symm _ _
 have hfy5_eq:fullCycleType y5=(ofFn ws2:Multiset ℕ)+br:=by
   have h1:=_ad ws i₁ 2;have h2:=_ad ws1 i₂ 2;rw [hws1_i2] at h2;rw [(huP i₁).1,(huP i₂).1,hfy] at hfy5
   exact add_right_cancel (b:={ws i₁,ws i₂}) (by
     rw [hfy5]
     have hupd:(ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂} =
         (ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2}:=by
       calc (ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂}
           = ((ofFn ws2:Multiset ℕ)+{ws i₂})+{ws i₁}:=by
             simp only [insert_eq_cons,← singleton_add];ac_rfl
         _=((ofFn ws1:Multiset ℕ)+{ws i₁})+{ws i₂ + 2}:=by rw [h2];ac_rfl
         _=(ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2}:=by
             rw [h1];simp only [insert_eq_cons,← singleton_add];ac_rfl
     calc (ofFn ws:Multiset ℕ)+br+{ws i₁ + 2,ws i₂ + 2}
         = ((ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2})+br:=by ac_rfl
       _=((ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂})+br:=by rw [← hupd]
       _=(ofFn ws2:Multiset ℕ)+br+{ws i₁,ws i₂}:=by ac_rfl)
 refine ⟨x5,y5,z5,g₁.succ.succ.succ.succ,g₂.succ.succ.succ.succ,
   fun i => (uP i).succ.succ.succ.succ,fun i => (uQ i).succ.succ.succ.succ,
   hxyz5,htr5,hfx5_eq,hfy5_eq,by rw [hfz5,hfz],
   by rw [hox_same g₁ (huP i₁).2.symm,hg₁],
   by rw [hox_other g₂ (fun hc => hns_g ((huP i₁).2.trans hc)),hg₂],
   fun hc => hns_g ((hx5_sc g₁ g₂).mp hc),?_,?_,?_,?_,?_,?_⟩
 · intro hp';rcases hcpp hp' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₁ u).mpr h1,
     ((hx5_sc g₁ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro hq';rcases hcqq hq' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₂ u).mpr h1,
     ((hx5_sc g₂ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro hpq';rcases hcpq hpq' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₁ u).mpr h1,
     ((hx5_sc g₂ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro i;refine ⟨?_,((hx5_sc g₁ (y (uP i))).mpr (huP i).2).trans (hx5_y5 (uP i)).symm⟩
   by_cases h2:i=i₂
   · subst h2;simp only [ws2,Function.update_self];rw [hoy2 (uP i) (Perm.SameCycle.refl _ _),(huP i).1]
   · by_cases h1:i=i₁
     · subst h1;simp only [ws2,ws1,Function.update_of_ne h2,Function.update_self];rw [hoy1 (uP i) (Perm.SameCycle.refl _ _),(huP i).1]
     · simp only [ws2,ws1,Function.update_of_ne h2,Function.update_of_ne h1];rw [hoy_other (uP i) (hdisj i₁ i (Ne.symm h1)) (hdisj i₂ i (Ne.symm h2)),(huP i).1]
 · intro i j hij';exact fun hc => hdisj i j hij' ((hy5_sc (uP i) (uP j)).mp hc)
 · intro hwq i;rcases huQ hwq i with ⟨hsc_q,hxq⟩
   exact ⟨(hy5_sc (uP i) (uQ i)).mpr hsc_q,
     ((hx5_sc g₂ (y (uQ i))).mpr hxq).trans (hx5_y5 (uQ i)).symm⟩

private lemma _c9 {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₁ i₂ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4) (p+2) (q+2)
     (Function.update (Function.update ws i₁ (ws i₁ + 2)) i₂
       ((Function.update ws i₁ (ws i₁ + 2)) i₂ + 2)) br (2::ₘ2::ₘc)
     hpp hqq hpq true:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns_g,
   hcpp,hcqq,hcpq,huP,hdisj,huQ⟩
 have hQ2:=huQ rfl i₂
 have hnsx : ¬ x.SameCycle (y (uP i₁)) (y (uQ i₂)) :=
   fun hc => hns_g ((huP i₁).2.trans (hc.trans hQ2.2.symm))
 have hne:uP i₁ ≠ uQ i₂ := fun heq => hnsx (heq ▸ Perm.SameCycle.refl x _)
 rcases _bT hxyz htr hne with
   ⟨x5,y5,z5,hxyz5,htr5,_,hxn,hys,hyn,hfz5,hx5_sc,hy5_sc,hx5_y5,hy5_ne⟩
 rcases hxn hnsx with ⟨hfx5,hox1,hox2⟩;have hox_p:oL x (y (uP i₁))=p:=(_j (huP i₁).2).symm.trans hg₁;have hox_q:oL x (y (uQ i₂))=q:=(_j hQ2.2).symm.trans hg₂
 have hfx5_eq:fullCycleType x5=(p+2)::ₘ(q+2)::ₘMultiset.replicate (d+4 - (p+2) - (q+2)) 1:=by
   rw [hox_p,hox_q,hfx] at hfx5;rw [show d+4 - (p+2) - (q+2)=d - p - q by omega]
   exact add_right_cancel (b:={p,q}) (by
     rw [hfx5];simp only [insert_eq_cons,← singleton_add];ac_rfl)
 set ws1:=Function.update ws i₁ (ws i₁ + 2);set ws2:=Function.update ws1 i₂ (ws1 i₂ + 2)
 have hfy5_and_oL:fullCycleType y5=(ofFn ws2:Multiset ℕ)+br ∧
     ∀ i:Fin n,oL y5 (uP i).succ.succ.succ.succ=ws2 i:=by
   by_cases hij:i₁ = i₂
   · subst hij;have hscy:y.SameCycle (uP i₁) (uQ i₁):=hQ2.1;rcases hys hscy with ⟨hfy5,hoy_s,hoy_o⟩
     have hws2_eq:ws2=Function.update ws i₁ (ws i₁ + 4):=by
       ext j;by_cases hj:j=i₁
       · subst hj;simp [ws2,ws1]
       · simp [ws2,ws1,hj]
     refine ⟨?_,fun i => ?_⟩
     · rw [hws2_eq];have h1:=_ad ws i₁ 4;rw [(huP i₁).1,hfy] at hfy5
       exact add_right_cancel (b:={ws i₁}) (by
         rw [hfy5,show (ofFn (Function.update ws i₁ (ws i₁ + 4)):Multiset ℕ)+br+{ws i₁} =
           ((ofFn (Function.update ws i₁ (ws i₁ + 4)):Multiset ℕ)+{ws i₁})+br by ac_rfl,h1]
         ac_rfl)
     · rw [hws2_eq]
       by_cases hi:i=i₁
       · subst hi;simp only [Function.update_self];rw [hoy_s (uP i) (Perm.SameCycle.refl _ _),(huP i).1]
       · simp only [Function.update_of_ne hi];rw [hoy_o (uP i) (hdisj i₁ i (Ne.symm hi)),(huP i).1]
   · have hnsy : ¬ y.SameCycle (uP i₁) (uQ i₂) :=
       fun hc => hdisj i₁ i₂ hij (hc.trans hQ2.1.symm)
     rcases hyn hnsy with ⟨hfy5,hoy1,hoy2,hoy_o⟩;have ho_q2:oL y (uQ i₂)=ws i₂ := (_j hQ2.1).symm.trans (huP i₂).1;have hws1_i2:ws1 i₂ = ws i₂ := Function.update_of_ne (Ne.symm hij) _ _;refine ⟨?_,fun i => ?_⟩
     · have h1:=_ad ws i₁ 2;have h2:=_ad ws1 i₂ 2;rw [(huP i₁).1,ho_q2,hfy] at hfy5
       exact add_right_cancel (b:={ws i₁,ws i₂}) (by
         rw [hfy5]
         have hupd:(ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂} =
             (ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2}:=by
           calc (ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂}
               = ((ofFn ws2:Multiset ℕ)+{ws1 i₂})+{ws i₁}:=by
                 rw [hws1_i2];simp only [insert_eq_cons,← singleton_add];ac_rfl
             _=((ofFn ws1:Multiset ℕ)+{ws i₁})+{ws i₂ + 2}:=by
                 rw [h2,hws1_i2];ac_rfl
             _=(ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2}:=by
                 rw [h1];simp only [insert_eq_cons,← singleton_add];ac_rfl
         calc (ofFn ws:Multiset ℕ)+br+{ws i₁ + 2,ws i₂ + 2}
             = ((ofFn ws:Multiset ℕ)+{ws i₁ + 2,ws i₂ + 2})+br:=by ac_rfl
           _=((ofFn ws2:Multiset ℕ)+{ws i₁,ws i₂})+br:=by rw [← hupd]
           _=(ofFn ws2:Multiset ℕ)+br+{ws i₁,ws i₂}:=by ac_rfl)
     · by_cases h2:i=i₂
       · subst h2;simp only [ws2,Function.update_self,hws1_i2];rw [hoy2 (uP i) hQ2.1.symm,(huP i).1]
       · by_cases h1:i=i₁
         · subst h1;simp only [ws2,ws1,Function.update_of_ne h2,Function.update_self];rw [hoy1 (uP i) (Perm.SameCycle.refl _ _),(huP i).1]
         · simp only [ws2,ws1,Function.update_of_ne h2,Function.update_of_ne h1]
           have hns2 : ¬ y.SameCycle (uQ i₂) (uP i) :=
             fun hc => hdisj i₂ i (Ne.symm h2) (hQ2.1.trans hc)
           rw [hoy_o (uP i) (hdisj i₁ i (Ne.symm h1)) hns2,(huP i).1]
 refine ⟨x5,y5,z5,g₁.succ.succ.succ.succ,g₂.succ.succ.succ.succ,
   fun i => (uP i).succ.succ.succ.succ,fun i => (uQ i).succ.succ.succ.succ,
   hxyz5,htr5,hfx5_eq,hfy5_and_oL.1,by rw [hfz5,hfz],
   by rw [hox1 g₁ (huP i₁).2.symm,hg₁],
   by rw [hox2 g₂ hQ2.2.symm,hg₂],
   fun hc => hns_g ((hx5_sc g₁ g₂).mp hc),?_,?_,?_,?_,?_,?_⟩
 · intro hp';rcases hcpp hp' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₁ u).mpr h1,
     ((hx5_sc g₁ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro hq';rcases hcqq hq' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₂ u).mpr h1,
     ((hx5_sc g₂ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro hpq';rcases hcpq hpq' with ⟨u,hne_u,h1,h2⟩
   exact ⟨u.succ.succ.succ.succ,hy5_ne u hne_u,(hx5_sc g₁ u).mpr h1,
     ((hx5_sc g₂ (y u)).mpr h2).trans (hx5_y5 u).symm⟩
 · intro i;exact ⟨hfy5_and_oL.2 i,((hx5_sc g₁ (y (uP i))).mpr (huP i).2).trans (hx5_y5 (uP i)).symm⟩
 · intro i j hij';exact fun hc => hdisj i j hij' ((hy5_sc (uP i) (uP j)).mp hc)
 · intro _ i;rcases huQ rfl i with ⟨hsc_q,hxq⟩
   exact ⟨(hy5_sc (uP i) (uQ i)).mpr hsc_q,
     ((hx5_sc g₂ (y (uQ i))).mpr hxq).trans (hx5_y5 (uQ i)).symm⟩

private lemma _cR {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4) (p+2) (q+2) (Function.update ws i₀ (ws i₀ + 4)) br (2::ₘ2::ₘc)
     hpp hqq hpq true:=by
 have h1:=_c9 hpq_le i₀ i₀ h
 have hu:Function.update (Function.update ws i₀ (ws i₀ + 2)) i₀
     ((Function.update ws i₀ (ws i₀ + 2)) i₀ + 2)=Function.update ws i₀ (ws i₀ + 4):=by
   ext j;by_cases hj:j=i₀
   · subst hj;simp
   · simp [hj]
 rwa [hu] at h1

private lemma _cL {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) {i₁ i₂ : Fin n} (hij:i₁ ≠ i₂)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4) (p+2) (q+2)
     (Function.update (Function.update ws i₁ (ws i₁ + 2)) i₂ (ws i₂ + 2)) br (2::ₘ2::ₘc)
     hpp hqq hpq true:=by
 have h1:=_c9 hpq_le i₁ i₂ h
 rwa [Function.update_of_ne (Ne.symm hij)] at h1

private lemma _cQ {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) {i₁ i₂ : Fin n} (hij:i₁ ≠ i₂)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4) p (q+4)
     (Function.update (Function.update ws i₁ (ws i₁ + 2)) i₂ (ws i₂ + 2)) br (2::ₘ2::ₘc)
     hpp hqq hpq true :=
 _al (_bh (by omega) hij (_al h))

private lemma _a2 (g : ℕ) :
   ∀ {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq withQ:Bool},
   p+q≤ d→ ∀ (i₀ : Fin n),
   _l n d p q ws br c hpp hqq hpq withQ →
   _l n (d+4 * g) (p+4 * g) q (Function.update ws i₀ (ws i₀ + 4 * g)) br
     (Multiset.replicate (2 * g) 2+c) hpp hqq hpq withQ:=by
 induction g with
 | zero =>
   intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
   have hu:Function.update ws i₀ (ws i₀ + 4 * 0)=ws:=by
     ext j;by_cases hj:j=i₀ <;> simp [hj]
   simpa [hu] using h
 | succ g ih =>
   intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
   have h1:=_d2 (by omega) i₀ (ih hpq_le i₀ h)
   have hu:Function.update (Function.update ws i₀ (ws i₀ + 4 * g)) i₀
       (Function.update ws i₀ (ws i₀ + 4 * g) i₀ + 4) =
       Function.update ws i₀ (ws i₀ + 4 * (g+1)):=by
     ext j;by_cases hj:j=i₀
     · subst hj;simp;omega
     · simp [hj]
   have hc:2::ₘ2::ₘ(Multiset.replicate (2 * g) 2+c) =
       Multiset.replicate (2 * (g+1)) 2+c:=by
     rw [show 2 * (g+1)=2 * g+1+1 by omega,replicate_add,
       replicate_add,replicate_one,← singleton_add]
     simp only [← singleton_add];ac_rfl
   rw [hu,hc] at h1
   simpa only [show d+4 * g+4=d+4 * (g+1) by omega,
     show p+4 * g+4=p+4 * (g+1) by omega] using h1

private lemma _bo (g : ℕ) {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4 * g) p (q+4 * g) (Function.update ws i₀ (ws i₀ + 4 * g)) br
     (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true :=
 _al (_a2 g (by omega) i₀ (_al h))

private lemma _N (g s : ℕ) (hs:s≤ 2 * g)
   {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq:Bool}
   (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4 * g) (p+4 * g - 2 * s) (q+2 * s)
     (Function.update ws i₀ (ws i₀ + 4 * g)) br
     (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true:=by
 set gQ:=s / 2;set gPQ:=s % 2;set gP:=g - gQ - gPQ
 have hgsum:gP+gPQ+gQ=g:=by dsimp only [gP,gPQ,gQ];omega
 have h1:=_a2 gP hpq_le i₀ h
 have h2:=_bo gQ (by omega) i₀ h1
 have hu12:Function.update (Function.update ws i₀ (ws i₀ + 4 * gP)) i₀
     (Function.update ws i₀ (ws i₀ + 4 * gP) i₀ + 4 * gQ) =
     Function.update ws i₀ (ws i₀ + 4 * (gP+gQ)):=by
   ext j;by_cases hj:j=i₀
   · subst hj;simp;omega
   · simp [hj]
 rw [hu12] at h2
 by_cases hpq0:gPQ=0
 · have hsum0:gP+gQ=g:=by omega
   have hs_eq:2 * s=4 * gQ:=by dsimp only [gQ,gPQ] at hpq0 ⊢;omega
   rw [hsum0] at h2
   have hrep:Multiset.replicate (2 * gQ) 2+(Multiset.replicate (2 * gP) 2+c) =
       Multiset.replicate (2 * g) 2+c:=by
     rw [← add_assoc,← replicate_add,show 2 * gQ+2 * gP=2 * g by omega]
   rw [hrep] at h2
   have hcast : ∀ {d' p' q' : ℕ},d'=d+4 * g→ p'=p+4 * g - 2 * s→ q'=q+2 * s →
       _l n d' p' q' (Function.update ws i₀ (ws i₀ + 4 * g)) br
         (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true →
       _l n (d+4 * g) (p+4 * g - 2 * s) (q+2 * s)
         (Function.update ws i₀ (ws i₀ + 4 * g)) br
         (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true:=by
     rintro _ _ _ rfl rfl rfl hx;exact hx
   exact hcast (by omega) (by omega) (by omega) h2
 · have hpq1:gPQ=1:=by dsimp only [gPQ] at hpq0 ⊢;omega
   have h3:=_cR (by omega) i₀ h2
   have hu3:Function.update (Function.update ws i₀ (ws i₀ + 4 * (gP+gQ))) i₀
       (Function.update ws i₀ (ws i₀ + 4 * (gP+gQ)) i₀ + 4) =
       Function.update ws i₀ (ws i₀ + 4 * g):=by
     ext j;by_cases hj:j=i₀
     · subst hj;simp;omega
     · simp [hj]
   have hrep:2::ₘ2::ₘ(Multiset.replicate (2 * gQ) 2+(Multiset.replicate (2 * gP) 2+c)) =
       Multiset.replicate (2 * g) 2+c:=by
     rw [← add_assoc,← replicate_add,
       show 2::ₘ2::ₘ(Multiset.replicate (2 * gQ+2 * gP) 2+c) =
         (Multiset.replicate (2 * gQ+2 * gP) 2+Multiset.replicate 1 2+Multiset.replicate 1 2)+c by
         simp only [replicate_one,← singleton_add];ac_rfl,
       ← replicate_add,← replicate_add,show 2 * gQ+2 * gP+1+1=2 * g by omega]
   rw [hu3,hrep] at h3
   have hcast : ∀ {d' p' q' : ℕ},d'=d+4 * g→ p'=p+4 * g - 2 * s→ q'=q+2 * s →
       _l n d' p' q' (Function.update ws i₀ (ws i₀ + 4 * g)) br
         (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true →
       _l n (d+4 * g) (p+4 * g - 2 * s) (q+2 * s)
         (Function.update ws i₀ (ws i₀ + 4 * g)) br
         (Multiset.replicate (2 * g) 2+c) hpp hqq hpq true:=by
     rintro _ _ _ rfl rfl rfl hx;exact hx
   exact hcast (by omega) (by dsimp only [gQ,gPQ] at hpq1 ⊢;omega)
     (by dsimp only [gQ,gPQ] at hpq1 ⊢;omega) h3

private lemma _dj {d : ℕ} {a:Multiset ℕ}
   (ha:Branch d a) (ha3:3≤ a.card)
   (hra2:(a.filter (2≤ ·)).card=2) (h2a:2 ∉ a) :
   ∃ p q s : ℕ,3≤ q∧q≤ p∧1≤ s∧p+q+s=d ∧
     a=p::ₘq::ₘMultiset.replicate s 1:=by
 have ha_pos : ∀ x ∈ a,1≤ x:=fun x hx => ha.1 x hx
 have hsplit:a=a.filter (2≤ ·)+a.filter (fun x => ¬ 2≤ x) :=
   (Multiset.filter_add_not (2≤ ·) a).symm
 rcases Multiset.card_eq_two.mp hra2 with ⟨u,v,huv⟩
 have hu_mem:u ∈ a.filter (2≤ ·):=by rw [huv];exact Multiset.mem_cons_self _ _
 have hv_mem:v ∈ a.filter (2≤ ·):=by
   rw [huv];exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
 have hu_ge3:3≤ u:=by
   have h1:=(mem_filter.mp hu_mem).2;have h2:u≠ 2:=fun h => h2a (h ▸ (mem_filter.mp hu_mem).1);omega
 have hv_ge3:3≤ v:=by
   have h1:=(mem_filter.mp hv_mem).2;have h2:v≠ 2:=fun h => h2a (h ▸ (mem_filter.mp hv_mem).1);omega
 set s:=(a.filter (fun x => ¬ 2≤ x)).card
 have hones:a.filter (fun x => ¬ 2≤ x)=Multiset.replicate s 1:=by
   rw [eq_replicate];refine ⟨rfl,fun x hx => ?_⟩;have h1:=ha_pos x (mem_filter.mp hx).1;have h2:=(mem_filter.mp hx).2;omega
 have ha_eq:a=u::ₘv::ₘMultiset.replicate s 1:=by
   rw [hsplit,huv,hones];simp only [insert_eq_cons,Multiset.cons_add,singleton_add]
 have hs1:1≤ s:=by
   have hc:=congrArg Multiset.card ha_eq;simp only [Multiset.card_cons,Multiset.card_replicate] at hc;omega
 have hsum:u+v+s=d:=by
   have hs:=congrArg Multiset.sum ha_eq;simp only [ha.2.1,Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
 by_cases huv_le:v≤ u
 · exact ⟨u,v,s,hv_ge3,huv_le,hs1,hsum,ha_eq⟩
 · refine ⟨v,u,s,hu_ge3,by omega,hs1,by omega,?_⟩
   rw [ha_eq,Multiset.cons_swap]

private lemma _cM {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d)
   (x y z:Perm (Fin d)) (g₁ g₂ z0:Fin d) (uP uQ:Fin n→ Fin d)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=p::ₘq::ₘMultiset.replicate (d - p - q) 1)
   (hfy:fullCycleType y=(ofFn ws:Multiset ℕ)+br)
   (hfz:fullCycleType z=1::ₘc)
   (hg₁ : oL x g₁ = p) (hg₂ : oL x g₂ = q) (hns : ¬ x.SameCycle g₁ g₂)
   (hcpp:hpp=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₁ (y u))
   (hcqq:hqq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₂ u∧x.SameCycle g₂ (y u))
   (hcpq:hpq=true→ ∃ u:Fin d,y u≠ u∧x.SameCycle g₁ u∧x.SameCycle g₂ (y u))
   (huP : ∀ i:Fin n,oL y (uP i)=ws i∧x.SameCycle g₁ (y (uP i)))
   (hdisj : ∀ i j:Fin n,i≠ j→ ¬ y.SameCycle (uP i) (uP j))
   (huQ:withQ=true→ ∀ i:Fin n,y.SameCycle (uP i) (uQ i)∧x.SameCycle g₂ (y (uQ i)))
   (hz0_fix:z z0=z0) (hz0_x:x.SameCycle g₁ z0) :
   _l n (d+1) (p+1) q ws (1::ₘbr) (2::ₘc) hpp hqq hpq withQ:=by
 set t:=swap z0.succ (0:Fin (d+1));set x':=t * _n x;set y':=_n y;set z':=_n z * t
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=t * (_n x * _n y * _n z) * t:=by dsimp only [x',y',z'];group
     _=t * _n (x * y * z) * t:=by rw [← _bY,← _bY]
     _=1:=by rw [hxyz,_cW,mul_one,swap_mul_self]
 have hns_x0 : ¬ (_n x).SameCycle z0.succ (0:Fin (d+1)):=_i x z0;have hns_z0 : ¬ (_n z).SameCycle z0.succ (0:Fin (d+1)):=_i z z0;have hox_z0:oL x z0=p:=(_j hz0_x).symm.trans hg₁
 have hfx':fullCycleType x'=(p+1)::ₘq::ₘMultiset.replicate (d+1 - (p+1) - q) 1:=by
   have hm:=_aM (_n x) hns_x0;rw [_a0,_A,_V,hox_z0,hfx] at hm
   rw [show d+1 - (p+1) - q=d - p - q by omega]
   exact add_right_cancel (b:={p,1}) (by
     dsimp only [x'];rw [hm];simp only [insert_eq_cons,← singleton_add];ac_rfl)
 have hfy':fullCycleType y'=(ofFn ws:Multiset ℕ)+(1::ₘbr):=by
   dsimp only [y'];rw [_a0,hfy];simp only [← singleton_add];ac_rfl
 have hfz':fullCycleType z'=2::ₘc:=by
   have hm:=_H (_n z) hns_z0;have hoz0:oL z z0=1:=(_ak z z0).mpr hz0_fix;rw [_a0,_A,_V,hoz0,hfz] at hm
   exact add_right_cancel (b:={1,1}) (by
     dsimp only [z'];rw [hm];simp only [insert_eq_cons,← singleton_add];ac_rfl)
 have hinv:x'⁻¹ = _n x⁻¹ * t:=by simp [x',t,mul_inv_rev,_du]
 have hx'_sc_succ : ∀ a b:Fin d,x'.SameCycle a.succ b.succ↔x.SameCycle a b:=by
   intro a b;rw [← Perm.sameCycle_inv,hinv,_d x⁻¹ z0 a b,Perm.sameCycle_inv]
 have hx'_sc_0:x'.SameCycle z0.succ (0:Fin (d+1)):=by
   rw [← Perm.sameCycle_inv,hinv];have hns_i : ¬ (_n x⁻¹).SameCycle z0.succ (0:Fin (d+1)):=_i x⁻¹ z0;exact (_r (_n x⁻¹) hns_i 0).mpr (Or.inr (Perm.SameCycle.refl _ 0))
 have hoL_g1:oL x' g₁.succ=p+1:=by
   rw [← _cs,hinv]
   have hsc1:(_n x⁻¹ * t).SameCycle g₁.succ z0.succ :=
     (_d x⁻¹ z0 g₁ z0).mpr ((_x x g₁ z0).mpr hz0_x)
   rw [_j hsc1,_O (_n x⁻¹) (_i x⁻¹ z0),
     _A,_V,_cs,hox_z0]
 have hoL_g2:oL x' g₂.succ=q:=by
   rw [← _cs,hinv]
   have h1 : ¬ (_n x⁻¹).SameCycle z0.succ g₂.succ:=fun hc =>
     hns (hz0_x.trans ((_x x z0 g₂).mp ((_q x⁻¹ z0 g₂).mp hc)))
   have h2 : ¬ (_n x⁻¹).SameCycle (0:Fin (d+1)) g₂.succ:=fun hc =>
     _i x⁻¹ g₂ hc.symm
   rw [_K (_n x⁻¹) h1 h2,_A,_cs,hg₂]
 have htr':Transitive x' y' z':=by
   rw [_L hxyz'];rw [_L hxyz] at htr;set H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d+1))))
   have hx'H:x' ∈ H:=subset_closure (by simp)
   have hy'H:y' ∈ H:=subset_closure (by simp)
   have hreach_succ : ∀ a b:Fin d,∃ g ∈ H,g a.succ=b.succ:=by
     intro a b;rcases htr a b with ⟨g0,hg0,rfl⟩
     refine closure_induction
       (p:=fun g _ => ∀ e:Fin d,∃ h ∈ H,h e.succ=(g e).succ) ?_ ?_ ?_ ?_ hg0 a
     · intro s hs e;rcases hs with hs | hs
       · rw [hs]
         rcases (hx'_sc_succ e (x e)).mpr ⟨1,by simp⟩ with ⟨m,hm⟩
         exact ⟨x' ^ m,H.zpow_mem hx'H m,hm⟩
       · rw [hs]
         exact ⟨y',hy'H,by simp [y',_k]⟩
     · intro e;exact ⟨1,H.one_mem,rfl⟩
     · intro g1 g2 _ _ ih1 ih2 e;rcases ih2 e with ⟨h2,hh2,h2e⟩;rcases ih1 (g2 e) with ⟨h1,hh1,h1e⟩
       exact ⟨h1 * h2,H.mul_mem hh1 hh2,by simp [Perm.mul_apply,h2e,h1e]⟩
     · intro g1 _ ih e;rcases ih (g1⁻¹ e) with ⟨h1,hh1,h1e⟩;rw [_t] at h1e
       exact ⟨h1⁻¹,H.inv_mem hh1,h1.injective (by rw [_t];exact h1e.symm)⟩
   have hreach_all : ∀ w:Fin (d+1),∃ g ∈ H,g z0.succ=w:=fun w =>
     Fin.cases (by rcases hx'_sc_0 with ⟨m,hm⟩;exact ⟨x' ^ m,H.zpow_mem hx'H m,hm⟩)
       (fun e => hreach_succ z0 e) w
   intro a b;rcases hreach_all a with ⟨ga,hga,rfl⟩;rcases hreach_all b with ⟨gb,hgb,rfl⟩
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by simp [Perm.mul_apply]⟩
 refine ⟨x',y',z',g₁.succ,g₂.succ,fun i => (uP i).succ,fun i => (uQ i).succ,
   hxyz',htr',hfx',hfy',hfz',hoL_g1,hoL_g2,fun hc => hns ((hx'_sc_succ g₁ g₂).mp hc),
   ?_,?_,?_,?_,?_,?_⟩
 · intro hp';rcases hcpp hp' with ⟨u,hne,h1,h2⟩
   exact ⟨u.succ,by simp only [y',_k];exact Fin.succ_injective _ |>.ne hne,
     (hx'_sc_succ g₁ u).mpr h1,by simp only [y',_k];exact (hx'_sc_succ g₁ (y u)).mpr h2⟩
 · intro hq';rcases hcqq hq' with ⟨u,hne,h1,h2⟩
   exact ⟨u.succ,by simp only [y',_k];exact Fin.succ_injective _ |>.ne hne,
     (hx'_sc_succ g₂ u).mpr h1,by simp only [y',_k];exact (hx'_sc_succ g₂ (y u)).mpr h2⟩
 · intro hpq';rcases hcpq hpq' with ⟨u,hne,h1,h2⟩
   exact ⟨u.succ,by simp only [y',_k];exact Fin.succ_injective _ |>.ne hne,
     (hx'_sc_succ g₁ u).mpr h1,by simp only [y',_k];exact (hx'_sc_succ g₂ (y u)).mpr h2⟩
 · intro i
   exact ⟨by simp only [y',_A];exact (huP i).1,
     by simp only [y',_k];exact (hx'_sc_succ g₁ (y (uP i))).mpr (huP i).2⟩
 · intro i j hij;exact fun hc => hdisj i j hij ((_q y (uP i) (uP j)).mp hc)
 · intro hwq i;rcases huQ hwq i with ⟨h1,h2⟩
   exact ⟨(_q y (uP i) (uQ i)).mpr h1,
     by simp only [y',_k];exact (hx'_sc_succ g₂ (y (uQ i))).mpr h2⟩

private lemma _dl {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq withQ:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+2) (p+2) q (Function.update ws i₀ (ws i₀ + 1)) (1::ₘbr) (2::ₘc)
     hpp hqq hpq withQ:=by
 rcases h with ⟨x,y,z,g₁,g₂,uP,uQ,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns_g,
   hcpp,hcqq,hcpq,huP,hdisj,huQ⟩
 set u:=uP i₀;have hsc_x_yu:x.SameCycle g₁ (y u):=(huP i₀).2;have hox_yu:oL x (y u)=p:=(_j hsc_x_yu).symm.trans hg₁;have hW:=_aY hxyz htr u;set t1:=swap u.succ (0:Fin (d+1));set ty1:=swap (y u).succ (0:Fin (d+1));set x1:=_n x * ty1;set y1:=_n y * t1;set z1:=_n z;rcases hW with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy1_0,hz1_0,hy1_sc0,hy1_other,hy1_same,_⟩
 have hfx1_eq:fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate (d+1 - (p+1) - q) 1:=by
   rw [hox_yu,hfx] at hfx1
   rw [show d+1 - (p+1) - q=d - p - q by omega]
   exact add_right_cancel (b:={p}) (by rw [hfx1];simp only [← singleton_add];ac_rfl)
 have hfy1_eq:fullCycleType y1=(ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+br:=by
   have hupd:=_ad ws i₀ 1;rw [(huP i₀).1,hfy] at hfy1
   exact add_right_cancel (b:={ws i₀}) (by
     rw [hfy1]
     calc (ofFn ws:Multiset ℕ)+br+{ws i₀ + 1}
         = ((ofFn ws:Multiset ℕ)+{ws i₀ + 1})+br:=by ac_rfl
       _=((ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+{ws i₀})+br:=by rw [← hupd]
       _=(ofFn (Function.update ws i₀ (ws i₀ + 1)):Multiset ℕ)+br+{ws i₀}:=by ac_rfl)
 have hfz1_eq:fullCycleType z1=1::ₘc:=by rw [hfz1,hfz,add_comm,singleton_add]
 have hsc_x1 : ∀ a b:Fin d,x1.SameCycle a.succ b.succ↔x.SameCycle a b :=
   fun a b => _d x (y u) a b
 have hsc_x1_0:x1.SameCycle g₁.succ 0 :=
   ((hsc_x1 g₁ (y u)).mpr hsc_x_yu).trans
     ((_r (_n x) (_i x (y u)) 0).mpr (Or.inr (Perm.SameCycle.refl _ 0)))
 have hoL_x1_g1:oL x1 g₁.succ=p+1:=by
   rw [_j ((hsc_x1 g₁ (y u)).mpr hsc_x_yu),
     _O (_n x) (_i x (y u)),_A,_V,hox_yu]
 have hoL_x1_g2:oL x1 g₂.succ=q:=by
   have h1 : ¬ (_n x).SameCycle (y u).succ g₂.succ:=fun hc =>
     hns_g (hsc_x_yu.trans ((_q x (y u) g₂).mp hc))
   have h2 : ¬ (_n x).SameCycle (0:Fin (d+1)) g₂.succ:=fun hc =>
     _i x g₂ hc.symm
   rw [_K (_n x) h1 h2,_A,hg₂]
 have hy1_0_val:y1 0=(y u).succ:=by simp [y1,t1,_k]
 have hy1_ne : ∀ e:Fin d,e≠ u→ y1 e.succ=(y e).succ:=fun e he => by
   simp only [y1,Perm.mul_apply,t1,
     swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne he) (Fin.succ_ne_zero _),_k]
 let uP1:Fin n→ Fin (d+1):=fun i => if i=i₀ then 0 else (uP i).succ;let uQ1:Fin n→ Fin (d+1):=fun i => (uQ i).succ
 have h1:=_cM (d:=d+1) (p:=p+1) (q:=q)
   (ws:=Function.update ws i₀ (ws i₀ + 1)) (br:=br) (c:=c)
   (hpp:=hpp) (hqq:=hqq) (hpq:=hpq) (withQ:=withQ) (by omega)
   x1 y1 z1 g₁.succ g₂.succ 0 uP1 uQ1
   hxyz1 htr1 hfx1_eq hfy1_eq hfz1_eq hoL_x1_g1 hoL_x1_g2
   (fun hc => hns_g ((hsc_x1 g₁ g₂).mp hc))
   (by
     intro hp';rcases hcpp hp' with ⟨e,he_ne,he1,he2⟩
     by_cases heu:e=u
     · subst heu
       exact ⟨0,by rw [hy1_0_val];exact Fin.succ_ne_zero _,hsc_x1_0,
         by rw [hy1_0_val];exact (hsc_x1 g₁ (y u)).mpr hsc_x_yu⟩
     · exact ⟨e.succ,by rw [hy1_ne e heu];exact Fin.succ_injective _ |>.ne he_ne,
         (hsc_x1 g₁ e).mpr he1,by rw [hy1_ne e heu];exact (hsc_x1 g₁ (y e)).mpr he2⟩)
   (by
     intro hq';rcases hcqq hq' with ⟨e,he_ne,he1,he2⟩;have heu:e≠ u:=fun h => hns_g (hsc_x_yu.trans (h ▸ he2.symm))
     exact ⟨e.succ,by rw [hy1_ne e heu];exact Fin.succ_injective _ |>.ne he_ne,
       (hsc_x1 g₂ e).mpr he1,by rw [hy1_ne e heu];exact (hsc_x1 g₂ (y e)).mpr he2⟩)
   (by
     intro hpq';rcases hcpq hpq' with ⟨e,he_ne,he1,he2⟩;have heu:e≠ u:=fun h => hns_g (hsc_x_yu.trans (h ▸ he2.symm))
     exact ⟨e.succ,by rw [hy1_ne e heu];exact Fin.succ_injective _ |>.ne he_ne,
       (hsc_x1 g₁ e).mpr he1,by rw [hy1_ne e heu];exact (hsc_x1 g₂ (y e)).mpr he2⟩)
   (by
     intro i
     by_cases hi:i=i₀
     · subst hi;simp only [uP1,↓reduceIte,Function.update_self]
       exact ⟨hy1_0.trans (congrArg (· + 1) (huP i).1),
         by rw [hy1_0_val];exact (hsc_x1 g₁ (y u)).mpr hsc_x_yu⟩
     · simp only [uP1,hi,↓reduceIte,Function.update_of_ne hi];have hns_i:=hdisj i₀ i (Ne.symm hi);have hne_i:uP i≠ u:=fun h => hns_i (h ▸ Perm.SameCycle.refl y _)
       exact ⟨(hy1_other (uP i) hns_i).1.trans (huP i).1,
         by rw [hy1_ne _ hne_i];exact (hsc_x1 g₁ (y (uP i))).mpr (huP i).2⟩)
   (by
     intro i j hij
     by_cases hi:i=i₀
     · subst hi;simp only [uP1,↓reduceIte,show j≠ i from Ne.symm hij];exact fun h => (hy1_other (uP j) (hdisj i j hij)).2 (hy1_sc0.trans h)
     · by_cases hj:j=i₀
       · subst hj;simp only [uP1,hi,↓reduceIte];exact fun h => (hy1_other (uP i) (hdisj j i (Ne.symm hij))).2 (hy1_sc0.trans h.symm)
       · simp only [uP1,hi,hj,↓reduceIte]
         exact fun hc => hdisj i j hij ((_d y u (uP i) (uP j)).mp hc))
   (by
     intro hwq i;rcases huQ hwq i with ⟨hsc_q,hxq⟩
     have hne_q:uQ i≠ u:=fun h => by rw [h] at hxq;exact hns_g (hsc_x_yu.trans hxq.symm)
     refine ⟨?_,by rw [hy1_ne _ hne_q];exact (hsc_x1 g₂ (y (uQ i))).mpr hxq⟩
     by_cases hi:i=i₀
     · subst hi;simp only [uP1,uQ1,↓reduceIte];exact hy1_sc0.symm.trans (hy1_same (uQ i) hsc_q).2
     · simp only [uP1,uQ1,hi,↓reduceIte]
       exact (_d y u (uP i) (uQ i)).mpr hsc_q)
   (by simp [z1,_E]) hsc_x1_0
 simpa only [show d+1+1=d+2 by omega,show p+1+1=p+2 by omega] using h1

private lemma _M (t : ℕ) :
   ∀ {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq withQ:Bool},
   p+q≤ d→ ∀ (i₀ : Fin n),
   _l n d p q ws br c hpp hqq hpq withQ →
   _l n (d+t) (p+t) q (Function.update ws i₀ (ws i₀ + t)) br
     (Multiset.replicate t 1+c) hpp hqq hpq withQ:=by
 induction t with
 | zero =>
   intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
   have hu:Function.update ws i₀ (ws i₀ + 0)=ws:=by
     ext j;by_cases hj:j=i₀ <;> simp [hj]
   simpa [hu] using h
 | succ t ih =>
   intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
   have h1:=_do (by omega) i₀ (ih hpq_le i₀ h)
   have hu:Function.update (Function.update ws i₀ (ws i₀ + t)) i₀
       (Function.update ws i₀ (ws i₀ + t) i₀ + 1)=Function.update ws i₀ (ws i₀ + (t+1)):=by
     ext j;by_cases hj:j=i₀
     · subst hj;simp;omega
     · simp [hj]
   have hc:1::ₘ(Multiset.replicate t 1+c)=Multiset.replicate (t+1) 1+c:=by
     rw [replicate_add,replicate_one,← singleton_add];ac_rfl
   rw [hu,hc] at h1
   simpa only [show d+t+1=d+(t+1) by omega,show p+t+1=p+(t+1) by omega] using h1

private lemma _a3 (t : ℕ) {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+t) p (q+t) (Function.update ws i₀ (ws i₀ + t)) br
     (Multiset.replicate t 1+c) hpp hqq hpq true :=
 _al (_M t (by omega) i₀ (_al h))

private lemma _G (t : ℕ) :
   ∀ {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq withQ:Bool},
   p+q≤ d→ ∀ (i₀ : Fin n),
   _l n d p q ws br c hpp hqq hpq withQ →
   _l n (d+2 * t) (p+2 * t) q (Function.update ws i₀ (ws i₀ + t))
     (Multiset.replicate t 1+br) (Multiset.replicate t 2+c) hpp hqq hpq withQ:=by
 induction t with
 | zero =>
   intro n d p q ws br c hpp hqq hpq withQ _ i₀ h
   have hu:Function.update ws i₀ (ws i₀ + 0)=ws:=by
     ext j;by_cases hj:j=i₀ <;> simp [hj]
   simpa [hu] using h
 | succ t ih =>
   intro n d p q ws br c hpp hqq hpq withQ hpq_le i₀ h
   have h1:=_dl (by omega) i₀ (ih hpq_le i₀ h)
   have hu:Function.update (Function.update ws i₀ (ws i₀ + t)) i₀
       (Function.update ws i₀ (ws i₀ + t) i₀ + 1)=Function.update ws i₀ (ws i₀ + (t+1)):=by
     ext j;by_cases hj:j=i₀
     · subst hj;simp;omega
     · simp [hj]
   have hbr:1::ₘ(Multiset.replicate t 1+br)=Multiset.replicate (t+1) 1+br:=by
     rw [replicate_add,replicate_one,← singleton_add];ac_rfl
   have hc:2::ₘ(Multiset.replicate t 2+c)=Multiset.replicate (t+1) 2+c:=by
     rw [replicate_add,replicate_one,← singleton_add];ac_rfl
   rw [hu,hbr,hc] at h1
   simpa only [show d+2 * t+2=d+2 * (t+1) by omega,
     show p+2 * t+2=p+2 * (t+1) by omega] using h1

private lemma _W (t : ℕ) {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ}
   {hpp hqq hpq:Bool} (hpq_le:p+q≤ d) (i₀ : Fin n)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+2 * t) p (q+2 * t) (Function.update ws i₀ (ws i₀ + t))
     (Multiset.replicate t 1+br) (Multiset.replicate t 2+c) hpp hqq hpq true :=
 _al (_G t (by omega) i₀ (_al h))

private lemma _az {u a mP mQ rP rQ : ℕ} (ha1:1≤ a) (hau:a≤ u) :
   let d0:=2 * u+(mP+mQ)+2 * (rP+rQ);let r1:=a+mP+2 * rP;let r2:=(u+1 - a)+mQ+2 * rQ
   ∃ (x₀ y₀ z₀ : Perm (Fin d0)) (a₀ : Fin d0),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = r1::ₘr2::ₘMultiset.replicate (d0 - r1 - r2) 1 ∧
     fullCycleType y₀ = (2 * u+(mP+mQ)+(rP+rQ))::ₘMultiset.replicate (rP+rQ) 1 ∧
     fullCycleType z₀ = Multiset.replicate (u+(rP+rQ)) 2+Multiset.replicate (mP+mQ) 1 ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r1∧oL x₀ (y₀ a₀)=r2 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀):=by
 intro d0 r1 r2;rcases _aa ha1 hau with ⟨x0,y0,z0,a0,hxyz0,htr0,hfx0,hfy0,hfz0,hne0,hox_a0,hox_ya0,hns0⟩
 have hseed0:_l 1 (2 * u) a (u+1 - a) ![2 * u] 0 (Multiset.replicate u 2) false false true true:=by
   refine ⟨x0,y0,z0,a0,y0 a0,![y0⁻¹ a0],![a0],hxyz0,htr0,hfx0,
     by simpa [ofFn_succ] using hfy0,hfz0,hox_a0,hox_ya0,hns0,
     fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,
     fun _ => ⟨a0,hne0,Perm.SameCycle.refl _ _,Perm.SameCycle.refl _ _⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     refine ⟨?_,by simp;exact Perm.SameCycle.refl _ _⟩
     have hmem:=_bN y0 (y0⁻¹ a0);rw [hfy0,Multiset.mem_singleton] at hmem;exact hmem
   · intro i j hij;fin_cases i;fin_cases j;exact absurd rfl hij
   · intro _ i;fin_cases i
     exact ⟨⟨1,by simp⟩,Perm.SameCycle.refl _ _⟩
 have s1:=_M mP (by omega) 0 hseed0
 have s2:=_a3 mQ (by omega) 0 s1
 have s3:=_G rP (by omega) 0 s2
 have s4:=_W rQ (by omega) 0 s3
 have hc4:=_o s4
 have hc4':_b d0 r1 r2
     ((2 * u+(mP+mQ)+(rP+rQ))::ₘMultiset.replicate (rP+rQ) 1)
     (Multiset.replicate (u+(rP+rQ)) 2+Multiset.replicate (mP+mQ) 1) false false true:=by
   refine _a (by dsimp only [d0];omega) rfl rfl ?_ ?_ hc4
   · simp only [ofFn_succ,List.ofFn_zero,Function.update_self,Matrix.cons_val_zero,
       _g,coe_nil,add_zero,replicate_add]
     have hw:2 * u+mP+mQ+rP+rQ=2 * u+(mP+mQ)+(rP+rQ):=by omega
     rw [hw];simp only [← singleton_add];ac_rfl
   · rw [show u+(rP+rQ)=rQ+rP+u by omega,show mP+mQ=mQ+mP by omega,
       replicate_add,replicate_add,replicate_add]
     ac_rfl
 rcases hc4' with ⟨x,y,z,g1,g2,hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,_,_,hpq⟩;rcases hpq rfl with ⟨u0,hne,hsc1,hsc2⟩
 exact ⟨x,y,z,u0,hxyz,htr,hfx,hfy,hfz,hne,
   (_j hsc1).symm.trans hg1,
   (_j hsc2).symm.trans hg2,
   fun hc => hns (hsc1.trans (hc.trans hsc2.symm))⟩

private lemma _bB (f:Fin 2→ ℕ):(ofFn f:Multiset ℕ)={f 0,f 1}:=by
 rw [ofFn_succ,ofFn_succ,List.ofFn_zero];simp only [_g,coe_nil,insert_eq_cons];rfl

private lemma _bZ (a b : ℕ):(![a,b]:Fin 2→ ℕ) 0=a:=rfl

private lemma _c0 (a b : ℕ):(![a,b]:Fin 2→ ℕ) 1=b:=rfl

private lemma _cb (a b v : ℕ) :
   Function.update (![a,b]:Fin 2→ ℕ) 0 v = ![v,b]:=by
 ext i;fin_cases i <;> rfl

private lemma _cc (a b v : ℕ) :
   Function.update (![a,b]:Fin 2→ ℕ) 1 v = ![a,v]:=by
 ext i;fin_cases i <;> rfl

private lemma _bX (f:Fin 4→ ℕ):(ofFn f:Multiset ℕ)={f 0,f 1,f 2,f 3}:=by
 rw [ofFn_succ,ofFn_succ,ofFn_succ,ofFn_succ,List.ofFn_zero];simp only [_g,coe_nil,insert_eq_cons];rfl

private lemma _bv (a b c d : ℕ):(![a,b,c,d]:Fin 4→ ℕ) 0=a:=rfl

private lemma _bw (a b c d : ℕ):(![a,b,c,d]:Fin 4→ ℕ) 1=b:=rfl

private lemma _bx (a b c d : ℕ):(![a,b,c,d]:Fin 4→ ℕ) 2=c:=rfl

private lemma _by (a b c d : ℕ):(![a,b,c,d]:Fin 4→ ℕ) 3=d:=rfl

private lemma _bD (a b c d v : ℕ) :
   Function.update (![a,b,c,d]:Fin 4→ ℕ) 0 v = ![v,b,c,d]:=by
 ext i;fin_cases i <;> rfl

private lemma _bE (a b c d v : ℕ) :
   Function.update (![a,b,c,d]:Fin 4→ ℕ) 1 v = ![a,v,c,d]:=by
 ext i;fin_cases i <;> rfl

private lemma _bF (a b c d v : ℕ) :
   Function.update (![a,b,c,d]:Fin 4→ ℕ) 2 v = ![a,b,v,d]:=by
 ext i;fin_cases i <;> rfl

private lemma _bG (a b c d v : ℕ) :
   Function.update (![a,b,c,d]:Fin 4→ ℕ) 3 v = ![a,b,c,v]:=by
 ext i;fin_cases i <;> rfl

private lemma _a8 (l:List ℕ) (hl : ∀ x ∈ l,x % 2=0):l.sum % 2=0:=by
 induction l with
 | nil => simp
 | cons a xs ih =>
   have h1:=hl a mem_cons_self;have h2:=ih (fun y hy => hl y (mem_cons_of_mem _ hy));simp;omega

private lemma _an (l:List ℕ) (hl : ∀ x ∈ l,x % 2=1) :
   l.sum % 2=l.length % 2:=by
 induction l with
 | nil => simp
 | cons a xs ih =>
   have h1:=hl a mem_cons_self;have h2:=ih (fun y hy => hl y (mem_cons_of_mem _ hy));simp;omega

private lemma _aq (l:List ℕ) (hl : ∀ x ∈ l,2≤ x) :
   2 * l.length≤ l.sum:=by
 induction l with
 | nil => simp
 | cons a xs ih =>
   have h1:=hl a mem_cons_self;have h2:=ih (fun y hy => hl y (mem_cons_of_mem _ hy));simp;omega

private lemma _aJ {u m0 r0 t : ℕ} (hu1:1≤ u) (hall:2≤ u∨1≤ m0)
   (ht1:1≤ t) (ht2:t≤ u+m0+2 * r0) :
   ∃ a mQ rQ : ℕ,1≤ a∧a≤ u∧mQ≤ m0∧rQ≤ r0∧(u+1 - a)+mQ+2 * rQ=t:=by
 obtain ⟨rQ,hrQ,hlo,hhi⟩ : ∃ rQ≤ r0,2 * rQ≤ t - 1∧t - 1 - 2 * rQ≤ (u - 1)+m0:=by
   by_cases h:(t - 1) / 2≤ r0
   · exact ⟨(t - 1) / 2,h,by omega,by rcases hall with h' | h' <;> omega⟩
   · exact ⟨r0,le_rfl,by omega,by omega⟩
 obtain ⟨mQ,hmQ,hlo2,hhi2⟩ : ∃ mQ≤ m0,mQ≤ t - 1 - 2 * rQ∧t - 1 - 2 * rQ - mQ≤ u - 1:=by
   by_cases h:t - 1 - 2 * rQ≤ m0
   · exact ⟨t - 1 - 2 * rQ,h,le_rfl,by omega⟩
   · exact ⟨m0,le_rfl,by omega,by omega⟩
 exact ⟨u - (t - 1 - 2 * rQ - mQ),mQ,rQ,by omega,by omega,hmQ,hrQ,by omega⟩

private lemma _aL {tWA m r S : ℕ} (hpos:1≤ tWA+m) (hS:S≤ tWA+m+2 * r) :
   ∃ tQ mQ rQ : ℕ,tQ≤ tWA∧mQ≤ m∧rQ≤ r∧tQ+mQ+2 * rQ=S:=by
 obtain ⟨rQ,hrQ,hlo,hhi⟩ : ∃ rQ≤ r,2 * rQ≤ S∧S - 2 * rQ≤ tWA+m:=by
   by_cases h:S / 2≤ r
   · exact ⟨S / 2,h,by omega,by omega⟩
   · exact ⟨r,le_rfl,by omega,by omega⟩
 obtain ⟨tQ,htQ,hlo2,hhi2⟩ : ∃ tQ≤ tWA,tQ≤ S - 2 * rQ∧S - 2 * rQ - tQ≤ m:=by
   by_cases h:S - 2 * rQ≤ tWA
   · exact ⟨S - 2 * rQ,h,le_rfl,by omega⟩
   · exact ⟨tWA,le_rfl,by omega,by omega⟩
 exact ⟨tQ,S - 2 * rQ - tQ,rQ,htQ,hhi2,hrQ,by omega⟩

private lemma _ah {t1 t2 tQ : ℕ} (h:tQ≤ t1+t2) :
   ∃ q1 q2 : ℕ,q1≤ t1∧q2≤ t2∧q1+q2=tQ:=by
 by_cases h1:tQ≤ t1
 · exact ⟨tQ,0,h1,Nat.zero_le _,by omega⟩
 · exact ⟨t1,tQ - t1,le_rfl,by omega,by omega⟩

private lemma _cT {t1 t2 t3 t4 tQ : ℕ} (h:tQ≤ t1+t2+t3+t4) :
   ∃ q1 q2 q3 q4 : ℕ,q1≤ t1∧q2≤ t2∧q3≤ t3∧q4≤ t4∧q1+q2+q3+q4=tQ:=by
 obtain ⟨q1,hq1,hle1,hrem1⟩ : ∃ q1≤ t1,q1≤ tQ∧tQ - q1≤ t2+t3+t4:=by
   by_cases h1:tQ≤ t1
   · exact ⟨tQ,h1,le_rfl,by omega⟩
   · exact ⟨t1,le_rfl,by omega,by omega⟩
 obtain ⟨q2,hq2,hle2,hrem2⟩ : ∃ q2≤ t2,q2≤ tQ - q1∧tQ - q1 - q2≤ t3+t4:=by
   by_cases h2:tQ - q1≤ t2
   · exact ⟨tQ - q1,h2,le_rfl,by omega⟩
   · exact ⟨t2,le_rfl,by omega,by omega⟩
 obtain ⟨q3,hq3,hle3,hrem3⟩ : ∃ q3≤ t3,q3≤ tQ - q1 - q2∧tQ - q1 - q2 - q3≤ t4:=by
   by_cases h3:tQ - q1 - q2≤ t3
   · exact ⟨tQ - q1 - q2,h3,le_rfl,by omega⟩
   · exact ⟨t3,le_rfl,by omega,by omega⟩
 exact ⟨q1,q2,q3,tQ - q1 - q2 - q3,hq1,hq2,hq3,hrem3,by omega⟩

private lemma _aE {cur u m0 r0 q1 : ℕ} (hu1:1≤ u) (hcur:6≤ cur)
   (hq1a:3≤ q1) (hq1b:q1+3≤ cur+(u+1+m0+2 * r0)) :
   ∃ a mQ rQ : ℕ,1≤ a∧a≤ u∧mQ≤ m0∧rQ≤ r0 ∧
     2≤ q1 - ((u+1 - a)+mQ+2 * rQ) ∧
     q1 - ((u+1 - a)+mQ+2 * rQ)≤ cur - 2 ∧
     (u+1 - a)+mQ+2 * rQ≤ q1:=by
 by_cases hall:2≤ u∨1≤ m0
 · obtain ⟨t,ht1,ht2,ht3,ht4⟩ :
       ∃ t : ℕ,1≤ t∧t≤ u+m0+2 * r0∧2≤ q1 - t∧q1 - t≤ cur - 2:=by
     by_cases h:q1≤ cur - 1
     · exact ⟨1,le_rfl,by omega,by omega,by omega⟩
     · exact ⟨q1 - (cur - 2),by omega,by omega,by omega,by omega⟩
   rcases _aJ hu1 hall ht1 ht2 with ⟨a,mQ,rQ,ha1,hau,hmQ,hrQ,hr2⟩
   exact ⟨a,mQ,rQ,ha1,hau,hmQ,hrQ,by omega,by omega,by omega⟩
 · have hu_eq:u=1:=by omega
   have hm_eq:m0=0:=by omega
   by_cases h:q1≤ cur - 1
   · exact ⟨1,0,0,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩
   · by_cases hodd:(q1 - (cur - 2)) % 2=1
     · exact ⟨1,0,(q1 - (cur - 2) - 1) / 2,le_rfl,by omega,by omega,by omega,
         by omega,by omega,by omega⟩
     · exact ⟨1,0,(q1 - (cur - 2)) / 2,le_rfl,by omega,by omega,by omega,
         by omega,by omega,by omega⟩

private lemma _aj {d cur u m0 r0 : ℕ} {b0 c0:Multiset ℕ}
   (hu1:1≤ u) (hcur:6≤ cur)
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) :
   let D:=u+1+m0+2 * r0
   ∀ q1 : ℕ,2≤ q1→ q1≤ cur+D - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+D - 3≤ q1→ hqq=true) ∧
       _b (d+(2 * u+m0+2 * r0)) (cur+D - q1) q1
         (b0+((2 * u+m0+r0)::ₘMultiset.replicate r0 1))
         (c0+(Multiset.replicate (u+r0) 2+Multiset.replicate m0 1)) hpp hqq true:=by
 intro D q1 hq1a hq1b
 by_cases hlo:q1=2
 · subst hlo
   rcases hbase 2 (by omega) (by omega) with ⟨hpp,hqq,hpp_t,_,hb⟩
   have hpt:=hpp_t rfl;subst hpt;have hblk:=_az (u:=u) (a:=1) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl hu1;have hins:=_B hb hblk
   refine ⟨true,hqq,fun _ => rfl,fun h => by dsimp only [D] at h;omega,
     _a (by omega) (by dsimp only [D];omega) rfl (by simp) (by simp) hins⟩
 · by_cases hhi:q1=cur+D - 2
   · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp,hqq,_,hqq_t,hb⟩
     have hqt:=hqq_t rfl;subst hqt;have hblk:=_az (u:=u) (a:=1) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl hu1;have hins:=_Q hb hblk
     refine ⟨hpp,true,fun h => by omega,fun _ => rfl,
       _a (by omega) (by dsimp only [D] at hhi ⊢;omega)
         (by dsimp only [D] at hhi;omega) (by simp) (by simp) hins⟩
   · rcases _aE (m0:=m0) (r0:=r0) (q1:=q1) hu1 hcur (by omega)
         (by dsimp only [D] at hq1b hhi;omega) with
       ⟨a,mQ,rQ,ha1,hau,hmQ,hrQ,hq0a,hq0b,hr2_le⟩
     rcases hbase (q1 - ((u+1 - a)+mQ+2 * rQ)) hq0a hq0b with ⟨hpp,hqq,hp1,hp2,hb⟩;have hblk:=_az (u:=u) (a:=a) (mP:=m0 - mQ) (mQ:=mQ) (rP:=r0 - rQ) (rQ:=rQ) ha1 hau;have hins:=_h hb hblk;have hm_eq:m0 - mQ+mQ=m0:=Nat.sub_add_cancel hmQ;have hr_eq:r0 - rQ+rQ=r0:=Nat.sub_add_cancel hrQ
     refine ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by dsimp only [D] at h;omega),
       _a (by omega) (by dsimp only [D];omega) (by omega)
         (by rw [hm_eq,hr_eq]) (by rw [hm_eq,hr_eq]) hins⟩

private lemma _Y (es:List ℕ) (hes : ∀ x ∈ es,2≤ x∧x % 2=0) :
   ∀ {d cur : ℕ} {b0 c0:Multiset ℕ},6≤ cur →
   (∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
       (es=[]→ q0≤ 3→ hpp=true)∧(es=[]→ cur - 3≤ q0→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) →
   ∀ q : ℕ,2≤ q→ q≤ cur+(es.map (· / 2)).sum+es.length - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true) ∧
       (cur+(es.map (· / 2)).sum+es.length - 3≤ q→ hqq=true) ∧
       _b (d+es.sum) (cur+(es.map (· / 2)).sum+es.length - q) q
         (b0+(es:Multiset ℕ)) (c0+Multiset.replicate (es.map (· / 2)).sum 2) hpp hqq true:=by
 induction es with
 | nil =>
   intro d cur b0 c0 _ hbase q hq1 hq2
   rcases hbase q hq1 (by simpa using hq2) with ⟨hpp,hqq,_,_,hp3,hq3,hres⟩
   exact ⟨hpp,hqq,hp3 rfl,fun h => hq3 rfl (by simpa using h),by simpa using hres⟩
 | cons x rest ih =>
   intro d cur b0 c0 hcur hbase q hq1 hq2;have hx:=hes x mem_cons_self;have hrest : ∀ y ∈ rest,2≤ y∧y % 2=0:=fun y hy => hes y (mem_cons_of_mem _ hy);set u:=x / 2
   have hbase2 : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
       ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
         _b d (cur - q0) q0 b0 c0 hpp hqq true:=fun q0 h1 h2 => by
     rcases hbase q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,_,_,hres⟩;exact ⟨hpp,hqq,hp1,hp2,hres⟩
   have hstep : ∀ q1 : ℕ,2≤ q1→ q1≤ cur+(u+1) - 2 →
       ∃ hpp hqq:Bool,(q1=2→ hpp=true)∧(q1=cur+(u+1) - 2→ hqq=true) ∧
         (rest=[]→ q1≤ 3→ hpp=true)∧(rest=[]→ cur+(u+1) - 3≤ q1→ hqq=true) ∧
         _b (d+x) (cur+(u+1) - q1) q1
           (b0+{x}) (c0+Multiset.replicate u 2) hpp hqq true:=by
     intro q1 hq1a hq1b
     rcases _aj (u:=u) (m0:=0) (r0:=0) (by omega) hcur hbase2 q1
       hq1a (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),
       fun _ h => hp1 h,fun _ h => hp2 (by omega),
       _a (by omega) (by omega) rfl ?_ ?_ hres⟩
     · simp only [add_zero,replicate_zero,show 2 * u=x by omega];rfl
     · simp
   have hrec:=ih hrest (d:=d+x) (cur:=cur+(u+1)) (b0:=b0+{x})
     (c0:=c0+Multiset.replicate u 2) (by omega) hstep q hq1
     (by simp only [map_cons,sum_cons,length_cons] at hq2 ⊢;omega)
   rcases hrec with ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,
     by simp only [map_cons,sum_cons,length_cons] at hp2 ⊢;exact fun h => hp2 (by omega),
     _a (by simp [sum_cons];omega)
       (by simp [map_cons,sum_cons,length_cons];omega) rfl ?_ ?_ hres⟩
   · simp only [_g,← singleton_add];ac_rfl
   · dsimp only [u];simp only [map_cons,sum_cons,replicate_add];ac_rfl

private lemma _ae (ps:List (ℕ × ℕ)) :
   ∀ {d cur : ℕ} {b0 c0:Multiset ℕ},10≤ cur →
   (∀ pr ∈ ps,3≤ pr.1∧3≤ pr.2∧pr.1 % 2=1∧pr.2 % 2=1∧pr.1+pr.2+8≤ 2 * cur) →
   (∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur - 3≤ q0→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) →
   ∀ q : ℕ,2≤ q→ q≤ cur+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true) ∧
       (cur+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 3≤ q→ hqq=true) ∧
       _b (d+(ps.map (fun pr => pr.1+pr.2)).sum)
         (cur+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - q) q
         (b0+(ps.flatMap (fun pr => [pr.1,pr.2]):Multiset ℕ))
         (c0+Multiset.replicate (ps.map (fun pr => (pr.1+pr.2) / 2)).sum 2) hpp hqq true:=by
 induction ps with
 | nil =>
   intro d cur b0 c0 _ _ hbase q hq1 hq2
   simpa using hbase q hq1 (by simpa using hq2)
 | cons pr rest ih =>
   intro d cur b0 c0 hcur hps hbase q hq1 hq2;rcases hps pr mem_cons_self with ⟨ho1,ho2,hod1,hod2,hbound⟩;set r:=(pr.1+pr.2) / 2
   have hr_sum:pr.1+pr.2=2 * r:=by omega
   have hstep : ∀ q1 : ℕ,2≤ q1→ q1≤ cur+(r+2) - 2 →
       ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+(r+2) - 3≤ q1→ hqq=true) ∧
         _b (d+2 * r) (cur+(r+2) - q1) q1
           (b0+{pr.1,pr.2}) (c0+Multiset.replicate r 2) hpp hqq true:=by
     intro q1 hq1a hq1b
     by_cases hlo:q1=2
     · subst hlo
       rcases hbase 2 (by omega) (by omega) with ⟨hpp,hqq,hpp_t,_,hb⟩
       have hpt:=hpp_t (by omega);subst hpt
       exact ⟨true,hqq,fun _ => rfl,fun h => by omega,
         _a rfl (by omega) rfl rfl rfl
           (_B hb (_aK ho1 ho2 hod1 hr_sum))⟩
     · by_cases hhi:q1=cur+(r+2) - 2
       · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp,hqq,_,hqq_t,hb⟩
         have hqt:=hqq_t (by omega);subst hqt
         exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
           _a rfl (by omega) (by omega) rfl rfl
             (_Q hb (_aK ho1 ho2 hod1 hr_sum))⟩
       · by_cases hleft:q1≤ cur - 1
         · rcases hbase (q1 - 1) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
           exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => by omega,
             _a rfl (by omega) (by omega) rfl rfl
               (_h hb (_aK ho1 ho2 hod1 hr_sum))⟩
         · rcases hbase (cur+(r+2) - q1 - 1) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
           exact ⟨hqq,hpp,fun h => by omega,fun h => hp1 (by omega),
             _a rfl (by omega) (by omega) rfl rfl
               (_f (_h hb (_aK ho1 ho2 hod1 hr_sum)))⟩
   have hrest_ps : ∀ x ∈ rest,3≤ x.1∧3≤ x.2∧x.1 % 2=1∧x.2 % 2=1 ∧
       x.1+x.2+8≤ 2 * (cur+(r+2)):=fun x hx => by
     rcases hps x (mem_cons_of_mem _ hx) with ⟨a1,a2,a3,a4,a5⟩
     exact ⟨a1,a2,a3,a4,by omega⟩
   have hrec:=ih (d:=d+2 * r) (cur:=cur+(r+2)) (b0:=b0+{pr.1,pr.2})
     (c0:=c0+Multiset.replicate r 2) (by omega) hrest_ps hstep q hq1
     (by simp only [map_cons,sum_cons,length_cons] at hq2 ⊢;omega)
   rcases hrec with ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,
     by simp only [map_cons,sum_cons,length_cons] at hp2 ⊢;exact fun h => hp2 (by omega),
     _a (by simp [map_cons,sum_cons];omega)
       (by simp [map_cons,sum_cons,length_cons];omega) rfl ?_ ?_ hres⟩
   · simp only [List.flatMap_cons,cons_append,List.nil_append,_g,
       insert_eq_cons,← singleton_add];ac_rfl
   · dsimp only [r];simp only [map_cons,sum_cons,replicate_add];ac_rfl

private lemma _ba {p0 q_ : ℕ} {hpp hqq:Bool} (tWA m r tQ mQ rQ : ℕ)
   (hpq0:p0+q_=6) (htQ:tQ≤ tWA) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 1 6 p0 q_ ![6] 0 (Multiset.replicate 3 2) hpp hqq true true) :
   _b (6+2 * tWA+m+2 * r)
     (p0+(tWA - tQ)+(m - mQ)+2 * (r - rQ)) (q_+tQ+mQ+2 * rQ)
     ((6+2 * tWA+m+r)::ₘMultiset.replicate r 1)
     (Multiset.replicate (3+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 have s1:=_y tQ (by omega) 0 (_m (tWA - tQ) (by omega) 0 h0)
 have s2:=_a3 mQ (by omega) 0 (_M (m - mQ) (by omega) 0 s1)
 have s3:=_W rQ (by omega) 0 (_G (r - rQ) (by omega) 0 s2)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s3)
 · simp only [ofFn_succ,List.ofFn_zero,Function.update_self,Matrix.cons_val_zero,
     _g,coe_nil,add_zero]
   have hw:6+2 * (tWA - tQ)+2 * tQ+(m - mQ)+mQ+(r - rQ)+rQ=6+2 * tWA+m+r:=by omega
   have hr_eq:rQ+(r - rQ)=r:=by omega
   rw [hw,← replicate_add,hr_eq];simp only [← singleton_add];ac_rfl
 · have hk_eq:rQ+(r - rQ)+(tQ+(tWA - tQ)+3)=3+tWA+r:=by omega
   have hm_eq:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk_eq,← hm_eq]
   simp only [replicate_add];ac_rfl

private lemma _aX (tWA m r : ℕ) :
   let d0:=6+2 * tWA+m+2 * r;let cur0:=6+tWA+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur0 - 2→ hqq=true) ∧
       (1≤ tWA+m→ q0≤ 3→ hpp=true)∧(1≤ tWA+m→ cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ((6+2 * tWA+m+r)::ₘMultiset.replicate r 1)
         (Multiset.replicate (3+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d0 cur0 q0 hq0a hq0b;rcases _d8 with ⟨h42,h33⟩
 by_cases hsum:1≤ tWA+m
 · by_cases hleft:q0≤ cur0 - 4
   · rcases _aL (r:=r) hsum (S:=q0 - 2) (by dsimp only [cur0] at hleft ⊢;omega) with
       ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h hleft;omega,
       fun _ _ => rfl,fun _ h => by dsimp only [cur0] at h hleft;omega,
       _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
         (_ba tWA m r tQ mQ rQ rfl ht hm hr h42)⟩
   · rcases _aL (r:=r) hsum (S:=cur0 - 2 - q0) (by dsimp only [cur0] at hleft ⊢;omega) with
       ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
     exact ⟨false,true,fun h => by dsimp only [cur0] at h hleft;omega,fun _ => rfl,
       fun _ h => by dsimp only [cur0] at h hleft;omega,fun _ _ => rfl,
       _a rfl (by dsimp only [cur0];omega) (by dsimp only [cur0] at hS;omega) rfl rfl
         (_f (_ba tWA m r tQ mQ rQ rfl ht hm hr h42))⟩
 · have ht0:tWA=0:=by omega
   have hm0:m=0:=by omega
   by_cases hev:q0 % 2=0
   · by_cases htop:q0=cur0 - 2
     · exact ⟨false,true,fun h => by dsimp only [cur0] at h htop;omega,fun _ => rfl,
         fun h _ => by omega,fun _ _ => rfl,
         _a rfl (by dsimp only [cur0];omega) (by dsimp only [cur0] at htop;omega) rfl rfl
           (_f (_ba tWA m r 0 0 0 rfl (by omega) (by omega) (by omega) h42))⟩
     · exact ⟨true,false,fun _ => rfl,fun h => absurd h htop,
         fun _ _ => rfl,fun h _ => by omega,
         _a rfl (by dsimp only [cur0];omega) (by dsimp only [cur0] at htop ⊢;omega) rfl rfl
           (_ba tWA m r 0 0 ((q0 - 2) / 2) rfl (by omega) (by omega)
             (by dsimp only [cur0] at htop;omega) h42)⟩
   · exact ⟨false,false,fun h => by omega,fun h => by dsimp only [cur0] at h;omega,
       fun h _ => by omega,fun h _ => by omega,
       _a rfl (by dsimp only [cur0];omega) (by dsimp only [cur0] at hq0b ⊢;omega) rfl rfl
         (_ba tWA m r 0 0 ((q0 - 3) / 2) rfl (by omega) (by omega)
           (by dsimp only [cur0] at hq0b;omega) h33)⟩

private lemma _br (m r : ℕ) :
   let d0:=12+m+2 * r;let cur0:=11+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({4,4}+((4+m+r)::ₘMultiset.replicate r 1))
         (Multiset.replicate (6+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d0 cur0 q0 hq0a hq0b;rcases _dq with ⟨h62,h44⟩;set D:=3+m+2 * r
 have hrep : ∀ k1 k2 : ℕ,Multiset.replicate 4 2+(Multiset.replicate (2+k1) 2+Multiset.replicate k2 1) =
     Multiset.replicate (6+k1) 2+Multiset.replicate k2 1:=fun k1 k2 => by
   rw [← add_assoc,← replicate_add];congr 2;omega
 by_cases hlo:q0=2
 · subst hlo
   have hblk:=_az (u:=2) (a:=1) (mP:=m) (mQ:=0) (rP:=r) (rQ:=0) le_rfl (by omega)
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h;omega,
     _a (by dsimp only [d0];omega) (by dsimp only [cur0];omega) rfl
       (by simp) (by simpa using hrep r m) (_B h62 hblk)⟩
 · by_cases hhi:q0=cur0 - 2
   · have hblk:=_az (u:=2) (a:=1) (mP:=m) (mQ:=0) (rP:=r) (rQ:=0) le_rfl (by omega)
     exact ⟨false,true,fun h => by omega,fun _ => rfl,
       _a (by dsimp only [d0];omega) (by dsimp only [cur0] at hhi ⊢;omega)
         (by dsimp only [cur0] at hhi;omega)
         (by simp) (by simpa using hrep r m) (_Q (_f h62) hblk)⟩
   · by_cases h1:q0≤ D+1
     · rcases _aJ (u:=2) (m0:=m) (r0:=r) (t:=q0 - 2) (by omega) (Or.inl le_rfl)
           (by omega) (by dsimp only [D] at h1;omega) with ⟨a,mQ,rQ,ha1,ha2,hmQ,hrQ,hr2⟩
       have hblk:=_az (u:=2) (a:=a) (mP:=m - mQ) (mQ:=mQ) (rP:=r - rQ) (rQ:=rQ) ha1 ha2
       exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,D] at h h1;omega,
         _a (by dsimp only [d0];omega) (by dsimp only [cur0,D];omega) (by omega)
           (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ])
           (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ];exact hrep r m)
           (_h h62 hblk)⟩
     · by_cases h2:q0≤ D+3
       · rcases _aJ (u:=2) (m0:=m) (r0:=r) (t:=q0 - 4) (by omega) (Or.inl le_rfl)
             (by dsimp only [D] at h1;omega) (by dsimp only [D] at h2;omega) with
           ⟨a,mQ,rQ,ha1,ha2,hmQ,hrQ,hr2⟩
         have hblk:=_az (u:=2) (a:=a) (mP:=m - mQ) (mQ:=mQ) (rP:=r - rQ) (rQ:=rQ) ha1 ha2
         exact ⟨true,true,fun _ => rfl,fun _ => rfl,
           _a (by dsimp only [d0];omega) (by dsimp only [cur0,D];omega) (by omega)
             (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ])
             (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ];exact hrep r m)
             (_h h44 hblk)⟩
       · rcases _aJ (u:=2) (m0:=m) (r0:=r) (t:=q0 - 6) (by omega) (Or.inl le_rfl)
             (by dsimp only [D] at h2;omega) (by dsimp only [cur0,D] at hq0b hhi;omega) with
           ⟨a,mQ,rQ,ha1,ha2,hmQ,hrQ,hr2⟩
         have hblk:=_az (u:=2) (a:=a) (mP:=m - mQ) (mQ:=mQ) (rP:=r - rQ) (rQ:=rQ) ha1 ha2
         exact ⟨false,true,fun h => by dsimp only [D] at h2;omega,fun _ => rfl,
           _a (by dsimp only [d0];omega) (by dsimp only [cur0,D];omega) (by omega)
             (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ])
             (by rw [Nat.sub_add_cancel hmQ,Nat.sub_add_cancel hrQ];exact hrep r m)
             (_h (_f h62) hblk)⟩

private lemma _ac {p0 q_ : ℕ} {hpp hqq:Bool} (t1 t2 m r tQ mQ rQ : ℕ)
   (hpq0:p0+q_=8) (htQ:tQ≤ t1+t2) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 2 8 p0 q_ ![5,3] 0 (Multiset.replicate 4 2) hpp hqq true true) :
   _b (8+2 * (t1+t2)+m+2 * r)
     (p0+(t1+t2 - tQ)+(m - mQ)+2 * (r - rQ)) (q_+tQ+mQ+2 * rQ)
     ({5+2 * t1,3+2 * t2+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (4+t1+t2+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _ah htQ with ⟨tq1,tq2,htq1,htq2,htsum⟩
 have s1:=_y tq1 (by omega) 0 (_m (t1 - tq1) (by omega) 0 h0)
 have s2:=_y tq2 (by omega) 1 (_m (t2 - tq2) (by omega) 1 s1)
 have s3:=_a3 mQ (by omega) 1 (_M (m - mQ) (by omega) 1 s2)
 have s4:=_W rQ (by omega) 1 (_G (r - rQ) (by omega) 1 s3)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s4)
 · simp only [_bZ,_c0,_cb,_cc,_bB,add_zero]
   have h0v:5+2 * (t1 - tq1)+2 * tq1=5+2 * t1:=by omega
   have h1v:3+2 * (t2 - tq2)+2 * tq2+(m - mQ)+mQ+(r - rQ)+rQ=3+2 * t2+m+r:=by omega
   have hrep:Multiset.replicate rQ 1+Multiset.replicate (r - rQ) 1=Multiset.replicate r 1:=by
     rw [← replicate_add];congr 1;omega
   rw [h0v,h1v,hrep]
 · have hk_eq:rQ+(r - rQ)+(tq2+(t2 - tq2)+(tq1+(t1 - tq1)+4))=4+t1+t2+r:=by omega
   have hm_eq:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk_eq,← hm_eq]
   simp only [replicate_add];ac_rfl

private lemma _d4 (t1 t2 m r : ℕ) (hsum:1≤ t1+t2+m) :
   let d0:=8+2 * (t1+t2)+m+2 * r;let cur0:=8+(t1+t2)+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({5+2 * t1,3+2 * t2+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (4+t1+t2+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d0 cur0 q0 hq0a hq0b;rcases _b3 with ⟨h62,h53⟩
 by_cases h1:q0=2
 · subst h1
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h;omega,
     _a rfl (by dsimp only [cur0];omega) rfl rfl rfl
       (_ac t1 t2 m r 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62)⟩
 · by_cases h2:q0≤ 3+(t1+t2)+m+2 * r
   · rcases _aL (r:=r) hsum (S:=q0 - 3) (by omega) with ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h;omega,
       _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
         (_ac t1 t2 m r tQ mQ rQ rfl ht hm hr h53)⟩
   · by_cases h3:q0=cur0 - 2
     · exact ⟨false,true,fun h => by dsimp only [cur0] at h h3;omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0] at h3 ⊢;omega) (by dsimp only [cur0] at h3;omega) rfl rfl
           (_f
             (_ac t1 t2 m r 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62))⟩
     · rcases _aL (r:=r) hsum (S:=cur0 - 3 - q0) (by dsimp only [cur0] at h2 h3 ⊢;omega) with
         ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
       exact ⟨false,true,fun h => by omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0] at hS ⊢;omega) (by dsimp only [cur0] at hS;omega) rfl rfl
           (_f (_ac t1 t2 m r tQ mQ rQ rfl ht hm hr h53))⟩

private lemma _d0 (r : ℕ) (hr1:1≤ r) :
   let d0:=8+2 * (0+0)+0+2 * r;let cur0:=8+(0+0)+0+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({5+2 * 0,3+2 * 0+0+r}+Multiset.replicate r 1)
         (Multiset.replicate (4+0+0+r) 2+Multiset.replicate 0 1) hpp hqq true:=by
 intro d0 cur0 q0 hq0a hq0b;rcases _b3 with ⟨h62,h53⟩
 by_cases hev:q0 % 2=0
 · by_cases htop:q0=cur0 - 2
   · exact ⟨false,true,fun h => by dsimp only [cur0] at h htop;omega,fun _ => rfl,
       _a rfl (by dsimp only [cur0] at htop ⊢;omega) (by dsimp only [cur0] at htop;omega) rfl rfl
         (_f (_ac 0 0 0 r 0 0 0 rfl le_rfl le_rfl (Nat.zero_le _) h62))⟩
   · by_cases hlow:q0≤ 2+2 * r
     · exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h htop;omega,
         _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
           (_ac 0 0 0 r 0 0 ((q0 - 2) / 2) rfl le_rfl le_rfl (by omega) h62)⟩
     · exact ⟨false,true,fun h => by omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0] at hlow hq0b ⊢;omega)
           (by dsimp only [cur0] at hlow hq0b ⊢;omega) rfl rfl
           (_f (_ac 0 0 0 r 0 0 ((cur0 - 2 - q0) / 2) rfl le_rfl le_rfl
             (by dsimp only [cur0] at hlow hq0b ⊢;omega) h62))⟩
 · by_cases hlow:q0≤ 3+2 * r
   · exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h;omega,
       _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
         (_ac 0 0 0 r 0 0 ((q0 - 3) / 2) rfl le_rfl le_rfl (by omega) h53)⟩
   · exact ⟨false,true,fun h => by omega,fun _ => rfl,
       _a rfl (by dsimp only [cur0] at hlow hq0b ⊢;omega)
         (by dsimp only [cur0] at hlow hq0b ⊢;omega) rfl rfl
         (_f (_ac 0 0 0 r 0 0 ((cur0 - 3 - q0) / 2) rfl le_rfl le_rfl
           (by dsimp only [cur0] at hlow hq0b ⊢;omega) h53))⟩

private lemma _bs (t1 t2 m r : ℕ) (hpos:1≤ t1+t2+m+r) :
   let d0:=8+2 * (t1+t2)+m+2 * r;let cur0:=8+(t1+t2)+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({5+2 * t1,3+2 * t2+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (4+t1+t2+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 by_cases hsum:1≤ t1+t2+m
 · exact _d4 t1 t2 m r hsum
 · have ht1:t1=0:=by omega
   have ht2:t2=0:=by omega
   have hm0:m=0:=by omega
   subst ht1 ht2 hm0
   exact _d0 r (by omega)

private lemma _aO {p0 q_ : ℕ} {hpp hqq withQ:Bool} (t1 t2 t3 t4 m r : ℕ)
   (hpq0:p0+q_=12)
   (h0:_l 4 12 p0 q_ ![3,3,3,3] 0 (Multiset.replicate 6 2) hpp hqq true withQ) :
   _b (12+2 * (t1+t2+t3+t4)+m+2 * r)
     (p0+(t1+t2+t3+t4)+m+2 * r) q_
     ({3+2 * t1,3+2 * t2,3+2 * t3,3+2 * t4+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (6+(t1+t2+t3+t4)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 have s1:=_m t1 (by omega) 0 h0
 have s2:=_m t2 (by omega) 1 s1
 have s3:=_m t3 (by omega) 2 s2
 have s4:=_m t4 (by omega) 3 s3
 have s5:=_M m (by omega) 3 s4
 have s6:=_G r (by omega) 3 s5
 refine _a (by omega) (by omega) rfl ?_ ?_ (_o s6)
 · simp only [_bv,_bw,_bx,_by,
     _bD,_bE,_bF,_bG,_bX,add_zero]
 · have hk_eq:r+(t4+(t3+(t2+(t1+6))))=6+(t1+t2+t3+t4)+r:=by omega
   conv_rhs => rw [← hk_eq]
   simp only [replicate_add];ac_rfl

private lemma _b6 {p0 q_ : ℕ} {hpp hqq:Bool} (t1 t2 t3 t4 m r tQ mQ rQ : ℕ)
   (hpq0:p0+q_=12) (htQ:tQ≤ t1+t2+t3+t4) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 4 12 p0 q_ ![3,3,3,3] 0 (Multiset.replicate 6 2) hpp hqq true true) :
   _b (12+2 * (t1+t2+t3+t4)+m+2 * r)
     (p0+(t1+t2+t3+t4 - tQ)+(m - mQ)+2 * (r - rQ)) (q_+tQ+mQ+2 * rQ)
     ({3+2 * t1,3+2 * t2,3+2 * t3,3+2 * t4+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (6+(t1+t2+t3+t4)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _cT htQ with ⟨q1,q2,q3,q4,hq1,hq2,hq3,hq4,hqsum⟩
 have s1:=_y q1 (by omega) 0 (_m (t1 - q1) (by omega) 0 h0)
 have s2:=_y q2 (by omega) 1 (_m (t2 - q2) (by omega) 1 s1)
 have s3:=_y q3 (by omega) 2 (_m (t3 - q3) (by omega) 2 s2)
 have s4:=_y q4 (by omega) 3 (_m (t4 - q4) (by omega) 3 s3)
 have s5:=_a3 mQ (by omega) 3 (_M (m - mQ) (by omega) 3 s4)
 have s6:=_W rQ (by omega) 3 (_G (r - rQ) (by omega) 3 s5)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s6)
 · simp only [_bv,_bw,_bx,_by,
     _bD,_bE,_bF,_bG,_bX,add_zero]
   have e0:3+2 * (t1 - q1)+2 * q1=3+2 * t1:=by omega
   have e1:3+2 * (t2 - q2)+2 * q2=3+2 * t2:=by omega
   have e2:3+2 * (t3 - q3)+2 * q3=3+2 * t3:=by omega
   have e3:3+2 * (t4 - q4)+2 * q4+(m - mQ)+mQ+(r - rQ)+rQ=3+2 * t4+m+r:=by omega
   have hrep:Multiset.replicate rQ 1+Multiset.replicate (r - rQ) 1=Multiset.replicate r 1:=by
     rw [← replicate_add];congr 1;omega
   rw [e0,e1,e2,e3,hrep]
 · have hk_eq:rQ+(r - rQ)+(q4+(t4 - q4)+(q3+(t3 - q3)+(q2+(t2 - q2)+(q1+(t1 - q1)+6)))) =
       6+(t1+t2+t3+t4)+r:=by omega
   have hm_eq:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk_eq,← hm_eq]
   simp only [replicate_add];ac_rfl

private lemma _bj (t1 t2 t3 t4 m r : ℕ) (ht_pos:1≤ t1+t2+t3+t4) :
   let tWA:=t1+t2+t3+t4;let d0:=12+2 * tWA+m+2 * r;let cur0:=12+tWA+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({3+2 * t1,3+2 * t2,3+2 * t3,3+2 * t4+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (6+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro tWA d0 cur0 q0 hq0a hq0b;rcases _aZ with ⟨h102,h93,h84,h66⟩
 have hsum:1≤ tWA+m:=by dsimp only [tWA];omega
 by_cases h1:q0=2
 · subst h1
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,tWA] at h;omega,
     _a rfl (by dsimp only [cur0,tWA];omega) rfl rfl rfl
       (_aO t1 t2 t3 t4 m r rfl h102)⟩
 · by_cases h2:q0=3
   · subst h2
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,tWA] at h;omega,
       _a rfl (by dsimp only [cur0,tWA];omega) rfl rfl rfl
         (_aO t1 t2 t3 t4 m r rfl h93)⟩
   · by_cases h3:q0=cur0 - 2
     · exact ⟨false,true,fun h => by dsimp only [cur0,tWA] at h h3;omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0,tWA] at h3 ⊢;omega)
           (by dsimp only [cur0,tWA] at h3;omega) rfl rfl
           (_f (_aO t1 t2 t3 t4 m r rfl h102))⟩
     · by_cases h4:q0=cur0 - 3
       · exact ⟨false,true,fun h => by dsimp only [cur0,tWA] at h h4;omega,fun _ => rfl,
           _a rfl (by dsimp only [cur0,tWA] at h4 ⊢;omega)
             (by dsimp only [cur0,tWA] at h4;omega) rfl rfl
             (_f (_aO t1 t2 t3 t4 m r rfl h93))⟩
       · by_cases h5:q0≤ 4+tWA+m+2 * r
         · rcases _aL (r:=r) hsum (S:=q0 - 4) (by omega) with ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
           exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,tWA] at h h3 h4;omega,
             _a rfl (by dsimp only [cur0,tWA];omega) (by omega) rfl rfl
               (_b6 t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h84)⟩
         · by_cases h6:q0≤ 6+tWA+m+2 * r
           · rcases _aL (r:=r) hsum (S:=q0 - 6) (by omega) with ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
             exact ⟨true,true,fun _ => rfl,fun _ => rfl,
               _a rfl (by dsimp only [cur0,tWA];omega) (by omega) rfl rfl
                 (_b6 t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h66)⟩
           · rcases _aL (r:=r) hsum (S:=cur0 - 4 - q0)
                 (by dsimp only [cur0,tWA] at h4 h5 h6 ⊢;omega) with ⟨tQ,mQ,rQ,ht,hm,hr,hS⟩
             exact ⟨false,true,fun h => by omega,fun _ => rfl,
               _a rfl (by dsimp only [cur0,tWA] at hS ⊢;omega)
                 (by dsimp only [cur0,tWA] at hS;omega) rfl rfl
                 (_f (_b6 t1 t2 t3 t4 m r tQ mQ rQ rfl ht hm hr h84))⟩

private lemma _bz (L:List ℕ) (hL : ∀ x ∈ L,2≤ x) :
   ∃ (odds evens4 twos:List ℕ),
     (L:Multiset ℕ)=(odds:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ) ∧
     odds.Pairwise (· ≥ ·)∧(∀ x ∈ odds,3≤ x∧x % 2=1) ∧
     evens4.Pairwise (· ≥ ·)∧(∀ x ∈ evens4,4≤ x∧x % 2=0) ∧
     (∀ x ∈ twos,x=2):=by
 let b:Multiset ℕ := (L:Multiset ℕ)
 let Ls:=b.sort (· ≥ ·)
 have hLs_coe:(Ls:Multiset ℕ)=b:=b.sort_eq (· ≥ ·)
 have hLs_ge2 : ∀ x ∈ Ls,2≤ x:=fun x hx =>
   hL x (mem_coe.mp (by change x ∈ b;rw [← hLs_coe];exact mem_coe.mpr hx))
 let odds:=Ls.filter (fun x => x % 2=1);let evens4:=Ls.filter (fun x => x % 2=0∧4≤ x);let twos:=Ls.filter (fun x => x=2)
 refine ⟨odds,evens4,twos,?_,
   (pairwise_sort b (· ≥ ·)).filter _,?_,
   (pairwise_sort b (· ≥ ·)).filter _,?_,?_⟩
 · change b=(odds:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ);rw [← hLs_coe]
   have hsplit : ∀ (M:List ℕ),(∀ x ∈ M,2≤ x) →
       (M:Multiset ℕ)=(M.filter (fun x => x % 2=1):Multiset ℕ) +
         (M.filter (fun x => x % 2=0∧4≤ x):Multiset ℕ) +
         (M.filter (fun x => x=2):Multiset ℕ):=by
     intro M;induction M with
     | nil => intro _;simp
     | cons x xs ih =>
       intro hM;have hx2:=hM x mem_cons_self;have hxs:=ih (fun y hy => hM y (mem_cons_of_mem _ hy));simp only [List.filter_cons,_g]
       by_cases h1:x % 2=1
       · have h2 : ¬ (x % 2=0∧4≤ x):=by omega
         have h3:x≠ 2:=by omega
         simp only [decide_eq_true_eq,if_pos h1,if_neg h2,if_neg h3,
           _g,← singleton_add]
         rw [hxs];abel
       · by_cases h4:4≤ x
         · have h2:x % 2=0∧4≤ x:=⟨by omega,h4⟩
           have h3:x≠ 2:=by omega
           simp only [decide_eq_true_eq,if_neg h1,if_pos h2,if_neg h3,
             _g,← singleton_add]
           rw [hxs];abel
         · have hx_eq:x=2:=by omega
           have h2 : ¬ (x % 2=0∧4≤ x):=by omega
           simp only [decide_eq_true_eq,if_neg h1,if_neg h2,if_pos hx_eq,
             _g,← singleton_add]
           rw [hxs];abel
   exact hsplit Ls hLs_ge2
 · intro x hx;rcases List.mem_filter.mp hx with ⟨hm,hp⟩;have:=hLs_ge2 x hm;simp at hp;omega
 · intro x hx;rcases List.mem_filter.mp hx with ⟨_,hp⟩;simp at hp;omega
 · intro x hx;rcases List.mem_filter.mp hx with ⟨_,hp⟩;simpa using hp

private lemma _I {d cur k d0 cur0 k0 q : ℕ} {B2:List ℕ} {b0:Multiset ℕ}
   (es:List ℕ) (hes : ∀ x ∈ es,2≤ x∧x % 2=0)
   (hcur0:6≤ cur0) (hd0:d0+es.sum=d)
   (hcur_eq:cur0+(es.map (· / 2)).sum+es.length=cur)
   (hk0:k0+(es.map (· / 2)).sum=k)
   (hb0:b0+(es:Multiset ℕ)=(B2:Multiset ℕ))
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur0 - 2→ hqq=true) ∧
       (es=[]→ q0≤ 3→ hpp=true)∧(es=[]→ cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0 b0 (Multiset.replicate k0 2) hpp hqq true)
   (hqa:2≤ q) (hqb:q≤ cur - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
     _b d (cur - q) q (B2:Multiset ℕ) (Multiset.replicate k 2) hpp hqq true:=by
 rcases _Y es hes hcur0 hbase q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 exact ⟨hpp,hqq,hp1,fun h => hp2 (by omega),
   _a hd0 (by omega) rfl hb0 (by rw [← replicate_add,hk0]) hres⟩

private lemma _cq {B2 evens4 twos:List ℕ} {s q : ℕ}
   (hpart:(B2:Multiset ℕ)=(evens4:Multiset ℕ)+(twos:Multiset ℕ))
   (hlen:B2.length=evens4.length+twos.length)
   (hsum:B2.sum=evens4.sum+twos.sum) (htw_sum:twos.sum=2 * twos.length)
   (hev_sort:evens4.Pairwise (· ≥ ·)) (hev_s : ∀ x ∈ evens4,4≤ x∧x % 2=0)
   (htw_s : ∀ x ∈ twos,x=2) (hs1:1≤ s) (hex:B2.sum=2 * B2.length+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum - s - 3≤ q→ hqq=true) ∧
     _b B2.sum (B2.sum - s - q) q (B2:Multiset ℕ)
       (Multiset.replicate (B2.length+s+2) 2) hpp hqq true:=by
 have hes_all : ∀ x ∈ evens4 ++ twos,2≤ x∧x % 2=0:=fun x hx => by
   rcases mem_append.mp hx with h1 | h2
   · have:=hev_s x h1;omega
   · have:=htw_s x h2;omega
 match evens4 with
 | [] => simp at hsum hlen;omega
 | e0 :: erest =>
   have he0:=hev_s e0 mem_cons_self
   have herest : ∀ x ∈ erest ++ twos,2≤ x∧x % 2=0:=fun x hx =>
     hes_all x (by simp only [mem_append,mem_cons] at hx ⊢;tauto)
   have h2s:=_F (erest ++ twos) herest;simp only [sum_cons,length_cons] at hsum hlen
   by_cases he0_6:6≤ e0
   · obtain ⟨tWA,htWA⟩ : ∃ tWA,6+2 * tWA=e0:=⟨(e0 - 6) / 2,by omega⟩
     refine _I (d0:=6+2 * tWA) (cur0:=6+tWA) (k0:=3+tWA) (b0:={e0})
       (erest ++ twos) herest (by omega) (by simp;omega)
       (by simp at h2s ⊢;omega) (by simp at h2s ⊢;omega)
       (by rw [hpart];simp only [_g,← coe_add,← singleton_add];ac_rfl)
       ?_ hqa hqb
     intro q0 hq0a hq0b
     rcases _aX tWA 0 0 q0 hq0a (by omega) with ⟨hpp,hqq,hp1,hp2,hp3,hq3,hres⟩
     have hnil_twa:erest ++ twos=[]→ 1≤ tWA+0:=fun hn => by
       rcases List.append_eq_nil_iff.mp hn with ⟨h1,h2⟩;subst h1 h2;simp at hsum hlen;omega
     exact ⟨hpp,hqq,hp1,fun h => hp2 (by omega),
       fun hn h => hp3 (hnil_twa hn) h,fun hn h => hq3 (hnil_twa hn) (by omega),
       _a (by omega) (by omega) rfl (by simp;omega) (by simp) hres⟩
   · have he0_4:e0=4:=by omega
     have hall4 : ∀ x ∈ erest,x=4:=fun x hx => by
       have:=(pairwise_cons.mp hev_sort).1 x hx;have:=(hev_s x (mem_cons_of_mem _ hx)).1;omega
     match erest with
     | [] => simp at hsum hlen;omega
     | [e1] => have:=hall4 e1 mem_cons_self;simp at hsum hlen;omega
     | e1 :: e2 :: erest2 =>
       have he1:e1=4:=hall4 e1 mem_cons_self;have he2:e2=4:=hall4 e2 (mem_cons_of_mem _ mem_cons_self)
       have herest2 : ∀ x ∈ erest2 ++ twos,2≤ x∧x % 2=0:=fun x hx =>
         herest x (by simp only [mem_append,mem_cons] at hx ⊢;tauto)
       have h2s2:=_F (erest2 ++ twos) herest2;simp only [sum_cons,length_cons] at hsum hlen
       refine _I (d0:=12) (cur0:=11) (k0:=6) (b0:={4,4,4})
         (erest2 ++ twos) herest2 (by omega) (by simp;omega)
         (by simp at h2s2 ⊢;omega) (by simp at h2s2 ⊢;omega)
         (by rw [hpart,he0_4,he1,he2];simp only [_g,← coe_add,
           insert_eq_cons,← singleton_add];ac_rfl) ?_ hqa hqb
       intro q0 hq0a hq0b
       rcases _br 0 0 q0 hq0a (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
       exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),
         fun _ h => hp1 h,fun _ h => hp2 (by omega),
         _a (by omega) (by omega) rfl
           (by simp [insert_eq_cons,← singleton_add];ac_rfl) (by simp) hres⟩

private lemma _cp {e0 m : ℕ} (hm2:2≤ m) (he0:2 * m=e0) :
   ∀ q0 : ℕ,2≤ q0→ q0≤ 8+(m+1) - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(8+(m+1) - 3≤ q0→ hqq=true) ∧
       _b (8+2 * m) (8+(m+1) - q0) q0 {5,3,e0}
         (Multiset.replicate (4+m) 2) hpp hqq true:=by
 intro q0 hq0a hq0b;rcases _b3 with ⟨h62s,h53s⟩;have h62:=_o h62s;have h53:=_o h53s
 have hb_eq:((ofFn ![5,3]:Multiset ℕ)+0)+{2 * m}={5,3,e0}:=by
   rw [he0,_bB];simp only [_bZ,_c0,add_zero,insert_eq_cons,← singleton_add]
   ac_rfl
 have hc_eq:Multiset.replicate 4 2+Multiset.replicate m 2=Multiset.replicate (4+m) 2:=by
   rw [← replicate_add]
 by_cases h1:q0=2
 · subst h1;exact ⟨true,false,fun _ => rfl,by omega,
     _a rfl (by omega) rfl hb_eq hc_eq (_B h62 (_aa le_rfl (by omega)))⟩
 · by_cases h2:q0≤ 2+m
   · exact ⟨true,false,fun _ => rfl,by omega,
       _a rfl (by omega) (by omega) hb_eq hc_eq
         (_h h62 (_aa (a:=m+1 - (q0 - 2)) (by omega) (by omega)))⟩
   · by_cases h3:q0=7+m
     · exact ⟨false,true,by omega,fun _ => rfl,
         _a rfl (by omega) (by omega) hb_eq hc_eq
           (_f (_B h62 (_aa le_rfl (by omega))))⟩
     · by_cases h4:q0=6+m
       · exact ⟨false,true,by omega,fun _ => rfl,
           _a rfl (by omega) (by omega) hb_eq hc_eq
             (_f (_h h62 (_aa (a:=m) (by omega) le_rfl)))⟩
       · by_cases h5:q0≤ 3+m
         · exact ⟨true,false,fun _ => rfl,by omega,
             _a rfl (by omega) (by omega) hb_eq hc_eq
               (_h h53 (_aa (a:=m+1 - (q0 - 3)) (by omega) (by omega)))⟩
         · exact ⟨false,true,by omega,fun _ => rfl,
             _a rfl (by omega) (by omega) hb_eq hc_eq
               (_f (_h h53 (_aa (a:=q0 - 5) (by omega) (by omega))))⟩

private lemma _co {e0 tWA : ℕ} (he0:4+2 * tWA=e0) :
   ∀ q0 : ℕ,2≤ q0→ q0≤ 10+tWA - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(10+tWA - 3≤ q0→ hqq=true) ∧
       _b (10+2 * tWA) (10+tWA - q0) q0 {e0,3,3}
         (Multiset.replicate (5+tWA) 2) hpp hqq true:=by
 intro q0 hq0a hq0b;rcases _dp with ⟨h82,h73,h64,h55⟩
 have hb_eq : ∀ {d' p' q' : ℕ} {hpp hqq:Bool} (tP tQ : ℕ),tP+tQ=tWA →
     _b d' p' q' ((4+2 * (tP+tQ))::ₘ{3,3}) (Multiset.replicate (5+tP+tQ) 2) hpp hqq true →
     _b d' p' q' {e0,3,3} (Multiset.replicate (5+tWA) 2) hpp hqq true :=
   fun tP tQ ht hc => _a rfl rfl rfl (by rw [ht,he0];rfl) (by congr 1;omega) hc
 by_cases h1:q0=2
 · subst h1
   have hc:=_o (_m tWA (by omega) 0 h82)
   exact ⟨true,false,fun _ => rfl,by omega,
     _a rfl (by omega) rfl
       (by simp [ofFn_succ,_g,insert_eq_cons,← singleton_add,he0])
       (by rw [← replicate_add];congr 1;omega) hc⟩
 · by_cases h2:q0=8+tWA
   · have hc:=_f (_o (_m tWA (by omega) 0 h82))
     exact ⟨false,true,by omega,fun _ => rfl,
       _a rfl (by omega) (by omega)
         (by simp [ofFn_succ,_g,insert_eq_cons,← singleton_add,he0])
         (by rw [← replicate_add];congr 1;omega) hc⟩
   · by_cases h3:q0≤ 3+tWA
     · exact ⟨true,false,fun _ => rfl,by omega,
         hb_eq (tWA - (q0 - 3)) (q0 - 3) (by omega)
           (_a (by omega) (by omega) (by omega) rfl rfl
             (_ar (tWA - (q0 - 3)) (q0 - 3) (by omega) h73))⟩
     · by_cases h4:q0≤ 4+tWA
       · exact ⟨true,false,fun _ => rfl,by omega,
           hb_eq (tWA - (q0 - 4)) (q0 - 4) (by omega)
             (_a (by omega) (by omega) (by omega) rfl rfl
               (_ar (tWA - (q0 - 4)) (q0 - 4) (by omega) h64))⟩
       · by_cases h5:q0≤ 5+tWA
         · exact ⟨true,true,fun _ => rfl,fun _ => rfl,
             hb_eq (tWA - (q0 - 5)) (q0 - 5) (by omega)
               (_a (by omega) (by omega) (by omega) rfl rfl
                 (_ar (tWA - (q0 - 5)) (q0 - 5) (by omega) h55))⟩
         · by_cases h6:q0≤ 6+tWA
           · exact ⟨false,true,by omega,fun _ => rfl,
               hb_eq tWA 0 (by omega)
                 (_a (by omega) (by omega) (by omega) rfl rfl
                   (_f (_ar tWA 0 (by omega) h64)))⟩
           · exact ⟨false,true,by omega,fun _ => rfl,
               hb_eq tWA 0 (by omega)
                 (_a (by omega) (by omega) (by omega) rfl rfl
                   (_f (_ar tWA 0 (by omega) h73)))⟩

private lemma _cr {B2 evens4 twos:List ℕ} {o1 o2 s q : ℕ}
   (hpart:(B2:Multiset ℕ)=({o1,o2}:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ))
   (hlen:B2.length=2+evens4.length+twos.length)
   (hsum:B2.sum=o1+o2+evens4.sum+twos.sum) (htw_sum:twos.sum=2 * twos.length)
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1) (hge12:o1≥ o2)
   (hev_s : ∀ x ∈ evens4,4≤ x∧x % 2=0) (htw_s : ∀ x ∈ twos,x=2)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum - s - 3≤ q→ hqq=true) ∧
     _b B2.sum (B2.sum - s - q) q (B2:Multiset ℕ)
       (Multiset.replicate (B2.length+s+2) 2) hpp hqq true:=by
 have hes_all : ∀ x ∈ evens4 ++ twos,2≤ x∧x % 2=0:=fun x hx => by
   rcases mem_append.mp hx with h1 | h2
   · have:=hev_s x h1;omega
   · have:=htw_s x h2;omega
 have h2s:=_F (evens4 ++ twos) hes_all
 by_cases ho1_5:5≤ o1
 · obtain ⟨t1,ht1⟩ : ∃ t1,5+2 * t1=o1:=⟨(o1 - 5) / 2,by omega⟩
   obtain ⟨t2,ht2⟩ : ∃ t2,3+2 * t2=o2:=⟨(o2 - 3) / 2,by omega⟩
   by_cases ht_pos:1≤ t1+t2
   · refine _I (d0:=8+2 * (t1+t2)) (cur0:=8+(t1+t2))
       (k0:=4+t1+t2) (b0:={o1,o2}) (evens4 ++ twos) hes_all (by omega)
       (by simp;omega) (by simp at h2s ⊢;omega) (by simp at h2s ⊢;omega)
       (by rw [hpart];simp only [← coe_add,insert_eq_cons,← singleton_add];ac_rfl)
       ?_ hqa hqb
     intro q0 hq0a hq0b
     rcases _bs t1 t2 0 0 (by omega) q0 hq0a (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),
       fun _ h => hp1 h,fun _ h => hp2 (by omega),
       _a (by omega) (by omega) rfl (by simp [ht1,ht2]) (by simp) hres⟩
   · have ho1_eq:o1=5:=by omega
     have ho2_eq:o2=3:=by omega
     match evens4 with
     | [] => simp at hsum hlen;omega
     | e0 :: erest =>
       have he0:=hev_s e0 mem_cons_self
       obtain ⟨m,hm2,hm_eq⟩ : ∃ m,2≤ m∧2 * m=e0:=⟨e0 / 2,by omega,by omega⟩
       have herest : ∀ x ∈ erest ++ twos,2≤ x∧x % 2=0:=fun x hx =>
         hes_all x (by simp only [mem_append,mem_cons] at hx ⊢;tauto)
       have h2s2:=_F (erest ++ twos) herest;simp only [sum_cons,length_cons] at hsum hlen
       exact _I (d0:=8+2 * m) (cur0:=8+(m+1)) (k0:=4+m)
         (b0:={5,3,e0}) (erest ++ twos) herest (by omega) (by simp;omega)
         (by simp at h2s2 ⊢;omega) (by simp at h2s2 ⊢;omega)
         (by rw [hpart,ho1_eq,ho2_eq];simp only [_g,← coe_add,
           insert_eq_cons,← singleton_add];ac_rfl)
         (fun q0 h1 h2 => by
           rcases _cp hm2 hm_eq q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
           exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) hqa hqb
 · have ho1_3:o1=3:=by omega
   have ho2_3:o2=3:=by omega
   match evens4 with
   | [] => simp at hsum hlen;omega
   | e0 :: erest =>
     have he0:=hev_s e0 mem_cons_self
     obtain ⟨tWA,htWA⟩ : ∃ tWA,4+2 * tWA=e0:=⟨(e0 - 4) / 2,by omega⟩
     have herest : ∀ x ∈ erest ++ twos,2≤ x∧x % 2=0:=fun x hx =>
       hes_all x (by simp only [mem_append,mem_cons] at hx ⊢;tauto)
     have h2s2:=_F (erest ++ twos) herest;simp only [sum_cons,length_cons] at hsum hlen
     exact _I (d0:=10+2 * tWA) (cur0:=10+tWA) (k0:=5+tWA)
       (b0:={e0,3,3}) (erest ++ twos) herest (by omega) (by simp;omega)
       (by simp at h2s2 ⊢;omega) (by simp at h2s2 ⊢;omega)
       (by rw [hpart,ho1_3,ho2_3];simp only [_g,← coe_add,
         insert_eq_cons,← singleton_add];ac_rfl)
       (fun q0 h1 h2 => by
         rcases _co htWA q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
         exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) hqa hqb

private lemma _cx {e0 m : ℕ} (hm2:2≤ m) (he0:2 * m=e0) :
   ∀ q1 : ℕ,2≤ q1→ q1≤ 12+(m+1) - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(12+(m+1) - 3≤ q1→ hqq=true) ∧
       _b (12+2 * m) (12+(m+1) - q1) q1 {3,3,3,3,e0}
         (Multiset.replicate (6+m) 2) hpp hqq true:=by
 intro q1 hq1a hq1b;rcases _aZ with ⟨h102s,h93s,h84s,h66s⟩;have h102:=_o h102s;have h93:=_o h93s;have h84:=_o h84s;have h66:=_o h66s
 have hb_eq:((ofFn ![3,3,3,3]:Multiset ℕ)+0)+{2 * m}={3,3,3,3,e0}:=by
   rw [he0,_bX]
   simp only [_bv,_bw,_bx,_by,add_zero,
     insert_eq_cons,← singleton_add]
   ac_rfl
 have hc_eq:Multiset.replicate 6 2+Multiset.replicate m 2=Multiset.replicate (6+m) 2:=by
   rw [← replicate_add]
 by_cases h1:q1=2
 · subst h1;exact ⟨true,false,fun _ => rfl,by omega,
     _a rfl (by omega) rfl hb_eq hc_eq (_B h102 (_aa le_rfl (by omega)))⟩
 · by_cases h2:q1=11+m
   · exact ⟨false,true,by omega,fun _ => rfl,
       _a rfl (by omega) (by omega) hb_eq hc_eq
         (_f (_B h102 (_aa le_rfl (by omega))))⟩
   · by_cases h3:q1≤ 2+m
     · exact ⟨true,false,fun _ => rfl,by omega,
         _a rfl (by omega) (by omega) hb_eq hc_eq
           (_h h102 (_aa (a:=m+1 - (q1 - 2)) (by omega) (by omega)))⟩
     · by_cases h4:q1≤ 3+m
       · exact ⟨true,false,fun _ => rfl,by omega,
           _a rfl (by omega) (by omega) hb_eq hc_eq
             (_h h93 (_aa (a:=m+1 - (q1 - 3)) (by omega) (by omega)))⟩
       · by_cases h5:q1≤ 4+m
         · exact ⟨true,false,fun _ => rfl,by omega,
             _a rfl (by omega) (by omega) hb_eq hc_eq
               (_h h84 (_aa (a:=m+1 - (q1 - 4)) (by omega) (by omega)))⟩
         · by_cases h6:q1≤ 6+m
           · exact ⟨true,true,fun _ => rfl,fun _ => rfl,
               _a rfl (by omega) (by omega) hb_eq hc_eq
                 (_h h66 (_aa (a:=m+1 - (q1 - 6)) (by omega) (by omega)))⟩
           · by_cases h7:q1≤ 8+m
             · exact ⟨false,true,by omega,fun _ => rfl,
                 _a rfl (by omega) (by omega) hb_eq hc_eq
                   (_f (_h h84 (_aa (a:=q1 - 8) (by omega) (by omega))))⟩
             · by_cases h8:q1≤ 9+m
               · exact ⟨false,true,by omega,fun _ => rfl,
                   _a rfl (by omega) (by omega) hb_eq hc_eq
                     (_f (_h h93 (_aa (a:=q1 - 9) (by omega) (by omega))))⟩
               · exact ⟨false,true,by omega,fun _ => rfl,
                   _a rfl (by omega) (by omega) hb_eq hc_eq
                     (_f (_h h102 (_aa (a:=q1 - 10) (by omega) (by omega))))⟩

private lemma _cg :
   ∀ q1 : ℕ,2≤ q1→ q1≤ 17 - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(17 - 3≤ q1→ hqq=true) ∧
       _b 18 (17 - q1) q1 {3,3,3,3,3,3} (Multiset.replicate 9 2) hpp hqq true:=by
 intro q1 hq1a hq1b;rcases _aZ with ⟨h102s,h93s,h84s,h66s⟩;have h102:=_o h102s;have h93:=_o h93s;have h84:=_o h84s;have h66:=_o h66s;have hb33:=_aK (o₁ := 3) (o₂ := 3) (r:=3) le_rfl le_rfl rfl rfl
 have hb_eq:((ofFn ![3,3,3,3]:Multiset ℕ)+0)+{3,3}={3,3,3,3,3,3}:=by
   rw [_bX]
   simp only [_bv,_bw,_bx,_by,add_zero,
     insert_eq_cons,← singleton_add]
   ac_rfl
 have hc_eq:Multiset.replicate 6 2+Multiset.replicate 3 2=Multiset.replicate 9 2:=by
   rw [← replicate_add]
 interval_cases q1
 · exact ⟨true,false,fun _ => rfl,by decide,_a rfl rfl rfl hb_eq hc_eq (_B h102 hb33)⟩
 · exact ⟨true,false,fun _ => rfl,by decide,_a rfl rfl rfl hb_eq hc_eq (_h h102 hb33)⟩
 · exact ⟨true,false,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_h h93 hb33)⟩
 · exact ⟨true,false,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_h h84 hb33)⟩
 · exact ⟨true,false,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_f (_h (_f h102) hb33))⟩
 · exact ⟨true,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_h h66 hb33)⟩
 · exact ⟨true,false,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_f (_h (_f h84) hb33))⟩
 · exact ⟨false,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_h (_f h84) hb33)⟩
 · exact ⟨true,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_f (_h h66 hb33))⟩
 · exact ⟨false,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_h (_f h102) hb33)⟩
 · exact ⟨false,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_f (_h h84 hb33))⟩
 · exact ⟨false,true,by decide,by decide,_a rfl rfl rfl hb_eq hc_eq (_f (_h h93 hb33))⟩
 · exact ⟨false,true,by decide,fun _ => rfl,_a rfl rfl rfl hb_eq hc_eq (_f (_h h102 hb33))⟩
 · exact ⟨false,true,by decide,fun _ => rfl,_a rfl rfl rfl hb_eq hc_eq (_f (_B h102 hb33))⟩

private lemma _c3 {B2 orest evens4 twos:List ℕ} {o1 o2 o3 o4 t1 t2 t3 t4 s q : ℕ}
   (hpart:(B2:Multiset ℕ) =
     ({o1,o2,o3,o4}:Multiset ℕ)+(orest:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ))
   (hlen:B2.length=4+orest.length+evens4.length+twos.length)
   (hsum:B2.sum=o1+o2+o3+o4+orest.sum+evens4.sum+twos.sum)
   (ht1:3+2 * t1=o1) (ht2:3+2 * t2=o2) (ht3:3+2 * t3=o3) (ht4:3+2 * t4=o4)
   (ht_pos:1≤ t1+t2+t3+t4)
   (_hge12:o1≥ o2) (hge23:o2≥ o3) (hge34:o3≥ o4)
   (horest_le : ∀ x ∈ orest,3≤ x∧x % 2=1∧x≤ o4) (horest_even:orest.length % 2=0)
   (hes_all : ∀ x ∈ evens4 ++ twos,2≤ x∧x % 2=0)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum - s - 3≤ q→ hqq=true) ∧
     _b B2.sum (B2.sum - s - q) q (B2:Multiset ℕ)
       (Multiset.replicate (B2.length+s+2) 2) hpp hqq true:=by
 let tWA:=t1+t2+t3+t4;have h2s:=_F (evens4 ++ twos) hes_all;let ps:=_a7 orest;rcases _bc orest horest_even with ⟨hp_fl,hp_sum,hp_mem,hp_h,hp_len⟩;have hps_len:ps.length * 2=orest.length:=hp_len
 have hps_odd:(ps.map (fun pr => (pr.1+pr.2) / 2)).sum * 2=orest.sum :=
   hp_h (fun v hv => (horest_le v hv).2.1)
 have hps_ok : ∀ pr ∈ ps,3≤ pr.1∧3≤ pr.2∧pr.1 % 2=1∧pr.2 % 2=1 ∧
     pr.1+pr.2+8≤ 2 * (12+tWA):=fun pr hpr => by
   rcases hp_mem pr hpr with ⟨h1,h2⟩;have s1:=horest_le pr.1 h1;have s2:=horest_le pr.2 h2;dsimp only [tWA];omega
 have hbase4 : ∀ q1 : ℕ,2≤ q1→ q1≤ 12+tWA - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(12+tWA - 3≤ q1→ hqq=true) ∧
       _b (12+2 * tWA) (12+tWA - q1) q1 {o1,o2,o3,o4}
         (Multiset.replicate (6+tWA) 2) hpp hqq true:=by
   intro q1 hq1a hq1b
   rcases _bj t1 t2 t3 t4 0 0 ht_pos q1 hq1a (by dsimp only [tWA] at hq1b;omega) with
     ⟨hpp,hqq,hp1,hp2,hres⟩
   exact ⟨hpp,hqq,hp1,fun h => hp2 (by dsimp only [tWA] at h;omega),
     _a (by dsimp only [tWA];omega) (by dsimp only [tWA];omega) rfl
       (by simp [ht1,ht2,ht3,ht4]) (by dsimp only [tWA];simp) hres⟩
 have hmid : ∀ q0 : ℕ,2≤ q0→ q0≤ (12+tWA)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true) ∧
       (q0=(12+tWA)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2→ hqq=true) ∧
       (evens4 ++ twos=[]→ q0≤ 3→ hpp=true) ∧
       (evens4 ++ twos=[]→ (12+tWA)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 3≤ q0→ hqq=true) ∧
       _b (12+2 * tWA+orest.sum)
         ((12+tWA)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - q0) q0
         ({o1,o2,o3,o4}+(orest:Multiset ℕ))
         (Multiset.replicate (6+tWA+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum) 2) hpp hqq true:=by
   intro q0 hq0a hq0b
   rcases _ae ps (by omega) hps_ok hbase4 q0 hq0a hq0b with ⟨hpp,hqq,hp1,hp2,hres⟩
   exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,
     _a (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← replicate_add]) hres⟩
 refine _I (evens4 ++ twos) hes_all (by omega)
   (by dsimp only [tWA];simp;omega) (by dsimp only [tWA];simp at h2s ⊢;omega)
   (by dsimp only [tWA];simp at h2s ⊢;omega)
   (by rw [hpart];simp only [← coe_add,insert_eq_cons,← singleton_add];ac_rfl)
   hmid hqa hqb

private lemma _bW {B2 orest evens4 twos:List ℕ} {s q : ℕ}
   (hpart:(B2:Multiset ℕ) =
     ({3,3,3,3}:Multiset ℕ)+(orest:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ))
   (hlen:B2.length=4+orest.length+evens4.length+twos.length)
   (hsum:B2.sum=12+orest.sum+evens4.sum+twos.sum) (htw_sum:twos.sum=2 * twos.length)
   (hall3 : ∀ x ∈ orest,x=3) (horest_even:orest.length % 2=0)
   (hev_s : ∀ x ∈ evens4,4≤ x∧x % 2=0) (htw_s : ∀ x ∈ twos,x=2)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum - s - 3≤ q→ hqq=true) ∧
     _b B2.sum (B2.sum - s - q) q (B2:Multiset ℕ)
       (Multiset.replicate (B2.length+s+2) 2) hpp hqq true:=by
 have hes_all : ∀ x ∈ evens4 ++ twos,2≤ x∧x % 2=0:=fun x hx => by
   rcases mem_append.mp hx with h1 | h2
   · have:=hev_s x h1;omega
   · have:=htw_s x h2;omega
 match evens4 with
 | e0 :: erest =>
   have he0:=hev_s e0 mem_cons_self
   obtain ⟨m,hm2,hm_eq⟩ : ∃ m,2≤ m∧2 * m=e0:=⟨e0 / 2,by omega,by omega⟩
   have herest : ∀ x ∈ erest ++ twos,2≤ x∧x % 2=0:=fun x hx =>
     hes_all x (by simp only [mem_append,mem_cons] at hx ⊢;tauto)
   have h2s2:=_F (erest ++ twos) herest;simp only [sum_cons,length_cons] at hsum hlen;let ps:=_a7 orest;rcases _bc orest horest_even with ⟨hp_fl,hp_sum,hp_mem,hp_h,hp_len⟩;have hps_len:ps.length * 2=orest.length:=hp_len
   have hps_odd:(ps.map (fun pr => (pr.1+pr.2) / 2)).sum * 2=orest.sum :=
     hp_h (fun v hv => by rw [hall3 v hv])
   have hps_ok : ∀ pr ∈ ps,3≤ pr.1∧3≤ pr.2∧pr.1 % 2=1∧pr.2 % 2=1 ∧
       pr.1+pr.2+8≤ 2 * (12+(m+1)):=fun pr hpr => by
     rcases hp_mem pr hpr with ⟨h1,h2⟩;have s1:=hall3 pr.1 h1;have s2:=hall3 pr.2 h2;omega
   have hmid : ∀ q0 : ℕ,2≤ q0→ q0≤ (12+(m+1))+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2 →
       ∃ hpp hqq:Bool,(q0=2→ hpp=true) ∧
         (q0=(12+(m+1))+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2→ hqq=true) ∧
         (erest ++ twos=[]→ q0≤ 3→ hpp=true) ∧
         (erest ++ twos=[]→ (12+(m+1))+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 3≤ q0→ hqq=true) ∧
         _b (12+2 * m+orest.sum)
           ((12+(m+1))+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - q0) q0
           ({3,3,3,3,e0}+(orest:Multiset ℕ))
           (Multiset.replicate (6+m+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum) 2) hpp hqq true:=by
     intro q0 hq0a hq0b
     rcases _ae ps (by omega) hps_ok (_cx hm2 hm_eq) q0 hq0a hq0b with
       ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,
       _a (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← replicate_add]) hres⟩
   exact _I (erest ++ twos) herest (by omega) (by simp;omega)
     (by simp at h2s2 ⊢;omega) (by simp at h2s2 ⊢;omega)
     (by rw [hpart];simp only [_g,← coe_add,insert_eq_cons,
       ← singleton_add];ac_rfl) hmid hqa hqb
 | [] =>
   match orest with
   | [] => simp at hsum hlen;omega
   | [_] => simp at horest_even
   | o5 :: o6 :: orest2 =>
     have ho5:o5=3:=hall3 o5 mem_cons_self;have ho6:o6=3:=hall3 o6 (mem_cons_of_mem _ mem_cons_self)
     have hor2_even:orest2.length % 2=0:=by simp at horest_even;omega
     let ps:=_a7 orest2;rcases _bc orest2 hor2_even with ⟨hp_fl,hp_sum,hp_mem,hp_h,hp_len⟩;have hps_len:ps.length * 2=orest2.length:=hp_len
     have hps_odd:(ps.map (fun pr => (pr.1+pr.2) / 2)).sum * 2=orest2.sum :=
       hp_h (fun v hv => by rw [hall3 v (by simp [hv])])
     have hps_ok : ∀ pr ∈ ps,3≤ pr.1∧3≤ pr.2∧pr.1 % 2=1∧pr.2 % 2=1 ∧
         pr.1+pr.2+8≤ 2 * 17:=fun pr hpr => by
       rcases hp_mem pr hpr with ⟨h1,h2⟩
       have s1:=hall3 pr.1 (by simp [h1]);have s2:=hall3 pr.2 (by simp [h2]);omega
     have hmid : ∀ q0 : ℕ,2≤ q0→ q0≤ 17+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2 →
         ∃ hpp hqq:Bool,(q0=2→ hpp=true) ∧
           (q0=17+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 2→ hqq=true) ∧
           (twos=[]→ q0≤ 3→ hpp=true) ∧
           (twos=[]→ 17+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - 3≤ q0→ hqq=true) ∧
           _b (18+orest2.sum)
             (17+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length - q0) q0
             ({3,3,3,3,3,3}+(orest2:Multiset ℕ))
             (Multiset.replicate (9+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum) 2) hpp hqq true:=by
       intro q0 hq0a hq0b
       rcases _ae ps (by omega) hps_ok _cg q0 hq0a hq0b with
         ⟨hpp,hqq,hp1,hp2,hres⟩
       exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,
         _a (by rw [hp_sum]) rfl rfl (by rw [hp_fl]) (by rw [← replicate_add]) hres⟩
     have htw_spec2 : ∀ x ∈ twos,2≤ x∧x % 2=0:=fun x hx => by have:=htw_s x hx;omega
     have h2tw:=_F twos htw_spec2;simp only [sum_cons,length_cons,sum_nil,length_nil,add_zero] at hsum hlen
     exact _I twos htw_spec2 (by omega) (by omega)
       (by omega) (by omega)
       (by rw [hpart,ho5,ho6]
           simp only [_g,coe_nil,add_zero,insert_eq_cons,
             ← singleton_add];ac_rfl) hmid hqa hqb

private lemma _b5 (B2:List ℕ) (hB2 : ∀ x ∈ B2,2≤ x) {s : ℕ}
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+2 * s+4) :
   let d:=B2.sum;let k:=B2.length+s+2;let cur:=B2.sum - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q (B2:Multiset ℕ) (Multiset.replicate k 2) hpp hqq true:=by
 intro d k cur q hqa hqb;rcases _bz B2 hB2 with ⟨odds,evens4,twos,hpart,hod_sort,hod_s,hev_sort,hev_s,htw_s⟩
 have hlen:B2.length=odds.length+evens4.length+twos.length:=by
   have:=congrArg Multiset.card hpart;simp at this;omega
 have hsum:B2.sum=odds.sum+evens4.sum+twos.sum:=by
   have:=congrArg Multiset.sum hpart;simp at this;omega
 have htw_sum:twos.sum=2 * twos.length:=by
   have hrep:twos=List.replicate twos.length 2:=List.eq_replicate_iff.mpr ⟨rfl,htw_s⟩
   conv_lhs => rw [hrep];rw [List.sum_replicate,smul_eq_mul,mul_comm]
 have hev_even:evens4.sum % 2=0:=_a8 evens4 (fun x hx => (hev_s x hx).2);have hod_par:odds.sum % 2=odds.length % 2:=_an odds (fun x hx => (hod_s x hx).2)
 have hod_even_len:odds.length % 2=0:=by omega
 match odds with
 | [] =>
   simp only [sum_nil,length_nil,zero_add] at hsum hlen
   exact _cq (by simpa using hpart) hlen hsum htw_sum hev_sort hev_s htw_s hs1 hex hqa hqb
 | [_] => simp at hod_even_len
 | [o1,o2] =>
   have ho1:=hod_s o1 mem_cons_self;have ho2:=hod_s o2 (mem_cons_of_mem _ mem_cons_self);have hge12:o1≥ o2:=(pairwise_cons.mp hod_sort).1 o2 mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
   exact _cr
     (by rw [hpart];simp only [_g,coe_nil,insert_eq_cons];rfl)
     (by omega) (by omega) htw_sum ho1 ho2 hge12 hev_s htw_s hs1 hex hqa hqb
 | [_,_,_] => simp at hod_even_len
 | o1 :: o2 :: o3 :: o4 :: orest =>
   have ho1:=hod_s o1 mem_cons_self;have ho2:=hod_s o2 (mem_cons_of_mem _ mem_cons_self);have ho3:=hod_s o3 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self));have ho4:=hod_s o4 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)));have hge12:o1≥ o2:=(pairwise_cons.mp hod_sort).1 o2 mem_cons_self;have hge23:o2≥ o3:=(pairwise_cons.mp (pairwise_cons.mp hod_sort).2).1 o3 mem_cons_self;have hge34:o3≥ o4:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_sort).2).2).1 o4 mem_cons_self
   have horest_le : ∀ x ∈ orest,3≤ x∧x % 2=1∧x≤ o4:=fun x hx =>
     ⟨(hod_s x (by simp [hx])).1,(hod_s x (by simp [hx])).2,
       (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_sort).2).2).2).1 x hx⟩
   have horest_even:orest.length % 2=0:=by simp at hod_even_len;omega
   have hes_all : ∀ x ∈ evens4 ++ twos,2≤ x∧x % 2=0:=fun x hx => by
     rcases mem_append.mp hx with h1 | h2
     · have:=hev_s x h1;omega
     · have:=htw_s x h2;omega
   simp only [sum_cons,length_cons] at hsum hlen
   have hpart4:(B2:Multiset ℕ) =
       ({o1,o2,o3,o4}:Multiset ℕ)+(orest:Multiset ℕ)+(evens4:Multiset ℕ)+(twos:Multiset ℕ):=by
     rw [hpart];simp only [_g,insert_eq_cons,← singleton_add];ac_rfl
   obtain ⟨t1,ht1⟩ : ∃ t1,3+2 * t1=o1:=⟨(o1 - 3) / 2,by omega⟩
   obtain ⟨t2,ht2⟩ : ∃ t2,3+2 * t2=o2:=⟨(o2 - 3) / 2,by omega⟩
   obtain ⟨t3,ht3⟩ : ∃ t3,3+2 * t3=o3:=⟨(o3 - 3) / 2,by omega⟩
   obtain ⟨t4,ht4⟩ : ∃ t4,3+2 * t4=o4:=⟨(o4 - 3) / 2,by omega⟩
   by_cases ht_pos:1≤ t1+t2+t3+t4
   · exact _c3 hpart4 (by omega) (by omega) ht1 ht2 ht3 ht4 ht_pos
       hge12 hge23 hge34 horest_le horest_even hes_all hs1 hex hqa hqb
   · have ho1_3:o1=3:=by omega
     have ho2_3:o2=3:=by omega
     have ho3_3:o3=3:=by omega
     have ho4_3:o4=3:=by omega
     have hall3 : ∀ x ∈ orest,x=3:=fun x hx => by have:=horest_le x hx;omega
     rw [ho1_3,ho2_3,ho3_3,ho4_3] at hpart4
     exact _bW hpart4 (by omega) (by omega) htw_sum hall3 horest_even
       hev_s htw_s hs1 hex hqa hqb

private lemma _c4 {B2 B2r:List ℕ} {b_max b_red m r s q : ℕ}
   (hperm:List.Perm (b_max :: B2r) B2)
   (hlen_r:B2r.length+1=B2.length) (hsum_r:b_max+B2r.sum=B2.sum)
   (hB2r : ∀ x ∈ B2r,2≤ x) (hbred_eq:b_red+m+r=b_max)
   (hbred3:3≤ b_red) (hpar:b_red % 2=0)
   (hsum_red:B2r.sum - 2 * B2r.length+(b_red - 2)=2 * s+4)
   (h2r:2 * B2r.length≤ B2r.sum) (hrest_big:6≤ B2r.sum - 2 * B2r.length)
   (_hs1:1≤ s) (hex:B2.sum=2 * B2.length+m+r+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hB2r_len:1≤ B2r.length:=by
   cases h:B2r with
   | nil => rw [h] at hrest_big;simp at hrest_big
   | cons _ _ => simp
 obtain ⟨u,hu2,hu_eq⟩ : ∃ u,2≤ u∧2 * u=b_red:=⟨b_red / 2,by omega,by omega⟩
 obtain ⟨sr,hsr1,hsr_eq⟩ : ∃ sr,1≤ sr∧B2r.sum=2 * B2r.length+2 * sr+4 :=
   ⟨(B2r.sum - 2 * B2r.length - 4) / 2,by omega,by omega⟩
 have hbase_r : ∀ q0 : ℕ,2≤ q0→ q0≤ B2r.sum - sr - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=B2r.sum - sr - 2→ hqq=true) ∧
       _b B2r.sum (B2r.sum - sr - q0) q0 (B2r:Multiset ℕ) (Multiset.replicate (B2r.length+sr+2) 2) hpp hqq true :=
   fun q0 h1 h2 => by
     rcases _b5 B2r hB2r hsr1 hsr_eq q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),hres⟩
 rcases _aj (u:=u) (m0:=m) (r0:=r) (by omega) (by omega) hbase_r q hqa
   (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · have hb_ms:(B2r:Multiset ℕ)+{b_max}=(B2:Multiset ℕ):=by
     have:=coe_eq_coe.mpr hperm;simpa [_g,← singleton_add,add_comm] using this
   rw [show 2 * u+m+r=b_max by omega,← hb_ms];simp only [← singleton_add];ac_rfl
 · rw [← add_assoc,← replicate_add];congr 2;omega

private lemma _bA {B2r od_r ev_r tw_r:List ℕ} {m r : ℕ}
   (hpart_r:(B2r:Multiset ℕ)=(od_r:Multiset ℕ)+(ev_r:Multiset ℕ)+(tw_r:Multiset ℕ))
   (hlen_rp:B2r.length=od_r.length+ev_r.length+tw_r.length)
   (hsum_rp:B2r.sum=od_r.sum+ev_r.sum+tw_r.sum) (htw_rsum:tw_r.sum=2 * tw_r.length)
   (hod_rs : ∀ x ∈ od_r,3≤ x∧x % 2=1) (hev_rs : ∀ x ∈ ev_r,4≤ x∧x % 2=0)
   (hB2r_big : ∀ x ∈ B2r,3≤ x→ m+r+3≤ x) (hmr_pos:1≤ m+r)
   (hrest_ev:(B2r.sum - 2 * B2r.length) % 2=0) (h2r:2 * B2r.length≤ B2r.sum)
   (hrest_sm : ¬ 6≤ B2r.sum - 2 * B2r.length):od_r=[]:=by
 have hev_mod:=_a8 ev_r (fun x hx => (hev_rs x hx).2);have hod_mod:=_an od_r (fun x hx => (hod_rs x hx).2)
 have hev_ge2:=_aq ev_r (fun x hx => by have:=(hev_rs x hx).1;omega)
 match od_r with
 | [] => rfl
 | [_] => simp at hsum_rp hlen_rp hod_mod;omega
 | a1 :: a2 :: rest_o =>
   exfalso
   have ha1_mem:a1 ∈ B2r:=mem_coe.mp (by rw [hpart_r];simp)
   have ha2_mem:a2 ∈ B2r:=mem_coe.mp (by rw [hpart_r];simp)
   have ha1_5:5≤ a1:=by
     have s1:=hod_rs a1 mem_cons_self;have s2:=hB2r_big a1 ha1_mem s1.1;omega
   have ha2_5:5≤ a2:=by
     have s1:=hod_rs a2 (mem_cons_of_mem _ mem_cons_self);have s2:=hB2r_big a2 ha2_mem s1.1;omega
   have hr_ge:=_aq rest_o (fun x hx => by have:=(hod_rs x (by simp [hx])).1;omega)
   simp only [sum_cons,length_cons] at hsum_rp hlen_rp;omega

private lemma _bQ {B2 B2r:List ℕ} {b_max b_red m r s q : ℕ}
   (hperm:List.Perm (b_max :: B2r) B2)
   (hlen_r:B2r.length+1=B2.length) (hsum_r:b_max+B2r.sum=B2.sum)
   (hB2r : ∀ x ∈ B2r,2≤ x) (hB2r_big : ∀ x ∈ B2r,3≤ x→ m+r+3≤ x)
   (hmr_pos:1≤ m+r) (hbred_eq:b_red+m+r=b_max)
   (hbred3:3≤ b_red) (hpar:b_red % 2=0)
   (hsum_red:B2r.sum - 2 * B2r.length+(b_red - 2)=2 * s+4)
   (h2r:2 * B2r.length≤ B2r.sum) (hrest_sm : ¬ 6≤ B2r.sum - 2 * B2r.length)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+m+r+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hb_ms:(B2r:Multiset ℕ)+{b_max}=(B2:Multiset ℕ):=by
   have:=coe_eq_coe.mpr hperm;simpa [_g,← singleton_add,add_comm] using this
 rcases _bz B2r hB2r with ⟨od_r,ev_r,tw_r,hpart_r,_,hod_rs,_,hev_rs,htw_rs⟩
 have hlen_rp:B2r.length=od_r.length+ev_r.length+tw_r.length:=by
   have:=congrArg Multiset.card hpart_r;simp at this;omega
 have hsum_rp:B2r.sum=od_r.sum+ev_r.sum+tw_r.sum:=by
   have:=congrArg Multiset.sum hpart_r;simp at this;omega
 have htw_rsum:tw_r.sum=2 * tw_r.length:=by
   have hrep:tw_r=List.replicate tw_r.length 2:=List.eq_replicate_iff.mpr ⟨rfl,htw_rs⟩
   conv_lhs => rw [hrep];rw [List.sum_replicate,smul_eq_mul,mul_comm]
 have hod_r_nil:od_r=[] :=
   _bA hpart_r hlen_rp hsum_rp htw_rsum hod_rs hev_rs hB2r_big hmr_pos
     (by omega) h2r hrest_sm
 have hB2r_ev : ∀ x ∈ B2r,2≤ x∧x % 2=0:=fun x hx => by
   have hm:x ∈ (B2r:Multiset ℕ):=mem_coe.mpr hx;rw [hpart_r,hod_r_nil,coe_nil,zero_add] at hm;rcases mem_add.mp hm with h1 | h2
   · have:=hev_rs x (mem_coe.mp h1);omega
   · have:=htw_rs x (mem_coe.mp h2);omega
 have h2sr:=_F B2r hB2r_ev
 by_cases hbred6:6≤ b_red
 · obtain ⟨tWA,htWA⟩ : ∃ tWA,6+2 * tWA=b_red:=⟨(b_red - 6) / 2,by omega⟩
   have hnil_twa:B2r=[]→ 1≤ tWA+m:=fun hn => by
     subst hn;simp at hsum_red;omega
   have hbase_s6 : ∀ q0 : ℕ,2≤ q0→ q0≤ (6+tWA+m+2 * r) - 2 →
       ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=(6+tWA+m+2 * r) - 2→ hqq=true) ∧
         (B2r=[]→ q0≤ 3→ hpp=true)∧(B2r=[]→ (6+tWA+m+2 * r) - 3≤ q0→ hqq=true) ∧
         _b (6+2 * tWA+m+2 * r) ((6+tWA+m+2 * r) - q0) q0
           ((6+2 * tWA+m+r)::ₘMultiset.replicate r 1)
           (Multiset.replicate (3+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=fun q0 h1 h2 => by
     rcases _aX tWA m r q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hp3,hq3,hres⟩;exact ⟨hpp,hqq,hp1,hp2,fun hn => hp3 (hnil_twa hn),fun hn => hq3 (hnil_twa hn),hres⟩
   rcases _Y B2r hB2r_ev (d:=6+2 * tWA+m+2 * r)
     (cur:=6+tWA+m+2 * r) (by omega) hbase_s6 q hqa
     (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,fun h => hp2 (by omega),
     _a (by omega) (by omega) rfl ?_ ?_ hres⟩
   · rw [show 6+2 * tWA+m+r=b_max by omega,← hb_ms];simp only [← singleton_add];ac_rfl
   · have hk_eq:3+tWA+r+(B2r.map (· / 2)).sum=B2.length+r+s+2:=by omega
     conv_rhs => rw [← hk_eq]
     simp only [replicate_add];ac_rfl
 · have hbred4:b_red=4:=by omega
   have htw_ev : ∀ x ∈ tw_r,2≤ x∧x % 2=0:=fun x hx => by have:=htw_rs x hx;omega
   have h2tw:=_F tw_r htw_ev;subst hod_r_nil;simp only [sum_nil,length_nil,zero_add] at hsum_rp hlen_rp
   match ev_r with
   | [] => simp at hsum_rp hlen_rp;omega
   | [e1] =>
     have he1_6:e1=6:=by simp at hsum_rp hlen_rp;omega
     have hbase6 : ∀ q1 : ℕ,2≤ q1→ q1≤ 6 - 2 →
         ∃ hpp hqq:Bool,(q1=2→ hpp=true)∧(q1=6 - 2→ hqq=true) ∧
           _b 6 (6 - q1) q1 {6} (Multiset.replicate 3 2) hpp hqq true:=by
       intro q1 hq1a hq1b
       rcases _aX 0 0 0 q1 hq1a (by omega) with ⟨hpp,hqq,hp1,hp2,_,_,hres⟩
       exact ⟨hpp,hqq,hp1,fun h => hp2 (by omega),
         _a (by omega) (by omega) rfl (by simp) (by simp) hres⟩
     have hmid:=_aj (u:=2) (m0:=m) (r0:=r) (by omega) (by omega) hbase6
     rcases _Y tw_r htw_ev (cur:=6+(2+1+m+2 * r)) (by omega) (fun q0 h1 h2 => by
         rcases hmid q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
         exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) q hqa
       (by simp at hsum_rp hlen_rp;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,hp1,fun h => hp2 (by simp at hsum_rp hlen_rp;omega),
       _a (by simp at hsum_rp;omega)
         (by simp at hsum_rp hlen_rp;omega) rfl ?_ ?_ hres⟩
     · rw [← hb_ms,hpart_r,he1_6,show 2 * 2+m+r=b_max by omega]
       simp only [coe_nil,zero_add,_g,← singleton_add];ac_rfl
     · have hk_eq:3+(2+r)+(tw_r.map (· / 2)).sum=B2.length+r+s+2:=by
         simp at hsum_rp hlen_rp;omega
       conv_rhs => rw [← hk_eq]
       simp only [replicate_add];ac_rfl
   | [e1,e2] =>
     have he1_4:e1=4:=by
       have h1:=(hev_rs e1 mem_cons_self).1;have h2:=(hev_rs e2 (mem_cons_of_mem _ mem_cons_self)).1;simp at hsum_rp hlen_rp;omega
     have he2_4:e2=4:=by
       have h1:=(hev_rs e1 mem_cons_self).1;have h2:=(hev_rs e2 (mem_cons_of_mem _ mem_cons_self)).1;simp at hsum_rp hlen_rp;omega
     rcases _Y tw_r htw_ev (cur:=11+m+2 * r) (by omega) (fun q0 h1 h2 => by
         rcases _br m r q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
         exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) q hqa
       (by simp at hsum_rp hlen_rp;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,hp1,fun h => hp2 (by simp at hsum_rp hlen_rp;omega),
       _a (by simp at hsum_rp;omega)
         (by simp at hsum_rp hlen_rp;omega) rfl ?_ ?_ hres⟩
     · rw [← hb_ms,hpart_r,he1_4,he2_4,show 4+m+r=b_max by omega]
       simp only [coe_nil,zero_add,_g,insert_eq_cons,
         ← singleton_add];ac_rfl
     · have hk_eq:(6+r)+(tw_r.map (· / 2)).sum=B2.length+r+s+2:=by
         simp at hsum_rp hlen_rp;omega
       conv_rhs => rw [← hk_eq]
       simp only [replicate_add];ac_rfl
   | e1 :: e2 :: e3 :: erest =>
     exfalso;have h1:=(hev_rs e1 mem_cons_self).1;have h2:=(hev_rs e2 (mem_cons_of_mem _ mem_cons_self)).1;have h3:=(hev_rs e3 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))).1
     have hr_ge:=_aq erest (fun x hx => by have:=(hev_rs x (by simp [hx])).1;omega)
     simp only [sum_cons,length_cons] at hsum_rp hlen_rp;omega

private lemma _ch {B2 B2r ev_r tw_r:List ℕ} {b_max b_red o2 m r s q : ℕ}
   (hperm:List.Perm (b_max :: B2r) B2)
   (hlen_r:B2r.length+1=B2.length) (hsum_r:b_max+B2r.sum=B2.sum)
   (hpart_r:(B2r:Multiset ℕ)=([o2]:Multiset ℕ)+(ev_r:Multiset ℕ)+(tw_r:Multiset ℕ))
   (hlen_rp:B2r.length=1+ev_r.length+tw_r.length)
   (hsum_rp:B2r.sum=o2+ev_r.sum+tw_r.sum)
   (ho2:5≤ o2∧o2 % 2=1) (hbred_eq:b_red+m+r=b_max)
   (hbred3:3≤ b_red) (hpar:b_red % 2≠ 0) (hmr_pos:1≤ m+r)
   (hes_r : ∀ x ∈ ev_r ++ tw_r,2≤ x∧x % 2=0)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+m+r+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2) 2+Multiset.replicate m 1) hpp hqq true:=by
 have h2sr:=_F (ev_r ++ tw_r) hes_r
 obtain ⟨t1,ht1⟩ : ∃ t1,5+2 * t1=o2:=⟨(o2 - 5) / 2,by omega⟩
 obtain ⟨t2,ht2⟩ : ∃ t2,3+2 * t2=b_red:=⟨(b_red - 3) / 2,by omega⟩
 rcases _Y (ev_r ++ tw_r) hes_r (cur:=8+(t1+t2)+m+2 * r) (by omega)
   (fun q0 h1 h2 => by
     rcases _bs t1 t2 m r (by omega) q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) q hqa
   (by simp at h2sr ⊢;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h => hp2 (by simp at h2sr ⊢;omega),
   _a (by simp;omega) (by simp at h2sr ⊢;omega) rfl ?_ ?_ hres⟩
 · have hb_ms:(B2r:Multiset ℕ)+{b_max}=(B2:Multiset ℕ):=by
     have:=coe_eq_coe.mpr hperm;simpa [_g,← singleton_add,add_comm] using this
   rw [← hb_ms,hpart_r,ht1,show 3+2 * t2+m+r=b_max by omega]
   simp only [_g,coe_nil,← coe_add,insert_eq_cons,
     ← singleton_add];ac_rfl
 · have hk_eq:(4+t1+t2+r)+((ev_r ++ tw_r).map (· / 2)).sum=B2.length+r+s+2:=by
     simp at h2sr ⊢;omega
   conv_rhs => rw [← hk_eq]
   simp only [replicate_add];ac_rfl

private lemma _ci {B2 B2r orest ev_r tw_r:List ℕ}
   {b_max b_red o2 o3 o4 m r s q : ℕ}
   (hperm:List.Perm (b_max :: B2r) B2)
   (hlen_r:B2r.length+1=B2.length) (hsum_r:b_max+B2r.sum=B2.sum)
   (hpart_r:(B2r:Multiset ℕ) =
     ((o2 :: o3 :: o4 :: orest:List ℕ):Multiset ℕ)+(ev_r:Multiset ℕ)+(tw_r:Multiset ℕ))
   (hlen_rp:B2r.length=3+orest.length+ev_r.length+tw_r.length)
   (hsum_rp:B2r.sum=o2+o3+o4+orest.sum+ev_r.sum+tw_r.sum)
   (ho2:5≤ o2∧o2 % 2=1) (ho3:5≤ o3∧o3 % 2=1) (ho4:5≤ o4∧o4 % 2=1)
   (_hge23:o2≥ o3) (hge34:o3≥ o4)
   (horest_le : ∀ x ∈ orest,5≤ x∧x % 2=1∧x≤ o4) (horest_even:orest.length % 2=0)
   (hbred_eq:b_red+m+r=b_max) (hbred3:3≤ b_red) (hpar:b_red % 2≠ 0)
   (hes_r : ∀ x ∈ ev_r ++ tw_r,2≤ x∧x % 2=0)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+m+r+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2) 2+Multiset.replicate m 1) hpp hqq true:=by
 have h2sr:=_F (ev_r ++ tw_r) hes_r
 obtain ⟨t1,ht1⟩ : ∃ t1,3+2 * t1=o2:=⟨(o2 - 3) / 2,by omega⟩
 obtain ⟨t2,ht2⟩ : ∃ t2,3+2 * t2=o3:=⟨(o3 - 3) / 2,by omega⟩
 obtain ⟨t3,ht3⟩ : ∃ t3,3+2 * t3=o4:=⟨(o4 - 3) / 2,by omega⟩
 obtain ⟨t4,ht4⟩ : ∃ t4,3+2 * t4=b_red:=⟨(b_red - 3) / 2,by omega⟩
 let ps:=_a7 orest;rcases _bc orest horest_even with ⟨hp_fl,hp_sum,hp_mem,hp_h,hp_len⟩;have hps_len:ps.length * 2=orest.length:=hp_len
 have hps_odd:(ps.map (fun pr => (pr.1+pr.2) / 2)).sum * 2=orest.sum :=
   hp_h (fun v hv => (horest_le v hv).2.1)
 have hps_ok : ∀ pr ∈ ps,3≤ pr.1∧3≤ pr.2∧pr.1 % 2=1∧pr.2 % 2=1 ∧
     pr.1+pr.2+8≤ 2 * (12+(t1+t2+t3+t4)+m+2 * r):=fun pr hpr => by
   rcases hp_mem pr hpr with ⟨h1,h2⟩;have s1:=horest_le pr.1 h1;have s2:=horest_le pr.2 h2;omega
 have hmid:=_ae ps (by omega) hps_ok
   (_bj t1 t2 t3 t4 m r (by omega))
 rcases _Y (ev_r ++ tw_r) hes_r
     (cur:=(12+(t1+t2+t3+t4)+m+2 * r)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum+2 * ps.length)
     (by omega) (fun q0 h1 h2 => by
     rcases hmid q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),fun _ => hp1,fun _ => hp2,hres⟩) q hqa
   (by simp at h2sr ⊢;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h => hp2 (by simp at h2sr ⊢;omega),
   _a (by rw [hp_sum];simp;omega)
     (by simp at h2sr ⊢;omega) rfl ?_ ?_ hres⟩
 · have hb_ms:(B2r:Multiset ℕ)+{b_max}=(B2:Multiset ℕ):=by
     have:=coe_eq_coe.mpr hperm;simpa [_g,← singleton_add,add_comm] using this
   rw [← hb_ms,hpart_r,hp_fl,ht1,ht2,ht3,show 3+2 * t4+m+r=b_max by omega]
   simp only [_g,← coe_add,insert_eq_cons,
     ← singleton_add];ac_rfl
 · have hk_eq:(6+(t1+t2+t3+t4)+r)+(ps.map (fun pr => (pr.1+pr.2) / 2)).sum +
       ((ev_r ++ tw_r).map (· / 2)).sum=B2.length+r+s+2:=by
     simp at h2sr ⊢;omega
   conv_rhs => rw [← hk_eq]
   simp only [replicate_add];ac_rfl

private lemma _cy {B2 B2r:List ℕ} {b_max b_red m r s q : ℕ}
   (hperm:List.Perm (b_max :: B2r) B2)
   (hlen_r:B2r.length+1=B2.length) (hsum_r:b_max+B2r.sum=B2.sum)
   (hB2r : ∀ x ∈ B2r,2≤ x) (hB2r_big : ∀ x ∈ B2r,3≤ x→ m+r+3≤ x)
   (hmr_pos:1≤ m+r) (hbred_eq:b_red+m+r=b_max)
   (hbred3:3≤ b_red) (hpar:b_red % 2≠ 0)
   (hsum_red:B2r.sum - 2 * B2r.length+(b_red - 2)=2 * s+4)
   (_h2r:2 * B2r.length≤ B2r.sum)
   (hs1:1≤ s) (hex:B2.sum=2 * B2.length+m+r+2 * s+4)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _bz B2r hB2r with ⟨od_r,ev_r,tw_r,hpart_r,hod_rsort,hod_rs,_,hev_rs,htw_rs⟩
 have hlen_rp:B2r.length=od_r.length+ev_r.length+tw_r.length:=by
   have:=congrArg Multiset.card hpart_r;simp at this;omega
 have hsum_rp:B2r.sum=od_r.sum+ev_r.sum+tw_r.sum:=by
   have:=congrArg Multiset.sum hpart_r;simp at this;omega
 have htw_rsum:tw_r.sum=2 * tw_r.length:=by
   have hrep:tw_r=List.replicate tw_r.length 2:=List.eq_replicate_iff.mpr ⟨rfl,htw_rs⟩
   conv_lhs => rw [hrep];rw [List.sum_replicate,smul_eq_mul,mul_comm]
 have hev_mod:=_a8 ev_r (fun x hx => (hev_rs x hx).2);have hod_mod:=_an od_r (fun x hx => (hod_rs x hx).2)
 have hod_odd_len:od_r.length % 2=1:=by omega
 have hod_ge5 : ∀ x ∈ od_r,5≤ x∧x % 2=1:=fun x hx => by
   have s1:=hod_rs x hx
   have hm:x ∈ B2r:=mem_coe.mp (by rw [hpart_r];simp [hx])
   have s2:=hB2r_big x hm s1.1;omega
 have hes_r : ∀ x ∈ ev_r ++ tw_r,2≤ x∧x % 2=0:=fun x hx => by
   rcases mem_append.mp hx with h1 | h2
   · have:=hev_rs x h1;omega
   · have:=htw_rs x h2;omega
 match od_r with
 | [] => simp at hod_odd_len
 | [o2] =>
   have ho2:=hod_ge5 o2 mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum_rp hlen_rp
   exact _ch hperm hlen_r hsum_r hpart_r (by omega) (by omega)
     ho2 hbred_eq hbred3 hpar hmr_pos hes_r hs1 hex hqa hqb
 | [_,_] => simp at hod_odd_len
 | o2 :: o3 :: o4 :: orest =>
   have ho2:=hod_ge5 o2 mem_cons_self;have ho3:=hod_ge5 o3 (mem_cons_of_mem _ mem_cons_self);have ho4:=hod_ge5 o4 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self));have hge23:o2≥ o3:=(pairwise_cons.mp hod_rsort).1 o3 mem_cons_self;have hge34:o3≥ o4:=(pairwise_cons.mp (pairwise_cons.mp hod_rsort).2).1 o4 mem_cons_self
   have horest_le : ∀ x ∈ orest,5≤ x∧x % 2=1∧x≤ o4:=fun x hx =>
     ⟨(hod_ge5 x (by simp [hx])).1,(hod_ge5 x (by simp [hx])).2,
       (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_rsort).2).2).1 x hx⟩
   have horest_even:orest.length % 2=0:=by simp at hod_odd_len;omega
   simp only [sum_cons,length_cons] at hsum_rp hlen_rp
   exact _ci hperm hlen_r hsum_r hpart_r (by omega) (by omega)
     ho2 ho3 ho4 hge23 hge34 horest_le horest_even hbred_eq hbred3 hpar hes_r hs1 hex hqa hqb

private lemma _cz :
   ∀ (n : ℕ) (B2:List ℕ) (m r s : ℕ),B2.length≤ n →
   (∀ x ∈ B2,2≤ x)→ 1≤ s →
   B2.sum=2 * B2.length+m+r+2 * s+4 →
   let d:=B2.sum+r;let k:=B2.length+r+s+2;let cur:=B2.sum+r - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q
         ((B2:Multiset ℕ)+Multiset.replicate r 1)
         (Multiset.replicate k 2+Multiset.replicate m 1) hpp hqq true:=by
 intro n
 induction n with
 | zero =>
   intro B2 m r s hlen _ _ hex
   have:B2=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst this;simp at hex
 | succ n ih =>
   intro B2 m r s hlen hB2 hs1 hex d k cur q hqa hqb
   by_cases hmr0:m+r=0
   · have hm0:m=0:=by omega
     have hr0:r=0:=by omega
     subst hm0 hr0
     simpa [d,k,cur] using _b5 B2 hB2 hs1 (by omega) q hqa (by dsimp only [cur] at hqb;omega)
   · by_cases hpeel : ∃ b ∈ B2,3≤ b∧b≤ m+r+2
     · rcases hpeel with ⟨b,hb_mem,hb3,hble⟩;set B2':=B2.erase b
       obtain ⟨m0,r0,hm0,hr0,hmr0_eq⟩ : ∃ m0 r0 : ℕ,m0≤ m∧r0≤ r∧m0+r0=b - 2:=by
         by_cases h:b - 2≤ m
         · exact ⟨b - 2,0,h,Nat.zero_le _,by omega⟩
         · exact ⟨m,b - 2 - m,le_rfl,by omega,by omega⟩
       have hperm:List.Perm (b :: B2') B2:=(List.perm_cons_erase hb_mem).symm
       have hlen':B2'.length+1=B2.length:=by
         have:=hperm.length_eq;simp at this;omega
       have hsum':b+B2'.sum=B2.sum:=by
         have:=hperm.sum_eq;simp at this;omega
       have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (List.mem_of_mem_erase hx)
       have hex':B2'.sum=2 * B2'.length+(m - m0)+(r - r0)+2 * s+4:=by omega
       have hB2'_len:1≤ B2'.length:=by
         cases h:B2' with
         | nil => rw [h] at hex';simp at hex'
         | cons _ _ => simp
       have hih : ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+(r - r0) - s - 2 →
           ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=B2'.sum+(r - r0) - s - 2→ hqq=true) ∧
             _b (B2'.sum+(r - r0)) (B2'.sum+(r - r0) - s - q0) q0
               ((B2':Multiset ℕ)+Multiset.replicate (r - r0) 1)
               (Multiset.replicate (B2'.length+(r - r0)+s+2) 2+Multiset.replicate (m - m0) 1) hpp hqq true :=
         fun q0 h1 h2 => by
           rcases ih B2' (m - m0) (r - r0) s (by omega) hB2' hs1 hex' q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
           exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by omega),hres⟩
       have hcur':6≤ B2'.sum+(r - r0) - s:=by omega
       rcases _aj (u:=1) (m0:=m0) (r0:=r0) le_rfl hcur' hih q hqa
         (by dsimp only [cur] at hqb ⊢;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
       refine ⟨hpp,hqq,hp1,fun h => hp2 (by dsimp only [cur] at h ⊢;omega),
         _a (by dsimp only [d];omega)
           (by dsimp only [cur];omega) rfl ?_ ?_ hres⟩
       · have hb_ms:(B2':Multiset ℕ)+{b}=(B2:Multiset ℕ):=by
           have:=coe_eq_coe.mpr hperm;simpa [_g,← singleton_add,add_comm] using this
         have hrep:Multiset.replicate (r - r0) 1+Multiset.replicate r0 1=Multiset.replicate r 1:=by
           rw [← replicate_add];congr 1;omega
         have hb_eq:2 * 1+m0+r0=b:=by omega
         rw [hb_eq,← hb_ms,← hrep];simp only [← singleton_add];ac_rfl
       · have hk_eq:(B2'.length+(r - r0)+s+2)+(1+r0)=k:=by dsimp only [k];omega
         have hm_eq:(m - m0)+m0=m:=by omega
         conv_rhs => rw [← hk_eq,← hm_eq]
         simp only [replicate_add];ac_rfl
     · push Not at hpeel
       have hbig : ∀ x ∈ B2,3≤ x→ m+r+3≤ x:=fun x hx h3 => by have:=hpeel x hx h3;omega
       have hex3 : ∃ x ∈ B2,3≤ x:=by
         by_contra hall2;push Not at hall2
         have hsum2:B2.sum=2 * B2.length:=by
           have hrep:B2=List.replicate B2.length 2 :=
             List.eq_replicate_iff.mpr ⟨rfl,fun x hx => by have:=hB2 x hx;have:=hall2 x hx;omega⟩
           conv_lhs => rw [hrep];rw [List.sum_replicate,smul_eq_mul,mul_comm]
         omega
       have hB2_ms_ne:(B2:Multiset ℕ)≠ 0:=by
         rcases hex3 with ⟨x,hx,_⟩;exact _cj (mem_coe.mpr hx)
       rcases _cK hB2_ms_ne with ⟨b_max,hbmax_m,hbmax_all⟩
       have hbmax_mem:b_max ∈ B2 ∧ ∀ x ∈ B2,x≤ b_max :=
         ⟨mem_coe.mp hbmax_m,fun x hx => hbmax_all x (mem_coe.mpr hx)⟩
       have hbmax_ge:m+r+3≤ b_max:=by
         rcases hex3 with ⟨x,hx,hx3⟩;exact hbig b_max hbmax_mem.1 (le_trans hx3 (hbmax_mem.2 x hx))
       set B2r:=B2.erase b_max;have hperm:List.Perm (b_max :: B2r) B2:=(List.perm_cons_erase hbmax_mem.1).symm
       have hlen_r:B2r.length+1=B2.length:=by have:=hperm.length_eq;simp at this;omega
       have hsum_r:b_max+B2r.sum=B2.sum:=by have:=hperm.sum_eq;simp at this;omega
       have hB2r : ∀ x ∈ B2r,2≤ x:=fun x hx => hB2 x (List.mem_of_mem_erase hx);have hB2r_big : ∀ x ∈ B2r,3≤ x→ m+r+3≤ x:=fun x hx h3 => hbig x (List.mem_of_mem_erase hx) h3
       obtain ⟨b_red,hbred_eq⟩ : ∃ b_red,b_red+m+r=b_max:=⟨b_max - (m+r),by omega⟩
       have hbred3:3≤ b_red:=by omega
       have h2r:2 * B2r.length≤ B2r.sum:=_aq B2r hB2r
       have hsum_red:B2r.sum - 2 * B2r.length+(b_red - 2)=2 * s+4:=by omega
       by_cases hpar:b_red % 2=0
       · by_cases hrest_big:6≤ B2r.sum - 2 * B2r.length
         · exact _c4 hperm hlen_r hsum_r hB2r hbred_eq hbred3 hpar
             hsum_red h2r hrest_big hs1 hex hqa hqb
         · exact _bQ hperm hlen_r hsum_r hB2r hB2r_big (by omega)
             hbred_eq hbred3 hpar hsum_red h2r hrest_big hs1 hex hqa hqb
       · exact _cy hperm hlen_r hsum_r hB2r hB2r_big (by omega)
           hbred_eq hbred3 hpar hsum_red h2r hs1 hex hqa hqb

private lemma _aH (pf s : ℕ) (hpf:pf≤ 1) (hs:s≤ 2 * pf)
   {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq:Bool}
   (hpq_le:p+q≤ d) {i₁ i₂ : Fin n} (hij:i₁ ≠ i₂)
   (h:_l n d p q ws br c hpp hqq hpq true) :
   _l n (d+4 * pf) (p+4 * pf - 2 * s) (q+2 * s)
     (Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf)) br
     (Multiset.replicate (2 * pf) 2+c) hpp hqq hpq true:=by
 have hcast : ∀ {d' p' q' : ℕ} {ws':Fin n→ ℕ} {c':Multiset ℕ},
     d'=d+4 * pf→ p'=p+4 * pf - 2 * s→ q'=q+2 * s →
     ws'=Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf) →
     c'=Multiset.replicate (2 * pf) 2+c →
     _l n d' p' q' ws' br c' hpp hqq hpq true →
     _l n (d+4 * pf) (p+4 * pf - 2 * s) (q+2 * s)
       (Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf)) br
       (Multiset.replicate (2 * pf) 2+c) hpp hqq hpq true:=by
   rintro _ _ _ _ _ rfl rfl rfl rfl rfl hx;exact hx
 interval_cases pf
 · have hs0:s=0:=by omega
   subst hs0
   refine hcast (by omega) (by omega) (by omega) ?_ (by simp) h
   ext j;by_cases h2:j=i₂
   · subst h2;simp
   · by_cases h1:j=i₁
     · subst h1;simp [h2]
     · simp [h2]
 · have hc2:(2::ₘ2::ₘc)=Multiset.replicate (2 * 1) 2+c:=by
     rw [show 2 * 1=1+1 by omega,replicate_add,replicate_one]
     simp only [← singleton_add];ac_rfl
   interval_cases s
   · exact hcast (by omega) (by omega) (by omega) rfl hc2 (_bh hpq_le hij h)
   · exact hcast (by omega) (by omega) (by omega) rfl hc2 (_cL hpq_le hij h)
   · exact hcast (by omega) (by omega) (by omega) rfl hc2 (_cQ hpq_le hij h)

private lemma _bO (pf : ℕ) (hpf:pf≤ 1)
   {n d p q : ℕ} {ws:Fin n→ ℕ} {br c:Multiset ℕ} {hpp hqq hpq withQ:Bool}
   (hpq_le:p+q≤ d) {i₁ i₂ : Fin n} (hij:i₁ ≠ i₂)
   (h:_l n d p q ws br c hpp hqq hpq withQ) :
   _l n (d+4 * pf) (p+4 * pf) q
     (Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf)) br
     (Multiset.replicate (2 * pf) 2+c) hpp hqq hpq withQ:=by
 have hcast : ∀ {d' p' : ℕ} {ws':Fin n→ ℕ} {c':Multiset ℕ},
     d'=d+4 * pf→ p'=p+4 * pf →
     ws'=Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf) →
     c'=Multiset.replicate (2 * pf) 2+c →
     _l n d' p' q ws' br c' hpp hqq hpq withQ →
     _l n (d+4 * pf) (p+4 * pf) q
       (Function.update (Function.update ws i₁ (ws i₁ + 2 * pf)) i₂ (ws i₂ + 2 * pf)) br
       (Multiset.replicate (2 * pf) 2+c) hpp hqq hpq withQ:=by
   rintro _ _ _ _ rfl rfl rfl rfl hx;exact hx
 interval_cases pf
 · refine hcast (by omega) (by omega) ?_ (by simp) h
   ext j;by_cases h2:j=i₂
   · subst h2;simp
   · by_cases h1:j=i₁
     · subst h1;simp [h2]
     · simp [h2]
 · have hc2:(2::ₘ2::ₘc)=Multiset.replicate (2 * 1) 2+c:=by
     rw [show 2 * 1=1+1 by omega,replicate_add,replicate_one]
     simp only [← singleton_add];ac_rfl
   exact hcast (by omega) (by omega) rfl hc2 (_bh hpq_le hij h)

private lemma _a9 {u a gP gQ mP mQ rP rQ : ℕ} (ha1:1≤ a) (hau:a≤ u) :
   let d0:=2 * u+4 * (gP+gQ)+(mP+mQ)+2 * (rP+rQ);let r1:=a+4 * gP+mP+2 * rP;let r2:=(u+1 - a)+4 * gQ+mQ+2 * rQ
   ∃ (x₀ y₀ z₀ : Perm (Fin d0)) (a₀ : Fin d0),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = r1::ₘr2::ₘMultiset.replicate (d0 - r1 - r2) 1 ∧
     fullCycleType y₀ = (2 * u+4 * (gP+gQ)+(mP+mQ)+(rP+rQ))::ₘMultiset.replicate (rP+rQ) 1 ∧
     fullCycleType z₀ = Multiset.replicate (u+2 * (gP+gQ)+(rP+rQ)) 2+Multiset.replicate (mP+mQ) 1 ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r1∧oL x₀ (y₀ a₀)=r2 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀):=by
 intro d0 r1 r2;rcases _aa ha1 hau with ⟨x0,y0,z0,a0,hxyz0,htr0,hfx0,hfy0,hfz0,hne0,hox_a0,hox_ya0,hns0⟩
 have hseed0:_l 1 (2 * u) a (u+1 - a) ![2 * u] 0 (Multiset.replicate u 2) false false true true:=by
   refine ⟨x0,y0,z0,a0,y0 a0,![y0⁻¹ a0],![a0],hxyz0,htr0,hfx0,
     by simpa [ofFn_succ] using hfy0,hfz0,hox_a0,hox_ya0,hns0,
     fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,
     fun _ => ⟨a0,hne0,Perm.SameCycle.refl _ _,Perm.SameCycle.refl _ _⟩,?_,?_,?_⟩
   · intro i;fin_cases i
     refine ⟨?_,by simp;exact Perm.SameCycle.refl _ _⟩
     have hmem:=_bN y0 (y0⁻¹ a0);rw [hfy0,Multiset.mem_singleton] at hmem;exact hmem
   · intro i j hij;fin_cases i;fin_cases j;exact absurd rfl hij
   · intro _ i;fin_cases i
     exact ⟨⟨1,by simp⟩,Perm.SameCycle.refl _ _⟩
 have s0a:=_a2 gP (by omega) 0 hseed0
 have s0b:=_bo gQ (by omega) 0 s0a
 have s1:=_M mP (by omega) 0 s0b
 have s2:=_a3 mQ (by omega) 0 s1
 have s3:=_G rP (by omega) 0 s2
 have s4:=_W rQ (by omega) 0 s3
 have hc4':_b d0 r1 r2
     ((2 * u+4 * (gP+gQ)+(mP+mQ)+(rP+rQ))::ₘMultiset.replicate (rP+rQ) 1)
     (Multiset.replicate (u+2 * (gP+gQ)+(rP+rQ)) 2+Multiset.replicate (mP+mQ) 1) false false true:=by
   refine _a (by dsimp only [d0];omega) rfl rfl ?_ ?_ (_o s4)
   · simp only [ofFn_succ,List.ofFn_zero,Function.update_self,Matrix.cons_val_zero,
       _g,coe_nil,add_zero]
     have hw:2 * u+4 * gP+4 * gQ+mP+mQ+rP+rQ =
         2 * u+4 * (gP+gQ)+(mP+mQ)+(rP+rQ):=by omega
     have hrep:Multiset.replicate rQ 1+Multiset.replicate rP 1=Multiset.replicate (rP+rQ) 1:=by
       rw [← replicate_add];congr 1;omega
     rw [hw,add_assoc,hrep,Multiset.cons_add,zero_add]
   · have hk:rQ+rP+(2 * gQ+2 * gP+u)=u+2 * (gP+gQ)+(rP+rQ):=by omega
     have hm:mQ+mP=mP+mQ:=by omega
     conv_rhs => rw [← hk,← hm]
     simp only [replicate_add];ac_rfl
 rcases hc4' with ⟨x,y,z,g1,g2,hxyz,htr,hfx,hfy,hfz,hg1,hg2,hns,_,_,hpq⟩;rcases hpq rfl with ⟨u0,hne,hsc1,hsc2⟩
 exact ⟨x,y,z,u0,hxyz,htr,hfx,hfy,hfz,hne,
   (_j hsc1).symm.trans hg1,
   (_j hsc2).symm.trans hg2,
   fun hc => hns (hsc1.trans (hc.trans hsc2.symm))⟩

private lemma _c6 {cur u g0 m0 r0 q1 : ℕ}
   (hu1:1≤ u) (hcur:7≤ cur∨(g0=0∧6≤ cur))
   (hq1a:3≤ q1) (hq1b:q1+3≤ cur+(u+1+4 * g0+m0+2 * r0)) :
   ∃ a gQ mQ rQ : ℕ,1≤ a∧a≤ u∧gQ≤ g0∧mQ≤ m0∧rQ≤ r0 ∧
     2≤ q1 - ((u+1 - a)+4 * gQ+mQ+2 * rQ) ∧
     q1 - ((u+1 - a)+4 * gQ+mQ+2 * rQ)≤ cur - 2 ∧
     (u+1 - a)+4 * gQ+mQ+2 * rQ≤ q1:=by
 by_cases hg0:g0=0
 · subst hg0
   have hc6:6≤ cur:=by rcases hcur with h | h <;> omega
   rcases _aE (m0:=m0) (r0:=r0) (q1:=q1) hu1 hc6 hq1a (by omega) with
     ⟨a,mQ,rQ,ha1,hau,hmQ,hrQ,h1,h2,h3⟩
   exact ⟨a,0,mQ,rQ,ha1,hau,le_rfl,hmQ,hrQ,by omega,by omega,by omega⟩
 · have hc7:7≤ cur:=by rcases hcur with h | h <;> omega
   by_cases hleft:q1≤ cur - 1
   · exact ⟨u,0,0,0,hu1,le_rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by omega,by omega,by omega⟩
   · by_cases hright:u+4 * g0+m0+2 * r0+2≤ q1
     · exact ⟨1,g0,m0,r0,le_rfl,hu1,le_rfl,le_rfl,le_rfl,by omega,by omega,by omega⟩
     · set lo:=q1 - (cur - 2)
       by_cases hlo:lo≤ 1+4 * g0
       · refine ⟨u,(lo+2) / 4,0,0,hu1,le_rfl,?_,Nat.zero_le _,Nat.zero_le _,?_,?_,?_⟩
         · dsimp only [lo] at hlo ⊢;omega
         · dsimp only [lo] at hlo ⊢;omega
         · dsimp only [lo] at hlo ⊢;omega
         · dsimp only [lo] at hlo ⊢;omega
       · have hq1':3≤ q1 - 4 * g0:=by dsimp only [lo] at hlo;omega
         have hq1b':(q1 - 4 * g0)+3≤ cur+(u+1+m0+2 * r0):=by dsimp only [lo] at hlo;omega
         rcases _aE (m0:=m0) (r0:=r0) (q1:=q1 - 4 * g0) hu1 (by omega) hq1' hq1b' with
           ⟨a,mQ,rQ,ha1,hau,hmQ,hrQ,h1,h2,h3⟩
         exact ⟨a,g0,mQ,rQ,ha1,hau,le_rfl,hmQ,hrQ,
           by dsimp only [lo] at hlo;omega,by dsimp only [lo] at hlo;omega,by dsimp only [lo] at hlo;omega⟩

private lemma _b4 {d cur u g0 m0 r0 : ℕ} {b0 c0:Multiset ℕ}
   (hu1:1≤ u) (hcur:7≤ cur∨(g0=0∧6≤ cur))
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) :
   let D:=u+1+4 * g0+m0+2 * r0
   ∀ q1 : ℕ,2≤ q1→ q1≤ cur+D - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+D - 3≤ q1→ hqq=true) ∧
       _b (d+(2 * u+4 * g0+m0+2 * r0)) (cur+D - q1) q1
         (b0+((2 * u+4 * g0+m0+r0)::ₘMultiset.replicate r0 1))
         (c0+(Multiset.replicate (u+2 * g0+r0) 2+Multiset.replicate m0 1)) hpp hqq true:=by
 intro D q1 hq1a hq1b
 have hc6:6≤ cur:=by rcases hcur with h | h <;> omega
 by_cases hlo:q1=2
 · subst hlo
   rcases hbase 2 (by omega) (by omega) with ⟨hpp,hqq,hpp_t,_,hb⟩
   have hpt:=hpp_t rfl;subst hpt;have hblk:=_a9 (u:=u) (a:=1) (gP:=g0) (gQ:=0) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl hu1
   exact ⟨true,hqq,fun _ => rfl,fun h => by dsimp only [D] at h;omega,
     _a (by omega) (by dsimp only [D];omega) rfl (by simp) (by simp) (_B hb hblk)⟩
 · by_cases hhi:q1=cur+D - 2
   · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp,hqq,_,hqq_t,hb⟩
     have hqt:=hqq_t rfl;subst hqt;have hblk:=_a9 (u:=u) (a:=1) (gP:=g0) (gQ:=0) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl hu1
     exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
       _a (by omega) (by dsimp only [D] at hhi ⊢;omega) (by dsimp only [D] at hhi;omega)
         (by simp) (by simp) (_Q hb hblk)⟩
   · rcases _c6 (g0:=g0) (m0:=m0) (r0:=r0) (q1:=q1) hu1 hcur (by omega)
         (by dsimp only [D] at hq1b hhi;omega) with
       ⟨a,gQ,mQ,rQ,ha1,hau,hgQ,hmQ,hrQ,hq0a,hq0b,hr2_le⟩
     rcases hbase (q1 - ((u+1 - a)+4 * gQ+mQ+2 * rQ)) hq0a hq0b with ⟨hpp,hqq,hp1,hp2,hb⟩
     have hblk:=_a9 (u:=u) (a:=a) (gP:=g0 - gQ) (gQ:=gQ)
       (mP:=m0 - mQ) (mQ:=mQ) (rP:=r0 - rQ) (rQ:=rQ) ha1 hau
     have hg_eq:g0 - gQ+gQ=g0:=Nat.sub_add_cancel hgQ;have hm_eq:m0 - mQ+mQ=m0:=Nat.sub_add_cancel hmQ;have hr_eq:r0 - rQ+rQ=r0:=Nat.sub_add_cancel hrQ
     refine ⟨hpp,hqq,fun h => hp1 (by omega),fun h => hp2 (by dsimp only [D] at h;omega),
       _a (by omega) (by dsimp only [D];omega) (by omega)
         (by rw [hg_eq,hm_eq,hr_eq]) (by rw [hg_eq,hm_eq,hr_eq]) (_h hb hblk)⟩

private lemma _aR {d p q : ℕ} {b c:Multiset ℕ} {hpp hqq:Bool}
   (h:_b d p q b c hpp hqq true) :
   ∃ (x₀ y₀ z₀ : Perm (Fin d)) (a₀ : Fin d),
     x₀ * y₀ * z₀ = 1∧Transitive x₀ y₀ z₀ ∧
     fullCycleType x₀ = p::ₘq::ₘMultiset.replicate (d - p - q) 1 ∧
     fullCycleType y₀ = b∧fullCycleType z₀ = c ∧
     y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = p∧oL x₀ (y₀ a₀)=q ∧ ¬ x₀.SameCycle a₀ (y₀ a₀):=by
 rcases h with ⟨x,y,z,g₁,g₂,hxyz,htr,hfx,hfy,hfz,hg₁,hg₂,hns,_,_,hpq⟩;rcases hpq rfl with ⟨a₀,hne,h1,h2⟩
 exact ⟨x,y,z,a₀,hxyz,htr,hfx,hfy,hfz,hne,
   (_j h1).symm.trans hg₁,(_j h2).symm.trans hg₂,
   fun hc => hns (h1.trans (hc.trans h2.symm))⟩

private lemma _ao {dA curA dB curB : ℕ} {bA cA bB cB:Multiset ℕ}
   (hcurA:7≤ curA) (hcurB:6≤ curB)
   (hA : ∀ qA : ℕ,2≤ qA→ qA≤ curA - 2 →
     ∃ hpp hqq:Bool,(qA≤ 3→ hpp=true)∧(curA - 3≤ qA→ hqq=true) ∧
       _b dA (curA - qA) qA bA cA hpp hqq true)
   (hB2 : ∃ hpp hqq:Bool,_b dB (curB - 2) 2 bB cB hpp hqq true)
   (hB_gap : ∀ lo hi : ℕ,2≤ lo→ hi≤ curB - 2→ lo+2≤ hi →
     ∃ r2 : ℕ,lo≤ r2∧r2≤ hi ∧ ∃ hpp hqq:Bool,_b dB (curB - r2) r2 bB cB hpp hqq true) :
   ∀ q : ℕ,2≤ q→ q≤ curA+curB - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(curA+curB - 3≤ q→ hqq=true) ∧
       _b (dA+dB) (curA+curB - q) q (bA+bB) (cA+cB) hpp hqq true:=by
 intro q hqa hqb;rcases hB2 with ⟨_,_,hB2c⟩;have hblk2:=_aR hB2c;have hblk_top:=_aR (_f hB2c)
 by_cases hlo:q≤ 3
 · rcases hA q hqa (by omega) with ⟨hpp,hqq,hp1,_,hcA⟩
   have hpt:=hp1 hlo;subst hpt
   exact ⟨true,hqq,fun _ => rfl,fun h => by omega,
     _a rfl (by omega) rfl rfl rfl (_B hcA hblk2)⟩
 · by_cases hhi:curA+curB - 3≤ q
   · rcases hA (q - curB) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hcA⟩
     have hqt:=hq1 (by omega);subst hqt
     exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
       _a rfl (by omega) (by omega) rfl rfl (_Q hcA hblk2)⟩
   · by_cases hleft:q≤ curA
     · rcases hA (q - 2) (by omega) (by omega) with ⟨hpp,hqq,_,_,hcA⟩
       exact ⟨hpp,hqq,fun h => by omega,fun h => by omega,
         _a rfl (by omega) (by omega) rfl rfl (_h hcA hblk2)⟩
     · by_cases hright:curB≤ q
       · rcases hA (q - (curB - 2)) (by omega) (by omega) with ⟨hpp,hqq,_,_,hcA⟩
         exact ⟨hpp,hqq,fun h => by omega,fun h => by omega,
           _a rfl (by omega) (by omega) rfl rfl (_h hcA hblk_top)⟩
       · rcases hB_gap (q - (curA - 2)) (q - 2) (by omega) (by omega) (by omega) with
           ⟨r2,hrlo,hrhi,_,_,hcB⟩
         rcases hA (q - r2) (by omega) (by omega) with ⟨hpp,hqq,_,_,hcA⟩
         exact ⟨hpp,hqq,fun h => by omega,fun h => by omega,
           _a rfl (by omega) (by omega) rfl rfl
             (_h hcA (_aR hcB))⟩

private lemma _aU {d cur : ℕ} {b0 c0:Multiset ℕ} (hcur:10≤ cur)
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) :
   ∀ q1 : ℕ,2≤ q1→ q1≤ cur+5 - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+5 - 3≤ q1→ hqq=true) ∧
       _b (d+6) (cur+5 - q1) q1 (b0+{3,3}) (c0+Multiset.replicate 3 2) hpp hqq true:=by
 intro q1 hq1a hq1b;have hb33:=_aK (o₁ := 3) (o₂ := 3) (r:=3) le_rfl le_rfl rfl rfl
 by_cases h2:q1=2
 · subst h2
   rcases hbase 2 (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
   have hpt:=hp1 rfl;subst hpt
   exact ⟨true,hqq,fun _ => rfl,fun h => by omega,
     _a rfl (by omega) rfl rfl rfl (_B hb hb33)⟩
 · by_cases htop:q1=cur+3
   · rcases hbase (cur - 2) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
     have hqt:=hq1 rfl;subst hqt
     exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
       _a rfl (by omega) (by omega) rfl rfl (_Q hb hb33)⟩
   · by_cases hleft:q1≤ cur - 1
     · rcases hbase (q1 - 1) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
       exact ⟨hpp,hqq,fun h => hp1 (by omega),fun h => by omega,
         _a rfl (by omega) (by omega) rfl rfl (_h hb hb33)⟩
     · rcases hbase (cur+5 - q1 - 1) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
       exact ⟨hqq,hpp,fun h => by omega,fun h => hp1 (by omega),
         _a rfl (by omega) (by omega) rfl rfl
           (_f (_h hb hb33))⟩

private lemma _bt {cur g0 m0 r0 q1 : ℕ}
   (hcur:8≤ cur) (hcur_ev:cur % 2=0)
   (hq1a:4≤ q1) (hq1b:q1+4≤ cur+(3+4 * g0+m0+2 * r0)) :
   ∃ a gQ mQ rQ : ℕ,1≤ a∧a≤ 2∧gQ≤ g0∧mQ≤ m0∧rQ≤ r0 ∧
     2≤ q1 - ((3 - a)+4 * gQ+mQ+2 * rQ) ∧
     q1 - ((3 - a)+4 * gQ+mQ+2 * rQ)≤ cur - 2 ∧
     (q1 - ((3 - a)+4 * gQ+mQ+2 * rQ)) % 2=0 ∧
     (3 - a)+4 * gQ+mQ+2 * rQ≤ q1:=by
 by_cases hleft:q1≤ cur
 · by_cases hpar:q1 % 2=1
   · exact ⟨2,0,0,0,by omega,le_rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by omega,by omega,by omega,by omega⟩
   · exact ⟨1,0,0,0,le_rfl,by omega,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by omega,by omega,by omega,by omega⟩
 · set lo:=q1 - (cur - 2)
   by_cases hpar:q1 % 2=1
   · by_cases hlo:lo≤ 1+4 * g0
     · refine ⟨2,(lo+2) / 4,0,0,by omega,le_rfl,?_,Nat.zero_le _,Nat.zero_le _,?_,?_,?_,?_⟩
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
     · set t:=if lo % 2=1 then lo - 4 * g0 else lo+1 - 4 * g0
       have ht1:1≤ t:=by dsimp only [t,lo] at hlo ⊢;split_ifs <;> omega
       have ht2:t≤ 2+m0+2 * r0:=by dsimp only [t,lo] at hlo ⊢;split_ifs <;> omega
       rcases _aJ (u:=2) (m0:=m0) (r0:=r0) (t:=t) (by omega) (Or.inl le_rfl) ht1 ht2 with
         ⟨a,mQ,rQ,ha1,ha2,hmQ,hrQ,hr2⟩
       refine ⟨a,g0,mQ,rQ,ha1,ha2,le_rfl,hmQ,hrQ,?_,?_,?_,?_⟩
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
   · by_cases hlo:lo≤ 2+4 * g0
     · refine ⟨1,(lo+1) / 4,0,0,le_rfl,by omega,?_,Nat.zero_le _,Nat.zero_le _,?_,?_,?_,?_⟩
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
       · dsimp only [lo] at hlo ⊢;omega
     · set t:=if lo % 2=0 then lo - 4 * g0 else lo+1 - 4 * g0
       have ht1:1≤ t:=by dsimp only [t,lo] at hlo ⊢;split_ifs <;> omega
       have ht2:t≤ 2+m0+2 * r0:=by dsimp only [t,lo] at hlo ⊢;split_ifs <;> omega
       rcases _aJ (u:=2) (m0:=m0) (r0:=r0) (t:=t) (by omega) (Or.inl le_rfl) ht1 ht2 with
         ⟨a,mQ,rQ,ha1,ha2,hmQ,hrQ,hr2⟩
       refine ⟨a,g0,mQ,rQ,ha1,ha2,le_rfl,hmQ,hrQ,?_,?_,?_,?_⟩
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega
       · dsimp only [t,lo] at hlo hr2 ⊢;split_ifs at hr2 <;> omega

private lemma _bP {d cur g0 m0 r0 : ℕ} {b0 c0:Multiset ℕ}
   (hcur:8≤ cur) (hcur_ev:cur % 2=0)
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur - 2→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) :
   let D:=3+4 * g0+m0+2 * r0
   ∀ q1 : ℕ,2≤ q1→ q1≤ cur+D - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+D - 3≤ q1→ hqq=true) ∧
       _b (d+(4+4 * g0+m0+2 * r0)) (cur+D - q1) q1
         (b0+((4+4 * g0+m0+r0)::ₘMultiset.replicate r0 1))
         (c0+(Multiset.replicate (2+2 * g0+r0) 2+Multiset.replicate m0 1)) hpp hqq true:=by
 intro D q1 hq1a hq1b
 by_cases h2:q1=2
 · subst h2
   rcases hbase 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
   have hpt:=hp1 rfl;subst hpt
   have hblk:=_a9 (u:=2) (a:=1) (gP:=g0) (gQ:=0) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl (by omega)
   exact ⟨true,hqq,fun _ => rfl,fun h => by dsimp only [D] at h;omega,
     _a (by omega) (by dsimp only [D];omega) rfl (by simp) (by simp) (_B hb hblk)⟩
 · by_cases h3:q1=3
   · subst h3
     rcases hbase 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
     have hpt:=hp1 rfl;subst hpt
     have hblk:=_a9 (u:=2) (a:=2) (gP:=g0) (gQ:=0) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) (by omega) le_rfl
     exact ⟨true,hqq,fun _ => rfl,fun h => by dsimp only [D] at h;omega,
       _a (by omega) (by dsimp only [D];omega) (by omega) (by simp) (by simp) (_h hb hblk)⟩
   · by_cases htop:q1=cur+D - 2
     · rcases hbase (cur - 2) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
       have hqt:=hq1 rfl;subst hqt
       have hblk:=_a9 (u:=2) (a:=1) (gP:=g0) (gQ:=0) (mP:=m0) (mQ:=0) (rP:=r0) (rQ:=0) le_rfl (by omega)
       exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
         _a (by omega) (by dsimp only [D] at htop ⊢;omega) (by dsimp only [D] at htop;omega)
           (by simp) (by simp) (_Q hb hblk)⟩
     · by_cases htop3:q1=cur+D - 3
       · rcases hbase (cur - 2) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
         have hqt:=hq1 rfl;subst hqt
         have hblk:=_a9 (u:=2) (a:=1) (gP:=0) (gQ:=g0) (mP:=0) (mQ:=m0) (rP:=0) (rQ:=r0) le_rfl (by omega)
         exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
           _a (by omega) (by dsimp only [D] at htop3 ⊢;omega) (by dsimp only [D] at htop3;omega)
             (by simp) (by simp) (_h hb hblk)⟩
       · rcases _bt (g0:=g0) (m0:=m0) (r0:=r0) (q1:=q1) hcur hcur_ev (by omega)
             (by dsimp only [D] at hq1b htop htop3;omega) with
           ⟨a,gQ,mQ,rQ,ha1,ha2,hgQ,hmQ,hrQ,hq0a,hq0b,hq0ev,hr2le⟩
         rcases hbase (q1 - ((3 - a)+4 * gQ+mQ+2 * rQ)) hq0a hq0b hq0ev with ⟨hpp,hqq,_,_,hb⟩
         have hblk:=_a9 (u:=2) (a:=a) (gP:=g0 - gQ) (gQ:=gQ)
           (mP:=m0 - mQ) (mQ:=mQ) (rP:=r0 - rQ) (rQ:=rQ) ha1 ha2
         have hg_eq:g0 - gQ+gQ=g0:=Nat.sub_add_cancel hgQ;have hm_eq:m0 - mQ+mQ=m0:=Nat.sub_add_cancel hmQ;have hr_eq:r0 - rQ+rQ=r0:=Nat.sub_add_cancel hrQ
         exact ⟨hpp,hqq,fun h => by omega,fun h => by dsimp only [D] at h htop htop3;omega,
           _a (by omega) (by dsimp only [D];omega) (by omega)
             (by rw [hg_eq,hm_eq,hr_eq]) (by rw [hg_eq,hm_eq,hr_eq]) (_h hb hblk)⟩

private lemma _bd {d cur : ℕ} {b0 c0:Multiset ℕ}
   (hcur:8≤ cur) (hcur_ev:cur % 2=0)
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0≤ 4→ hpp=true)∧(cur - 4≤ q0→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true)
   {q1 : ℕ} (hq1a:2≤ q1) (hq1b:q1≤ cur+5 - 2) (hbdry:q1≤ 4∨cur+1≤ q1) :
   ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+5 - 3≤ q1→ hqq=true) ∧
     _b (d+6) (cur+5 - q1) q1 (b0+{3,3}) (c0+Multiset.replicate 3 2) hpp hqq true:=by
 have hb33:=_aK (o₁ := 3) (o₂ := 3) (r:=3) le_rfl le_rfl rfl rfl;rcases hbdry with hlo | hhi
 · interval_cases q1
   · rcases hbase 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
     have hpt:=hp1 (by omega);subst hpt
     exact ⟨true,hqq,fun _ => rfl,fun h => by omega,
       _a rfl (by omega) rfl rfl rfl (_B hb hb33)⟩
   · rcases hbase 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
     have hpt:=hp1 (by omega);subst hpt
     exact ⟨true,hqq,fun _ => rfl,fun h => by omega,
       _a rfl (by omega) (by omega) rfl rfl (_h hb hb33)⟩
   · rcases hbase 4 (by omega) (by omega) (by omega) with ⟨hpp,hqq,hp1,_,hb⟩
     have hpt:=hp1 (by omega);subst hpt
     exact ⟨true,hqq,fun h => by omega,fun h => by omega,
       _a rfl (by omega) rfl rfl rfl (_B hb hb33)⟩
 · by_cases htop:q1=cur+3
   · rcases hbase (cur - 2) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
     have hqt:=hq1 (by omega);subst hqt
     exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
       _a rfl (by omega) (by omega) rfl rfl (_Q hb hb33)⟩
   · by_cases htop3:q1=cur+2
     · rcases hbase (cur - 2) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
       have hqt:=hq1 (by omega);subst hqt
       have hstep:=_f (_h (_f hb) hb33)
       exact ⟨hpp,true,fun h => by omega,fun _ => rfl,
         _a rfl (by omega) (by omega) rfl rfl hstep⟩
     · have htop4:q1=cur+1:=by omega
       rcases hbase (cur - 4) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,hq1,hb⟩
       have hqt:=hq1 (by omega);subst hqt
       exact ⟨hpp,true,fun h => by omega,fun h => by omega,
         _a rfl (by omega) (by omega) rfl rfl (_Q hb hb33)⟩

private lemma _bH {d cur : ℕ} {b0 c0:Multiset ℕ}
   (hcur:8≤ cur) (hcur_ev:cur % 2=0)
   (hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ cur - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0≤ 4→ hpp=true)∧(cur - 4≤ q0→ hqq=true) ∧
       _b d (cur - q0) q0 b0 c0 hpp hqq true) :
   ∀ q1 : ℕ,2≤ q1→ q1≤ cur+5 - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(cur+5 - 3≤ q1→ hqq=true) ∧
       _b (d+6) (cur+5 - q1) q1 (b0+{3,3}) (c0+Multiset.replicate 3 2) hpp hqq true:=by
 intro q1 hq1a hq1b
 by_cases hbdry:q1≤ 4∨cur+1≤ q1
 · exact _bd hcur hcur_ev hbase hq1a hq1b hbdry
 · have hb33:=_aK (o₁ := 3) (o₂ := 3) (r:=3) le_rfl le_rfl rfl rfl
   by_cases hpar:q1 % 2=1
   · rcases hbase (q1 - 1) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,_,hb⟩
     exact ⟨hpp,hqq,fun h => by omega,fun h => by omega,
       _a rfl (by omega) (by omega) rfl rfl (_h hb hb33)⟩
   · rcases hbase (q1 - 4) (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,_,hb⟩
     have hstep:=_f (_h (_f hb) hb33)
     exact ⟨hpp,hqq,fun h => by omega,fun h => by omega,
       _a rfl (by omega) (by omega) rfl rfl hstep⟩

private lemma _bu (g0 : ℕ) :
   ∀ q1 : ℕ,2≤ q1→ q1≤ 11+4 * g0 - 2 →
     ∃ hpp hqq:Bool,(q1≤ 3→ hpp=true)∧(11+4 * g0 - 3≤ q1→ hqq=true) ∧
       _b (12+4 * g0) (11+4 * g0 - q1) q1 {5,3,4+4 * g0}
         (Multiset.replicate (6+2 * g0) 2) hpp hqq true:=by
 intro q1 hq1a hq1b;rcases _b3 with ⟨h62s,h53s⟩;have h62:=_o h62s;have h53:=_o h53s
 have hb_eq:((ofFn ![5,3]:Multiset ℕ)+0)+((2 * 2+4 * g0+0+0)::ₘMultiset.replicate 0 1) =
     {5,3,4+4 * g0}:=by
   rw [_bB,show 2 * 2+4 * g0+0+0=4+4 * g0 by omega]
   simp only [_bZ,_c0,add_zero,replicate_zero,
     insert_eq_cons,← singleton_add];ac_rfl
 have hc_eq:Multiset.replicate 4 2+(Multiset.replicate (2+2 * g0+0) 2+Multiset.replicate 0 1) =
     Multiset.replicate (6+2 * g0) 2:=by
   simp only [add_zero,replicate_zero,← replicate_add];congr 1;omega
 have mk_pq : ∀ {p0 q0 : ℕ} {hpp hqq:Bool} (a gQ : ℕ),1≤ a→ a≤ 2→ gQ≤ g0 →
     p0+q0=8→ q0+(3 - a)+4 * gQ=q1 →
     _b 8 p0 q0 ((ofFn ![5,3]:Multiset ℕ)+0) (Multiset.replicate 4 2) hpp hqq true →
     _b (12+4 * g0) (11+4 * g0 - q1) q1 {5,3,4+4 * g0}
       (Multiset.replicate (6+2 * g0) 2) hpp hqq true:=by
   intro p0 q0 hpp hqq a gQ ha1 ha2 hgQ hpq0 hqeq hbase;have hblk:=_a9 (u:=2) (a:=a) (gP:=g0 - gQ) (gQ:=gQ) (mP:=0) (mQ:=0) (rP:=0) (rQ:=0) ha1 ha2;have hge:g0 - gQ+gQ=g0:=Nat.sub_add_cancel hgQ
   refine _a (by omega) (by omega) (by omega) ?_ ?_ (_h hbase hblk)
   · rw [hge];exact hb_eq
   · rw [hge];exact hc_eq
 by_cases h2:q1=2
 · subst h2
   have hblk:=_a9 (u:=2) (a:=1) (gP:=g0) (gQ:=0) (mP:=0) (mQ:=0) (rP:=0) (rQ:=0) le_rfl (by omega)
   exact ⟨true,false,fun _ => rfl,fun h => by omega,
     _a (by omega) (by omega) rfl (by simpa using hb_eq) (by simpa using hc_eq)
       (_B h62 hblk)⟩
 · by_cases h3:q1=3
   · subst h3
     exact ⟨true,false,fun _ => rfl,fun h => by omega,mk_pq 2 0 (by omega) le_rfl (Nat.zero_le _) rfl rfl h62⟩
   · by_cases htop:q1=9+4 * g0
     · have hblk:=_a9 (u:=2) (a:=1) (gP:=g0) (gQ:=0) (mP:=0) (mQ:=0) (rP:=0) (rQ:=0) le_rfl (by omega)
       exact ⟨false,true,fun h => by omega,fun _ => rfl,
         _a (by omega) (by omega) (by omega) (by simpa using hb_eq) (by simpa using hc_eq)
           (_Q (_f h62) hblk)⟩
     · by_cases htop3:q1=8+4 * g0
       · exact ⟨false,true,fun h => by omega,fun _ => rfl,
           mk_pq 1 g0 le_rfl (by omega) le_rfl rfl (by omega) (_f h62)⟩
       · set gQ:=min g0 ((q1 - 4) / 4);set rem:=q1 - 4 * gQ;have hgQ:gQ≤ g0:=Nat.min_le_left _ _
         have hrem_lo:4≤ rem:=by dsimp only [rem,gQ];omega
         have hrem_hi:rem≤ 7:=by dsimp only [rem,gQ];omega
         interval_cases hrv:rem
         · exact ⟨true,false,fun h => by omega,fun h => by omega,
             mk_pq 1 gQ le_rfl (by omega) hgQ rfl (by omega) h62⟩
         · exact ⟨true,false,fun h => by omega,fun h => by omega,
             mk_pq 1 gQ le_rfl (by omega) hgQ rfl (by omega) h53⟩
         · exact ⟨false,true,fun h => by omega,fun h => by omega,
             mk_pq 2 gQ (by omega) le_rfl hgQ rfl (by omega) (_f h53)⟩
         · exact ⟨false,true,fun h => by omega,fun h => by omega,
             mk_pq 2 gQ (by omega) le_rfl hgQ rfl (by omega) (_f h62)⟩

private lemma _as {g tWA m r S : ℕ} (hpos:1≤ tWA+m) (hS:S≤ 4 * g+tWA+m+2 * r) :
   ∃ sg tQ mQ rQ : ℕ,sg≤ 2 * g∧tQ≤ tWA∧mQ≤ m∧rQ≤ r∧2 * sg+tQ+mQ+2 * rQ=S:=by
 set sg:=min (2 * g) (S / 2);have hsg:sg≤ 2 * g:=Nat.min_le_left _ _
 have hrem:S - 2 * sg≤ tWA+m+2 * r:=by dsimp only [sg];omega
 rcases _aL hpos hrem with ⟨tQ,mQ,rQ,ht,hm,hr,hsum⟩
 exact ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,by dsimp only [sg] at hsum ⊢;omega⟩

private lemma _dm {a b c S : ℕ} (h:S≤ a+b+c) :
   ∃ x y z : ℕ,x≤ a∧y≤ b∧z≤ c∧x+y+z=S:=by
 rcases _ah (t1:=a) (t2:=b+c) (tQ:=S) (by omega) with ⟨x,yz,hx,hyz,h1⟩
 rcases _ah (t1:=b) (t2:=c) (tQ:=yz) hyz with ⟨y,z,hy,hz,h2⟩
 exact ⟨x,y,z,hx,hy,hz,by omega⟩

private lemma _dt {a1 a2 a3 a4 a5 a6 S : ℕ} (h:S≤ a1+a2+a3+a4+a5+a6) :
   ∃ x1 x2 x3 x4 x5 x6 : ℕ,x1≤ a1∧x2≤ a2∧x3≤ a3∧x4≤ a4∧x5≤ a5∧x6≤ a6 ∧
     x1+x2+x3+x4+x5+x6=S:=by
 rcases _ah (t1:=a1+a2+a3+a4) (t2:=a5+a6) (tQ:=S) (by omega) with ⟨s14,s56,h14,h56,hs⟩
 rcases _cT h14 with ⟨x1,x2,x3,x4,hx1,hx2,hx3,hx4,hs1⟩;rcases _ah h56 with ⟨x5,x6,hx5,hx6,hs2⟩
 exact ⟨x1,x2,x3,x4,x5,x6,hx1,hx2,hx3,hx4,hx5,hx6,by omega⟩

private lemma _cd {d1 d2 g t : ℕ} (h:d1+d2=2 * g+t) :
   ∃ g1 g2 g12 t1 t2 : ℕ,g12≤ 1∧g1+g2+g12=g ∧
     2 * g1+g12+t1=d1∧2 * g2+g12+t2=d2∧t1+t2=t:=by
 set g1:=min g (d1 / 2);set g2:=min (g - g1) (d2 / 2);set g12:=g - g1 - g2;refine ⟨g1,g2,g12,d1 - 2 * g1 - g12,d2 - 2 * g2 - g12,?_,?_,?_,?_,?_⟩
 · dsimp only [g12,g2,g1];omega
 · dsimp only [g12,g2,g1];omega
 · dsimp only [g12,g2,g1];omega
 · dsimp only [g12,g2,g1];omega
 · dsimp only [g12,g2,g1];omega

private lemma _b8 {a1 a2 a3 a4 g t : ℕ}
   (hsum:a1+a2+a3+a4=2 * g+t)
   (hm01:a1 % 2=0→ a2 % 2=0) (hm02:a1 % 2=0→ a3 % 2=0)
   (hm03:a1 % 2=0→ a4 % 2=0) (hm12:a2 % 2=0→ a3 % 2=0)
   (hm13:a2 % 2=0→ a4 % 2=0) (_hm23:a3 % 2=0→ a4 % 2=0) :
   ∃ g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 : ℕ,p12≤ 1∧p34≤ 1 ∧
     g1+g2+g3+g4+p12+p34=g ∧
     2 * g1+p12+t1=a1∧2 * g2+p12+t2=a2 ∧
     2 * g3+p34+t3=a3∧2 * g4+p34+t4=a4 ∧
     t1+t2+t3+t4=t:=by
 obtain ⟨g1,hg1_le,hg1_a,hg1_eq⟩ : ∃ g1,g1≤ g∧2 * g1≤ a1∧(g1=g∨a1 - 2 * g1=a1 % 2) :=
   ⟨min g (a1 / 2),Nat.min_le_left _ _,by omega,by omega⟩
 obtain ⟨g2,hg2_le,hg2_a,hg2_eq⟩ : ∃ g2,g2≤ g - g1∧2 * g2≤ a2∧(g2=g - g1∨a2 - 2 * g2=a2 % 2) :=
   ⟨min (g - g1) (a2 / 2),Nat.min_le_left _ _,by omega,by omega⟩
 obtain ⟨g3,hg3_le,hg3_a,hg3_eq⟩ : ∃ g3,g3≤ g - g1 - g2∧2 * g3≤ a3∧(g3=g - g1 - g2∨a3 - 2 * g3=a3 % 2) :=
   ⟨min (g - g1 - g2) (a3 / 2),Nat.min_le_left _ _,by omega,by omega⟩
 obtain ⟨g4,hg4_le,hg4_a,hg4_eq⟩ : ∃ g4,g4≤ g - g1 - g2 - g3∧2 * g4≤ a4∧(g4=g - g1 - g2 - g3∨a4 - 2 * g4=a4 % 2) :=
   ⟨min (g - g1 - g2 - g3) (a4 / 2),Nat.min_le_left _ _,by omega,by omega⟩
 obtain ⟨rem,hgle⟩ : ∃ rem,g1+g2+g3+g4+rem=g:=⟨g - g1 - g2 - g3 - g4,by omega⟩
 have hcap:1≤ rem→ a1 - 2 * g1=a1 % 2∧a2 - 2 * g2=a2 % 2 ∧
     a3 - 2 * g3=a3 % 2∧a4 - 2 * g4=a4 % 2:=by
   intro hpos;refine ⟨?_,?_,?_,?_⟩
   · rcases hg1_eq with h1 | h1 <;> omega
   · rcases hg2_eq with h2 | h2 <;> omega
   · rcases hg3_eq with h3 | h3 <;> omega
   · rcases hg4_eq with h4 | h4 <;> omega
 have hrem_le:rem≤ 2:=by
   by_cases hpos:1≤ rem
   · have:=hcap hpos;omega
   · omega
 obtain ⟨p12,p34,hp12,hp34,hps,hple⟩ :
     ∃ p12 p34,p12≤ 1∧p34≤ 1∧p12+p34=rem∧p34≤ p12:=by
   by_cases h0:rem=0
   · exact ⟨0,0,by omega,by omega,by omega,le_rfl⟩
   · by_cases h1:rem=1
     · exact ⟨1,0,le_rfl,by omega,by omega,by omega⟩
     · exact ⟨1,1,le_rfl,le_rfl,by omega,le_rfl⟩
 have hr12:p12≤ a1 - 2 * g1∧p12≤ a2 - 2 * g2:=by
   by_cases hpos:1≤ rem
   · have hc:=hcap hpos
     have hsum_mod:2≤ a1 % 2+a2 % 2+a3 % 2+a4 % 2:=by omega
     have h1:a1 % 2=1:=by
       by_contra hne;have h0:a1 % 2=0:=by omega
       have:=hm01 h0;have:=hm02 h0;have:=hm03 h0;omega
     have h2:a2 % 2=1:=by
       by_contra hne;have h0:a2 % 2=0:=by omega
       have:=hm12 h0;have:=hm13 h0;omega
     omega
   · omega
 have hr34:p34≤ a3 - 2 * g3∧p34≤ a4 - 2 * g4:=by
   by_cases h2:rem=2
   · have hc:=hcap (by omega)
     omega
   · omega
 exact ⟨g1,g2,g3,g4,p12,p34,a1 - 2 * g1 - p12,a2 - 2 * g2 - p12,a3 - 2 * g3 - p34,a4 - 2 * g4 - p34,
   hp12,hp34,by omega,by omega,by omega,by omega,by omega,by omega⟩

private lemma _bM (L:List ℕ) (p : ℕ → Bool) (a : ℕ) :
   (L.filter p).count a=if p a then L.count a else 0:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   cases hpx:p x
   · simp only [List.filter_cons,hpx,Bool.false_eq_true,↓reduceIte,List.count_cons,ih,beq_iff_eq]
     split_ifs <;> first | omega | (subst_vars;simp_all)
   · simp only [List.filter_cons,hpx,↓reduceIte,List.count_cons,ih,beq_iff_eq]
     split_ifs <;> first | omega | (subst_vars;simp_all)

private lemma _ce {d1 d2 d3 d4 g t : ℕ} (h:d1+d2+d3+d4=2 * g+t) :
   ∃ a1 a2 a3 a4 : ℕ,List.Perm [a1,a2,a3,a4] [d1,d2,d3,d4] ∧
     ∃ g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 : ℕ,p12≤ 1∧p34≤ 1 ∧
       g1+g2+g3+g4+p12+p34=g ∧
       2 * g1+p12+t1=a1∧2 * g2+p12+t2=a2 ∧
       2 * g3+p34+t3=a3∧2 * g4+p34+t4=a4 ∧
       t1+t2+t3+t4=t:=by
 let L:=[d1,d2,d3,d4];let odds:=L.filter (fun x => decide (x % 2=1));let evens:=L.filter (fun x => decide (x % 2≠ 1))
 have hpermL:List.Perm (odds ++ evens) L:=by
   rw [List.perm_iff_count];intro x;simp only [odds,evens,List.count_append,_bM]
   by_cases hx:x % 2=1
   · simp [hx]
   · have hx0:x % 2=0:=by omega
     simp [hx0]
 have hlen:(odds ++ evens).length=4:=by rw [hpermL.length_eq];rfl
 rcases List.length_eq_four.mp hlen with ⟨a1,a2,a3,a4,ha_eq⟩;have hperm4:List.Perm [a1,a2,a3,a4] [d1,d2,d3,d4]:=ha_eq ▸ hpermL
 have hsum4:a1+a2+a3+a4=2 * g+t:=by
   have hs:=hperm4.sum_eq;simp at hs;omega
 have hmono : ∀ i j:Fin 4,i < j→ ([a1,a2,a3,a4][i.val] % 2=0)→ ([a1,a2,a3,a4][j.val] % 2=0):=by
   intro i j hij hi_ev
   have hi_ge:odds.length≤ i.val:=by
     by_contra hlt;push Not at hlt
     have hmem:[a1,a2,a3,a4][i.val] ∈ odds:=by
       have hget:(odds ++ evens)[i.val]'(by omega)=[a1,a2,a3,a4][i.val]:=by simp [ha_eq]
       rw [← hget,List.getElem_append_left hlt];exact List.getElem_mem _
     have hm:=(List.mem_filter.mp hmem).2;simp at hm;omega
   have hj_ge:odds.length≤ j.val:=by omega
   have hmem_j:[a1,a2,a3,a4][j.val] ∈ evens:=by
     have hget:(odds ++ evens)[j.val]'(by omega)=[a1,a2,a3,a4][j.val]:=by simp [ha_eq]
     rw [← hget,List.getElem_append_right hj_ge];exact List.getElem_mem _
   have hm:=(List.mem_filter.mp hmem_j).2;simp at hm;omega
 exact ⟨a1,a2,a3,a4,hperm4,_b8 hsum4
   (hmono 0 1 (by decide)) (hmono 0 2 (by decide)) (hmono 0 3 (by decide))
   (hmono 1 2 (by decide)) (hmono 1 3 (by decide)) (hmono 2 3 (by decide))⟩

private lemma _b9 {p0 q_ : ℕ} {hpp hqq:Bool} (g tWA m r sg tQ mQ rQ : ℕ)
   (hpq0:p0+q_=6) (hsg:sg≤ 2 * g) (htQ:tQ≤ tWA) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 1 6 p0 q_ ![6] 0 (Multiset.replicate 3 2) hpp hqq true true) :
   _b (6+4 * g+2 * tWA+m+2 * r)
     (p0+(4 * g - 2 * sg)+(tWA - tQ)+(m - mQ)+2 * (r - rQ)) (q_+2 * sg+tQ+mQ+2 * rQ)
     ((6+4 * g+2 * tWA+m+r)::ₘMultiset.replicate r 1)
     (Multiset.replicate (3+2 * g+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 have s0:=_N g sg hsg (by omega) 0 h0
 have s1:=_y tQ (by omega) 0 (_m (tWA - tQ) (by omega) 0 s0)
 have s2:=_a3 mQ (by omega) 0 (_M (m - mQ) (by omega) 0 s1)
 have s3:=_W rQ (by omega) 0 (_G (r - rQ) (by omega) 0 s2)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s3)
 · simp only [ofFn_succ,List.ofFn_zero,Function.update_self,Matrix.cons_val_zero,
     _g,coe_nil,add_zero]
   have hw:6+4 * g+2 * (tWA - tQ)+2 * tQ+(m - mQ)+mQ+(r - rQ)+rQ =
       6+4 * g+2 * tWA+m+r:=by omega
   have hr_eq:rQ+(r - rQ)=r:=by omega
   rw [hw,← replicate_add,hr_eq];simp only [← singleton_add];ac_rfl
 · have hk_eq:rQ+(r - rQ)+(tQ+(tWA - tQ)+(2 * g+3))=3+2 * g+tWA+r:=by omega
   have hm_eq:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk_eq,← hm_eq]
   simp only [replicate_add];ac_rfl

private lemma _bq (g tWA m r : ℕ) :
   let d0:=6+4 * g+2 * tWA+m+2 * r;let cur0:=6+4 * g+tWA+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur0 - 2→ hqq=true) ∧
       (1≤ tWA+m→ q0≤ 3→ hpp=true)∧(1≤ tWA+m→ cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ((6+4 * g+2 * tWA+m+r)::ₘMultiset.replicate r 1)
         (Multiset.replicate (3+2 * g+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d0 cur0 q0 hq0a hq0b;rcases _d8 with ⟨h42,h33⟩
 by_cases hsum:1≤ tWA+m
 · by_cases hleft:q0≤ cur0 - 4
   · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 2) (by dsimp only [cur0] at hleft ⊢;omega) with
       ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0] at h hleft;omega,
       fun _ _ => rfl,fun _ h => by dsimp only [cur0] at h hleft;omega,
       _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
         (_b9 g tWA m r sg tQ mQ rQ rfl hsg ht hm hr h42)⟩
   · rcases _as (g:=g) (r:=r) hsum (S:=cur0 - 2 - q0) (by dsimp only [cur0] at hleft ⊢;omega) with
       ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
     exact ⟨false,true,fun h => by dsimp only [cur0] at h hleft;omega,fun _ => rfl,
       fun _ h => by dsimp only [cur0] at h hleft;omega,fun _ _ => rfl,
       _a rfl (by dsimp only [cur0];omega) (by dsimp only [cur0] at hS;omega) rfl rfl
         (_f (_b9 g tWA m r sg tQ mQ rQ rfl hsg ht hm hr h42))⟩
 · have ht0:tWA=0:=by omega
   have hm0:m=0:=by omega
   by_cases hev:q0 % 2=0
   · by_cases htop:q0=cur0 - 2
     · exact ⟨false,true,fun h => by dsimp only [cur0] at h htop;omega,fun _ => rfl,
         fun h _ => by omega,fun _ _ => rfl,
         _a rfl (by dsimp only [cur0] at htop ⊢;omega) (by dsimp only [cur0] at htop;omega) rfl rfl
           (_f (_b9 g tWA m r 0 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h42))⟩
     · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(q0 - 2) / 2)
           (by dsimp only [cur0] at htop hq0b ⊢;omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
       exact ⟨true,false,fun _ => rfl,fun h => absurd h htop,
         fun _ _ => rfl,fun h _ => by omega,
         _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
           (_b9 g tWA m r sg 0 0 rQ rfl hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h42)⟩
   · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(q0 - 3) / 2)
         (by dsimp only [cur0] at hq0b ⊢;omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
     exact ⟨false,false,fun h => by omega,fun h => by dsimp only [cur0] at h;omega,
       fun h _ => by omega,fun h _ => by omega,
       _a rfl (by dsimp only [cur0];omega) (by omega) rfl rfl
         (_b9 g tWA m r sg 0 0 rQ rfl hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h33)⟩

private lemma _am {p0 q_ : ℕ} {hpp hqq:Bool}
   (g1 g2 g12 t1 t2 m r sg tQ mQ rQ : ℕ)
   (hpq0:p0+q_=8) (hg12:g12≤ 1) (hsg:sg≤ 2 * (g1+g2+g12))
   (htQ:tQ≤ t1+t2) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 2 8 p0 q_ ![5,3] 0 (Multiset.replicate 4 2) hpp hqq true true) :
   _b (8+4 * (g1+g2+g12)+2 * (t1+t2)+m+2 * r)
     (p0+(4 * (g1+g2+g12) - 2 * sg)+(t1+t2 - tQ)+(m - mQ)+2 * (r - rQ))
     (q_+2 * sg+tQ+mQ+2 * rQ)
     ({5+4 * g1+2 * g12+2 * t1,3+4 * g2+2 * g12+2 * t2+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (4+2 * (g1+g2+g12)+(t1+t2)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _dm (a:=2 * g1) (b:=2 * g2) (c:=2 * g12) (S:=sg) (by omega) with
   ⟨sg1,sg2,sg12,hsg1,hsg2,hsg12,hsg_sum⟩
 rcases _ah htQ with ⟨tq1,tq2,htq1,htq2,htsum⟩
 have s0a:=_N g1 sg1 hsg1 (by omega) 0 h0
 have s0b:=_N g2 sg2 hsg2 (by omega) 1 s0a
 have s0c:=_aH g12 sg12 hg12 hsg12 (by omega) (i₁ := 0) (i₂ := 1) (by decide) s0b
 have s1:=_y tq1 (by omega) 0 (_m (t1 - tq1) (by omega) 0 s0c)
 have s2:=_y tq2 (by omega) 1 (_m (t2 - tq2) (by omega) 1 s1)
 have s3:=_a3 mQ (by omega) 1 (_M (m - mQ) (by omega) 1 s2)
 have s4:=_W rQ (by omega) 1 (_G (r - rQ) (by omega) 1 s3)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s4)
 · simp only [_bZ,_c0,_cb,_cc,_bB,add_zero]
   have h0v:5+4 * g1+2 * g12+2 * (t1 - tq1)+2 * tq1=5+4 * g1+2 * g12+2 * t1:=by omega
   have h1v:3+4 * g2+2 * g12+2 * (t2 - tq2)+2 * tq2+(m - mQ)+mQ+(r - rQ)+rQ =
       3+4 * g2+2 * g12+2 * t2+m+r:=by omega
   have hrep:Multiset.replicate rQ 1+Multiset.replicate (r - rQ) 1=Multiset.replicate r 1:=by
     rw [← replicate_add];congr 1;omega
   rw [h0v,h1v,hrep]
 · have hk:rQ+(r - rQ)+(tq2+(t2 - tq2)+(tq1+(t1 - tq1)+(2 * g12+(2 * g2+(2 * g1+4))))) =
       4+2 * (g1+g2+g12)+(t1+t2)+r:=by omega
   have hm:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk,← hm]
   simp only [replicate_add];ac_rfl

private lemma _c1 (g1 g2 g12 t1 t2 m r : ℕ) (hg12:g12≤ 1)
   (hpos:1≤ g1+g2+g12+t1+t2+m+r) :
   let g:=g1+g2+g12;let d0:=8+4 * g+2 * (t1+t2)+m+2 * r;let cur0:=8+4 * g+(t1+t2)+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({5+4 * g1+2 * g12+2 * t1,3+4 * g2+2 * g12+2 * t2+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (4+2 * g+(t1+t2)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro g d0 cur0 q0 hq0a hq0b;rcases _b3 with ⟨h62,h53⟩
 by_cases hsum:1≤ t1+t2+m
 · by_cases h1:q0=2
   · subst h1
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h;omega,
       _a rfl (by dsimp only [cur0,g];omega) rfl rfl rfl
         (_am g1 g2 g12 t1 t2 m r 0 0 0 0 rfl hg12 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62)⟩
   · by_cases h2:q0≤ 3+4 * g+(t1+t2)+m+2 * r
     · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 3) (by omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
       exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h h2;omega,
         _a rfl (by dsimp only [cur0,g];omega) (by omega) rfl rfl
           (_am g1 g2 g12 t1 t2 m r sg tQ mQ rQ rfl hg12 hsg ht hm hr h53)⟩
     · by_cases h3:q0=cur0 - 2
       · exact ⟨false,true,fun h => by dsimp only [cur0,g] at h h3;omega,fun _ => rfl,
           _a rfl (by dsimp only [cur0,g] at h3 ⊢;omega) (by dsimp only [cur0,g] at h3;omega) rfl rfl
             (_f
               (_am g1 g2 g12 t1 t2 m r 0 0 0 0 rfl hg12 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h62))⟩
       · rcases _as (g:=g) (r:=r) hsum (S:=cur0 - 3 - q0)
             (by dsimp only [cur0,g] at h2 h3 ⊢;omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
         exact ⟨false,true,fun h => by omega,fun _ => rfl,
           _a rfl (by dsimp only [cur0,g] at hS ⊢;omega) (by dsimp only [cur0,g] at hS;omega) rfl rfl
             (_f (_am g1 g2 g12 t1 t2 m r sg tQ mQ rQ rfl hg12 hsg ht hm hr h53))⟩
 · have ht1:t1=0:=by omega
   have ht2:t2=0:=by omega
   have hm0:m=0:=by omega
   by_cases hev:q0 % 2=0
   · by_cases hlow:q0≤ 2+4 * g+2 * r
     · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(q0 - 2) / 2) (by omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
       exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h hlow;omega,
         _a rfl (by dsimp only [cur0,g];omega) (by omega) rfl rfl
           (_am g1 g2 g12 t1 t2 m r sg 0 0 rQ rfl hg12 hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h62)⟩
     · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(cur0 - 2 - q0) / 2)
           (by dsimp only [cur0,g] at hlow hq0b ⊢;omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
       exact ⟨false,true,fun h => by omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0,g] at hlow hq0b ⊢;omega)
           (by dsimp only [cur0,g] at hlow hq0b ⊢;omega) rfl rfl
           (_f
             (_am g1 g2 g12 t1 t2 m r sg 0 0 rQ rfl hg12 hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h62))⟩
   · by_cases hlow:q0≤ 3+4 * g+2 * r
     · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(q0 - 3) / 2) (by omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
       exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h hlow;omega,
         _a rfl (by dsimp only [cur0,g];omega) (by omega) rfl rfl
           (_am g1 g2 g12 t1 t2 m r sg 0 0 rQ rfl hg12 hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h53)⟩
     · rcases _ah (t1:=2 * g) (t2:=r) (tQ:=(cur0 - 3 - q0) / 2)
           (by dsimp only [cur0,g] at hlow hq0b ⊢;omega) with ⟨sg,rQ,hsg,hrQ,hS⟩
       exact ⟨false,true,fun h => by omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0,g] at hlow hq0b ⊢;omega)
           (by dsimp only [cur0,g] at hlow hq0b ⊢;omega) rfl rfl
           (_f
             (_am g1 g2 g12 t1 t2 m r sg 0 0 rQ rfl hg12 hsg (Nat.zero_le _) (Nat.zero_le _) hrQ h53))⟩

private lemma _aI {p0 q_ : ℕ} {hpp hqq:Bool}
   (g1 g2 g12 t1 t2 m r sg tQ mQ rQ : ℕ)
   (hpq0:p0+q_=8) (hg12:g12≤ 1) (hsg:sg≤ 2 * (g1+g2+g12))
   (htQ:tQ≤ t1+t2) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 2 8 p0 q_ ![4,4] 0 (Multiset.replicate 4 2) hpp hqq true true) :
   _b (8+4 * (g1+g2+g12)+2 * (t1+t2)+m+2 * r)
     (p0+(4 * (g1+g2+g12) - 2 * sg)+(t1+t2 - tQ)+(m - mQ)+2 * (r - rQ))
     (q_+2 * sg+tQ+mQ+2 * rQ)
     ({4+4 * g1+2 * g12+2 * t1,4+4 * g2+2 * g12+2 * t2+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (4+2 * (g1+g2+g12)+(t1+t2)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _dm (a:=2 * g1) (b:=2 * g2) (c:=2 * g12) (S:=sg) (by omega) with
   ⟨sg1,sg2,sg12,hsg1,hsg2,hsg12,hsg_sum⟩
 rcases _ah htQ with ⟨tq1,tq2,htq1,htq2,htsum⟩
 have s0a:=_N g1 sg1 hsg1 (by omega) 0 h0
 have s0b:=_N g2 sg2 hsg2 (by omega) 1 s0a
 have s0c:=_aH g12 sg12 hg12 hsg12 (by omega) (i₁ := 0) (i₂ := 1) (by decide) s0b
 have s1:=_y tq1 (by omega) 0 (_m (t1 - tq1) (by omega) 0 s0c)
 have s2:=_y tq2 (by omega) 1 (_m (t2 - tq2) (by omega) 1 s1)
 have s3:=_a3 mQ (by omega) 1 (_M (m - mQ) (by omega) 1 s2)
 have s4:=_W rQ (by omega) 1 (_G (r - rQ) (by omega) 1 s3)
 refine _a (by omega) (by omega) (by omega) ?_ ?_ (_o s4)
 · simp only [_bZ,_c0,_cb,_cc,_bB,add_zero]
   have h0v:4+4 * g1+2 * g12+2 * (t1 - tq1)+2 * tq1=4+4 * g1+2 * g12+2 * t1:=by omega
   have h1v:4+4 * g2+2 * g12+2 * (t2 - tq2)+2 * tq2+(m - mQ)+mQ+(r - rQ)+rQ =
       4+4 * g2+2 * g12+2 * t2+m+r:=by omega
   have hrep:Multiset.replicate rQ 1+Multiset.replicate (r - rQ) 1=Multiset.replicate r 1:=by
     rw [← replicate_add];congr 1;omega
   rw [h0v,h1v,hrep]
 · have hk:rQ+(r - rQ)+(tq2+(t2 - tq2)+(tq1+(t1 - tq1)+(2 * g12+(2 * g2+(2 * g1+4))))) =
       4+2 * (g1+g2+g12)+(t1+t2)+r:=by omega
   have hm:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk,← hm]
   simp only [replicate_add];ac_rfl

private lemma _cO (g1 g2 g12 t1 t2 m r : ℕ) (hg12:g12≤ 1)
   (hsum:1≤ t1+t2+m) :
   let g:=g1+g2+g12;let d0:=8+4 * g+2 * (t1+t2)+m+2 * r;let cur0:=8+4 * g+(t1+t2)+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({4+4 * g1+2 * g12+2 * t1,4+4 * g2+2 * g12+2 * t2+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (4+2 * g+(t1+t2)+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro g d0 cur0 q0 hq0a hq0b;rcases _ca with ⟨h62,h44⟩
 by_cases h1:q0≤ 2+4 * g+(t1+t2)+m+2 * r
 · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 2) (by omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h h1;omega,
     _a rfl (by dsimp only [cur0,g];omega) (by omega) rfl rfl
       (_aI g1 g2 g12 t1 t2 m r sg tQ mQ rQ rfl hg12 hsg ht hm hr h62)⟩
 · by_cases h2:q0≤ 4+4 * g+(t1+t2)+m+2 * r
   · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 4) (by omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
     exact ⟨true,true,fun _ => rfl,fun _ => rfl,
       _a rfl (by dsimp only [cur0,g];omega) (by omega) rfl rfl
         (_aI g1 g2 g12 t1 t2 m r sg tQ mQ rQ rfl hg12 hsg ht hm hr h44)⟩
   · rcases _as (g:=g) (r:=r) hsum (S:=cur0 - 2 - q0)
         (by dsimp only [cur0,g] at h1 h2 hq0b ⊢;omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
     exact ⟨false,true,fun h => by omega,fun _ => rfl,
       _a rfl (by dsimp only [cur0,g] at hS ⊢;omega) (by dsimp only [cur0,g] at hS;omega) rfl rfl
         (_f (_aI g1 g2 g12 t1 t2 m r sg tQ mQ rQ rfl hg12 hsg ht hm hr h62))⟩

private lemma _bf (g1 g2 g12 : ℕ) (hg12:g12≤ 1) :
   let g:=g1+g2+g12;let d0:=8+4 * g;let cur0:=8+4 * g
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0≤ 4→ hpp=true)∧(cur0 - 4≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         {4+4 * g1+2 * g12,4+4 * g2+2 * g12} (Multiset.replicate (4+2 * g) 2) hpp hqq true:=by
 intro g d0 cur0 q0 hq0a hq0b hqev;rcases _ca with ⟨h62,h44⟩
 have cast_zero : ∀ {p' q' : ℕ} {hpp hqq:Bool},p'=cur0 - q0→ q'=q0 →
     _b (8+4 * (g1+g2+g12)+2 * (0+0)+0+2 * 0) p' q'
       ({4+4 * g1+2 * g12+2 * 0,4+4 * g2+2 * g12+2 * 0+0+0}+Multiset.replicate 0 1)
       (Multiset.replicate (4+2 * (g1+g2+g12)+(0+0)+0) 2+Multiset.replicate 0 1) hpp hqq true →
     _b d0 (cur0 - q0) q0
       {4+4 * g1+2 * g12,4+4 * g2+2 * g12} (Multiset.replicate (4+2 * g) 2) hpp hqq true:=by
   intro p' q' hpp hqq hp hq hc
   exact _a (by dsimp only [d0,g];omega) hp hq (by simp) (by dsimp only [g];simp) hc
 by_cases h2:q0=2
 · subst h2
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h;omega,
     cast_zero (by dsimp only [cur0,g];omega) rfl
       (_aI g1 g2 g12 0 0 0 0 0 0 0 0 rfl hg12 (Nat.zero_le _) le_rfl le_rfl le_rfl h62)⟩
 · by_cases htop:q0=cur0 - 2
   · exact ⟨false,true,fun h => by dsimp only [cur0,g] at h htop;omega,fun _ => rfl,
       cast_zero (by dsimp only [cur0,g] at htop ⊢;omega) (by dsimp only [cur0,g] at htop;omega)
         (_f
           (_aI g1 g2 g12 0 0 0 0 0 0 0 0 rfl hg12 (Nat.zero_le _) le_rfl le_rfl le_rfl h62))⟩
   · exact ⟨true,true,fun _ => rfl,fun _ => rfl,
       cast_zero (by dsimp only [cur0,g] at htop ⊢;omega) (by omega)
         (_aI g1 g2 g12 0 0 0 0 ((q0 - 4) / 2) 0 0 0 rfl hg12
           (by dsimp only [cur0,g] at htop;omega) le_rfl le_rfl le_rfl h44)⟩

private lemma _ap {p0 q_ : ℕ} {hpp hqq withQ:Bool}
   (g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r : ℕ)
   (hpq0:p0+q_=12) (hp12:p12≤ 1) (hp34:p34≤ 1)
   (h0:_l 4 12 p0 q_ ![3,3,3,3] 0 (Multiset.replicate 6 2) hpp hqq true withQ) :
   let g:=g1+g2+g3+g4+p12+p34;let tWA:=t1+t2+t3+t4
   _b (12+4 * g+2 * tWA+m+2 * r) (p0+4 * g+tWA+m+2 * r) q_
     ({3+4 * g1+2 * p12+2 * t1,3+4 * g2+2 * p12+2 * t2,
       3+4 * g3+2 * p34+2 * t3,3+4 * g4+2 * p34+2 * t4+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (6+2 * g+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro g tWA
 have a1:=_a2 g1 (by omega) 0 h0
 have a2:=_a2 g2 (by omega) 1 a1
 have a3:=_a2 g3 (by omega) 2 a2
 have a4:=_a2 g4 (by omega) 3 a3
 have a5:=_bO p12 hp12 (by omega) (i₁ := 0) (i₂ := 1) (by decide) a4
 have a6:=_bO p34 hp34 (by omega) (i₁ := 2) (i₂ := 3) (by decide) a5
 have s1:=_m t1 (by omega) 0 a6
 have s2:=_m t2 (by omega) 1 s1
 have s3:=_m t3 (by omega) 2 s2
 have s4:=_m t4 (by omega) 3 s3
 have s5:=_M m (by omega) 3 s4
 have s6:=_G r (by omega) 3 s5
 refine _a (by dsimp only [g,tWA];omega) (by dsimp only [g,tWA];omega) rfl ?_ ?_ (_o s6)
 · simp only [_bv,_bw,_bx,_by,
     _bD,_bE,_bF,_bG,_bX,add_zero]
 · have hk:r+(t4+(t3+(t2+(t1+(2 * p34+(2 * p12+(2 * g4+(2 * g3+(2 * g2+(2 * g1+6)))))))))) =
       6+2 * g+tWA+r:=by dsimp only [g,tWA];omega
   conv_rhs => rw [← hk]
   simp only [replicate_add];ac_rfl

private lemma _ag {p0 q_ : ℕ} {hpp hqq:Bool}
   (g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r sg tQ mQ rQ : ℕ)
   (hpq0:p0+q_=12) (hp12:p12≤ 1) (hp34:p34≤ 1)
   (hsg:sg≤ 2 * (g1+g2+g3+g4+p12+p34))
   (htQ:tQ≤ t1+t2+t3+t4) (hmQ:mQ≤ m) (hrQ:rQ≤ r)
   (h0:_l 4 12 p0 q_ ![3,3,3,3] 0 (Multiset.replicate 6 2) hpp hqq true true) :
   let g:=g1+g2+g3+g4+p12+p34;let tWA:=t1+t2+t3+t4
   _b (12+4 * g+2 * tWA+m+2 * r)
     (p0+(4 * g - 2 * sg)+(tWA - tQ)+(m - mQ)+2 * (r - rQ)) (q_+2 * sg+tQ+mQ+2 * rQ)
     ({3+4 * g1+2 * p12+2 * t1,3+4 * g2+2 * p12+2 * t2,
       3+4 * g3+2 * p34+2 * t3,3+4 * g4+2 * p34+2 * t4+m+r}+Multiset.replicate r 1)
     (Multiset.replicate (6+2 * g+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro g tWA
 rcases _dt (a1:=2 * g1) (a2:=2 * g2) (a3:=2 * g3) (a4:=2 * g4)
     (a5:=2 * p12) (a6:=2 * p34) (S:=sg) (by omega) with
   ⟨s1g,s2g,s3g,s4g,s12,s34,h1g,h2g,h3g,h4g,h12,h34,hsg_s⟩
 rcases _cT htQ with ⟨q1,q2,q3,q4,hq1,hq2,hq3,hq4,hqsum⟩
 have a1:=_N g1 s1g h1g (by omega) 0 h0
 have a2:=_N g2 s2g h2g (by omega) 1 a1
 have a3:=_N g3 s3g h3g (by omega) 2 a2
 have a4:=_N g4 s4g h4g (by omega) 3 a3
 have a5:=_aH p12 s12 hp12 h12 (by omega) (i₁ := 0) (i₂ := 1) (by decide) a4
 have a6:=_aH p34 s34 hp34 h34 (by omega) (i₁ := 2) (i₂ := 3) (by decide) a5
 have s1:=_y q1 (by omega) 0 (_m (t1 - q1) (by omega) 0 a6)
 have s2:=_y q2 (by omega) 1 (_m (t2 - q2) (by omega) 1 s1)
 have s3:=_y q3 (by omega) 2 (_m (t3 - q3) (by omega) 2 s2)
 have s4:=_y q4 (by omega) 3 (_m (t4 - q4) (by omega) 3 s3)
 have s5:=_a3 mQ (by omega) 3 (_M (m - mQ) (by omega) 3 s4)
 have s6:=_W rQ (by omega) 3 (_G (r - rQ) (by omega) 3 s5)
 refine _a (by dsimp only [g,tWA];omega) (by dsimp only [g,tWA];omega) (by omega) ?_ ?_ (_o s6)
 · simp only [_bv,_bw,_bx,_by,
     _bD,_bE,_bF,_bG,_bX,add_zero]
   have e0:3+4 * g1+2 * p12+2 * (t1 - q1)+2 * q1=3+4 * g1+2 * p12+2 * t1:=by omega
   have e1:3+4 * g2+2 * p12+2 * (t2 - q2)+2 * q2=3+4 * g2+2 * p12+2 * t2:=by omega
   have e2:3+4 * g3+2 * p34+2 * (t3 - q3)+2 * q3=3+4 * g3+2 * p34+2 * t3:=by omega
   have e3:3+4 * g4+2 * p34+2 * (t4 - q4)+2 * q4+(m - mQ)+mQ+(r - rQ)+rQ =
       3+4 * g4+2 * p34+2 * t4+m+r:=by omega
   have hrep:Multiset.replicate rQ 1+Multiset.replicate (r - rQ) 1=Multiset.replicate r 1:=by
     rw [← replicate_add];congr 1;omega
   rw [e0,e1,e2,e3,hrep]
 · have hk:rQ+(r - rQ)+(q4+(t4 - q4)+(q3+(t3 - q3)+(q2+(t2 - q2)+(q1+(t1 - q1) +
       (2 * p34+(2 * p12+(2 * g4+(2 * g3+(2 * g2+(2 * g1+6))))))))))=6+2 * g+tWA+r:=by
     dsimp only [g,tWA];omega
   have hm:mQ+(m - mQ)=m:=by omega
   conv_rhs => rw [← hk,← hm]
   simp only [replicate_add];ac_rfl

private lemma _bK (g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r : ℕ)
   (hp12:p12≤ 1) (hp34:p34≤ 1) (hsum:1≤ t1+t2+t3+t4+m) :
   let g:=g1+g2+g3+g4+p12+p34;let tWA:=t1+t2+t3+t4;let d0:=12+4 * g+2 * tWA+m+2 * r;let cur0:=12+4 * g+tWA+m+2 * r
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2 →
     ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(cur0 - 3≤ q0→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         ({3+4 * g1+2 * p12+2 * t1,3+4 * g2+2 * p12+2 * t2,
           3+4 * g3+2 * p34+2 * t3,3+4 * g4+2 * p34+2 * t4+m+r}+Multiset.replicate r 1)
         (Multiset.replicate (6+2 * g+tWA+r) 2+Multiset.replicate m 1) hpp hqq true:=by
 intro g tWA d0 cur0 q0 hq0a hq0b;rcases _aZ with ⟨h102,h93,h84,h66⟩
 by_cases h1:q0=2
 · subst h1
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g,tWA] at h;omega,
     _a rfl (by dsimp only [cur0,g,tWA];omega) rfl rfl rfl
       (_ap g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r rfl hp12 hp34 h102)⟩
 · by_cases h2:q0=3
   · subst h2
     exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g,tWA] at h;omega,
       _a rfl (by dsimp only [cur0,g,tWA];omega) rfl rfl rfl
         (_ap g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r rfl hp12 hp34 h93)⟩
   · by_cases h3:q0=cur0 - 2
     · exact ⟨false,true,fun h => by dsimp only [cur0,g,tWA] at h h3;omega,fun _ => rfl,
         _a rfl (by dsimp only [cur0,g,tWA] at h3 ⊢;omega)
           (by dsimp only [cur0,g,tWA] at h3;omega) rfl rfl
           (_f (_ap g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r rfl hp12 hp34 h102))⟩
     · by_cases h4:q0=cur0 - 3
       · exact ⟨false,true,fun h => by dsimp only [cur0,g,tWA] at h h4;omega,fun _ => rfl,
           _a rfl (by dsimp only [cur0,g,tWA] at h4 ⊢;omega)
             (by dsimp only [cur0,g,tWA] at h4;omega) rfl rfl
             (_f (_ap g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r rfl hp12 hp34 h93))⟩
       · by_cases h5:q0≤ 4+4 * g+tWA+m+2 * r
         · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 4) (by omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
           exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g,tWA] at h h3 h4;omega,
             _a rfl (by dsimp only [cur0,g,tWA];omega) (by omega) rfl rfl
               (_ag g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r sg tQ mQ rQ rfl hp12 hp34 hsg ht hm hr h84)⟩
         · by_cases h6:q0≤ 6+4 * g+tWA+m+2 * r
           · rcases _as (g:=g) (r:=r) hsum (S:=q0 - 6) (by omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
             exact ⟨true,true,fun _ => rfl,fun _ => rfl,
               _a rfl (by dsimp only [cur0,g,tWA];omega) (by omega) rfl rfl
                 (_ag g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r sg tQ mQ rQ rfl hp12 hp34 hsg ht hm hr h66)⟩
           · rcases _as (g:=g) (r:=r) hsum (S:=cur0 - 4 - q0)
                 (by dsimp only [cur0,g,tWA] at h4 h5 h6 ⊢;omega) with ⟨sg,tQ,mQ,rQ,hsg,ht,hm,hr,hS⟩
             exact ⟨false,true,fun h => by omega,fun _ => rfl,
               _a rfl (by dsimp only [cur0,g,tWA] at hS ⊢;omega)
                 (by dsimp only [cur0,g,tWA] at hS;omega) rfl rfl
                 (_f
                   (_ag g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r sg tQ mQ rQ rfl hp12 hp34 hsg ht hm hr h84))⟩

private lemma _aV (g1 g2 g3 g4 p12 p34 : ℕ) (hp12:p12≤ 1) (hp34:p34≤ 1) :
   let g:=g1+g2+g3+g4+p12+p34;let d0:=12+4 * g;let cur0:=12+4 * g
   ∀ q0 : ℕ,2≤ q0→ q0≤ cur0 - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=cur0 - 2→ hqq=true) ∧
       _b d0 (cur0 - q0) q0
         {3+4 * g1+2 * p12,3+4 * g2+2 * p12,3+4 * g3+2 * p34,3+4 * g4+2 * p34}
         (Multiset.replicate (6+2 * g) 2) hpp hqq true:=by
 intro g d0 cur0 q0 hq0a hq0b hqev;rcases _aZ with ⟨h102,_,h84,h66⟩
 have cast_zero : ∀ {p' q' : ℕ} {hpp hqq:Bool},p'=cur0 - q0→ q'=q0 →
     _b (12+4 * g+2 * (0+0+0+0)+0+2 * 0) p' q'
       ({3+4 * g1+2 * p12+2 * 0,3+4 * g2+2 * p12+2 * 0,
         3+4 * g3+2 * p34+2 * 0,3+4 * g4+2 * p34+2 * 0+0+0}+Multiset.replicate 0 1)
       (Multiset.replicate (6+2 * g+(0+0+0+0)+0) 2+Multiset.replicate 0 1) hpp hqq true →
     _b d0 (cur0 - q0) q0
       {3+4 * g1+2 * p12,3+4 * g2+2 * p12,3+4 * g3+2 * p34,3+4 * g4+2 * p34}
       (Multiset.replicate (6+2 * g) 2) hpp hqq true:=by
   intro p' q' hpp hqq hp hq hc
   exact _a (by dsimp only [d0,g];omega) hp hq (by simp) (by dsimp only [g];simp) hc
 by_cases h2:q0=2
 · subst h2
   exact ⟨true,false,fun _ => rfl,fun h => by dsimp only [cur0,g] at h;omega,
     cast_zero (by dsimp only [cur0,g];omega) rfl
       (_ap g1 g2 g3 g4 p12 p34 0 0 0 0 0 0 rfl hp12 hp34 h102)⟩
 · by_cases htop:q0=cur0 - 2
   · exact ⟨false,true,fun h => by dsimp only [cur0,g] at h htop;omega,fun _ => rfl,
       cast_zero (by dsimp only [cur0,g] at htop ⊢;omega) (by dsimp only [cur0,g] at htop;omega)
         (_f (_ap g1 g2 g3 g4 p12 p34 0 0 0 0 0 0 rfl hp12 hp34 h102))⟩
   · by_cases h4:q0=4
     · subst h4
       exact ⟨true,false,fun h => by omega,fun h => by dsimp only [cur0,g] at h;omega,
         cast_zero (by dsimp only [cur0,g];omega) rfl
           (_ag g1 g2 g3 g4 p12 p34 0 0 0 0 0 0 0 0 0 0 rfl hp12 hp34 (Nat.zero_le _) le_rfl le_rfl le_rfl h84)⟩
     · by_cases htop4:q0=cur0 - 4
       · exact ⟨false,true,fun h => by omega,fun h => by dsimp only [cur0,g] at h htop4;omega,
           cast_zero (by dsimp only [cur0,g] at htop4 ⊢;omega) (by dsimp only [cur0,g] at htop4;omega)
             (_f
               (_ag g1 g2 g3 g4 p12 p34 0 0 0 0 0 0 0 0 0 0 rfl hp12 hp34 (Nat.zero_le _) le_rfl le_rfl le_rfl h84))⟩
       · exact ⟨true,true,fun h => by omega,fun h => by dsimp only [cur0,g] at h htop;omega,
           cast_zero (by dsimp only [cur0,g] at htop htop4 ⊢;omega) (by omega)
             (_ag g1 g2 g3 g4 p12 p34 0 0 0 0 0 0 ((q0 - 6) / 2) 0 0 0 rfl hp12 hp34
               (by dsimp only [cur0,g] at htop htop4;omega) le_rfl le_rfl le_rfl h66)⟩

private lemma _cD {dA curA : ℕ} {bA cA:Multiset ℕ} (g1 g2 : ℕ) (hcurA:7≤ curA)
   (hA : ∀ qA : ℕ,2≤ qA→ qA≤ curA - 2 →
     ∃ hpp hqq:Bool,(qA≤ 3→ hpp=true)∧(curA - 3≤ qA→ hqq=true) ∧
       _b dA (curA - qA) qA bA cA hpp hqq true) :
   let dB:=8+4 * (g1+g2)
   ∀ q : ℕ,2≤ q→ q≤ curA+dB - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(curA+dB - 3≤ q→ hqq=true) ∧
       _b (dA+dB) (curA+dB - q) q (bA+{4+4 * g1,4+4 * g2})
         (cA+Multiset.replicate (4+2 * (g1+g2)) 2) hpp hqq true:=by
 intro dB
 refine _ao hcurA (by dsimp only [dB];omega) hA ?_ ?_
 · rcases _bf g1 g2 0 (Nat.zero_le 1) 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,_,hc⟩
   exact ⟨hpp,hqq,_a (by dsimp only [dB];omega) (by dsimp only [dB];omega) rfl (by simp) (by simp) hc⟩
 · intro lo hi hlo hhi hgap;set r2:=if lo % 2=0 then lo else lo+1
   have hr_lo:lo≤ r2:=by dsimp only [r2];split_ifs <;> omega
   have hr_hi:r2≤ hi:=by dsimp only [r2];split_ifs <;> omega
   have hr_ev:r2 % 2=0:=by dsimp only [r2];split_ifs <;> omega
   rcases _bf g1 g2 0 (Nat.zero_le 1) r2 (by omega) (by dsimp only [dB] at hhi;omega) hr_ev with
     ⟨hpp,hqq,_,_,hc⟩
   exact ⟨r2,hr_lo,hr_hi,hpp,hqq,
     _a (by dsimp only [dB];omega) (by dsimp only [dB];omega) rfl (by simp) (by simp) hc⟩

private lemma _bJ {dA curA : ℕ} {bA cA:Multiset ℕ} (g1 g2 t1 t2 : ℕ) (hcurA:7≤ curA)
   (hA : ∀ qA : ℕ,2≤ qA→ qA≤ curA - 2 →
     ∃ hpp hqq:Bool,(qA≤ 3→ hpp=true)∧(curA - 3≤ qA→ hqq=true) ∧
       _b dA (curA - qA) qA bA cA hpp hqq true) :
   let dB:=8+4 * (g1+g2)+2 * (t1+t2);let curB:=8+4 * (g1+g2)+(t1+t2)
   ∀ q : ℕ,2≤ q→ q≤ curA+curB - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(curA+curB - 3≤ q→ hqq=true) ∧
       _b (dA+dB) (curA+curB - q) q (bA+{5+4 * g1+2 * t1,3+4 * g2+2 * t2})
         (cA+Multiset.replicate (4+2 * (g1+g2)+(t1+t2)) 2) hpp hqq true:=by
 intro dB curB
 by_cases hpos:1≤ g1+g2+t1+t2
 · have hcast : ∀ r2 : ℕ,2≤ r2→ r2≤ curB - 2 →
       ∃ hpp hqq:Bool,_b dB (curB - r2) r2 {5+4 * g1+2 * t1,3+4 * g2+2 * t2}
         (Multiset.replicate (4+2 * (g1+g2)+(t1+t2)) 2) hpp hqq true:=fun r2 h1 h2 => by
     rcases _c1 g1 g2 0 t1 t2 0 0 (Nat.zero_le 1) (by omega) r2 h1 (by dsimp only [curB] at h2;omega) with
       ⟨hpp,hqq,_,_,hc⟩
     exact ⟨hpp,hqq,_a (by dsimp only [dB];omega) (by dsimp only [curB];omega) rfl (by simp) (by simp) hc⟩
   refine _ao hcurA (by dsimp only [curB];omega) hA (hcast 2 (by omega) (by dsimp only [curB];omega)) ?_
   intro lo hi hlo hhi hgap
   exact ⟨lo,le_rfl,by omega,hcast lo hlo (by omega)⟩
 · have hg1:g1=0:=by omega
   have hg2:g2=0:=by omega
   have ht1:t1=0:=by omega
   have ht2:t2=0:=by omega
   subst hg1 hg2 ht1 ht2;rcases _b3 with ⟨h62s,h53s⟩
   have h62:_b 8 6 2 {5,3} (Multiset.replicate 4 2) true false true :=
     _a rfl rfl rfl (by rw [_bB];simp) rfl (_o h62s)
   have h53:_b 8 5 3 {5,3} (Multiset.replicate 4 2) true false true :=
     _a rfl rfl rfl (by rw [_bB];simp) rfl (_o h53s)
   refine _ao (dB:=8) (curB:=8) hcurA (by omega) hA ⟨true,false,h62⟩ ?_
   intro lo hi hlo hhi hgap
   have hlo_hi:lo≤ 4:=by omega
   interval_cases lo
   · exact ⟨2,le_rfl,by omega,true,false,h62⟩
   · exact ⟨3,le_rfl,by omega,true,false,h53⟩
   · exact ⟨5,by omega,by omega,false,true,_f h53⟩

private lemma _bl {dA curA : ℕ} {bA cA:Multiset ℕ}
   (g1 g2 g3 g4 p12 p34 : ℕ) (hp12:p12≤ 1) (hp34:p34≤ 1) (hcurA:7≤ curA)
   (hA : ∀ qA : ℕ,2≤ qA→ qA≤ curA - 2 →
     ∃ hpp hqq:Bool,(qA≤ 3→ hpp=true)∧(curA - 3≤ qA→ hqq=true) ∧
       _b dA (curA - qA) qA bA cA hpp hqq true) :
   let g:=g1+g2+g3+g4+p12+p34;let dB:=12+4 * g
   ∀ q : ℕ,2≤ q→ q≤ curA+dB - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(curA+dB - 3≤ q→ hqq=true) ∧
       _b (dA+dB) (curA+dB - q) q
         (bA+{3+4 * g1+2 * p12,3+4 * g2+2 * p12,3+4 * g3+2 * p34,3+4 * g4+2 * p34})
         (cA+Multiset.replicate (6+2 * g) 2) hpp hqq true:=by
 intro g dB
 refine _ao hcurA (by dsimp only [dB,g];omega) hA ?_ ?_
 · rcases _aV g1 g2 g3 g4 p12 p34 hp12 hp34 2 (by omega) (by omega) (by omega) with ⟨hpp,hqq,_,_,hc⟩
   exact ⟨hpp,hqq,_a rfl rfl rfl rfl rfl hc⟩
 · intro lo hi hlo hhi hgap;set r2:=if lo % 2=0 then lo else lo+1
   have hr_lo:lo≤ r2:=by dsimp only [r2];split_ifs <;> omega
   have hr_hi:r2≤ hi:=by dsimp only [r2];split_ifs <;> omega
   have hr_ev:r2 % 2=0:=by dsimp only [r2];split_ifs <;> omega
   rcases _aV g1 g2 g3 g4 p12 p34 hp12 hp34 r2 (by omega)
       (by dsimp only [dB,g] at hhi;omega) hr_ev with ⟨hpp,hqq,_,_,hc⟩
   exact ⟨r2,hr_lo,hr_hi,hpp,hqq,_a rfl rfl rfl rfl rfl hc⟩

private lemma _aW {a b m r s h : ℕ}
   (ha5:5≤ a) (hb3:3≤ b) (ha_odd:a % 2=1) (hb_odd:b % 2=1)
   (hh1:1≤ h) (hpos:1≤ (h - 1)+s+m+r)
   (hsum:a+b=8+4 * (h - 1)+2 * s) :
   let d:=a+(b+m+r)+r;let k:=2+r+s+2 * h;let cur:=a+(b+m+r)+r - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q ({a,b+m+r}+Multiset.replicate r 1)
         (Multiset.replicate k 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d k cur q hqa hqb
 rcases _cd (d1:=(a - 5) / 2) (d2:=(b - 3) / 2) (g:=h - 1) (t:=s) (by omega) with
   ⟨g1,g2,g12,t1,t2,hg12,hgsum,hd1,hd2,htsum⟩
 rcases _c1 g1 g2 g12 t1 t2 m r hg12 (by omega) q hqa (by dsimp only [cur] at hqb;omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 exact ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [cur] at h0 ⊢;omega),
   _a (by dsimp only [d];omega) (by dsimp only [cur];omega) rfl
     (by rw [show 5+4 * g1+2 * g12+2 * t1=a by omega,
             show 3+4 * g2+2 * g12+2 * t2+m+r=b+m+r by omega])
     (by rw [show 4+2 * (g1+g2+g12)+(t1+t2)+r=k by dsimp only [k];omega]) hres⟩

private lemma _cF {a b m r s h : ℕ}
   (ha4:4≤ a) (hb4:4≤ b) (ha_ev:a % 2=0) (hb_ev:b % 2=0)
   (hh1:1≤ h) (hsm:1≤ s+m) (hsum:a+b=8+4 * (h - 1)+2 * s) :
   let d:=a+(b+m+r)+r;let k:=2+r+s+2 * h;let cur:=a+(b+m+r)+r - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q ({a,b+m+r}+Multiset.replicate r 1)
         (Multiset.replicate k 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d k cur q hqa hqb
 rcases _cd (d1:=(a - 4) / 2) (d2:=(b - 4) / 2) (g:=h - 1) (t:=s) (by omega) with
   ⟨g1,g2,g12,t1,t2,hg12,hgsum,hd1,hd2,htsum⟩
 rcases _cO g1 g2 g12 t1 t2 m r hg12 (by omega) q hqa (by dsimp only [cur] at hqb;omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 exact ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [cur] at h0 ⊢;omega),
   _a (by dsimp only [d];omega) (by dsimp only [cur];omega) rfl
     (by rw [show 4+4 * g1+2 * g12+2 * t1=a by omega,
             show 4+4 * g2+2 * g12+2 * t2+m+r=b+m+r by omega])
     (by rw [show 4+2 * (g1+g2+g12)+(t1+t2)+r=k by dsimp only [k];omega]) hres⟩

private lemma _c2 {o1 o2 o3 o4 s h : ℕ}
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1)
   (ho3:3≤ o3∧o3 % 2=1) (ho4:3≤ o4∧o4 % 2=1)
   (hh1:1≤ h) (hs1:1≤ s) (hsum:o1+o2+o3+o4=12+4 * (h - 1)+2 * s)
   {q : ℕ} (hqa:2≤ q) (hqb:q≤ o1+o2+o3+o4 - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(o1+o2+o3+o4 - s - 3≤ q→ hqq=true) ∧
     _b (o1+o2+o3+o4) (o1+o2+o3+o4 - s - q) q {o1,o2,o3,o4}
       (Multiset.replicate (4+s+2 * h) 2) hpp hqq true:=by
 rcases _ce (d1:=(o1 - 3) / 2) (d2:=(o2 - 3) / 2) (d3:=(o3 - 3) / 2) (d4:=(o4 - 3) / 2)
     (g:=h - 1) (t:=s) (by omega) with
   ⟨a1,a2,a3,a4,hperm,g1,g2,g3,g4,p12,p34,t1,t2,t3,t4,hp12,hp34,hgsum,
     ha1,ha2,ha3,ha4,htsum⟩
 rcases _bK g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 0 0 hp12 hp34 (by omega) q hqa
     (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 have hms:({3+2 * a1,3+2 * a2,3+2 * a3,3+2 * a4}:Multiset ℕ)={o1,o2,o3,o4}:=by
   have hm:=coe_eq_coe.mpr (hperm.map (fun x => 3+2 * x));simp only [map_cons,List.map_nil,_g,coe_nil] at hm
   rw [show 3+2 * ((o1 - 3) / 2)=o1 by omega,show 3+2 * ((o2 - 3) / 2)=o2 by omega,
       show 3+2 * ((o3 - 3) / 2)=o3 by omega,show 3+2 * ((o4 - 3) / 2)=o4 by omega] at hm
   simp only [insert_eq_cons,← singleton_add,add_zero] at hm ⊢;exact hm
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · simp only [add_zero,replicate_zero]
   rw [show 3+4 * g1+2 * p12+2 * t1=3+2 * a1 by omega,
       show 3+4 * g2+2 * p12+2 * t2=3+2 * a2 by omega,
       show 3+4 * g3+2 * p34+2 * t3=3+2 * a3 by omega,
       show 3+4 * g4+2 * p34+2 * t4=3+2 * a4 by omega]
   exact hms
 · simp only [add_zero,replicate_zero]
   rw [show 6+2 * (g1+g2+g3+g4+p12+p34)+(t1+t2+t3+t4)=4+s+2 * h by omega]

private lemma _bV {o1 o2 o3 o4 m r s h : ℕ}
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1)
   (ho3:3≤ o3∧o3 % 2=1) (ho4:3≤ o4∧o4 % 2=1)
   (h1m:o1 % 4=1) (h2m:o2 % 4=1) (h3m:o3 % 4=1)
   (hh1:1≤ h) (hsm:1≤ s+m) (hsum:o1+o2+o3+o4=12+4 * (h - 1)+2 * s)
   {q : ℕ} (hqa:2≤ q) (hqb:q≤ o1+o2+o3+(o4+m+r)+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(o1+o2+o3+(o4+m+r)+r - s - 3≤ q→ hqq=true) ∧
     _b (o1+o2+o3+(o4+m+r)+r) (o1+o2+o3+(o4+m+r)+r - s - q) q
       ({o1,o2,o3,o4+m+r}+Multiset.replicate r 1)
       (Multiset.replicate (4+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hd1:((o1 - 3) / 2) % 2=1:=by omega
 have hd2:((o2 - 3) / 2) % 2=1:=by omega
 have hd3:((o3 - 3) / 2) % 2=1:=by omega
 rcases _b8 (a1:=(o1 - 3) / 2) (a2:=(o2 - 3) / 2)
     (a3:=(o3 - 3) / 2) (a4:=(o4 - 3) / 2) (g:=h - 1) (t:=s)
     (by omega) (fun h0 => absurd h0 (by omega)) (fun h0 => absurd h0 (by omega))
     (fun h0 => absurd h0 (by omega)) (fun h0 => absurd h0 (by omega))
     (fun h0 => absurd h0 (by omega)) (fun h0 => absurd h0 (by omega)) with
   ⟨g1,g2,g3,g4,p12,p34,t1,t2,t3,t4,hp12,hp34,hgsum,ha1,ha2,ha3,ha4,htsum⟩
 rcases _bK g1 g2 g3 g4 p12 p34 t1 t2 t3 t4 m r hp12 hp34 (by omega) q hqa
     (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · rw [show 3+4 * g1+2 * p12+2 * t1=o1 by omega,
       show 3+4 * g2+2 * p12+2 * t2=o2 by omega,
       show 3+4 * g3+2 * p34+2 * t3=o3 by omega,
       show 3+4 * g4+2 * p34+2 * t4+m+r=o4+m+r by omega]
 · rw [show 6+2 * (g1+g2+g3+g4+p12+p34)+(t1+t2+t3+t4)+r=4+r+s+2 * h by omega]

private lemma _cn {o1 o2 o3 o4 m r s h : ℕ}
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1)
   (ho3:3≤ o3∧o3 % 2=1) (ho4:3≤ o4∧o4 % 2=1)
   (hh1:1≤ h) (hsm:1≤ s+m) (hsum:o1+o2+o3+o4=12+4 * (h - 1)+2 * s)
   (hmr_ok:m+r=0∨(o1 % 4=1∧o2 % 4=1∧o3 % 4=1)) :
   let d:=o1+o2+o3+(o4+m+r)+r;let k:=4+r+s+2 * h;let cur:=o1+o2+o3+(o4+m+r)+r - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q ({o1,o2,o3,o4+m+r}+Multiset.replicate r 1)
         (Multiset.replicate k 2+Multiset.replicate m 1) hpp hqq true:=by
 intro d k cur q hqa hqb;rcases hmr_ok with hmr0 | ⟨h1m,h2m,h3m⟩
 · have hm0:m=0:=by omega
   have hr0:r=0:=by omega
   subst hm0 hr0
   rcases _c2 ho1 ho2 ho3 ho4 hh1 (by omega) hsum hqa
       (by dsimp only [cur] at hqb;omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
   exact ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [cur] at h0;omega),
     _a (by dsimp only [d];omega) (by dsimp only [cur];omega) rfl
       (by simp) (by dsimp only [k];simp) hres⟩
 · exact _bV ho1 ho2 ho3 ho4 h1m h2m h3m hh1 hsm hsum hqa hqb

private lemma _bU {o1 o2 o3 o4 h : ℕ}
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1)
   (ho3:3≤ o3∧o3 % 2=1) (ho4:3≤ o4∧o4 % 2=1)
   (hh1:1≤ h) (hsum:o1+o2+o3+o4=12+4 * (h - 1)) :
   let d:=o1+o2+o3+o4
   ∀ q0 : ℕ,2≤ q0→ q0≤ d - 2→ q0 % 2=0 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=d - 2→ hqq=true) ∧
       _b d (d - q0) q0 {o1,o2,o3,o4} (Multiset.replicate (4+2 * h) 2) hpp hqq true:=by
 intro d q0 hqa hqb hqev
 rcases _ce (d1:=(o1 - 3) / 2) (d2:=(o2 - 3) / 2) (d3:=(o3 - 3) / 2) (d4:=(o4 - 3) / 2)
     (g:=h - 1) (t:=0) (by omega) with
   ⟨a1,a2,a3,a4,hperm,g1,g2,g3,g4,p12,p34,t1,t2,t3,t4,hp12,hp34,hgsum,
     ha1,ha2,ha3,ha4,htsum⟩
 rcases _aV g1 g2 g3 g4 p12 p34 hp12 hp34 q0 hqa (by dsimp only [d] at hqb;omega) hqev with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 have hms:({3+2 * a1,3+2 * a2,3+2 * a3,3+2 * a4}:Multiset ℕ)={o1,o2,o3,o4}:=by
   have hm:=coe_eq_coe.mpr (hperm.map (fun x => 3+2 * x));simp only [map_cons,List.map_nil,_g,coe_nil] at hm
   rw [show 3+2 * ((o1 - 3) / 2)=o1 by omega,show 3+2 * ((o2 - 3) / 2)=o2 by omega,
       show 3+2 * ((o3 - 3) / 2)=o3 by omega,show 3+2 * ((o4 - 3) / 2)=o4 by omega] at hm
   simp only [insert_eq_cons,← singleton_add,add_zero] at hm ⊢;exact hm
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [d] at h0 ⊢;omega),
   _a (by dsimp only [d];omega) (by dsimp only [d];omega) rfl ?_ ?_ hres⟩
 · rw [show 3+4 * g1+2 * p12=3+2 * a1 by omega,
       show 3+4 * g2+2 * p12=3+2 * a2 by omega,
       show 3+4 * g3+2 * p34=3+2 * a3 by omega,
       show 3+4 * g4+2 * p34=3+2 * a4 by omega]
   exact hms
 · rw [show 6+2 * (g1+g2+g3+g4+p12+p34)=4+2 * h by omega]

private lemma _bI {x s h mr : ℕ} (hs1:1≤ s) (hh2:2≤ h) (hx3:3≤ x)
   (hno : ∀ u g0 : ℕ,1≤ u→ u≤ s→ g0≤ h - 1→ 2 * u+4 * g0≤ x→ ¬ x≤ 2 * u+4 * g0+mr)
   (hstep:(2 * (s - 1)+mr≥ 3∧1≤ mr∧x < 4 * h+2 * s+mr - 3) ∨
     (mr=0∧2≤ s∧x % 2=0∧x < 4 * h+2 * s - 2)):False:=by
 set g0:=min (h - 1) ((x - 2) / 4);set v:=min (s - 1) ((x - 2 - 4 * g0) / 2)
 have hg0:g0≤ h - 1∧4 * g0≤ x - 2:=by dsimp only [g0];omega
 have hv:v≤ s - 1∧2 * v≤ x - 2 - 4 * g0:=by dsimp only [v];omega
 have hlow:2 * (v+1)+4 * g0≤ x:=by omega
 have hup:x≤ 2 * (v+1)+4 * g0+mr:=by
   by_cases hv_top:v=s - 1
   · by_cases hg_top:g0=h - 1
     · rcases hstep with h1 | h2 <;> omega
     · have hg_rem:x - 2 - 4 * g0≤ 3:=by dsimp only [g0] at hg_top;omega
       rcases hstep with h1 | h2 <;> omega
   · have hv_rem:x - 2 - 4 * g0 - 2 * v≤ 1:=by dsimp only [v] at hv_top;omega
     rcases hstep with h1 | h2 <;> omega
 exact hno (v+1) g0 (by omega) (by omega) hg0.1 hlow hup

private lemma _cC {x s h mr : ℕ} (hs1:1≤ s) (hh2:2≤ h) (hx2:2≤ x)
   (hno : ∀ u g0 : ℕ,1≤ u→ u≤ s→ g0≤ h - 1→ 2 * u+4 * g0≤ x→ ¬ x≤ 2 * u+4 * g0+mr) :
   3≤ x∧mr+3≤ x ∧
   (2 * (s - 1)+mr≥ 3∧1≤ mr→ 4 * h+2 * s+mr - 3≤ x) ∧
   (mr=0∧2≤ s∧x % 2=0→ 4 * h+2 * s - 2≤ x) ∧
   (x % 4=2→ 4 * h+2≤ x) ∧
   (mr=2∧s=1→ 4 * h+1≤ x∨x % 4=1) ∧
   (mr=1∧s=1→ 4 * h≤ x∨x % 4=0∨x % 4=1):=by
 have hx3:3≤ x:=by
   by_contra hlt;exact hno 1 0 le_rfl hs1 (Nat.zero_le _) (by omega) (by omega)
 have hxmr:mr+3≤ x:=by
   by_contra hlt;exact hno 1 0 le_rfl hs1 (Nat.zero_le _) (by omega) (by omega)
 refine ⟨hx3,hxmr,?_,?_,?_,?_,?_⟩
 · rintro ⟨hbig,hmr1⟩
   by_contra hlt;push Not at hlt
   exact _bI hs1 hh2 hx3 hno (Or.inl ⟨hbig,hmr1,hlt⟩)
 · rintro ⟨hmr0,hs2,hxev⟩
   by_contra hlt;push Not at hlt
   exact _bI hs1 hh2 hx3 hno (Or.inr ⟨hmr0,hs2,hxev,hlt⟩)
 · intro hxmod
   by_contra hlt;push Not at hlt
   exact hno 1 ((x - 2) / 4) le_rfl hs1 (by omega) (by omega) (by omega)
 · rintro ⟨hmr2,hs1'⟩
   by_contra hnot;push Not at hnot
   exact hno 1 ((x - 2) / 4) le_rfl hs1 (by omega) (by omega) (by omega)
 · rintro ⟨hmr1,hs1'⟩
   by_contra hnot;push Not at hnot
   exact hno 1 ((x - 2) / 4) le_rfl hs1 (by omega) (by omega) (by omega)

private lemma _cY (L:List ℕ) (hL : ∀ x ∈ L,3≤ x) :
   ∃ e0s e2s o1s o3s:List ℕ,
     List.Perm (e0s ++ e2s ++ o1s ++ o3s) L ∧
     e0s.Pairwise (· ≤ ·)∧(∀ x ∈ e0s,6≤ x∧x % 4=2) ∧
     e2s.Pairwise (· ≤ ·)∧(∀ x ∈ e2s,4≤ x∧x % 4=0) ∧
     o1s.Pairwise (· ≤ ·)∧(∀ x ∈ o1s,3≤ x∧x % 4=3) ∧
     o3s.Pairwise (· ≤ ·)∧(∀ x ∈ o3s,5≤ x∧x % 4=1):=by
 let f0:=L.filter (fun x => decide (x % 4=2));let f2:=L.filter (fun x => decide (x % 4=0));let f1:=L.filter (fun x => decide (x % 4=3));let f3:=L.filter (fun x => decide (x % 4=1))
 let e0s:=(f0:Multiset ℕ).sort (· ≤ ·)
 let e2s:=(f2:Multiset ℕ).sort (· ≤ ·)
 let o1s:=(f1:Multiset ℕ).sort (· ≤ ·)
 let o3s:=(f3:Multiset ℕ).sort (· ≤ ·)
 have hpe0:List.Perm e0s f0:=coe_eq_coe.mp (sort_eq (f0:Multiset ℕ) (· ≤ ·))
 have hpe2:List.Perm e2s f2:=coe_eq_coe.mp (sort_eq (f2:Multiset ℕ) (· ≤ ·))
 have hpo1:List.Perm o1s f1:=coe_eq_coe.mp (sort_eq (f1:Multiset ℕ) (· ≤ ·))
 have hpo3:List.Perm o3s f3:=coe_eq_coe.mp (sort_eq (f3:Multiset ℕ) (· ≤ ·))
 have hperm_f:List.Perm (f0 ++ f2 ++ f1 ++ f3) L:=by
   rw [List.perm_iff_count];intro a;simp only [f0,f2,f1,f3,List.count_append,_bM]
   by_cases h0:a % 4=2
   · simp [h0]
   · by_cases h2:a % 4=0
     · simp [h2]
     · by_cases h1:a % 4=3
       · simp [h1]
       · have h3:a % 4=1:=by omega
         simp [h3]
 have hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) L :=
   (((hpe0.append hpe2).append hpo1).append hpo3).trans hperm_f
 refine ⟨e0s,e2s,o1s,o3s,hperm,
   pairwise_sort _ _,fun x hx => ?_,
   pairwise_sort _ _,fun x hx => ?_,
   pairwise_sort _ _,fun x hx => ?_,
   pairwise_sort _ _,fun x hx => ?_⟩
 · have hm:=List.mem_filter.mp (hpe0.subset hx);have:=hL x hm.1;simp at hm;omega
 · have hm:=List.mem_filter.mp (hpe2.subset hx);have:=hL x hm.1;simp at hm;omega
 · have hm:=List.mem_filter.mp (hpo1.subset hx);have:=hL x hm.1;simp at hm;omega
 · have hm:=List.mem_filter.mp (hpo3.subset hx);have:=hL x hm.1;simp at hm;omega

private lemma _v {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,c≤ x) :
   c * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   have ha:=h a mem_cons_self;have ht:=ih (fun x hx => h x (mem_cons_of_mem _ hx));simp only [length_cons,sum_cons,Nat.mul_succ];omega

private lemma _ab :
   ∀ {l₁ l₂ : List ℕ},List.Perm l₁ l₂ → l₁.Pairwise (· ≤ ·)→ l₂.Pairwise (· ≤ ·)→ l₁ = l₂
 | [],[],_,_,_ => rfl
 | [],_ :: _,hp,_,_ => by simp at hp
 | _ :: _,[],hp,_,_ => by simp at hp
 | a :: t₁,b :: t₂,hp,h₁,h₂ => by
   have hab:a≤ b:=by
     rcases mem_cons.mp (hp.symm.subset mem_cons_self) with rfl | hmem
     · exact le_rfl
     · exact (pairwise_cons.mp h₁).1 b hmem
   have hba:b≤ a:=by
     rcases mem_cons.mp (hp.subset mem_cons_self) with rfl | hmem
     · exact le_rfl
     · exact (pairwise_cons.mp h₂).1 a hmem
   have heq:a=b:=le_antisymm hab hba;subst heq;rw [_ab hp.cons_inv (pairwise_cons.mp h₁).2 (pairwise_cons.mp h₂).2]

private lemma _b7 (L:List ℕ) (r : ℕ) (h : ∀ x ∈ L,x % 4=r) :
   L.sum % 4=(r * L.length) % 4:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   have ha:=h a mem_cons_self;have ht:=ih (fun x hx => h x (mem_cons_of_mem _ hx));simp only [sum_cons,length_cons]
   have hm:(r * (t.length+1))=r+r * t.length:=by ring
   rw [hm];omega

private lemma _aN {B2:List ℕ} {b1 m r s h q : ℕ}
   (hperm:List.Perm [b1] B2) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen:B2.length=1:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=b1:=by have:=hperm.sum_eq;simpa using this.symm
 have hb_eq:(B2:Multiset ℕ)={b1}:=(coe_eq_coe.mpr hperm).symm
 rcases _bq (h - 1) s m r q hqa (by omega) with ⟨hpp,hqq,_,_,hp3,hq3,hres⟩
 refine ⟨hpp,hqq,hp3 (by omega),fun h0 => hq3 (by omega) (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · rw [hb_eq,show 6+4 * (h - 1)+2 * s+m+r=b1 by omega];rfl
 · congr 1;congr 1;omega

private lemma _bm {B2:List ℕ} {b1 b2 m r s h q : ℕ}
   (hperm:List.Perm [b1,b2] B2) (hb1_ge:m+r+3≤ b1) (hb2_ge:m+r+3≤ b2)
   (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen:B2.length=2:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=b1+b2:=by have:=hperm.sum_eq;simpa using this.symm
 have hb_ms:(B2:Multiset ℕ)={b1,b2}:=(coe_eq_coe.mpr hperm).symm;set a:=b1 - (m+r)
 have ha3:3≤ a:=by dsimp only [a];omega
 have hsum_ab:a+b2=8+4 * (h - 1)+2 * s:=by dsimp only [a];omega
 by_cases hpar:a % 2=1
 · have hb2_odd:b2 % 2=1:=by omega
   by_cases hb2_5:5≤ b2
   · rcases _aW (a:=b2) (b:=a) (m:=m) (r:=r) (s:=s) (h:=h)
         hb2_5 ha3 hb2_odd hpar (by omega) (by omega) (by omega) q hqa (by omega) with
       ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
       _a (by omega) (by omega) rfl ?_ ?_ hres⟩
     · rw [hb_ms,show a+m+r=b1 by dsimp only [a];omega]
       simp only [insert_eq_cons,← singleton_add];ac_rfl
     · congr 1;congr 1;omega
   · have hb2_3:b2=3:=by omega
     have hmr0:m+r=0:=by omega
     have hm0:m=0:=by omega
     have hr0:r=0:=by omega
     subst hm0 hr0
     rcases _aW (a:=b1) (b:=3) (m:=0) (r:=0) (s:=s) (h:=h)
         (by omega) le_rfl (by dsimp only [a] at hpar;omega) rfl (by omega) (by omega)
         (by omega) q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
       _a (by omega) (by omega) rfl ?_ ?_ hres⟩
     · rw [hb_ms,hb2_3]
     · congr 1;congr 1;omega
 · have hb2_ev:b2 % 2=0:=by omega
   rcases _cF (a:=b2) (b:=a) (m:=m) (r:=r) (s:=s) (h:=h)
       (by omega) (by omega) hb2_ev (by omega) (by omega) (by omega) (by omega) q hqa (by omega) with
     ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
     _a (by omega) (by omega) rfl ?_ ?_ hres⟩
   · rw [hb_ms,show a+m+r=b1 by dsimp only [a];omega]
     simp only [insert_eq_cons,← singleton_add];ac_rfl
   · congr 1;congr 1;omega

private lemma _cf {B2:List ℕ} {b1 s h q : ℕ}
   (hperm:List.Perm [b1,3,3] B2) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+0+0+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+0 - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+0 - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+0) (B2.sum+0 - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate 0 1)
       (Multiset.replicate (B2.length+0+s+2 * h) 2+Multiset.replicate 0 1) hpp hqq true:=by
 have hlen:B2.length=3:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=b1+6:=by have:=hperm.sum_eq;simp at this;omega
 have hb_ms:(B2:Multiset ℕ)={b1,3,3}:=(coe_eq_coe.mpr hperm).symm
 have hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ (6+4 * (h - 1)+(s - 1)) - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=(6+4 * (h - 1)+(s - 1)) - 2→ hqq=true) ∧
       _b (6+4 * (h - 1)+2 * (s - 1)) ((6+4 * (h - 1)+(s - 1)) - q0) q0
         {b1} (Multiset.replicate (3+2 * (h - 1)+(s - 1)) 2) hpp hqq true:=by
   intro q0 h1 h2
   rcases _bq (h - 1) (s - 1) 0 0 q0 h1 (by omega) with ⟨hpp,hqq,hp1,hp2,_,_,hres⟩
   refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
     _a (by omega) (by omega) rfl ?_ ?_ hres⟩
   · simp only [add_zero,replicate_zero,show 6+4 * (h - 1)+2 * (s - 1)=b1 by omega];rfl
   · simp
 rcases _aU (by omega) hbase q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · rw [hb_ms];simp only [replicate_zero,add_zero,insert_eq_cons,← singleton_add]
 · simp only [replicate_zero,add_zero,← replicate_add];congr 1;omega

private lemma _aB {B2:List ℕ} {e o1 o2 m r h q : ℕ}
   (hperm:List.Perm [e,o1,o2] B2) (he4:4≤ e) (hemod:e % 4=0)
   (_hg0_le:(e - 4) / 4≤ h - 1)
   (ho1:5≤ o1∧o1 % 2=1) (ho2_ge:m+r+3≤ o2) (ho2_odd:(o2 - (m+r)) % 2=1)
   (hh2:2≤ h) (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen:B2.length=3:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=e+o1+o2:=by have:=hperm.sum_eq;simp at this;omega
 have hb_ms:(B2:Multiset ℕ)={e,o1,o2}:=(coe_eq_coe.mpr hperm).symm;set g0:=(e - 4) / 4;set h':=h - g0
 have he_eq:4+4 * g0=e:=by dsimp only [g0];omega
 set o2r:=o2 - (m+r)
 have hsum_oo:o1+o2r=8+4 * (h' - 1):=by dsimp only [h',g0,o2r];omega
 by_cases hbase53:h'=1∧m+r=0
 · have hm0:m=0:=by omega
   have hr0:r=0:=by omega
   subst hm0 hr0
   have ho1_5:o1=5:=by omega
   have ho2_3:o2=3:=by dsimp only [o2r] at hsum_oo;omega
   rcases _bu g0 q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
     _a (by omega) (by omega) rfl ?_ ?_ hres⟩
   · rw [hb_ms,ho1_5,ho2_3,he_eq];simp only [replicate_zero,add_zero,insert_eq_cons,← singleton_add];ac_rfl
   · simp only [replicate_zero,add_zero];congr 1;dsimp only [h',g0] at hbase53 ⊢;omega
 · have hbase : ∀ q0 : ℕ,2≤ q0→ q0≤ (o1+o2+r) - 2 →
       ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=(o1+o2+r) - 2→ hqq=true) ∧
         _b (o1+o2+r) ((o1+o2+r) - q0) q0
           ({o1,o2}+Multiset.replicate r 1)
           (Multiset.replicate (2+r+2 * h') 2+Multiset.replicate m 1) hpp hqq true:=by
     intro q0 h1 h2
     rcases _aW (a:=o1) (b:=o2r) (m:=m) (r:=r) (s:=0) (h:=h')
         ho1.1 (by dsimp only [o2r];omega) ho1.2 ho2_odd (by dsimp only [h'];omega)
         (by omega) (by omega) q0 h1 (by dsimp only [o2r];omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
     refine ⟨hpp,hqq,fun h0 => hp1 (by omega),fun h0 => hp2 (by dsimp only [o2r] at h0 ⊢;omega),
       _a (by dsimp only [o2r];omega) (by dsimp only [o2r];omega) rfl ?_ ?_ hres⟩
     · rw [show o2r+m+r=o2 by dsimp only [o2r];omega]
     · rfl
   rcases _b4 (u:=2) (g0:=g0) (m0:=0) (r0:=0) (by omega)
       (Or.inl (by omega)) hbase q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
   refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
     _a (by omega) (by omega) rfl ?_ ?_ hres⟩
   · rw [hb_ms,show 2 * 2+4 * g0+0+0=e by omega]
     simp only [replicate_zero,insert_eq_cons,← singleton_add];ac_rfl
   · have hk:(2+r+2 * h')+(2+2 * g0+0)=B2.length+r+1+2 * h:=by dsimp only [h',g0];omega
     simp only [replicate_zero,add_zero]
     conv_rhs => rw [← hk]
     simp only [replicate_add];ac_rfl

private lemma _cZ {B2:List ℕ} {e1 e2 h q : ℕ}
   (hperm:List.Perm [e1,e2,3,3] B2) (he1:4≤ e1∧e1 % 4=0) (he2:4≤ e2∧e2 % 4=0)
   (hh2:2≤ h) (hex:B2.sum=2 * B2.length+0+0+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+0 - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+0 - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+0) (B2.sum+0 - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate 0 1)
       (Multiset.replicate (B2.length+0+1+2 * h) 2+Multiset.replicate 0 1) hpp hqq true:=by
 have hlen:B2.length=4:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=e1+e2+6:=by have:=hperm.sum_eq;simp at this;omega
 have hb_ms:(B2:Multiset ℕ)={e1,e2,3,3}:=(coe_eq_coe.mpr hperm).symm;set g1:=(e1 - 4) / 4;set g2:=(e2 - 4) / 4
 have hgsum:g1+g2=h - 1:=by dsimp only [g1,g2];omega
 rcases _bH (by omega) (by omega)
     (_bf g1 g2 0 (Nat.zero_le 1)) q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · rw [hb_ms,show 4+4 * g1+2 * 0=e1 by dsimp only [g1];omega,
       show 4+4 * g2+2 * 0=e2 by dsimp only [g2];omega]
   simp only [replicate_zero,add_zero,insert_eq_cons,← singleton_add];ac_rfl
 · simp only [replicate_zero,add_zero,← replicate_add];congr 1;omega

private lemma _b2 {B2:List ℕ} {o1 o2 o3 o4 m r s h q : ℕ}
   (hperm:List.Perm [o1,o2,o3,o4] B2)
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1) (ho3:3≤ o3∧o3 % 2=1)
   (ho4_ge:m+r+3≤ o4) (ho4_odd:(o4 - (m+r)) % 2=1)
   (hmr_ok:m+r=0∨(o1 % 4=1∧o2 % 4=1∧o3 % 4=1))
   (hs1:1≤ s) (hh2:2≤ h) (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen:B2.length=4:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=o1+o2+o3+o4:=by have:=hperm.sum_eq;simp at this;omega
 have hb_ms:(B2:Multiset ℕ)={o1,o2,o3,o4}:=(coe_eq_coe.mpr hperm).symm;set o4r:=o4 - (m+r)
 rcases _cn (o1:=o1) (o2:=o2) (o3:=o3) (o4:=o4r) (m:=m) (r:=r)
     (s:=s) (h:=h) ho1 ho2 ho3 ⟨by dsimp only [o4r];omega,ho4_odd⟩ (by omega) (by omega)
     (by dsimp only [o4r];omega) hmr_ok q hqa (by dsimp only [o4r];omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [o4r];omega),
   _a (by dsimp only [o4r];omega) (by dsimp only [o4r];omega) rfl ?_ ?_ hres⟩
 · rw [hb_ms,show o4r+m+r=o4 by dsimp only [o4r];omega]
 · congr 1;congr 1;omega

private lemma _bn {B2:List ℕ} {e o1 o2 o3 o4 m r h q : ℕ}
   (hperm:List.Perm [e,o1,o2,o3,o4] B2)
   (he_ge:4+m+r≤ e) (hemod:(e - (m+r)) % 4=0)
   (_hg0_le:(e - (m+r) - 4) / 4≤ h - 1)
   (ho1:3≤ o1∧o1 % 2=1) (ho2:3≤ o2∧o2 % 2=1)
   (ho3:3≤ o3∧o3 % 2=1) (ho4:3≤ o4∧o4 % 2=1)
   (hh2:2≤ h) (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen:B2.length=5:=by have:=hperm.length_eq;simpa using this.symm
 have hsum:B2.sum=e+o1+o2+o3+o4:=by have:=hperm.sum_eq;simp at this;omega
 have hb_ms:(B2:Multiset ℕ)={e,o1,o2,o3,o4}:=(coe_eq_coe.mpr hperm).symm;set g0:=(e - (m+r) - 4) / 4;set h':=h - g0
 have he_eq:4+4 * g0+m+r=e:=by dsimp only [g0];omega
 have hbase:=_bU ho1 ho2 ho3 ho4 (h:=h') (by dsimp only [h'];omega)
   (by dsimp only [h',g0];omega)
 rcases _bP (g0:=g0) (m0:=m) (r0:=r) (by omega) (by omega)
     hbase q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · rw [hb_ms,he_eq];simp only [insert_eq_cons,← singleton_add];ac_rfl
 · have hk:(4+2 * h')+(2+2 * g0+r)=B2.length+r+1+2 * h:=by dsimp only [h',g0];omega
   conv_rhs => rw [← hk]
   simp only [replicate_add];ac_rfl

private lemma _di {B2 e0s e2s o1s o3s:List ℕ} {m r h q : ℕ}
   (hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (_ho3_sort:o3s.Pairwise (· ≤ ·))
   (hbounds : ∀ x ∈ B2,5≤ x∧(4 * h+1≤ x∨x % 4=1))
   (hno_4o3 : ∀ a1 a2 a3 a4 rest,o3s=a1 :: a2 :: a3 :: a4 :: rest →
     h≤ 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4)
   (hmr2:m+r=2) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have h_ge5 : ∀ x ∈ B2,5≤ x:=fun x hx => (hbounds x hx).1
 match hne:e0s ++ e2s ++ o1s with
 | x :: nrest =>
   have hperm_n:List.Perm ((x :: nrest) ++ o3s) B2:=by rwa [hne] at hperm
   have hx_mem:x ∈ B2:=hperm_n.subset (by simp)
   have hx_not1:x % 4≠ 1:=by
     have hm:x ∈ e0s ++ e2s ++ o1s:=hne.symm ▸ mem_cons_self;simp only [mem_append] at hm;rcases hm with (h1 | h1) | h1
     · have:=(he0 x h1).2;omega
     · have:=(he2 x h1).2;omega
     · have:=(ho1 x h1).2;omega
   have hx_big:4 * h+1≤ x:=by
     rcases (hbounds x hx_mem).2 with h1 | h2
     · exact h1
     · exact absurd h2 hx_not1
   have hrest_ge5 : ∀ y ∈ nrest ++ o3s,5≤ y:=fun y hy =>
     h_ge5 y (hperm_n.subset (by simp only [cons_append,mem_cons];exact Or.inr hy))
   have hrest_sum:x+(nrest ++ o3s).sum=B2.sum:=by
     have:=hperm_n.sum_eq;simp only [cons_append,sum_cons] at this;exact this
   have hrest_len:1+(nrest ++ o3s).length=B2.length:=by
     have:=hperm_n.length_eq;simp only [cons_append,length_cons] at this;omega
   match hro:nrest ++ o3s with
   | [] =>
     have hp1:List.Perm [x] B2:=by
       rw [cons_append,hro] at hperm_n;exact hperm_n
     exact _aN hp1 le_rfl hh2 hex hqa hqb
   | [y] =>
     have hp2:List.Perm [x,y] B2:=by
       rw [cons_append,hro] at hperm_n;exact hperm_n
     exact _bm hp2 (by omega) (by have:=hrest_ge5 y (by rw [hro];simp);omega) le_rfl hh2 hex hqa hqb
   | y1 :: y2 :: yrest =>
     exfalso
     have hy1:=hrest_ge5 y1 (by rw [hro];simp)
     have hy2:=hrest_ge5 y2 (by rw [hro];simp)
     have hyr:=_v (L:=yrest) (c:=5) (fun z hz => hrest_ge5 z (by rw [hro];simp [hz]))
     rw [hro] at hrest_sum hrest_len;simp at hrest_sum hrest_len;omega
 | [] =>
   have hpo3:List.Perm o3s B2:=by rw [hne,List.nil_append] at hperm;exact hperm
   have hlen3:B2.length=o3s.length:=hpo3.length_eq.symm;have hsum3:B2.sum=o3s.sum:=hpo3.sum_eq.symm;have hmod:o3s.sum % 4=(1 * o3s.length) % 4:=_b7 o3s 1 (fun x hx => (ho3 x hx).2)
   have hlen_mod4:o3s.length % 4=0:=by omega
   match o3s with
   | [] => simp at hsum3 hlen3;omega
   | [_] => simp at hlen_mod4
   | [_,_] => simp at hlen_mod4
   | [_,_,_] => simp at hlen_mod4
   | [a1,a2,a3,a4] =>
     have ha1:=ho3 a1 mem_cons_self;have ha2:=ho3 a2 (mem_cons_of_mem _ mem_cons_self);have ha3:=ho3 a3 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self));have ha4:=ho3 a4 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
     exact _b2 hpo3 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
       (by omega) (by omega) (Or.inr ⟨ha1.2,ha2.2,ha3.2⟩) le_rfl hh2 hex hqa hqb
   | a1 :: a2 :: a3 :: a4 :: a5 :: arest =>
     exfalso
     have hge8:8≤ (a1 :: a2 :: a3 :: a4 :: a5 :: arest).length:=by simp at hlen_mod4 ⊢;omega
     have hno4:=hno_4o3 a1 a2 a3 a4 (a5 :: arest) rfl;have ha1:=ho3 a1 mem_cons_self
     have ha2:=ho3 a2 (by simp)
     have ha3:=ho3 a3 (by simp)
     have ha4:=ho3 a4 (by simp)
     have htail:=_v (L:=a5 :: arest) (c:=5) (fun z hz => (ho3 z (by simp [hz])).1)
     simp only [sum_cons,length_cons] at hsum3 hlen3 hge8 htail ⊢;omega

private lemma _cI {B2 e0s e2s o1s o3s brest:List ℕ} {x m r h q : ℕ}
   (hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (hperm_re:List.Perm ((x :: brest) ++ (e2s ++ o3s)) B2)
   (hbig:e0s ++ o1s=x :: brest)
   (he0 : ∀ z ∈ e0s,6≤ z∧z % 4=2) (he2 : ∀ z ∈ e2s,4≤ z∧z % 4=0)
   (ho1 : ∀ z ∈ o1s,3≤ z∧z % 4=3) (ho3 : ∀ z ∈ o3s,5≤ z∧z % 4=1)
   (he2_sort:e2s.Pairwise (· ≤ ·))
   (hbounds : ∀ z ∈ B2,4≤ z∧(4 * h≤ z∨z % 4=0∨z % 4=1))
   (hno_2e2 : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h≤ 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hmr1:m+r=1) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hx_mem:x ∈ B2:=hperm_re.subset (by simp)
 have hx_big:4 * h≤ x:=by
   have hm:x ∈ e0s ++ o1s:=hbig.symm ▸ mem_cons_self
   have h01:x % 4≠ 0∧x % 4≠ 1:=by
     rcases mem_append.mp hm with h1 | h2
     · have:=(he0 x h1).2;omega
     · have:=(ho1 x h2).2;omega
   rcases (hbounds x hx_mem).2 with h1 | h2 | h3
   · exact h1
   · exact absurd h2 h01.1
   · exact absurd h3 h01.2
 have hrest_ge4 : ∀ y ∈ brest ++ (e2s ++ o3s),4≤ y:=fun y hy =>
   (hbounds y (hperm_re.subset (by simp only [cons_append,mem_cons];exact Or.inr hy))).1
 have hrest_sum:x+(brest ++ (e2s ++ o3s)).sum=B2.sum:=by
   have:=hperm_re.sum_eq;simp only [cons_append,sum_cons] at this;exact this
 have hrest_len:1+(brest ++ (e2s ++ o3s)).length=B2.length:=by
   have:=hperm_re.length_eq;simp only [cons_append,length_cons] at this;omega
 match hro:brest ++ (e2s ++ o3s) with
 | [] =>
   have hp1:List.Perm [x] B2:=by rw [cons_append,hro] at hperm_re;exact hperm_re
   exact _aN hp1 le_rfl hh2 hex hqa hqb
 | [y] =>
   have hp2:List.Perm [x,y] B2:=by rw [cons_append,hro] at hperm_re;exact hperm_re
   exact _bm hp2 (by omega) (by have:=hrest_ge4 y (by rw [hro];simp);omega) le_rfl hh2 hex hqa hqb
 | [y1,y2] =>
   have hy1:=hrest_ge4 y1 (by rw [hro];simp)
   have hy2:=hrest_ge4 y2 (by rw [hro];simp)
   rw [hro] at hrest_sum hrest_len;simp at hrest_sum hrest_len
   have hhp:List.Perm [x,y1,y2] B2:=by rw [cons_append,hro] at hperm_re;exact hperm_re
   by_cases hy1_4:y1=4∧y2=4
   · exfalso
     have hcnt:e2s.count 4=B2.count 4:=by
       have hce:=hperm.count_eq (a:=4);simp only [List.count_append] at hce
       have c0:e0s.count 4=0:=List.count_eq_zero.mpr (fun hm => by have:=(he0 4 hm).1;omega)
       have c1:o1s.count 4=0:=List.count_eq_zero.mpr (fun hm => by have:=(ho1 4 hm).2;omega)
       have c3:o3s.count 4=0:=List.count_eq_zero.mpr (fun hm => by have:=(ho3 4 hm).2;omega)
       omega
     have hcB:2≤ B2.count 4:=by
       rw [← hhp.count_eq,hy1_4.1,hy1_4.2];simp only [List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte];omega
     match e2s with
     | [] => simp at hcnt;omega
     | [a] => have hle1:=List.count_le_length (a:=4) (l:=[a]);simp at hle1;omega
     | a1 :: a2 :: rest =>
       have hle:=hno_2e2 a1 a2 rest rfl
       have h41:a1=4:=by
         have h4m:4 ∈ a1 :: a2 :: rest:=List.count_pos_iff.mp (by omega)
         have h1:=(he2 a1 mem_cons_self).1;rcases mem_cons.mp h4m with rfl | htl
         · rfl
         · have:=(pairwise_cons.mp he2_sort).1 4 htl;omega
       have h42:a2=4:=by
         have hc2:2≤ (a1 :: a2 :: rest).count 4:=by omega
         rw [h41,List.count_cons_self] at hc2
         have h4m2:4 ∈ a2 :: rest:=List.count_pos_iff.mp (by omega)
         have h2:=(he2 a2 (by simp)).1
         rcases mem_cons.mp h4m2 with rfl | htl
         · rfl
         · have:=(pairwise_cons.mp (pairwise_cons.mp he2_sort).2).1 4 htl;omega
       omega
   · by_cases hy1e:y1=4
     · have hy2_5:y2=5:=by omega
       have hx_4h:x=4 * h:=by omega
       have hp3:List.Perm [y1,y2,x] B2 :=
         List.Perm.trans (coe_eq_coe.mp (by
           simp only [_g,coe_nil,← singleton_add];ac_rfl)) hhp
       exact _aB hp3 (by omega) (by omega) (by omega)
         ⟨by omega,by omega⟩ (by omega) (by omega) hh2 hex hqa hqb
     · have hy1_5:y1=5:=by omega
       have hy2_4:y2=4:=by omega
       have hx_4h:x=4 * h:=by omega
       have hp3:List.Perm [y2,y1,x] B2 :=
         List.Perm.trans (coe_eq_coe.mp (by
           simp only [_g,coe_nil,← singleton_add];ac_rfl)) hhp
       exact _aB hp3 (by omega) (by omega) (by omega)
         ⟨by omega,by omega⟩ (by omega) (by omega) hh2 hex hqa hqb
 | y1 :: y2 :: y3 :: yrest =>
   exfalso
   have hy1:=hrest_ge4 y1 (by rw [hro];simp)
   have hy2:=hrest_ge4 y2 (by rw [hro];simp)
   have hy3:=hrest_ge4 y3 (by rw [hro];simp)
   have hyr:=_v (L:=yrest) (c:=4) (fun z hz => hrest_ge4 z (by rw [hro];simp [hz]))
   rw [hro] at hrest_sum hrest_len;simp at hrest_sum hrest_len;omega

private lemma _cJ {B2 e2s o3s:List ℕ} {m r h q : ℕ}
   (hp_eo:List.Perm (e2s ++ o3s) B2)
   (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (he2_sort:e2s.Pairwise (· ≤ ·)) (ho3_sort:o3s.Pairwise (· ≤ ·))
   (hno_2e2 : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h≤ 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hno_4o3 : ∀ a1 a2 a3 a4 rest,o3s=a1 :: a2 :: a3 :: a4 :: rest →
     h≤ 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4)
   (hmr1:m+r=1) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hlen_eo:B2.length=e2s.length+o3s.length:=by have:=hp_eo.length_eq;simp at this;omega
 have hsum_eo:B2.sum=e2s.sum+o3s.sum:=by have:=hp_eo.sum_eq;simp at this;omega
 have hm_e2:=_b7 e2s 0 (fun x hx => (he2 x hx).2);have hm_o3:=_b7 o3s 1 (fun x hx => (ho3 x hx).2)
 match e2s with
 | e1 :: e2 :: erest =>
   have hno:=hno_2e2 e1 e2 erest rfl;have he1s:=he2 e1 mem_cons_self
   have he2s:=he2 e2 (by simp)
   have ho3_ge:=_v (L:=o3s) (c:=5) (fun z hz => (ho3 z hz).1);simp only [sum_cons,length_cons] at hsum_eo hlen_eo
   have her_nil:erest=[]:=by
     cases erest with
     | nil => rfl
     | cons a t =>
       have ha:=(he2 a (by simp)).1
       have ht:=_v (L:=t) (c:=4) (fun z hz => (he2 z (by simp [hz])).1)
       simp only [sum_cons,length_cons,zero_mul,Nat.zero_mod] at hsum_eo hlen_eo hm_e2;omega
   subst her_nil
   match o3s with
   | [] => simp at hsum_eo hlen_eo;omega
   | [o1] =>
     have ho1_5:o1=5:=by have:=(ho3 o1 mem_cons_self).1;simp at hsum_eo hlen_eo;omega
     have he12_le:e1≤ e2:=(pairwise_cons.mp he2_sort).1 e2 mem_cons_self
     have hp3:List.Perm [e1,o1,e2] B2 :=
       List.Perm.trans (List.Perm.cons e1 (List.Perm.swap e2 o1 [])) (by simpa using hp_eo)
     exact _aB hp3 he1s.1 he1s.2 (by simp at hsum_eo hlen_eo;omega)
       ⟨by omega,by omega⟩ (by omega) (by omega) hh2 hex hqa hqb
   | o1 :: o2 :: orest =>
     exfalso;have h1:=(ho3 o1 mem_cons_self).1
     have h2:=(ho3 o2 (by simp)).1
     have hr:=_v (L:=orest) (c:=5) (fun z hz => (ho3 z (by simp [hz])).1)
     simp at hsum_eo hlen_eo;omega
 | [e1] =>
   have he1s:=he2 e1 mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum_eo hlen_eo
   match o3s with
   | [] => simp at hsum_eo hlen_eo;omega
   | [o1] => simp at hsum_eo hlen_eo hm_o3;omega
   | [_,_] => simp at hsum_eo hlen_eo hm_o3;omega
   | [o1,o2,o3] =>
     have h1:=ho3 o1 mem_cons_self
     have h2:=ho3 o2 (by simp)
     have h3:=ho3 o3 (by simp)
     have hp4:List.Perm [o1,o2,o3,e1] B2 :=
       List.Perm.trans (coe_eq_coe.mp (by
         simp only [_g,coe_nil,← singleton_add];ac_rfl))
         (by simpa using hp_eo)
     exact _b2 hp4 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
       (by omega) (by omega) (Or.inr ⟨h1.2,h2.2,h3.2⟩) le_rfl hh2 hex hqa hqb
   | o1 :: o2 :: o3 :: o4 :: orest =>
     exfalso;have hno4:=hno_4o3 o1 o2 o3 o4 orest rfl;have h1:=ho3 o1 mem_cons_self
     have h2:=ho3 o2 (by simp)
     have h3:=ho3 o3 (by simp)
     have h4:=ho3 o4 (by simp)
     have htail:=_v (L:=orest) (c:=5) (fun z hz => (ho3 z (by simp [hz])).1)
     simp only [sum_cons,length_cons] at hsum_eo hlen_eo hm_o3 ⊢
     have hor_pos:1≤ orest.length:=by
       cases orest with
       | nil => simp at hsum_eo hlen_eo hm_o3;omega
       | cons _ _ => simp
     omega
 | [] =>
   simp only [sum_nil,length_nil,zero_add] at hsum_eo hlen_eo
   have hpo3:List.Perm o3s B2:=by simpa using hp_eo
   match o3s with
   | [] => simp at hsum_eo hlen_eo;omega
   | [o1] => exact _aN hpo3 le_rfl hh2 hex hqa hqb
   | [_,_] => simp at hsum_eo hlen_eo hm_o3;omega
   | [_,_,_] => simp at hsum_eo hlen_eo hm_o3;omega
   | [_,_,_,_] => simp at hsum_eo hlen_eo hm_o3;omega
   | o1 :: o2 :: o3 :: o4 :: o5 :: orest =>
     have hno4:=hno_4o3 o1 o2 o3 o4 (o5 :: orest) rfl;have h1:=ho3 o1 mem_cons_self
     have h2:=ho3 o2 (by simp)
     have h3:=ho3 o3 (by simp)
     have h4:=ho3 o4 (by simp)
     have h5:=ho3 o5 (by simp)
     have hp1:o1≤ o2:=(pairwise_cons.mp ho3_sort).1 o2 (by simp)
     have hp2:o2≤ o3:=(pairwise_cons.mp (pairwise_cons.mp ho3_sort).2).1 o3 (by simp)
     have hp3:o3≤ o4:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp ho3_sort).2).2).1 o4 (by simp)
     have hp4:o4≤ o5:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp ho3_sort).2).2).2).1 o5 (by simp)
     have htail:=_v (L:=orest) (c:=5) (fun z hz => (ho3 z (by simp [hz])).1)
     simp only [sum_cons,length_cons] at hsum_eo hlen_eo
     have hor_nil:orest=[]:=List.eq_nil_of_length_eq_zero (by omega)
     subst hor_nil;simp at hsum_eo hlen_eo
     have h5s:o1=5∧o2=5∧o3=5∧o4=5∧o5=5:=by omega
     exact _bn hpo3 (by omega) (by omega) (by omega)
       ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
       hh2 hex hqa hqb

private lemma _dh {B2 e0s e2s o1s o3s:List ℕ} {m r h q : ℕ}
   (hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (he2_sort:e2s.Pairwise (· ≤ ·)) (ho3_sort:o3s.Pairwise (· ≤ ·))
   (hbounds : ∀ x ∈ B2,4≤ x∧(4 * h≤ x∨x % 4=0∨x % 4=1))
   (hno_2e2 : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h≤ 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hno_4o3 : ∀ a1 a2 a3 a4 rest,o3s=a1 :: a2 :: a3 :: a4 :: rest →
     h≤ 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4)
   (hmr1:m+r=1) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+1+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 have hperm_re:List.Perm ((e0s ++ o1s) ++ (e2s ++ o3s)) B2:=by
   refine List.Perm.trans ?_ hperm
   have h1:List.Perm (e0s ++ (o1s ++ e2s) ++ o3s) (e0s ++ (e2s ++ o1s) ++ o3s) :=
     ((List.Perm.refl e0s).append List.perm_append_comm).append (List.Perm.refl o3s)
   simpa only [List.append_assoc] using h1
 match hb:e0s ++ o1s with
 | x :: brest =>
   rw [hb] at hperm_re;exact _cI hperm hperm_re hb he0 he2 ho1 ho3 he2_sort hbounds hno_2e2 hmr1 hh2 hex hqa hqb
 | [] =>
   rw [hb,List.nil_append] at hperm_re;exact _cJ hperm_re he2 ho3 he2_sort ho3_sort hno_2e2 hno_4o3 hmr1 hh2 hex hqa hqb

private lemma _av {b : ℕ} {bs os:List ℕ} {pref:List ℕ} {M : ℕ}
   (hsort:(b :: bs).Pairwise (· ≤ ·)) (hsub : ∀ z ∈ pref,z ∈ (b :: bs) ++ os)
   (hdisj : ∀ z ∈ os,z % 4≠ b % 4)
   (hmem : ∃ z ∈ pref,z % 4=b % 4∧z≤ M):b≤ M:=by
 rcases hmem with ⟨z,hz_p,hz_mod,hz_le⟩
 have hz_b:z ∈ b :: bs:=by
   rcases mem_append.mp (hsub z hz_p) with h1 | h2
   · exact h1
   · exact absurd hz_mod (hdisj z h2)
 have hbz:b≤ z:=by
   rcases mem_cons.mp hz_b with rfl | htl
   · exact le_rfl
   · exact (pairwise_cons.mp hsort).1 z htl
 exact le_trans hbz hz_le

private lemma _cm {odds o1s o3s:List ℕ} {a1 a2 a3 a4 : ℕ} {arest:List ℕ} {h : ℕ}
   (hodm:odds=a1 :: a2 :: a3 :: a4 :: arest)
   (hperm_od:List.Perm odds (o1s ++ o3s)) (hod_sort:odds.Pairwise (· ≤ ·))
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (ho1_sort:o1s.Pairwise (· ≤ ·)) (ho3_sort:o3s.Pairwise (· ≤ ·))
   (ha_odd:(3≤ a1∧a1 % 2=1)∧(3≤ a2∧a2 % 2=1)∧(3≤ a3∧a3 % 2=1)∧(3≤ a4∧a4 % 2=1))
   (hp:a1≤ a2∧a2≤ a3∧a3≤ a4)
   (hsum4_le:(a1 - 2)+(a2 - 2)+(a3 - 2)+(a4 - 2)≤ 4 * h - 4)
   (hno_53 : ∀ a b r1 r3,o3s=a :: r3→ o1s=b :: r1→ h≤ 1+(a - 5) / 4+(b - 3) / 4)
   (hno_4o1 : ∀ x1 x2 x3 x4 r1,o1s=x1 :: x2 :: x3 :: x4 :: r1 →
     h≤ 1+(x1 - 3) / 4+(x2 - 3) / 4+(x3 - 3) / 4+(x4 - 3) / 4)
   (hno_4o3 : ∀ x1 x2 x3 x4 r3,o3s=x1 :: x2 :: x3 :: x4 :: r3 →
     h≤ 3+(x1 - 5) / 4+(x2 - 5) / 4+(x3 - 5) / 4+(x4 - 5) / 4):False:=by
 have hfilt1:odds.filter (fun x => decide (x % 4=3))=o1s:=by
   have hp1:=hperm_od.filter (fun x => decide (x % 4=3));rw [List.filter_append] at hp1
   have h1f:o1s.filter (fun x => decide (x % 4=3))=o1s :=
     List.filter_eq_self.mpr (fun x hx => by simp [(ho1 x hx).2])
   have h3f:o3s.filter (fun x => decide (x % 4=3))=[] :=
     List.filter_eq_nil_iff.mpr (fun x hx => by have:=(ho3 x hx).2;simp;omega)
   rw [h1f,h3f,List.append_nil] at hp1;exact _ab hp1 (hod_sort.filter _) ho1_sort
 have hfilt3:odds.filter (fun x => decide (x % 4=1))=o3s:=by
   have hp3:=hperm_od.filter (fun x => decide (x % 4=1));rw [List.filter_append] at hp3
   have h1f:o1s.filter (fun x => decide (x % 4=1))=[] :=
     List.filter_eq_nil_iff.mpr (fun x hx => by have:=(ho1 x hx).2;simp;omega)
   have h3f:o3s.filter (fun x => decide (x % 4=1))=o3s :=
     List.filter_eq_self.mpr (fun x hx => by simp [(ho3 x hx).2])
   rw [h1f,h3f,List.nil_append] at hp3;exact _ab hp3 (hod_sort.filter _) ho3_sort
 by_cases h14:a1 % 4=3∧a2 % 4=3∧a3 % 4=3∧a4 % 4=3
 · rw [hodm] at hfilt1;simp only [List.filter_cons,h14.1,h14.2.1,h14.2.2.1,h14.2.2.2,decide_true,↓reduceIte] at hfilt1;have:=hno_4o1 a1 a2 a3 a4 _ hfilt1.symm;omega
 · by_cases h34:a1 % 4=1∧a2 % 4=1∧a3 % 4=1∧a4 % 4=1
   · rw [hodm] at hfilt3;simp only [List.filter_cons,h34.1,h34.2.1,h34.2.2.1,h34.2.2.2,decide_true,↓reduceIte] at hfilt3;have:=hno_4o3 a1 a2 a3 a4 _ hfilt3.symm;omega
   · cases o1s with
     | nil =>
       have hnone3 : ∀ z ∈ [a1,a2,a3,a4],z % 4≠ 3:=fun z hz => by
         have hm:z ∈ o3s:=by
           have hmem:z ∈ odds:=by
             rw [hodm];simp only [mem_cons,List.not_mem_nil,or_false] at hz
             rcases hz with rfl | rfl | rfl | rfl <;> simp
           simpa using hperm_od.subset hmem
         have:=(ho3 z hm).2;omega
       have h1:=hnone3 a1 (by simp);have h2:=hnone3 a2 (by simp)
       have h3:=hnone3 a3 (by simp);have h4:=hnone3 a4 (by simp)
       exact h34 ⟨by omega,by omega,by omega,by omega⟩
     | cons b1 r1 =>
       cases o3s with
       | nil =>
         have hnone1 : ∀ z ∈ [a1,a2,a3,a4],z % 4≠ 1:=fun z hz => by
           have hm:z ∈ b1 :: r1:=by
             have hmem:z ∈ odds:=by
               rw [hodm];simp only [mem_cons,List.not_mem_nil,or_false] at hz
               rcases hz with rfl | rfl | rfl | rfl <;> simp
             simpa using hperm_od.subset hmem
           have:=(ho1 z hm).2;omega
         have h1:=hnone1 a1 (by simp);have h2:=hnone1 a2 (by simp)
         have h3:=hnone1 a3 (by simp);have h4:=hnone1 a4 (by simp)
         exact h14 ⟨by omega,by omega,by omega,by omega⟩
       | cons c1 r3 =>
         have hno:=hno_53 c1 b1 r1 r3 rfl rfl;have hb1s:=ho1 b1 mem_cons_self;have hc1s:=ho3 c1 mem_cons_self
         have hsub1 : ∀ z ∈ [a1,a2,a3,a4],z ∈ (b1 :: r1) ++ (c1 :: r3):=fun z hz =>
           hperm_od.subset (by
             rw [hodm];simp only [mem_cons,List.not_mem_nil,or_false] at hz
             rcases hz with rfl | rfl | rfl | rfl <;> simp)
         have hsub3 : ∀ z ∈ [a1,a2,a3,a4],z ∈ (c1 :: r3) ++ (b1 :: r1):=fun z hz =>
           mem_append.mpr (mem_append.mp (hsub1 z hz)).symm
         have hb1_le4:b1≤ a4:=_av ho1_sort hsub1
           (fun z hz => by have:=(ho3 z hz).2;omega) (by
             by_cases h1:a1 % 4=3
             · exact ⟨a1,by simp,by omega,by omega⟩
             · by_cases h2:a2 % 4=3
               · exact ⟨a2,by simp,by omega,by omega⟩
               · by_cases h3:a3 % 4=3
                 · exact ⟨a3,by simp,by omega,by omega⟩
                 · exact ⟨a4,by simp,by omega,le_rfl⟩)
         have hc1_le4:c1≤ a4:=_av ho3_sort hsub3
           (fun z hz => by have:=(ho1 z hz).2;omega) (by
             by_cases h1:a1 % 4=1
             · exact ⟨a1,by simp,by omega,by omega⟩
             · by_cases h2:a2 % 4=1
               · exact ⟨a2,by simp,by omega,by omega⟩
               · by_cases h3:a3 % 4=1
                 · exact ⟨a3,by simp,by omega,by omega⟩
                 · exact ⟨a4,by simp,by omega,le_rfl⟩)
         have hbc_le:b1+c1≤ a3+a4:=by
           by_cases ha4_3:a4 % 4=3
           · have hc1_le3:c1≤ a3:=_av (pref:=[a1,a2,a3]) ho3_sort
               (fun z hz => hsub3 z (by
                 simp only [mem_cons,List.not_mem_nil,or_false] at hz
                 rcases hz with rfl | rfl | rfl <;> simp))
               (fun z hz => by have:=(ho1 z hz).2;omega) (by
                 by_cases h1:a1 % 4=1
                 · exact ⟨a1,by simp,by omega,by omega⟩
                 · by_cases h2:a2 % 4=1
                   · exact ⟨a2,by simp,by omega,by omega⟩
                   · exact ⟨a3,by simp,by omega,le_rfl⟩)
             omega
           · have hb1_le3:b1≤ a3:=_av (pref:=[a1,a2,a3]) ho1_sort
               (fun z hz => hsub1 z (by
                 simp only [mem_cons,List.not_mem_nil,or_false] at hz
                 rcases hz with rfl | rfl | rfl <;> simp))
               (fun z hz => by have:=(ho3 z hz).2;omega) (by
                 by_cases h1:a1 % 4=3
                 · exact ⟨a1,by simp,by omega,by omega⟩
                 · by_cases h2:a2 % 4=3
                   · exact ⟨a2,by simp,by omega,by omega⟩
                   · exact ⟨a3,by simp,by omega,le_rfl⟩)
             omega
         omega

private lemma _cH {B2 odds e0s e2s o1s o3s:List ℕ} {s h : ℕ}
   (hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (hperm_od:List.Perm odds (o1s ++ o3s)) (hod_sort:odds.Pairwise (· ≤ ·))
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (ho1_sort:o1s.Pairwise (· ≤ ·)) (ho3_sort:o3s.Pairwise (· ≤ ·))
   (hno_53 : ∀ a b r1 r3,o3s=a :: r3→ o1s=b :: r1→ h≤ 1+(a - 5) / 4+(b - 3) / 4)
   (hno_4o1 : ∀ a1 a2 a3 a4 r1,o1s=a1 :: a2 :: a3 :: a4 :: r1 →
     h≤ 1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4)
   (hno_4o3 : ∀ a1 a2 a3 a4 r3,o3s=a1 :: a2 :: a3 :: a4 :: r3 →
     h≤ 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4)
   (hno_33 : ∀ r,odds=3 :: 3 :: r→ ¬ 2≤ s)
   (hno_od53 : ∀ a b r,odds=a :: b :: r→ 5≤ b→ s≤ (b - 5) / 2+(a - 3) / 2)
   (hs1:1≤ s) (hh2:2≤ h) (hex:B2.sum=2 * B2.length+2 * s+4 * h) :
   odds.length≤ 4:=by
 have hsum_ge:odds.sum - 2 * odds.length≤ 2 * s+4 * h:=by
   have hlen:=hperm.length_eq;have hsum:=hperm.sum_eq;have hlo:=hperm_od.length_eq;have hso:=hperm_od.sum_eq
   have he0g:=_v (L:=e0s) (c:=2) (fun z hz => by have:=(he0 z hz).1;omega)
   have he2g:=_v (L:=e2s) (c:=2) (fun z hz => by have:=(he2 z hz).1;omega)
   simp at hlen hsum hlo hso;omega
 have hod_ge3 : ∀ x ∈ odds,3≤ x∧x % 2=1:=fun x hx => by
   rcases mem_append.mp (hperm_od.subset hx) with h1 | h2
   · have:=ho1 x h1;omega
   · have:=ho3 x h2;omega
 have h_od_even:odds.length % 2=0:=by
   have hlen:=hperm.length_eq;have hsum:=hperm.sum_eq;have hlo:=hperm_od.length_eq;have hso:=hperm_od.sum_eq
   have hm0:=_a8 e0s (fun x hx => by have:=(he0 x hx).2;omega)
   have hm2:=_a8 e2s (fun x hx => by have:=(he2 x hx).2;omega)
   have hmo:=_an odds (fun x hx => (hod_ge3 x hx).2);simp at hlen hsum hlo hso;omega
 by_contra hgt;push Not at hgt
 match odds with
 | [] => simp at hgt
 | [_] => simp at hgt
 | [_,_] => simp at hgt
 | [_,_,_] => simp at hgt
 | [_,_,_,_] => simp at hgt
 | [_,_,_,_,_] => simp at h_od_even
 | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: arest =>
   have ha1:=hod_ge3 a1 mem_cons_self
   have ha2:=hod_ge3 a2 (by simp)
   have ha3:=hod_ge3 a3 (by simp)
   have ha4:=hod_ge3 a4 (by simp)
   have ha5:=hod_ge3 a5 (by simp)
   have ha6:=hod_ge3 a6 (by simp)
   have hp12:a1≤ a2:=(pairwise_cons.mp hod_sort).1 a2 (by simp)
   have hp23:a2≤ a3:=(pairwise_cons.mp (pairwise_cons.mp hod_sort).2).1 a3 (by simp)
   have hp34:a3≤ a4:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_sort).2).2).1 a4 (by simp)
   have hp45:a4≤ a5:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_sort).2).2).2).1 a5 (by simp)
   have hp56:a5≤ a6:=(pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp (pairwise_cons.mp hod_sort).2).2).2).2).1 a6 (by simp)
   have har_ge:=_v (L:=arest) (c:=3) (fun z hz => (hod_ge3 z (by simp [hz])).1)
   simp only [sum_cons,length_cons] at hsum_ge
   by_cases ha2_5:5≤ a2
   · have hbig12:=hno_od53 a1 a2 (a3 :: a4 :: a5 :: a6 :: arest) rfl ha2_5
     have hsum4_le:(a1 - 2)+(a2 - 2)+(a3 - 2)+(a4 - 2)≤ 4 * h - 4:=by omega
     exact _cm rfl hperm_od hod_sort ho1 ho3 ho1_sort ho3_sort
       ⟨ha1,ha2,ha3,ha4⟩ ⟨hp12,hp23,hp34⟩ hsum4_le hno_53 hno_4o1 hno_4o3
   · have ha1_3:a1=3:=by omega
     have ha2_3:a2=3:=by omega
     subst ha1_3 ha2_3
     have hs_eq1:s=1:=by
       have:=hno_33 (a3 :: a4 :: a5 :: a6 :: arest) rfl;omega
     cases o3s with
     | cons c1 r3 =>
       have h3_in:3 ∈ o1s:=by
         have hm:3 ∈ o1s ++ (c1 :: r3):=hperm_od.subset mem_cons_self;rcases mem_append.mp hm with h1 | h2
         · exact h1
         · have:=(ho3 3 h2).1;omega
       cases o1s with
       | nil => simp at h3_in
       | cons b1 r1 =>
         have hb1_3:b1=3:=by
           have h1:=(ho1 b1 mem_cons_self).1;rcases mem_cons.mp h3_in with rfl | htl
           · rfl
           · have:=(pairwise_cons.mp ho1_sort).1 3 htl;omega
         have hno:=hno_53 c1 b1 r1 r3 rfl rfl;have hc1s:=ho3 c1 mem_cons_self;let L0:List ℕ := 3 :: 3 :: a3 :: a4 :: a5 :: a6 :: arest
         have hc1_in:c1 ∈ L0:=hperm_od.symm.subset (by simp)
         have hpe:=List.perm_cons_erase hc1_in
         have hlen_e:(L0.erase c1).length+1=L0.length:=by
           have:=hpe.symm.length_eq;rw [length_cons] at this;exact this
         have hsum_e:c1+(L0.erase c1).sum=L0.sum:=by
           have:=hpe.symm.sum_eq;rw [sum_cons] at this;exact this
         have he_ge:=_v (L:=L0.erase c1) (c:=3)
           (fun z hz => (hod_ge3 z (List.mem_of_mem_erase hz)).1)
         dsimp only [L0] at hlen_e hsum_e he_ge;simp only [length_cons,sum_cons] at hlen_e hsum_e;omega
     | nil =>
       have heq_o1:(3 :: 3 :: a3 :: a4 :: a5 :: a6 :: arest)=o1s :=
         _ab (by simpa using hperm_od) hod_sort ho1_sort
       have hno4:=hno_4o1 3 3 a3 a4 (a5 :: a6 :: arest) heq_o1.symm
       have hm3:=(ho1 a3 (by rw [← heq_o1];simp)).2
       have hm4:=(ho1 a4 (by rw [← heq_o1];simp)).2
       omega

private lemma _d3 {B2 odds e0s e2s o1s o3s:List ℕ} {s h q : ℕ}
   (hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2)
   (hperm_od:List.Perm odds (o1s ++ o3s)) (hod_sort:odds.Pairwise (· ≤ ·))
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (hod_s : ∀ x ∈ odds,3≤ x∧x % 2=1) (hev_s : ∀ x ∈ e0s ++ e2s,4≤ x∧x % 2=0)
   (hev_big : ∀ x ∈ e0s ++ e2s,4 * h+2 * s - 2≤ x)
   (hno_53 : ∀ a b r1 r3,o3s=a :: r3→ o1s=b :: r1→ h≤ 1+(a - 5) / 4+(b - 3) / 4)
   (hno_4o1 : ∀ a1 a2 a3 a4 r1,o1s=a1 :: a2 :: a3 :: a4 :: r1 →
     h≤ 1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4)
   (hod_le4:odds.length≤ 4) (h_od_even:odds.length % 2=0)
   (hs2:2≤ s) (hh2:2≤ h) (hex:B2.sum=2 * B2.length+0+0+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+0 - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+0 - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+0) (B2.sum+0 - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate 0 1)
       (Multiset.replicate (B2.length+0+s+2 * h) 2+Multiset.replicate 0 1) hpp hqq true:=by
 have hlen:B2.length=(e0s ++ e2s).length+odds.length:=by
   have:=hperm_eo.length_eq;rw [List.length_append] at this;exact this.symm
 have hsum:B2.sum=(e0s ++ e2s).sum+odds.sum:=by
   have:=hperm_eo.sum_eq;rw [List.sum_append] at this;exact this.symm
 match hevm:e0s ++ e2s with
 | [] =>
   have hp_od:List.Perm odds B2:=by rw [hevm,List.nil_append] at hperm_eo;exact hperm_eo
   rw [hevm] at hlen hsum;simp at hlen hsum
   match odds with
   | [] => simp at hsum hlen;omega
   | [_] => simp at h_od_even
   | [a1,a2] =>
     have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
     exact _bm hp_od (by omega) (by omega) (by omega) hh2 hex hqa hqb
   | [_,_,_] => simp at h_od_even
   | [a1,a2,a3,a4] =>
     have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
     have h3:=hod_s a3 (by simp);have h4:=hod_s a4 (by simp)
     exact _b2 hp_od h1 h2 h3 (by omega) (by omega)
       (Or.inl rfl) (by omega) hh2 hex hqa hqb
   | _ :: _ :: _ :: _ :: _ :: _ => simp at hod_le4;omega
 | [e] =>
   have he_b:=hev_big e (hevm.symm ▸ mem_cons_self);rw [hevm] at hperm_eo hsum hlen;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
   match odds with
   | [] => exact _aN (by simpa using hperm_eo) (by omega) hh2 hex hqa hqb
   | [_] => simp at h_od_even
   | [a1,a2] =>
     have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
     have hle12:a1≤ a2:=(pairwise_cons.mp hod_sort).1 a2 mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
     by_cases h33:a1=3∧a2=3
     · rcases h33 with ⟨rfl,rfl⟩
       exact _cf (by simpa using hperm_eo) (by omega) hh2 hex hqa hqb
     · exfalso
       have ha1_3:a1=3:=by omega
       have ha2_5:a2=5:=by omega
       subst ha1_3 ha2_5
       have h5_o3:5 ∈ o3s:=by
         have h5_in:5 ∈ o1s ++ o3s:=hperm_od.subset (by simp)
         rcases mem_append.mp h5_in with h1 | h2
         · have:=(ho1 5 h1).2;omega
         · exact h2
       have h3_o1:3 ∈ o1s:=by
         have h3_in:3 ∈ o1s ++ o3s:=hperm_od.subset mem_cons_self;rcases mem_append.mp h3_in with h1 | h2
         · exact h1
         · have:=(ho3 3 h2).1;omega
       have hlo:o1s.length+o3s.length=2:=by
         have:=hperm_od.length_eq;simp at this;omega
       match o1s,o3s with
       | [b1],[c1] =>
         have hb3:3=b1:=by simpa using h3_o1
         have hc5:5=c1:=by simpa using h5_o3
         have:=hno_53 c1 b1 [] [] rfl rfl;omega
       | [],_ => simp at h3_o1
       | _,[] => simp at h5_o3
       | _ :: _ :: _,_ :: _ => simp at hlo;omega
       | _ :: _,_ :: _ :: _ => simp at hlo;omega
   | [_,_,_] => simp at h_od_even
   | [a1,a2,a3,a4] =>
     exfalso
     have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
     have h3:=hod_s a3 (by simp);have h4:=hod_s a4 (by simp)
     simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
     have hall3:a1=3∧a2=3∧a3=3∧a4=3:=by omega
     rcases hall3 with ⟨rfl,rfl,rfl,rfl⟩
     have ho3_nil:o3s=[]:=by
       cases o3s with
       | nil => rfl
       | cons c r3 =>
         have hc:=(ho3 c mem_cons_self).1
         have hcm:c ∈ [3,3,3,3]:=hperm_od.symm.subset (by simp)
         simp at hcm;omega
     subst ho3_nil
     have hp1:List.Perm [3,3,3,3] o1s:=by simpa using hperm_od
     have hlen1:o1s.length=4:=by have:=hp1.length_eq;simpa using this.symm
     rcases List.length_eq_four.mp hlen1 with ⟨x1,x2,x3,x4,hx_eq⟩;subst hx_eq
     have hxs:x1=3∧x2=3∧x3=3∧x4=3:=by
       have hx1:x1 ∈ [3,3,3,3]:=hp1.symm.subset mem_cons_self
       have hx2:x2 ∈ [3,3,3,3]:=hp1.symm.subset (by simp)
       have hx3:x3 ∈ [3,3,3,3]:=hp1.symm.subset (by simp)
       have hx4:x4 ∈ [3,3,3,3]:=hp1.symm.subset (by simp)
       simp at hx1 hx2 hx3 hx4;exact ⟨hx1,hx2,hx3,hx4⟩
     rcases hxs with ⟨rfl,rfl,rfl,rfl⟩;have:=hno_4o1 3 3 3 3 [] rfl;omega
   | _ :: _ :: _ :: _ :: _ :: _ => simp at hod_le4;omega
 | e1 :: e2 :: erest =>
   exfalso;have h1:=hev_big e1 (hevm.symm ▸ mem_cons_self)
   have h2:=hev_big e2 (hevm.symm ▸ by simp)
   have her:=_v (L:=erest) (c:=4) (fun z hz => (hev_s z (hevm.symm ▸ by simp [hz])).1)
   have hod:=_v (L:=odds) (c:=3) (fun z hz => (hod_s z hz).1);rw [hevm] at hsum hlen;simp at hsum hlen;omega

private lemma _dg {B2 odds e0s e2s:List ℕ} {h q : ℕ}
   (hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2) (hod_sort:odds.Pairwise (· ≤ ·))
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (he2_sort:e2s.Pairwise (· ≤ ·))
   (hod_s : ∀ x ∈ odds,3≤ x∧x % 2=1)
   (he0_big : ∀ x ∈ e0s,4 * h+2≤ x)
   (hno_2e2 : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h≤ 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hod_le4:odds.length≤ 4) (h_od_even:odds.length % 2=0)
   (hh2:2≤ h) (hex:B2.sum=2 * B2.length+0+0+2 * 1+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+0 - 1 - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+0 - 1 - 3≤ q→ hqq=true) ∧
     _b (B2.sum+0) (B2.sum+0 - 1 - q) q
       ((B2:Multiset ℕ)+Multiset.replicate 0 1)
       (Multiset.replicate (B2.length+0+1+2 * h) 2+Multiset.replicate 0 1) hpp hqq true:=by
 have hlen:B2.length=(e0s ++ e2s).length+odds.length:=by
   have:=hperm_eo.length_eq;rw [List.length_append] at this;exact this.symm
 have hsum:B2.sum=(e0s ++ e2s).sum+odds.sum:=by
   have:=hperm_eo.sum_eq;rw [List.sum_append] at this;exact this.symm
 cases e0s with
 | cons e0 e0rest =>
   have he0b:=he0_big e0 mem_cons_self
   have hperm_c:List.Perm (e0 :: (e0rest ++ e2s ++ odds)) B2:=by
     simpa only [cons_append,List.append_assoc] using hperm_eo
   have hsum_r:e0+(e0rest ++ e2s ++ odds).sum=B2.sum:=by
     have:=hperm_c.sum_eq;rw [sum_cons] at this;exact this
   have hlen_r:1+(e0rest ++ e2s ++ odds).length=B2.length:=by
     have:=hperm_c.length_eq;rw [length_cons] at this;omega
   have hrest_ge3 : ∀ z ∈ e0rest ++ e2s ++ odds,3≤ z:=fun z hz => by
     simp only [mem_append] at hz;rcases hz with (h1 | h1) | h1
     · have:=(he0 z (mem_cons_of_mem _ h1)).1;omega
     · have:=(he2 z h1).1;omega
     · exact (hod_s z h1).1
   match hro:e0rest ++ e2s ++ odds with
   | [] =>
     rw [hro] at hperm_c;exact _aN hperm_c le_rfl hh2 hex hqa hqb
   | [y] =>
     rw [hro] at hperm_c
     exact _bm hperm_c (by omega) (by have:=hrest_ge3 y (by rw [hro];simp);omega) le_rfl hh2 hex hqa hqb
   | [y1,y2] =>
     have hy1:=hrest_ge3 y1 (by rw [hro];simp)
     have hy2:=hrest_ge3 y2 (by rw [hro];simp)
     rw [hro] at hsum_r hlen_r hperm_c;simp at hsum_r hlen_r
     have h33:y1=3∧y2=3:=by omega
     rw [h33.1,h33.2] at hperm_c;exact _cf hperm_c le_rfl hh2 hex hqa hqb
   | y1 :: y2 :: y3 :: yrest =>
     exfalso
     have h1:=hrest_ge3 y1 (by rw [hro];simp)
     have h2:=hrest_ge3 y2 (by rw [hro];simp)
     have h3:=hrest_ge3 y3 (by rw [hro];simp)
     have hr:=_v (L:=yrest) (c:=3) (fun z hz => hrest_ge3 z (by rw [hro];simp [hz]))
     rw [hro] at hsum_r hlen_r;simp at hsum_r hlen_r;omega
 | nil =>
   simp only [List.nil_append] at hperm_eo hlen hsum
   match e2s with
   | [] =>
     have hp_od:List.Perm odds B2:=by simpa using hperm_eo
     simp at hsum hlen
     match odds with
     | [] => simp at hsum hlen;omega
     | [_] => simp at h_od_even
     | [a1,a2] =>
       have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
       exact _bm hp_od (by omega) (by omega) le_rfl hh2 hex hqa hqb
     | [_,_,_] => simp at h_od_even
     | [a1,a2,a3,a4] =>
       have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
       have h3:=hod_s a3 (by simp);have h4:=hod_s a4 (by simp)
       exact _b2 hp_od h1 h2 h3 (by omega) (by omega)
         (Or.inl rfl) le_rfl hh2 hex hqa hqb
     | _ :: _ :: _ :: _ :: _ :: _ => simp at hod_le4;omega
   | [e] =>
     have hes:=he2 e mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
     match odds with
     | [] => exact _aN (by simpa using hperm_eo) le_rfl hh2 hex hqa hqb
     | [_] => simp at h_od_even
     | [a1,a2] =>
       have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
       have hle12:a1≤ a2:=(pairwise_cons.mp hod_sort).1 a2 mem_cons_self;simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
       have ha2_5:5≤ a2:=by omega
       have hp3:List.Perm [e,a2,a1] B2 :=
         List.Perm.trans (List.Perm.cons e (List.Perm.swap a1 a2 [])) (by simpa using hperm_eo)
       exact _aB hp3 hes.1 hes.2 (by omega) ⟨ha2_5,h2.2⟩ (by omega) (by omega) hh2 hex hqa hqb
     | [_,_,_] => simp at h_od_even
     | [a1,a2,a3,a4] =>
       have h1:=hod_s a1 mem_cons_self;have h2:=hod_s a2 (by simp)
       have h3:=hod_s a3 (by simp);have h4:=hod_s a4 (by simp)
       simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
       exact _bn (by simpa using hperm_eo) (by omega) (by omega)
         (by omega) h1 h2 h3 h4 hh2 hex hqa hqb
     | _ :: _ :: _ :: _ :: _ :: _ => simp at hod_le4;omega
   | [e1,e2] =>
     have hno:=hno_2e2 e1 e2 [] rfl
     have h1:=he2 e1 mem_cons_self;have h2:=he2 e2 (by simp)
     simp only [sum_cons,sum_nil,length_cons,length_nil,add_zero] at hsum hlen
     match odds with
     | [] => simp at hsum hlen;omega
     | [_] => simp at h_od_even
     | [a1,a2] =>
       have ha1:=hod_s a1 mem_cons_self;have ha2:=hod_s a2 (by simp)
       simp at hsum hlen
       have h33:a1=3∧a2=3:=by omega
       rcases h33 with ⟨rfl,rfl⟩
       exact _cZ (by simpa using hperm_eo) h1 h2 hh2 hex hqa hqb
     | [_,_,_] => simp at h_od_even
     | a1 :: a2 :: a3 :: a4 :: arest =>
       exfalso;have ha1:=(hod_s a1 mem_cons_self).1
       have ha2:=(hod_s a2 (by simp)).1
       have ha3:=(hod_s a3 (by simp)).1
       have ha4:=(hod_s a4 (by simp)).1
       have har:=_v (L:=arest) (c:=3) (fun z hz => (hod_s z (by simp [hz])).1)
       simp only [sum_cons,length_cons] at hsum hlen;omega
   | e1 :: e2 :: e3 :: erest =>
     exfalso;have hno:=hno_2e2 e1 e2 (e3 :: erest) rfl
     have h1:=he2 e1 mem_cons_self;have h2:=he2 e2 (by simp)
     have h3:=he2 e3 (by simp)
     have hp12:e1≤ e2:=(pairwise_cons.mp he2_sort).1 e2 (by simp)
     have hp23:e2≤ e3:=(pairwise_cons.mp (pairwise_cons.mp he2_sort).2).1 e3 (by simp)
     have her:=_v (L:=erest) (c:=4) (fun z hz => (he2 z (by simp [hz])).1)
     have hod_ge:=_v (L:=odds) (c:=2) (fun z hz => by have:=(hod_s z hz).1;omega)
     simp only [sum_cons,length_cons] at hsum hlen;omega

private lemma _ds {B2 odds e0s e2s o1s o3s:List ℕ} {s h q : ℕ}
   (hperm:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (hperm_od:List.Perm odds (o1s ++ o3s)) (hod_sort:odds.Pairwise (· ≤ ·))
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (he2_sort:e2s.Pairwise (· ≤ ·))
   (he0_big : ∀ x ∈ e0s,4 * h+2≤ x)
   (hev_big:2≤ s→ ∀ x ∈ e0s ++ e2s,4 * h+2 * s - 2≤ x)
   (hno_2e2 : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h≤ 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hno_53 : ∀ a b r1 r3,o3s=a :: r3→ o1s=b :: r1→ h≤ 1+(a - 5) / 4+(b - 3) / 4)
   (hno_4o1 : ∀ a1 a2 a3 a4 r1,o1s=a1 :: a2 :: a3 :: a4 :: r1 →
     h≤ 1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4)
   (hod_le4:odds.length≤ 4)
   (hs1:1≤ s) (hh2:2≤ h) (hex:B2.sum=2 * B2.length+0+0+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+0 - s - 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+0 - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+0) (B2.sum+0 - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate 0 1)
       (Multiset.replicate (B2.length+0+s+2 * h) 2+Multiset.replicate 0 1) hpp hqq true:=by
 have hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2 :=
   (List.Perm.append_left (e0s ++ e2s) hperm_od).trans (by simpa [List.append_assoc] using hperm)
 have hod_s : ∀ x ∈ odds,3≤ x∧x % 2=1:=fun x hx => by
   rcases mem_append.mp (hperm_od.subset hx) with h1 | h2
   · have:=ho1 x h1;omega
   · have:=ho3 x h2;omega
 have hev_s : ∀ x ∈ e0s ++ e2s,4≤ x∧x % 2=0:=fun x hx => by
   rcases mem_append.mp hx with h1 | h2
   · have:=he0 x h1;omega
   · have:=he2 x h2;omega
 have hlen:B2.length=(e0s ++ e2s).length+odds.length:=by
   have:=hperm_eo.length_eq;rw [List.length_append] at this;exact this.symm
 have hsum:B2.sum=(e0s ++ e2s).sum+odds.sum:=by
   have:=hperm_eo.sum_eq;rw [List.sum_append] at this;exact this.symm
 have h_od_even:odds.length % 2=0:=by
   have hme:=_a8 (e0s ++ e2s) (fun x hx => (hev_s x hx).2);have hmo:=_an odds (fun x hx => (hod_s x hx).2);omega
 by_cases hs2:2≤ s
 · exact _d3 hperm_eo hperm_od hod_sort ho1 ho3 hod_s hev_s (hev_big hs2)
     hno_53 hno_4o1 hod_le4 h_od_even hs2 hh2 hex hqa hqb
 · have hs_eq1:s=1:=by omega
   subst hs_eq1
   exact _dg hperm_eo hod_sort he0 he2 he2_sort hod_s he0_big hno_2e2
     hod_le4 h_od_even hh2 hex hqa hqb

private lemma _a6 (k1 k2 ktot m : ℕ) (hk:k1+k2=ktot) :
   (Multiset.replicate k1 2+Multiset.replicate m 1)+Multiset.replicate k2 2 =
     Multiset.replicate ktot 2+Multiset.replicate m 1:=by
 rw [add_right_comm,← replicate_add,hk]

private lemma _cP (k1 k2 ktot m1 m2 mtot : ℕ) (hk:k1+k2=ktot) (hm:m1+m2=mtot) :
   (Multiset.replicate k1 2+Multiset.replicate m1 1) +
     (Multiset.replicate k2 2+Multiset.replicate m2 1) =
     Multiset.replicate ktot 2+Multiset.replicate mtot 1:=by
 rw [add_add_add_comm,← replicate_add,← replicate_add,hk,hm]

private lemma _c7 (B2' B2:List ℕ) (b r1 r2 rtot : ℕ)
   (hperm:List.Perm (b :: B2') B2) (hr:r1+r2=rtot) :
   ((B2':Multiset ℕ)+Multiset.replicate r1 1)+(b::ₘMultiset.replicate r2 1) =
     (B2:Multiset ℕ)+Multiset.replicate rtot 1:=by
 have hb:(B2':Multiset ℕ)+{b}=(B2:Multiset ℕ):=by
   rw [← coe_eq_coe.mpr hperm,_g,← singleton_add,add_comm]
 rw [← singleton_add,add_add_add_comm,hb,← replicate_add,hr]

private lemma _aG (B2' B2:List ℕ) (x y r : ℕ)
   (hperm:List.Perm (x :: y :: B2') B2) :
   ((B2':Multiset ℕ)+Multiset.replicate r 1)+{x,y} =
     (B2:Multiset ℕ)+Multiset.replicate r 1:=by
 have hb:(B2':Multiset ℕ)+{x,y}=(B2:Multiset ℕ):=by
   rw [← coe_eq_coe.mpr hperm];simp only [_g,insert_eq_cons,← singleton_add];ac_rfl
 rw [add_right_comm,hb]

private lemma _bR (B2' B2:List ℕ) (x1 x2 x3 x4 r : ℕ)
   (hperm:List.Perm (x1 :: x2 :: x3 :: x4 :: B2') B2) :
   ((B2':Multiset ℕ)+Multiset.replicate r 1)+{x1,x2,x3,x4} =
     (B2:Multiset ℕ)+Multiset.replicate r 1:=by
 have hb:(B2':Multiset ℕ)+{x1,x2,x3,x4}=(B2:Multiset ℕ):=by
   rw [← coe_eq_coe.mpr hperm];simp only [_g,insert_eq_cons,← singleton_add];ac_rfl
 rw [add_right_comm,hb]

private lemma _cu {N : ℕ} {B2:List ℕ} {b u g0 m r s h : ℕ}
   (hb_mem:b ∈ B2) (hu1:1≤ u) (hus:u≤ s) (hg0:g0≤ h - 1)
   (hlo:2 * u+4 * g0≤ b) (hhi:b≤ 2 * u+4 * g0+m+r)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h) :
   ∃ (B2':List ℕ) (m0 r0 : ℕ),
     List.Perm (b :: B2') B2∧m0≤ m∧r0≤ r∧2 * u+4 * g0+m0+r0=b ∧
     (h - g0)+B2'.length≤ N∧(∀ x ∈ B2',2≤ x) ∧
     1≤ s - (u - 1)∧1≤ h - g0 ∧
     B2'.sum=2 * B2'.length+(m - m0)+(r - r0)+2 * (s - (u - 1))+4 * (h - g0) ∧
     7≤ B2'.sum+(r - r0) - (s - (u - 1)) ∧
     (B2'.sum+(r - r0))+(2 * u+4 * g0+m0+2 * r0)=B2.sum+r ∧
     (B2'.sum+(r - r0) - (s - (u - 1)))+(u+1+4 * g0+m0+2 * r0)=B2.sum+r - s ∧
     (B2'.length+(r - r0)+(s - (u - 1))+2 * (h - g0))+(u+2 * g0+r0) =
       B2.length+r+s+2 * h:=by
 let B2':=B2.erase b
 obtain ⟨m0,r0,hm0,hr0,hmr0⟩ : ∃ m0 r0 : ℕ,m0≤ m∧r0≤ r∧m0+r0=b - (2 * u+4 * g0):=by
   by_cases hc:b - (2 * u+4 * g0)≤ m
   · exact ⟨b - (2 * u+4 * g0),0,hc,Nat.zero_le _,by omega⟩
   · exact ⟨m,b - (2 * u+4 * g0) - m,le_rfl,by omega,by omega⟩
 have hperm:List.Perm (b :: B2') B2:=(List.perm_cons_erase hb_mem).symm
 have hlen':B2'.length+1=B2.length:=by have:=hperm.length_eq;simp at this;omega
 have hsum':b+B2'.sum=B2.sum:=by have:=hperm.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (List.mem_of_mem_erase hx)
 have hex':B2'.sum=2 * B2'.length+(m - m0)+(r - r0)+2 * (s - (u - 1))+4 * (h - g0):=by omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with
   | nil => rw [h'] at hex';simp at hex';omega
   | cons _ _ => simp
 exact ⟨B2',m0,r0,hperm,hm0,hr0,by omega,by omega,hB2',by omega,by omega,hex',
   by omega,by omega,by omega,by omega⟩

private lemma _cE {N : ℕ} {B2:List ℕ} {b u g0 m r s h q : ℕ}
   (hb_mem:b ∈ B2) (hu1:1≤ u) (hus:u≤ s) (hg0:g0≤ h - 1)
   (hlo:2 * u+4 * g0≤ b) (hhi:b≤ 2 * u+4 * g0+m+r)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 rcases _cu hb_mem hu1 hus hg0 hlo hhi hN hB2 hh2 hex with
   ⟨B2',m0,r0,hperm,hm0,hr0,hb_eq,hN',hB2',hs',hh',hex',hcur',hd_eq,hcur_eq,hk_eq⟩
 have hih : ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+(r - r0) - (s - (u - 1)) - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=B2'.sum+(r - r0) - (s - (u - 1)) - 2→ hqq=true) ∧
       _b (B2'.sum+(r - r0)) (B2'.sum+(r - r0) - (s - (u - 1)) - q0) q0
         ((B2':Multiset ℕ)+Multiset.replicate (r - r0) 1)
         (Multiset.replicate (B2'.length+(r - r0)+(s - (u - 1))+2 * (h - g0)) 2 +
           Multiset.replicate (m - m0) 1) hpp hqq true:=fun q0 h1 h2 => by
   rcases ih B2' (m - m0) (r - r0) (s - (u - 1)) (h - g0) hN' hB2' hs' hh' hex' q0 h1 h2 with
     ⟨hpp,hqq,hp1,hp2,hres⟩
   exact ⟨hpp,hqq,fun h0 => hp1 (by omega),fun h0 => hp2 (by omega),hres⟩
 rcases _b4 (u:=u) (g0:=g0) (m0:=m0) (r0:=r0) hu1 (Or.inl hcur') hih q hqa
     (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a hd_eq (by omega) rfl ?_ ?_ hres⟩
 · rw [hb_eq];exact _c7 B2' B2 b (r - r0) r0 r hperm (Nat.sub_add_cancel hr0)
 · exact _cP _ _ _ (m - m0) m0 m hk_eq (Nat.sub_add_cancel hm0)

private lemma _d9 {N : ℕ} {B2 e0s e2s o1s o3s rest:List ℕ} {a1 a2 m r s h q : ℕ}
   (hperm4:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0) (he2_eq:e2s=a1 :: a2 :: rest)
   (hdh:1+(a1 - 4) / 4+(a2 - 4) / 4≤ h - 1)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set g1:=(a1 - 4) / 4;set g2:=(a2 - 4) / 4;set dh:=1+g1+g2;set B2':=e0s ++ rest ++ o1s ++ o3s
 have hperm':List.Perm (a1 :: a2 :: B2') B2:=by
   refine List.Perm.trans ?_ hperm4;rw [he2_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+2=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':a1+a2+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have ha1s:=he2 a1 (by rw [he2_eq];simp);have ha2s:=he2 a2 (by rw [he2_eq];simp)
 have hex':B2'.sum=2 * B2'.length+m+r+2 * s+4 * (h - dh):=by dsimp only [dh,g1,g2];omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih:=ih B2' m r s (h - dh) (by omega) hB2' hs1 (by dsimp only [dh];omega) hex'
 rcases _cD g1 g2 (by omega) hih q hqa (by dsimp only [dh,g1,g2];omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [dh,g1,g2];omega),
   _a (by dsimp only [g1,g2];omega) (by dsimp only [g1,g2];omega) rfl ?_ ?_ hres⟩
 · rw [show 4+4 * g1=a1 by dsimp only [g1];omega,
       show 4+4 * g2=a2 by dsimp only [g2];omega]
   exact _aG B2' B2 a1 a2 r hperm'
 · exact _a6 _ _ _ m (by dsimp only [dh,g1,g2];omega)

private lemma _da {N : ℕ} {B2 e0s e2s o1s o3s r1 r3:List ℕ} {a b m r s h q : ℕ}
   (hperm4:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (ho3_eq:o3s=a :: r3) (ho1_eq:o1s=b :: r1)
   (hdh:1+(a - 5) / 4+(b - 3) / 4≤ h - 1)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set g1:=(a - 5) / 4;set g2:=(b - 3) / 4;set dh:=1+g1+g2;set B2':=e0s ++ e2s ++ r1 ++ r3
 have hperm':List.Perm (a :: b :: B2') B2:=by
   refine List.Perm.trans ?_ hperm4;rw [ho3_eq,ho1_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+2=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':a+b+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have has:=ho3 a (by rw [ho3_eq];simp);have hbs:=ho1 b (by rw [ho1_eq];simp)
 have hex':B2'.sum=2 * B2'.length+m+r+2 * s+4 * (h - dh):=by dsimp only [dh,g1,g2];omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih:=ih B2' m r s (h - dh) (by omega) hB2' hs1 (by dsimp only [dh];omega) hex'
 rcases _bJ g1 g2 0 0 (by omega) hih q hqa (by dsimp only [dh,g1,g2];omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [dh,g1,g2];omega),
   _a (by dsimp only [g1,g2];omega) (by dsimp only [g1,g2];omega) rfl ?_ ?_ hres⟩
 · rw [show 5+4 * g1+2 * 0=a by dsimp only [g1];omega,
       show 3+4 * g2+2 * 0=b by dsimp only [g2];omega]
   exact _aG B2' B2 a b r hperm'
 · exact _a6 _ _ _ m (by dsimp only [dh,g1,g2];omega)

private lemma _db {N : ℕ} {B2 e0s e2s o1s o3s r1:List ℕ} {a1 a2 a3 a4 m r s h q : ℕ}
   (hperm4:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho1_eq:o1s=a1 :: a2 :: a3 :: a4 :: r1)
   (hdh:1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4≤ h - 1)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set g1:=(a1 - 3) / 4;set g2:=(a2 - 3) / 4;set g3:=(a3 - 3) / 4;set g4:=(a4 - 3) / 4;set dh:=1+g1+g2+g3+g4;set B2':=e0s ++ e2s ++ r1 ++ o3s
 have hperm':List.Perm (a1 :: a2 :: a3 :: a4 :: B2') B2:=by
   refine List.Perm.trans ?_ hperm4;rw [ho1_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+4=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':a1+a2+a3+a4+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have h1s:=ho1 a1 (by rw [ho1_eq];simp);have h2s:=ho1 a2 (by rw [ho1_eq];simp)
 have h3s:=ho1 a3 (by rw [ho1_eq];simp);have h4s:=ho1 a4 (by rw [ho1_eq];simp)
 have hex':B2'.sum=2 * B2'.length+m+r+2 * s+4 * (h - dh):=by
   dsimp only [dh,g1,g2,g3,g4];omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih:=ih B2' m r s (h - dh) (by omega) hB2' hs1 (by dsimp only [dh];omega) hex'
 rcases _bl g1 g2 g3 g4 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega) hih q hqa
     (by dsimp only [dh,g1,g2,g3,g4];omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [dh,g1,g2,g3,g4];omega),
   _a (by dsimp only [g1,g2,g3,g4];omega)
     (by dsimp only [g1,g2,g3,g4];omega) rfl ?_ ?_ hres⟩
 · rw [show 3+4 * g1+2 * 0=a1 by dsimp only [g1];omega,
       show 3+4 * g2+2 * 0=a2 by dsimp only [g2];omega,
       show 3+4 * g3+2 * 0=a3 by dsimp only [g3];omega,
       show 3+4 * g4+2 * 0=a4 by dsimp only [g4];omega]
   exact _bR B2' B2 a1 a2 a3 a4 r hperm'
 · exact _a6 _ _ _ m (by dsimp only [dh,g1,g2,g3,g4];omega)

private lemma _dc {N : ℕ} {B2 e0s e2s o1s o3s r3:List ℕ} {a1 a2 a3 a4 m r s h q : ℕ}
   (hperm4:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1) (ho3_eq:o3s=a1 :: a2 :: a3 :: a4 :: r3)
   (hdh:3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4≤ h - 1)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set g1:=(a1 - 5) / 4;set g2:=(a2 - 5) / 4;set g3:=(a3 - 5) / 4;set g4:=(a4 - 5) / 4;set dh:=3+g1+g2+g3+g4;set B2':=e0s ++ e2s ++ o1s ++ r3
 have hperm':List.Perm (a1 :: a2 :: a3 :: a4 :: B2') B2:=by
   refine List.Perm.trans ?_ hperm4;rw [ho3_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+4=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':a1+a2+a3+a4+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have h1s:=ho3 a1 (by rw [ho3_eq];simp);have h2s:=ho3 a2 (by rw [ho3_eq];simp)
 have h3s:=ho3 a3 (by rw [ho3_eq];simp);have h4s:=ho3 a4 (by rw [ho3_eq];simp)
 have hex':B2'.sum=2 * B2'.length+m+r+2 * s+4 * (h - dh):=by
   dsimp only [dh,g1,g2,g3,g4];omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih:=ih B2' m r s (h - dh) (by omega) hB2' hs1 (by dsimp only [dh];omega) hex'
 rcases _bl g1 g2 g3 g4 1 1 le_rfl le_rfl (by omega) hih q hqa
     (by dsimp only [dh,g1,g2,g3,g4];omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [dh,g1,g2,g3,g4];omega),
   _a (by dsimp only [g1,g2,g3,g4];omega)
     (by dsimp only [g1,g2,g3,g4];omega) rfl ?_ ?_ hres⟩
 · rw [show 3+4 * g1+2 * 1=a1 by dsimp only [g1];omega,
       show 3+4 * g2+2 * 1=a2 by dsimp only [g2];omega,
       show 3+4 * g3+2 * 1=a3 by dsimp only [g3];omega,
       show 3+4 * g4+2 * 1=a4 by dsimp only [g4];omega]
   exact _bR B2' B2 a1 a2 a3 a4 r hperm'
 · exact _a6 _ _ _ m (by dsimp only [dh,g1,g2,g3,g4];omega)

private lemma _dd {N : ℕ} {B2 e0s e2s odds orest:List ℕ} {m r s h q : ℕ}
   (hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2) (hod_eq:odds=3 :: 3 :: orest)
   (hs2:2≤ s) (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set B2':=e0s ++ e2s ++ orest
 have hperm':List.Perm (3 :: 3 :: B2') B2:=by
   refine List.Perm.trans ?_ hperm_eo;rw [hod_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+2=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':6+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have hex':B2'.sum=2 * B2'.length+m+r+2 * (s - 1)+4 * h:=by omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih : ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r - (s - 1) - 2 →
     ∃ hpp hqq:Bool,(q0=2→ hpp=true)∧(q0=B2'.sum+r - (s - 1) - 2→ hqq=true) ∧
       _b (B2'.sum+r) (B2'.sum+r - (s - 1) - q0) q0
         ((B2':Multiset ℕ)+Multiset.replicate r 1)
         (Multiset.replicate (B2'.length+r+(s - 1)+2 * h) 2+Multiset.replicate m 1) hpp hqq true :=
   fun q0 h1 h2 => by
     rcases ih B2' m r (s - 1) h (by omega) hB2' (by omega) (by omega) hex' q0 h1 h2 with ⟨hpp,hqq,hp1,hp2,hres⟩
     exact ⟨hpp,hqq,fun h0 => hp1 (by omega),fun h0 => hp2 (by omega),hres⟩
 rcases _aU (by omega) hih q hqa (by omega) with ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by omega),
   _a (by omega) (by omega) rfl ?_ ?_ hres⟩
 · exact _aG B2' B2 3 3 r hperm'
 · exact _a6 _ _ _ m (by omega)

private lemma _de {N : ℕ} {B2 e0s e2s o1s o3s odds orest:List ℕ} {a b m r s h q : ℕ}
   (hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2)
   (hperm_od:List.Perm odds (o1s ++ o3s))
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (hod_eq:odds=a :: b :: orest) (hb5:5≤ b) (hds:(b - 5) / 2+(a - 3) / 2 < s)
   (hN:h+B2.length≤ N+1) (hB2 : ∀ x ∈ B2,2≤ x) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (ih : ∀ (B2':List ℕ) (m' r' s' h' : ℕ),h'+B2'.length≤ N →
     (∀ x ∈ B2',2≤ x)→ 1≤ s'→ 1≤ h' →
     B2'.sum=2 * B2'.length+m'+r'+2 * s'+4 * h' →
     ∀ q0 : ℕ,2≤ q0→ q0≤ B2'.sum+r' - s' - 2 →
       ∃ hpp hqq:Bool,(q0≤ 3→ hpp=true)∧(B2'.sum+r' - s' - 3≤ q0→ hqq=true) ∧
         _b (B2'.sum+r') (B2'.sum+r' - s' - q0) q0
           ((B2':Multiset ℕ)+Multiset.replicate r' 1)
           (Multiset.replicate (B2'.length+r'+s'+2 * h') 2+Multiset.replicate m' 1) hpp hqq true) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 set t1:=(b - 5) / 2;set t2:=(a - 3) / 2;set B2':=e0s ++ e2s ++ orest
 have hperm':List.Perm (b :: a :: B2') B2:=by
   refine List.Perm.trans ?_ hperm_eo;rw [hod_eq]
   exact coe_eq_coe.mp (by
     simp only [B2',← coe_add,_g,← singleton_add];ac_rfl)
 have hlen':B2'.length+2=B2.length:=by have:=hperm'.length_eq;simp at this;omega
 have hsum':b+a+B2'.sum=B2.sum:=by have:=hperm'.sum_eq;simp at this;omega
 have hB2' : ∀ x ∈ B2',2≤ x:=fun x hx => hB2 x (hperm'.subset (by simp [hx]))
 have has:3≤ a∧a % 2=1:=by
   have ha_in:a ∈ o1s ++ o3s:=hperm_od.subset (by rw [hod_eq];simp)
   rcases mem_append.mp ha_in with h1 | h2
   · have:=ho1 a h1;omega
   · have:=ho3 a h2;omega
 have hbs:5≤ b∧b % 2=1:=by
   have hb_in:b ∈ o1s ++ o3s:=hperm_od.subset (by rw [hod_eq];simp)
   rcases mem_append.mp hb_in with h1 | h2
   · have:=ho1 b h1;omega
   · have:=ho3 b h2;omega
 have hex':B2'.sum=2 * B2'.length+m+r+2 * (s - (t1+t2))+4 * (h - 1):=by
   dsimp only [t1,t2];omega
 have hB2'_len:1≤ B2'.length:=by
   cases h':B2' with | nil => rw [h'] at hex';simp at hex';omega | cons _ _ => simp
 have hih:=ih B2' m r (s - (t1+t2)) (h - 1) (by omega) hB2' (by dsimp only [t1,t2];omega)
   (by omega) hex'
 rcases _bJ 0 0 t1 t2 (by omega) hih q hqa (by dsimp only [t1,t2];omega) with
   ⟨hpp,hqq,hp1,hp2,hres⟩
 refine ⟨hpp,hqq,hp1,fun h0 => hp2 (by dsimp only [t1,t2];omega),
   _a (by dsimp only [t1,t2];omega) (by dsimp only [t1,t2];omega) rfl ?_ ?_ hres⟩
 · rw [show 5+4 * 0+2 * t1=b by dsimp only [t1];omega,
       show 3+4 * 0+2 * t2=a by dsimp only [t2];omega]
   exact _aG B2' B2 b a r hperm'
 · exact _a6 _ _ _ m (by dsimp only [t1,t2];omega)

private lemma _cw {B2 e0s e2s o1s o3s odds:List ℕ} {m r s h q : ℕ}
   (hB2 : ∀ x ∈ B2,2≤ x) (hs1:1≤ s) (hh2:2≤ h)
   (hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h)
   (hqa:2≤ q) (hqb:q≤ B2.sum+r - s - 2)
   (hB2_bnds : ∀ x ∈ B2,
     3≤ x∧m+r+3≤ x ∧
     (2 * (s - 1)+(m+r)≥ 3∧1≤ m+r→ 4 * h+2 * s+(m+r) - 3≤ x) ∧
     (m+r=0∧2≤ s∧x % 2=0→ 4 * h+2 * s - 2≤ x) ∧
     (x % 4=2→ 4 * h+2≤ x) ∧
     (m+r=2∧s=1→ 4 * h+1≤ x∨x % 4=1) ∧
     (m+r=1∧s=1→ 4 * h≤ x∨x % 4=0∨x % 4=1))
   (hperm4:List.Perm (e0s ++ e2s ++ o1s ++ o3s) B2)
   (hperm_od:List.Perm odds (o1s ++ o3s)) (hod_sort:odds.Pairwise (· ≤ ·))
   (he0 : ∀ x ∈ e0s,6≤ x∧x % 4=2) (he2 : ∀ x ∈ e2s,4≤ x∧x % 4=0)
   (ho1 : ∀ x ∈ o1s,3≤ x∧x % 4=3) (ho3 : ∀ x ∈ o3s,5≤ x∧x % 4=1)
   (he2_sort:e2s.Pairwise (· ≤ ·)) (ho1_sort:o1s.Pairwise (· ≤ ·)) (ho3_sort:o3s.Pairwise (· ≤ ·))
   (hp3a : ∀ a1 a2 rest,e2s=a1 :: a2 :: rest→ h - 1 < 1+(a1 - 4) / 4+(a2 - 4) / 4)
   (hp3b : ∀ a b r1 r3,o3s=a :: r3→ o1s=b :: r1→ h - 1 < 1+(a - 5) / 4+(b - 3) / 4)
   (hp3c : ∀ a1 a2 a3 a4 r1,o1s=a1 :: a2 :: a3 :: a4 :: r1 →
     h - 1 < 1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4)
   (hp3d : ∀ a1 a2 a3 a4 r3,o3s=a1 :: a2 :: a3 :: a4 :: r3 →
     h - 1 < 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4)
   (hp4a : ∀ orest,odds=3 :: 3 :: orest→ s < 2)
   (hp4b : ∀ a b orest,odds=a :: b :: orest→ 5≤ b→ s≤ (b - 5) / 2+(a - 3) / 2) :
   ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(B2.sum+r - s - 3≤ q→ hqq=true) ∧
     _b (B2.sum+r) (B2.sum+r - s - q) q
       ((B2:Multiset ℕ)+Multiset.replicate r 1)
       (Multiset.replicate (B2.length+r+s+2 * h) 2+Multiset.replicate m 1) hpp hqq true:=by
 by_cases hcase1:2 * (s - 1)+(m+r)≥ 3∧1≤ m+r
 · match B2 with
   | [] => simp at hex;omega
   | [b1] => exact _aN (List.Perm.refl [b1]) hs1 hh2 hex hqa hqb
   | b1 :: b2 :: brest =>
     exfalso;have h1:=(hB2_bnds b1 mem_cons_self).2.2.1 hcase1
     have h2:=(hB2_bnds b2 (by simp)).2.2.1 hcase1
     have hr:=_v (L:=brest) (c:=2) (fun z hz => hB2 z (by simp [hz]))
     simp at hex;omega
 · by_cases hmr2:m+r=2
   · have hs_eq1:s=1:=by omega
     subst hs_eq1
     exact _di hperm4 he0 he2 ho1 ho3 ho3_sort
       (fun x hx => ⟨by have:=(hB2_bnds x hx).2.1;omega,(hB2_bnds x hx).2.2.2.2.2.1 ⟨hmr2,rfl⟩⟩)
       (fun a1 a2 a3 a4 rest h0 => by have:=hp3d a1 a2 a3 a4 rest h0;omega)
       hmr2 hh2 hex hqa hqb
   · by_cases hmr1:m+r=1
     · have hs_eq1:s=1:=by omega
       subst hs_eq1
       exact _dh hperm4 he0 he2 ho1 ho3 he2_sort ho3_sort
         (fun x hx => ⟨by have:=(hB2_bnds x hx).2.1;omega,(hB2_bnds x hx).2.2.2.2.2.2 ⟨hmr1,rfl⟩⟩)
         (fun a1 a2 rest h0 => by have:=hp3a a1 a2 rest h0;omega)
         (fun a1 a2 a3 a4 rest h0 => by have:=hp3d a1 a2 a3 a4 rest h0;omega)
         hmr1 hh2 hex hqa hqb
     · have hmr0:m+r=0:=by omega
       have hm0:m=0:=by omega
       have hr0:r=0:=by omega
       subst hm0 hr0
       have hod_le4:=_cH hperm4 hperm_od hod_sort he0 he2 ho1 ho3 ho1_sort ho3_sort
         (fun a b r1 r3 h3 h1 => by have:=hp3b a b r1 r3 h3 h1;omega)
         (fun a1 a2 a3 a4 r1 h0 => by have:=hp3c a1 a2 a3 a4 r1 h0;omega)
         (fun a1 a2 a3 a4 r3 h0 => by have:=hp3d a1 a2 a3 a4 r3 h0;omega)
         (fun orest h0 => by have:=hp4a orest h0;omega) hp4b hs1 hh2 (by omega)
       exact _ds hperm4 hperm_od hod_sort he0 he2 ho1 ho3 he2_sort
         (fun x hx => (hB2_bnds x (hperm4.subset (by simp [hx]))).2.2.2.2.1 (he0 x hx).2)
         (fun hs2 x hx => by
           have hmem:x ∈ B2:=hperm4.subset (by
             simp only [mem_append] at hx ⊢;rcases hx with h1 | h2
             · exact Or.inl (Or.inl (Or.inl h1))
             · exact Or.inl (Or.inl (Or.inr h2)))
           have hev:x % 2=0:=by
             rcases mem_append.mp hx with h1 | h2
             · have:=(he0 x h1).2;omega
             · have:=(he2 x h2).2;omega
           exact (hB2_bnds x hmem).2.2.2.1 ⟨rfl,hs2,hev⟩)
         (fun a1 a2 rest h0 => by have:=hp3a a1 a2 rest h0;omega)
         (fun a b r1 r3 h3 h1 => by have:=hp3b a b r1 r3 h3 h1;omega)
         (fun a1 a2 a3 a4 r1 h0 => by have:=hp3c a1 a2 a3 a4 r1 h0;omega)
         hod_le4 hs1 hh2 hex hqa hqb

private lemma _cv :
   ∀ (N : ℕ) (B2:List ℕ) (m r s h : ℕ),h+B2.length≤ N →
   (∀ x ∈ B2,2≤ x)→ 1≤ s→ 1≤ h →
   B2.sum=2 * B2.length+m+r+2 * s+4 * h →
   let d:=B2.sum+r;let k:=B2.length+r+s+2 * h;let cur:=B2.sum+r - s
   ∀ q : ℕ,2≤ q→ q≤ cur - 2 →
     ∃ hpp hqq:Bool,(q≤ 3→ hpp=true)∧(cur - 3≤ q→ hqq=true) ∧
       _b d (cur - q) q
         ((B2:Multiset ℕ)+Multiset.replicate r 1)
         (Multiset.replicate k 2+Multiset.replicate m 1) hpp hqq true:=by
 intro N
 induction N with
 | zero =>
   intro B2 m r s h hN _ _ hh1 _;omega
 | succ N ih =>
   intro B2 m r s h hN hB2 hs1 hh1 hex d k cur q hqa hqb
   by_cases hh1_eq:h=1
   · subst hh1_eq;exact _cz B2.length B2 m r s le_rfl hB2 hs1 hex q hqa hqb
   · have hh2:2≤ h:=by omega
     by_cases hpeel1 : ∃ b ∈ B2,∃ u g0 : ℕ,1≤ u∧u≤ s∧g0≤ h - 1 ∧
         2 * u+4 * g0≤ b∧b≤ 2 * u+4 * g0+m+r
     · rcases hpeel1 with ⟨b,hb_mem,u,g0,hu1,hus,hg0,hlo,hhi⟩;exact _cE hb_mem hu1 hus hg0 hlo hhi hN hB2 hh2 hex hqa hqb ih
     · push Not at hpeel1
       have hB2_bnds:=fun x hx => _cC (mr:=m+r) hs1 hh2 (hB2 x hx)
         (fun u g0 hu1 hus hg0 hlo hhi => by have:=hpeel1 x hx u g0 hu1 hus hg0 hlo;omega)
       have hB2_ge3 : ∀ x ∈ B2,3≤ x:=fun x hx => (hB2_bnds x hx).1
       rcases _cY B2 hB2_ge3 with
         ⟨e0s,e2s,o1s,o3s,hperm4,_,he0,he2_sort,he2,ho1_sort,ho1,ho3_sort,ho3⟩
       by_cases hp3a : ∃ a1 a2 rest,e2s=a1 :: a2 :: rest∧1+(a1 - 4) / 4+(a2 - 4) / 4≤ h - 1
       · rcases hp3a with ⟨a1,a2,rest,he2_eq,hdh⟩;exact _d9 hperm4 he2 he2_eq hdh hN hB2 hs1 hh2 hex hqa hqb ih
       · by_cases hp3b : ∃ a b r1 r3,o3s=a :: r3∧o1s=b :: r1∧1+(a - 5) / 4+(b - 3) / 4≤ h - 1
         · rcases hp3b with ⟨a,b,r1,r3,ho3_eq,ho1_eq,hdh⟩;exact _da hperm4 ho1 ho3 ho3_eq ho1_eq hdh hN hB2 hs1 hh2 hex hqa hqb ih
         · by_cases hp3c : ∃ a1 a2 a3 a4 r1,o1s=a1 :: a2 :: a3 :: a4 :: r1 ∧
               1+(a1 - 3) / 4+(a2 - 3) / 4+(a3 - 3) / 4+(a4 - 3) / 4≤ h - 1
           · rcases hp3c with ⟨a1,a2,a3,a4,r1,ho1_eq,hdh⟩;exact _db hperm4 ho1 ho1_eq hdh hN hB2 hs1 hh2 hex hqa hqb ih
           · by_cases hp3d : ∃ a1 a2 a3 a4 r3,o3s=a1 :: a2 :: a3 :: a4 :: r3 ∧
                 3+(a1 - 5) / 4+(a2 - 5) / 4+(a3 - 5) / 4+(a4 - 5) / 4≤ h - 1
             · rcases hp3d with ⟨a1,a2,a3,a4,r3,ho3_eq,hdh⟩;exact _dc hperm4 ho3 ho3_eq hdh hN hB2 hs1 hh2 hex hqa hqb ih
             · let odds:=((o1s ++ o3s:List ℕ):Multiset ℕ).sort (· ≤ ·)
               have hperm_od:List.Perm odds (o1s ++ o3s) :=
                 coe_eq_coe.mp (sort_eq ((o1s ++ o3s:List ℕ):Multiset ℕ) (· ≤ ·))
               have hod_sort:odds.Pairwise (· ≤ ·):=pairwise_sort _ _
               have hperm_eo:List.Perm ((e0s ++ e2s) ++ odds) B2 :=
                 (List.Perm.append_left (e0s ++ e2s) hperm_od).trans (by simpa [List.append_assoc] using hperm4)
               by_cases hp4a : ∃ orest,odds=3 :: 3 :: orest∧2≤ s
               · rcases hp4a with ⟨orest,hod_eq,hs2⟩;exact _dd hperm_eo hod_eq hs2 hN hB2 hh2 hex hqa hqb ih
               · by_cases hp4b : ∃ a b orest,odds=a :: b :: orest∧5≤ b∧(b - 5) / 2+(a - 3) / 2 < s
                 · rcases hp4b with ⟨a,b,orest,hod_eq,hb5,hds⟩;exact _de hperm_eo hperm_od ho1 ho3 hod_eq hb5 hds hN hB2 hh2 hex hqa hqb ih
                 · push Not at hp3a hp3b hp3c hp3d hp4a hp4b
                   exact _cw hB2 hs1 hh2 hex hqa hqb hB2_bnds hperm4 hperm_od hod_sort
                     he0 he2 ho1 ho3 he2_sort ho1_sort ho3_sort hp3a hp3b hp3c hp3d hp4a hp4b

def H1 : Prop :=
 ∀ (d h : ℕ),2≤ h→ 11≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c →
   3≤ a.card→ 3≤ b.card→ 3≤ c.card →
   a.card+b.card+c.card+2 * h=d+2 →
   (a.filter (2≤ ·)).card=2→ 2 ∉ a→ 3 ∈ a →
   2≤ (b.filter (2≤ ·)).card→ 2≤ (c.filter (2≤ ·)).card →
   1≤ (b.filter (3≤ ·)).card→ 1≤ (c.filter (3≤ ·)).card →
   2≤ a.lcm→ 2≤ b.lcm→ 2≤ c.lcm →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

def H2 : Prop :=
 ∀ (d h : ℕ),2≤ h→ 11≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c →
   3≤ a.card→ 3≤ b.card→ 3≤ c.card →
   a.card+b.card+c.card+2 * h=d+2 →
   (a.filter (2≤ ·)).card=2→ 2 ∉ a→ 3 ∉ a →
   2≤ (b.filter (2≤ ·)).card→ 2≤ (c.filter (2≤ ·)).card →
   1≤ (b.filter (3≤ ·)).card→ 1≤ (c.filter (3≤ ·)).card →
   ¬ (∃ w,3≤ w ∧ ∀ x ∈ b,x=w∨x=1) →
   ¬ (∃ v,3≤ v ∧ ∀ y ∈ c,y=v∨y=1) →
   ¬ (∃ w v,3≤ w∧3≤ v ∧
       (∀ x ∈ b.erase 1,x=w∨x=w - 1)∧(∀ y ∈ c.erase 1,y=v∨y=v - 1)) →
   2≤ a.lcm→ 2≤ b.lcm→ 2≤ c.lcm →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

def H3 : Prop :=
 ∀ (d h : ℕ),2≤ h→ 11≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c →
   3≤ a.card→ 3≤ b.card→ 3≤ c.card →
   a.card+b.card+c.card+2 * h=d+2 →
   (a.filter (2≤ ·)).card=2→ 2 ∉ a→ 3 ∉ a →
   2≤ (b.filter (2≤ ·)).card→ 2≤ (c.filter (2≤ ·)).card →
   1≤ (b.filter (3≤ ·)).card→ 1≤ (c.filter (3≤ ·)).card →
   ((∃ w,3≤ w ∧ ∀ x ∈ b,x=w∨x=1) ∨
    (∃ v,3≤ v ∧ ∀ y ∈ c,y=v∨y=1) ∨
    (∃ w v,3≤ w∧3≤ v ∧
       (∀ x ∈ b.erase 1,x=w∨x=w - 1)∧(∀ y ∈ c.erase 1,y=v∨y=v - 1))) →
   2≤ a.lcm→ 2≤ b.lcm→ 2≤ c.lcm →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

theorem main :
   H1→ H2→ H3 →
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1.H1:=by
 intro h1 h2 h3 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 hal hbl hcl hlcm;rcases _dj ha ha3 hra2 h2a with ⟨p,q,s,hq3,hqp,hs1,hpqs,ha_eq⟩
 have hbc_card:b.card+c.card+2 * h=p+q:=by
   have hac:a.card=s+2:=by rw [ha_eq];simp
   omega
 have hs_sub:d - p - q=s:=by omega
 have solve_twos_ones : ∀ (B C:Multiset ℕ),Branch d B→ Branch d C →
     B.card+C.card+2 * h=p+q→ (C.filter (3≤ ·)).card=0 →
     ∃ x y z:Perm (Fin d),
       fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C ∧
       x * y * z=1∧Transitive x y z:=by
   intro B C hB hC hBC hC0
   let B2_ms:=B.filter (2≤ ·)
   set r:=(B.filter (fun x => ¬ 2≤ x)).card
   have hB_split:B=B2_ms+Multiset.replicate r 1:=by
     have hs:=(Multiset.filter_add_not (2≤ ·) B).symm
     have hones:B.filter (fun x => ¬ 2≤ x)=Multiset.replicate r 1:=by
       rw [eq_replicate];refine ⟨rfl,fun x hx => ?_⟩;have:=hB.1 x (mem_filter.mp hx).1;have:=(mem_filter.mp hx).2;omega
     rw [← hones];exact hs
   set k:=(C.filter (2≤ ·)).card
   set m:=(C.filter (fun x => ¬ 2≤ x)).card
   have hC_split:C=Multiset.replicate k 2+Multiset.replicate m 1:=by
     have hs:=(Multiset.filter_add_not (2≤ ·) C).symm
     have htwos:C.filter (2≤ ·)=Multiset.replicate k 2:=by
       rw [eq_replicate];refine ⟨rfl,fun y hy => ?_⟩;have h2:=(mem_filter.mp hy).2
       have hnot3 : ¬ 3≤ y:=fun h3 => by
         have hm:y ∈ C.filter (3≤ ·):=mem_filter.mpr ⟨(mem_filter.mp hy).1,h3⟩
         have h0:C.filter (3≤ ·)=0:=Multiset.card_eq_zero.mp hC0
         simp [h0] at hm
       omega
     have hones:C.filter (fun x => ¬ 2≤ x)=Multiset.replicate m 1:=by
       rw [eq_replicate];refine ⟨rfl,fun y hy => ?_⟩;have:=hC.1 y (mem_filter.mp hy).1;have:=(mem_filter.mp hy).2;omega
     rw [← htwos,← hones];exact hs
   let B2:=B2_ms.sort (· ≤ ·)
   have hB2_eq:(B2:Multiset ℕ)=B2_ms:=sort_eq B2_ms (· ≤ ·)
   have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx => by
     have:x ∈ B2_ms:=by rw [← hB2_eq];exact mem_coe.mpr hx
     exact (mem_filter.mp this).2
   have hB_card:B.card=B2.length+r:=by
     have:=congrArg Multiset.card hB_split;rw [← hB2_eq] at this;simp at this;omega
   have hB_sum:d=B2.sum+r:=by
     have:=congrArg Multiset.sum hB_split;rw [hB.2.1,← hB2_eq] at this;simp at this;omega
   have hC_card:C.card=k+m:=by
     have:=congrArg Multiset.card hC_split;simp at this;omega
   have hC_sum:d=2 * k+m:=by
     have:=congrArg Multiset.sum hC_split;rw [hC.2.1] at this;simp at this;omega
   have hk_eq:k=B2.length+r+s+2 * h:=by omega
   have hex:B2.sum=2 * B2.length+m+r+2 * s+4 * h:=by omega
   rcases _cv (h+B2.length) B2 m r s h le_rfl hB2_ge2 hs1 (by omega) hex q
       (by omega) (by omega) with ⟨hpp,hqq,_,_,hcor⟩
   have hcor':_b d p q B C hpp hqq true :=
     _a hB_sum.symm (by omega) rfl
       (by rw [hB_split,← hB2_eq]) (by rw [hC_split,hk_eq]) hcor
   have hres:=_c5 hcor';rw [hs_sub,← ha_eq] at hres;exact hres
 by_cases hc0:(c.filter (3≤ ·)).card=0
 · exact solve_twos_ones b c hb hc hbc_card hc0
 · by_cases hb0:(b.filter (3≤ ·)).card=0
   · exact _cS (solve_twos_ones c b hc hb (by omega) hb0)
   · have hb_ge1:1≤ (b.filter (3≤ ·)).card:=by omega
     have hc_ge1:1≤ (c.filter (3≤ ·)).card:=by omega
     by_cases h3a:3 ∈ a
     · exact h1 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hb_ge1 hc_ge1 hal hbl hcl hlcm
     · by_cases hspec :
           (∃ w,3≤ w ∧ ∀ x ∈ b,x=w∨x=1) ∨
           (∃ v,3≤ v ∧ ∀ y ∈ c,y=v∨y=1) ∨
           (∃ w v,3≤ w∧3≤ v ∧
             (∀ x ∈ b.erase 1,x=w∨x=w - 1)∧(∀ y ∈ c.erase 1,y=v∨y=v - 1))
       · exact h3 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hb_ge1 hc_ge1 hspec hal hbl hcl hlcm
       · exact h2 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hb_ge1 hc_ge1
           (fun hx => hspec (Or.inl hx))
           (fun hx => hspec (Or.inr (Or.inl hx)))
           (fun hx => hspec (Or.inr (Or.inr hx)))
           hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1
