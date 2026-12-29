import OMAReductions.R_mo_256498_R3

-- Proof of mo-256498.R3.H2: Stembridge's q = -1 theorem for even cubes m = 2*n
-- Credit: @MonMothma1ABY for the quantum and ordinary path correspondences in reductions/mo-256498.R2.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13c0701d496846b34a721f075bfde1d82bd1dffd/reductions/mo-256498.R2.lean#L108-L1618
-- Credit: @dchaplinsky and the credited mo-256498.R2.H3 authors for proofs/mo-256498.R1.H2.lean (Pfaffian minor summation and CountTSSCPP.formula).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13c0701d496846b34a721f075bfde1d82bd1dffd/proofs/mo-256498.R1.H2.lean
-- Credit: @tanaeem-moosa for R2H4Part2 (det_cauchy, det_kuperbergS_eq) and q-integer product identities in proofs/mo-256498.R2.H4.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13c0701d496846b34a721f075bfde1d82bd1dffd/proofs/mo-256498.R2.H4.lean

namespace CountTSSCPP
open OMA.S_mo_256498 Polynomial Finset Function
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma ordinary (n : ℕ) : (Nat.card (SelfComplementary (2*n)) : ℤ)=(
 let Slice (m : ℕ):=Fin m → ℕ
 let channels (m B : ℕ) : Finset (Slice m) :=(Fintype.piFinset fun _ : Fin m=>range (B+1)).filter StrictAnti
 let pBn (r x d : ℕ) : ℤ :=
   if x ≤ d then (Nat.choose (min r x) (d-x) : ℤ) else 0
 let bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=(Matrix.of (fun i j=>pBn r (x i) (d j))).det
 let bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=∑ d ∈ channels m (2*m),bminor r x d
 let rSl (n : ℕ) : Slice n:=fun i=>n-1-i.val
 bsum n (rSl n)):=by
 let Tri (n : ℕ):={a : Fin n × Fin n // a.1 ≤ a.2}
 let Magog (n : ℕ) :=
   {f : Tri n → ℕ //
     (∀ a,f a ≤ a.val.1.val) ∧
     ∀ a b,a.val.1 ≤ b.val.1 → a.val.2 ≤ b.val.2 → f a ≤ f b}
 let upperCell {n : ℕ} (a : Tri n) (r : Fin n) : Orbit (2*n) :=⟨(⟨a.val.1.val,by omega⟩,⟨a.val.2.val,by omega⟩,⟨2*n-1-r.val,by omega⟩),by
     have:=a.property
     simp only[Fin.le_def]
     constructor <;> omega⟩
 have flipTwice {m : ℕ} (p : Orbit m) :
     reflectedOrbit (reflectedOrbit p)=p:=by
   apply Subtype.ext
   simp[reflectedOrbit]
 have forced {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) :
     upperCell a a.val.1 ∈ P.val.val:=by
   let p:=upperCell a a.val.1
   apply (P.property p).mpr
   intro he
   have hp : p ∈ P.val.val:=by
     apply P.val.property _ he
     all_goals simp only[p,upperCell,reflectedOrbit,Fin.le_def,Fin.val_rev];omega
   exact (P.property p).mp hp he
 let magogMap {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) : ℕ :=Nat.find (show ∃ r : ℕ,∃ h : r < n,upperCell a ⟨r,h⟩ ∈ P.val.val from ⟨a.val.1.val,a.val.1.isLt,forced P a⟩)
 have reached {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) :
     ∃ h : magogMap P a < n,upperCell a ⟨magogMap P a,h⟩ ∈ P.val.val:=by
   unfold magogMap;exact Nat.find_spec (show ∃ r : ℕ,∃ h : r < n,upperCell a ⟨r,h⟩ ∈ P.val.val from ⟨a.val.1.val,a.val.1.isLt,forced P a⟩)
 have magogTest {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) (r : Fin n) :
     magogMap P a ≤ r.val ↔ upperCell a r ∈ P.val.val:=by
   constructor
   . intro h
     obtain ⟨_,hp⟩ := reached P a
     apply P.val.property _ hp
     all_goals simp only[upperCell,Fin.le_def];omega
   . intro he
     unfold magogMap;exact Nat.find_min' _ (m:=r.val) ⟨r.isLt,he⟩
 let toMagog {n : ℕ} (P : SelfComplementary (2*n)) : Magog n:=by
   refine ⟨magogMap P,?_,?_⟩
   . exact fun a=>(magogTest P a a.val.1).mpr (forced P a)
   . intro a b h1 h2
     obtain ⟨hb,hm⟩ := reached P b
     apply (magogTest P a ⟨magogMap P b,hb⟩).mpr
     exact P.val.property _ hm _ h1 h2 le_rfl
 let triOf {n : ℕ} (p : Orbit (2*n)) (hp : p.val.2.1.val < n) : Tri n :=⟨(⟨p.val.1.val,lt_of_le_of_lt p.property.1 hp⟩,⟨p.val.2.1.val,hp⟩),p.property.1⟩
 let low {n : ℕ} (F : Magog n) (p : Orbit (2*n)) : Prop :=∃ hp : p.val.2.1.val < n,F.val (triOf p hp)+p.val.2.2.val < 2*n
 have lowDown {n : ℕ} {F : Magog n} {p q : Orbit (2*n)}
     (hp : low F p) (h1 : q.val.1 ≤ p.val.1)
     (h2 : q.val.2.1 ≤ p.val.2.1) (h3 : q.val.2.2 ≤ p.val.2.2) : low F q:=by
   obtain ⟨h,e⟩ := hp
   have hq : q.val.2.1.val < n:=lt_of_le_of_lt h2 h
   exact ⟨hq,lt_of_le_of_lt (Nat.add_le_add (F.property.2 (triOf q hq) (triOf p h) h1 h2) h3) e⟩
 have notLow {n : ℕ} {F : Magog n} {p : Orbit (2*n)}
     (h : n ≤ p.val.2.1.val) (e : ¬ low F (reflectedOrbit p)) :
     p.val.1.val+p.val.2.2.val < 2*n:=by
   have hm : (reflectedOrbit p).val.2.1.val < n:=by
     rw[reflectedOrbit];simp only[Fin.val_rev];omega
   have hi:=F.property.1 (triOf (reflectedOrbit p) hm)
   have hn : ¬ F.val (triOf (reflectedOrbit p) hm) +(reflectedOrbit p).val.2.2.val < 2*n:=fun hh=>e ⟨hm,hh⟩
   change F.val (triOf (reflectedOrbit p) hm) ≤ p.val.2.2.rev.val at hi
   change ¬ F.val (triOf (reflectedOrbit p) hm)+p.val.1.rev.val < 2*n at hn
   rw[Fin.val_rev] at hi hn;omega
 let fill {n : ℕ} (F : Magog n) (p : Orbit (2*n)) : Prop :=
   if p.val.2.1.val < n then low F p else ¬ low F (reflectedOrbit p)
 have fillDown {n : ℕ} {F : Magog n} {p q : Orbit (2*n)}
     (hp : fill F p) (h1 : q.val.1 ≤ p.val.1)
     (h2 : q.val.2.1 ≤ p.val.2.1) (h3 : q.val.2.2 ≤ p.val.2.2) : fill F q:=by
   unfold fill at hp ⊢
   by_cases h : p.val.2.1.val < n
   . rw[if_pos h] at hp
     rw[if_pos (show q.val.2.1.val < n by omega)]
     exact lowDown hp h1 h2 h3
   rw[if_neg h] at hp
   split
   . rename_i hq
     have hh:=notLow (le_of_not_gt h) hp
     have he : F.val (triOf q hq) ≤ q.val.1.val:=F.property.1 _
     exact ⟨hq,by omega⟩
   . intro hc
     exact hp (lowDown hc (Fin.rev_le_rev.mpr h3) (Fin.rev_le_rev.mpr h2) (Fin.rev_le_rev.mpr h1))
 have fillDual {n : ℕ} (F : Magog n) (p : Orbit (2*n)) :
     fill F p ↔ ¬ fill F (reflectedOrbit p):=by
   have e : (reflectedOrbit p).val.2.1.val < n ↔ ¬p.val.2.1.val < n:=by
     simp only[reflectedOrbit,Fin.val_rev];omega
   unfold fill;rw[flipTwice]
   by_cases hp : p.val.2.1.val < n
   . rw[if_pos hp,if_neg (fun h=>e.mp h hp),not_not]
   . rw[if_neg hp,if_pos (e.mpr hp)]
 let fromMagog {n : ℕ} (F : Magog n) : SelfComplementary (2*n):=by
   refine ⟨⟨univ.filter (fill F),?_⟩,?_⟩
   . intro p hp q h1 h2 h3
     exact mem_filter.mpr ⟨mem_univ _,fillDown (mem_filter.mp hp).2 h1 h2 h3⟩
   . intro p
     simpa only [mem_filter,mem_univ,true_and] using fillDual F p
 have fromMem {n : ℕ} (F : Magog n) (p : Orbit (2*n)) :
     p ∈ (fromMagog F).val.val ↔ fill F p:=by
   simp[fromMagog]
 have lowMem {n : ℕ} (P : SelfComplementary (2*n)) (p : Orbit (2*n))
     (hp : p.val.2.1.val < n) :
     low (toMagog P) p ↔ p ∈ P.val.val:=by
   let a:=triOf p hp
   by_cases h : p.val.2.2.val < n
   . have hm : low (toMagog P) p:=by
       have he : (toMagog P).val (triOf p hp) ≤ p.val.1.val:=(toMagog P).property.1 _
       have h1:=p.property.1
       exact ⟨hp,by omega⟩
     have hc:=forced P a
     have he : p ∈ P.val.val:=by
       apply P.val.property _ hc
       . exact le_rfl
       . exact le_rfl
       . simp only[upperCell,Fin.le_def];omega
     exact iff_of_true hm he
   let r : Fin n:=⟨2*n-1-p.val.2.2.val,by omega⟩
   have he : upperCell a r=p:=by
     apply Subtype.ext
     refine Prod.ext rfl (Prod.ext rfl ?_)
     apply Fin.ext
     simp only[upperCell,r];omega
   have ht:=magogTest P a r
   rw[he] at ht;rw[← ht]
   have hr : r.val=2*n-1-p.val.2.2.val:=rfl
   constructor
   . rintro ⟨_,hf⟩
     change magogMap P a+p.val.2.2.val < 2*n at hf
     omega
   . intro hf
     refine ⟨hp,?_⟩
     change magogMap P a+p.val.2.2.val < 2*n
     omega
 let magogEquiv (n : ℕ) :
     SelfComplementary (2*n) ≃ Magog n:={
   toFun:=toMagog
   invFun:=fromMagog
   left_inv P:=by
     apply Subtype.ext
     apply Subtype.ext
     apply Finset.ext
     intro p
     rw[fromMem];unfold fill
     split
     . exact lowMem _ _ (by assumption)
     . rename_i h
       have hr : (reflectedOrbit p).val.2.1.val < n:=by
         simp only[reflectedOrbit,Fin.val_rev];omega
       rw[lowMem _ _ hr];exact (P.property p).symm
   right_inv F:=by
     apply Subtype.ext
     funext a
     change magogMap (fromMagog F) a=F.val a
     have he (r : Fin n) : magogMap (fromMagog F) a ≤ r.val ↔ F.val a ≤ r.val:=by
       rw[magogTest,fromMem];unfold fill;rw[if_pos (show (upperCell a r).val.2.1.val < n from a.val.2.isLt)]
       constructor
       . rintro ⟨_,h⟩
         change F.val a+(2*n-1-r.val) < 2*n at h
         omega
       . intro h
         refine ⟨a.val.2.isLt,?_⟩
         change F.val a+(2*n-1-r.val) < 2*n
         omega
     exact le_antisymm
       ((he ⟨F.val a,lt_of_le_of_lt (F.property.1 a) a.val.1.isLt⟩).mpr le_rfl)
       ((he ⟨magogMap (fromMagog F) a,(reached (fromMagog F) a).choose⟩).mp le_rfl) }
 let choices (b x : ℕ) : Finset ℕ := Icc x (if b < x then x+1 else x)
 have memChoices {b x y : ℕ} :
     y ∈ choices b x ↔ x ≤ y ∧ y ≤ x+1 ∧ (x ≤ b → y=x):=by
   unfold choices;rw[mem_Icc]
   split <;> omega
 let Slice (m : ℕ):=Fin m → ℕ
 let advance {m : ℕ} (b : ℕ) (x : Slice m) : Finset (Slice m) :=(Fintype.piFinset (fun i=>choices b (x i))).filter StrictAnti
 have memAdvance {m b : ℕ} {x y : Slice m} :
     y ∈ advance b x ↔ (∀ i,y i ∈ choices b (x i)) ∧ StrictAnti y:=by
   unfold advance;rw[mem_filter,Fintype.mem_piFinset]
 let channels (m B : ℕ) : Finset (Slice m) :=(Fintype.piFinset fun _ : Fin m=>range (B+1)).filter StrictAnti
 have mCh {m B : ℕ} {x : Slice m} :
     x ∈ channels m B ↔ (∀ i,x i ≤ B) ∧ StrictAnti x:=by
   unfold channels;rw[mem_filter,Fintype.mem_piFinset]
   simp
 let pBn (r x d : ℕ) : ℤ :=
   if x ≤ d then (Nat.choose (min r x) (d-x) : ℤ) else 0
 have binomZero (x d : ℕ) :
     pBn 0 x d=if x=d then 1 else 0:=by
   by_cases he : x=d
   . subst d;simp[pBn]
   . by_cases ht : x ≤ d
     . have hz:=Nat.choose_eq_zero_of_lt (show 0 < d-x by omega)
       simp[pBn,he,ht,hz]
     . simp[pBn,he,ht]
 have binomMove (r x d : ℕ) :
     pBn (r+1) x d=∑ y ∈ choices r x,pBn r y d:=by
   by_cases hx : x ≤ r
   . have e : choices r x={x}:=by ext a;rw[memChoices,mem_singleton];omega
     rw[e,sum_singleton]
     simp[pBn,min_eq_right hx,min_eq_right (show x ≤ r+1 by omega)]
   . have e : choices r x={x,x+1}:=by ext a;rw[memChoices,mem_insert,mem_singleton];omega
     rw[e,sum_insert (by simp),sum_singleton];unfold pBn
     rw[min_eq_left (show r+1 ≤ x by omega),min_eq_left (show r ≤ x by omega),
         min_eq_left (show r ≤ x+1 by omega)]
     rcases lt_trichotomy d x with hd|he|hd
     . simp[show ¬ x ≤ d by omega,show ¬ x+1 ≤ d by omega]
     . subst d;simp
     . rw[if_pos hd.le,if_pos hd.le,if_pos (show x+1 ≤ d by omega),show d-x=d-(x+1)+1 by omega,
           Nat.choose_succ_succ,Nat.cast_add,add_comm]
 let bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=(Matrix.of (fun i j=>pBn r (x i) (d j))).det
 have binomExpand {m : ℕ} (r : ℕ) (x d : Slice m) (hx : StrictAnti x) :
     bminor (r+1) x d=∑ y ∈ advance r x,bminor r y d:=by
   let F:=(Matrix.detRowAlternating (n:=Fin m) (R:=ℤ)).toMultilinearMap
   let v:=fun (_ : Fin m) (a : ℕ) (j : Fin m)=>pBn r a (d j)
   let u:=fun i=>choices r (x i)
   have he : bminor (r+1) x d=F (fun i=>∑ a ∈ u i,v i a):=by
     unfold bminor
     change Matrix.det _=Matrix.det (Matrix.of _)
     congr 1
     ext i j : 1
     change pBn (r+1) (x i) (d j)=(∑ a ∈ u i,v i a) j
     rw[binomMove,Finset.sum_apply]
   rw[he,F.map_sum_finset];unfold advance;symm
   apply sum_subset (filter_subset _ _)
   intro y hy hn
   have hc:=Fintype.mem_piFinset.mp hy
   have hne : ¬StrictAnti y:=fun h=>hn (mem_filter.mpr ⟨hy,h⟩)
   unfold StrictAnti at hne
   push Not at hne
   obtain ⟨i,j,hij,hij'⟩ := hne
   have heq : y i=y j:=by
     have hi:=memChoices.mp (hc i)
     have hj:=memChoices.mp (hc j)
     have:=hx hij
     omega
   unfold bminor
   apply Matrix.det_zero_of_row_eq hij.ne
   funext k
   simp[heq]
 have binomInitial {m : ℕ} (x d : Slice m)
     (hx : StrictAnti x) (hd : StrictAnti d) :
     bminor 0 x d=if x=d then 1 else 0:=by
   unfold bminor
   split
   . rename_i h
     subst d
     have he : Matrix.of (fun i j=>pBn 0 (x i) (x j))=1:=by
       ext i j : 1
       simp[binomZero,Matrix.one_apply,hx.injective.eq_iff]
     rw[he,Matrix.det_one]
   . rename_i hne
     rw[Matrix.det_apply']
     refine sum_eq_zero fun σ _=>?_
     have hdiff : ∃ i,x (σ i) ≠ d i:=by
       by_contra! h
       have hm : StrictMono σ := by
         intro i j hij
         apply hx.lt_iff_gt.mp
         rw[h,h];exact hd hij
       have hi : (⇑σ)=id:=le_antisymm hm.le_id hm.id_le
       exact hne (funext fun i=>by simpa only [hi,id_eq] using h i)
     obtain ⟨i,hi⟩ := hdiff
     rw[prod_eq_zero (mem_univ i) (by simp[binomZero,hi]),mul_zero]
 let bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=∑ d ∈ channels m (2*m),bminor r x d
 have bsumZero {m : ℕ} (x : Slice m) (hx : StrictAnti x) :
     bsum 0 x=if (∀ i,x i ≤ 2*m) then 1 else 0:=by
   unfold bsum
   trans ∑ d ∈ channels m (2*m),if x=d then (1 : ℤ) else 0
   . exact sum_congr rfl fun d hd=>binomInitial x d hx (mCh.mp hd).2
   . erw[sum_ite_eq]
     by_cases h : ∀ i,x i ≤ 2*m
     . have hm : x ∈ channels m (2*m):=mCh.mpr ⟨h,hx⟩
       rw[if_pos hm,if_pos h]
     . have hm : x ∉ channels m (2*m):=fun e=>h (mCh.mp e).1
       rw[if_neg hm,if_neg h]
 have bsumStep {m : ℕ} (r : ℕ) (x : Slice m) (hx : StrictAnti x) :
     bsum (r+1) x=∑ y ∈ advance r x,bsum r y:=by
   unfold bsum;simp_rw[binomExpand r x _ hx];rw[sum_comm]
 let Ribbon {m : ℕ} (r : ℕ) (x : Slice m) :=
   {z : ℕ → Slice m //
     (∀ t,r ≤ t → z t=x) ∧ (∀ t,StrictAnti (z t)) ∧
     (∀ t i,z t i ∈ choices t (z (t+1) i))}
 have ribbonRow {m r : ℕ} {x : Slice m} (z : Ribbon (r+1) x) :
     z.val r ∈ advance r x:=by
   rw[memAdvance]
   refine ⟨fun i=>?_,z.property.2.1 r⟩
   have:=z.property.2.2 r i
   rwa [z.property.1 _ le_rfl] at this
 let chopRibbon {m r : ℕ} {x : Slice m} (z : Ribbon (r+1) x) :
     Ribbon r (z.val r):=by
   refine ⟨fun t=>z.val (min r t),?_,fun t=>z.property.2.1 _,?_⟩
   . intro t ht;dsimp only;rw[min_eq_left ht]
   . intro t i
     dsimp only
     by_cases ht : r ≤ t
     . rw[min_eq_left ht,min_eq_left (show r ≤ t+1 by omega),memChoices]
       omega
     . rw[min_eq_right (by omega : t ≤ r),min_eq_right (by omega : t+1 ≤ r)];exact z.property.2.2 t i
 let extendRibbon {m r : ℕ} {x y : Slice m} (hx : StrictAnti x)
     (hy : y ∈ advance r x) (z : Ribbon r y) : Ribbon (r+1) x:=by
   refine ⟨fun t=>if t ≤ r then z.val t else x,?_,?_,?_⟩
   . intro t ht;dsimp only;rw[if_neg (by omega)]
   . intro t;dsimp only;split;exact z.property.2.1 _;exact hx
   . intro t i
     dsimp only
     rcases lt_trichotomy t r with h|h|h
     . rw[if_pos h.le,if_pos (by omega)];exact z.property.2.2 t i
     . subst t;rw[if_pos le_rfl,if_neg (by omega),z.property.1 _ le_rfl];exact (memAdvance.mp hy).1 i
     . rw[if_neg (by omega),if_neg (by omega),memChoices];omega
 have ribHEq {m r : ℕ} {x y : Slice m} {a : Ribbon r x} {b : Ribbon r y}
     (h : x=y) (he : a.val=b.val) : HEq a b:=by
   subst y;exact heq_of_eq (Subtype.ext he)
 let ribbonEquiv {m r : ℕ} {x : Slice m} (hx : StrictAnti x) :
     Ribbon (r+1) x ≃ Σ y : ↥(advance r x),Ribbon r y.val:={
   toFun z:=⟨⟨z.val r,ribbonRow z⟩,chopRibbon z⟩
   invFun u:=extendRibbon hx u.1.property u.2
   left_inv z:=by
     apply Subtype.ext
     funext t
     change (if t ≤ r then z.val (min r t) else x)=z.val t
     split
     . rw[min_eq_right (by omega : t ≤ r)]
     . exact (z.property.1 _ (by omega)).symm
   right_inv:=by
     rintro ⟨⟨y,hy⟩,z⟩
     apply Sigma.ext
     . apply Subtype.ext
       change (if r ≤ r then z.val r else x)=y
       rw[if_pos le_rfl,z.property.1 _ le_rfl]
     . apply ribHEq
       . change (if r ≤ r then z.val r else x)=y
         rw[if_pos le_rfl,z.property.1 _ le_rfl]
       funext t
       change (if min r t ≤ r then z.val (min r t) else x)=z.val t
       rw[if_pos (min_le_left _ _)]
       rcases le_total r t with h|h
       . rw[min_eq_left h,z.property.1 _ le_rfl,z.property.1 t h]
       . rw[min_eq_right h] }
 have singleRibbon {m : ℕ} {x : Slice m} (hx : StrictAnti x) :
     Subsingleton (Ribbon 0 x) ∧ Nonempty (Ribbon 0 x):=by
   constructor
   . constructor
     intro g h
     apply Subtype.ext
     funext t
     rw[g.property.1 t (Nat.zero_le _),h.property.1 t (Nat.zero_le _)]
   . refine ⟨⟨fun _=>x,fun _ _=>rfl,fun _=>hx,?_⟩⟩
     intro t i;dsimp only;rw[memChoices];omega
 have finiteRibbon {m : ℕ} (r : ℕ) (x : Slice m) (hx : StrictAnti x) :
     Finite (Ribbon r x):=by
   induction r generalizing x with
   | zero =>
     have hs:=(singleRibbon hx).1
     infer_instance
   | succ r ih =>
     have hf (y : ↥(advance r x)) : Finite (Ribbon r y.val) :=ih _ (memAdvance.mp y.property).2
     exact Finite.of_injective (ribbonEquiv hx) (ribbonEquiv hx).injective
 have ribbonCount {m : ℕ} (r : ℕ) (x : Slice m)
     (hx : StrictAnti x) (hb : ∀ i,x i+r ≤ 2*m) :
     (Nat.card (Ribbon r x) : ℤ)=bsum r x:=by
   induction r generalizing x with
   | zero =>
     rw[bsumZero x hx,if_pos (by simpa using hb),Nat.card_eq_one_iff_unique.mpr (singleRibbon hx),Nat.cast_one]
   | succ r ih =>
     have hf (y : ↥(advance r x)) : Finite (Ribbon r y.val) :=finiteRibbon r _ (memAdvance.mp y.property).2
     rw[bsumStep r x hx,Nat.card_congr (ribbonEquiv hx)];rw[Nat.card_sigma,Nat.cast_sum];rw[← Finset.sum_coe_sort (advance r x) (bsum r)]
     apply sum_congr rfl
     intro y _
     apply ih y.val (memAdvance.mp y.property).2
     intro i
     have:=memChoices.mp ((memAdvance.mp y.property).1 i)
     have hi:=hb i
     omega
 let rSl (n : ℕ) : Slice n:=fun i=>n-1-i.val
 let Nexus (n : ℕ):=Ribbon n (rSl n)
 let triangleCell (n u t : ℕ) (hu : u+t < n) : Tri n :=⟨(⟨n-1-(u+t),by omega⟩,⟨n-1-u,by omega⟩),by simp only[Fin.le_def];omega⟩
 let covers {n : ℕ} (f : Magog n) (i : Fin n) (t u : ℕ) : Prop :=∃ hu : u+t < n,i.val < f.val (triangleCell n u t hu)
 have less {n : ℕ} {f : Magog n} {i j : Fin n} {t u s v : ℕ}
     (h : covers f i t u) (h1 : j ≤ i) (h2 : v ≤ u) (h3 : v+s ≤ u+t) :
     covers f j s v:=by
   obtain ⟨hu,h⟩ := h
   have hv : v+s < n:=by omega
   refine ⟨hv,lt_of_le_of_lt h1 (lt_of_lt_of_le h (f.property.2 _ _ ?_ ?_))⟩
   all_goals simp only[triangleCell,Fin.le_def];omega
 have coverBound {n : ℕ} {f : Magog n} {i : Fin n} {t u : ℕ}
     (h : covers f i t u) : u+t < rSl n i:=by
   obtain ⟨hu,h⟩ := h
   have he:=f.property.1 (triangleCell n u t hu)
   simp only[triangleCell] at he h;unfold rSl;omega
 have firstMissing {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ) :
     ∃ u,¬ covers f i t u:=by
   refine ⟨n,?_⟩
   rintro ⟨h,_⟩
   omega
 let cut {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ) :=Nat.find (firstMissing f i t)
 have cutTest {n : ℕ} {f : Magog n} {i : Fin n} {t u : ℕ} :
     u < cut f i t ↔ covers f i t u:=by
   constructor
   . intro h
     exact of_not_not (Nat.find_min (firstMissing f i t) h)
   . intro h
     by_contra! hn
     apply Nat.find_spec (firstMissing f i t)
     exact less h le_rfl hn (Nat.add_le_add_right hn t)
 have cutoff {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ)
     (ht : rSl n i ≤ t) : cut f i t=0:=by
   by_contra! hn
   have:=coverBound (cutTest.mp (show 0 < cut f i t by omega))
   omega
 let tracks {n : ℕ} (f : Magog n) : Nexus n:=by
   refine ⟨fun t i=>rSl n i+cut f i t,?_,?_,?_⟩
   . intro t ht
     funext i
     exact Nat.add_eq_left.mpr (cutoff f i t (by unfold rSl;omega))
   . intro t i j hij
     have hc : cut f j t ≤ cut f i t:=by
       by_contra! hn
       exact (lt_irrefl _) (cutTest.mpr (less (cutTest.mp hn) hij.le le_rfl le_rfl))
     change rSl n j+cut f j t < rSl n i+cut f i t
     unfold rSl;omega
   . intro t i
     have h1 : cut f i (t+1) ≤ cut f i t:=by
       by_contra! hn
       exact (lt_irrefl _) (cutTest.mpr (less (cutTest.mp hn) le_rfl le_rfl (by omega)))
     have h2 : cut f i t ≤ cut f i (t+1)+1:=by
       by_contra! hn
       have he : covers f i (t+1) (cut f i (t+1)):=less (cutTest.mp hn) le_rfl (by omega) (by omega)
       exact (lt_irrefl _) (cutTest.mpr he)
     dsimp only;rw[memChoices]
     have h3:=cutoff f i t
     by_cases he : rSl n i ≤ t
     . specialize h3 he;omega
     . omega
 have rowBounds {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :
     rSl n i ≤ z.val t i ∧ z.val t i ≤ rSl n i+(rSl n i-t):=by
   by_cases h : t ≤ n
   . induction h using Nat.decreasingInduction with
     | self=>rw[z.property.1 n le_rfl];omega
     | of_succ t ht ih =>
       have he:=memChoices.mp (z.property.2.2 t i)
       omega
   . rw[z.property.1 t (by omega)];omega
 let depth {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :=z.val t i-rSl n i
 have columnWeak {n : ℕ} (z : Nexus n) {i j : Fin n} (t : ℕ) (hij : i ≤ j) :
     depth z j t ≤ depth z i t:=by
   cases n with
   | zero=>exact Fin.elim0 i
   | succ m=>induction j using Fin.induction with
     | zero =>
       have he : i=0:=le_antisymm hij (Fin.zero_le _)
       rw[he]
     | succ j ih =>
       rcases hij.eq_or_lt with he|hl
       . rw[he]
       have hs : j.succ.val=j.castSucc.val+1:=rfl
       apply le_trans _ (ih (by omega))
       have he:=z.property.2.1 t (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
       unfold depth rSl;omega
 have across {n : ℕ} (z : Nexus n) (i : Fin n) {s t : ℕ} (hst : s ≤ t) :
     depth z i t ≤ depth z i s ∧ depth z i s+s ≤ depth z i t+t:=by
   unfold depth
   induction t,hst using Nat.le_induction with
   | base=>exact ⟨le_rfl,le_rfl⟩
   | succ t _ ih =>
     have:=memChoices.mp (z.property.2.2 t i)
     omega
 let rightGap {n : ℕ} (a : Tri n):=n-1-a.val.2.val
 let triangleGap {n : ℕ} (a : Tri n):=a.val.2.val-a.val.1.val
 let hit {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n) : Prop :=rightGap a < depth z i (triangleGap a)
 have hitBound {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n)
     (h : hit z a i) : i.val < a.val.1.val:=by
   have hb:=(rowBounds z i (triangleGap a)).2
   have ha:=a.property
   unfold hit rightGap depth at h;unfold rSl triangleGap at hb h;omega
 have hitMono {n : ℕ} (z : Nexus n) (a b : Tri n) (i : Fin n)
     (h1 : a.val.1 ≤ b.val.1) (h2 : a.val.2 ≤ b.val.2) (h : hit z a i) :
     hit z b i:=by
   have ha:=a.property
   have hb:=b.property
   unfold hit rightGap triangleGap at h ⊢
   rcases le_total (a.val.2.val-a.val.1.val) (b.val.2.val-b.val.1.val) with he|he
   . have:=across z i he;omega
   . have:=across z i he;omega
 have foundEmpty {n : ℕ} (z : Nexus n) (a : Tri n) :
     ∃ j : ℕ,∃ hj : j < n,¬hit z a ⟨j,hj⟩ :=
   ⟨a.val.1.val,a.val.1.isLt,fun h=>lt_irrefl _ (hitBound z a _ h)⟩
 let rankAt {n : ℕ} (z : Nexus n) (a : Tri n) :=Nat.find (foundEmpty z a)
 have rankAbsent {n : ℕ} (z : Nexus n) (a : Tri n) :
     ∃ h : rankAt z a < n,¬ hit z a ⟨rankAt z a,h⟩ := Nat.find_spec (foundEmpty z a)
 have rankTest {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n) :
     i.val < rankAt z a ↔ hit z a i:=by
   constructor
   . intro h
     exact of_not_not (fun he=>Nat.find_min (foundEmpty z a) h ⟨i.isLt,he⟩)
   . intro h
     by_contra! hn
     obtain ⟨hr,hneg⟩ := rankAbsent z a
     exact hneg (lt_of_lt_of_le h (columnWeak z (triangleGap a) (show (⟨rankAt z a,hr⟩ : Fin n) ≤ i from hn)))
 let fromTracks {n : ℕ} (z : Nexus n) : Magog n:=by
   refine ⟨rankAt z,?_,?_⟩
   . intro a
     by_contra! hn
     exact lt_irrefl _ (hitBound z a a.val.1 ((rankTest z a a.val.1).mp hn))
   . intro a b h1 h2
     by_contra! hn
     obtain ⟨hr,hneg⟩ := rankAbsent z b
     exact hneg (hitMono z a b _ h1 h2 ((rankTest z a ⟨_,hr⟩).mp hn))
 have sourceCoords {n : ℕ} (a : Tri n) :
     ∃ h : rightGap a+triangleGap a < n,triangleCell n (rightGap a) (triangleGap a) h=a:=by
   have ha:=a.property
   unfold rightGap triangleGap
   refine ⟨by omega,?_⟩
   apply Subtype.ext
   apply Prod.ext <;> apply Fin.ext <;> simp only[triangleCell] <;> omega
 have cellGaps {n u t : ℕ} (h : u+t < n) :
     rightGap (triangleCell n u t h)=u ∧ triangleGap (triangleCell n u t h)=t:=by
   simp only[rightGap,triangleGap,triangleCell];omega
 have hitTracks {n : ℕ} (f : Magog n) (a : Tri n) (i : Fin n) :
     hit (tracks f) a i ↔ i.val < f.val a:=by
   unfold hit
   change rightGap a < rSl n i+cut f i (triangleGap a)-rSl n i ↔ _
   rw[Nat.add_sub_cancel_left,cutTest]
   obtain ⟨h,e⟩ := sourceCoords a
   constructor
   . rintro ⟨_,he⟩
     rwa [e] at he
   . intro he
     exact ⟨h,e.symm ▸ he⟩
 have cutFrom {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :
     cut (fromTracks z) i t=depth z i t:=by
   have he (u : ℕ) : u < cut (fromTracks z) i t ↔ u < depth z i t:=by
     rw[cutTest]
     constructor
     . rintro ⟨hu,h⟩
       have hh:=(rankTest z (triangleCell n u t hu) i).mp h
       unfold hit at hh
       rwa [(cellGaps hu).1,(cellGaps hu).2] at hh
     . intro h
       have hb:=rowBounds z i t
       unfold depth at h;unfold rSl at hb h
       have hu : u+t < n:=by omega
       refine ⟨hu,(rankTest z _ i).mpr ?_⟩
       unfold hit;rw[(cellGaps hu).1,(cellGaps hu).2];exact h
   have ha:=he (cut (fromTracks z) i t)
   have hb:=he (depth z i t)
   omega
 let magogPaths (n : ℕ) : Magog n ≃ Nexus n:={
   toFun:=tracks
   invFun:=fromTracks
   left_inv f:=by
     apply Subtype.ext
     funext a
     have he (i : Fin n):=(rankTest (tracks f) a i).trans (hitTracks f a i)
     change rankAt (tracks f) a=f.val a
     obtain ⟨hr,_⟩ := rankAbsent (tracks f) a
     have hf:=lt_of_le_of_lt (f.property.1 a) a.val.1.isLt
     have hu : rankAt (tracks f) a < rankAt (tracks f) a ↔ rankAt (tracks f) a < f.val a :=he ⟨_,hr⟩
     have hv : f.val a < rankAt (tracks f) a ↔ f.val a < f.val a:=he ⟨_,hf⟩
     omega
   right_inv z:=by
     apply Subtype.ext
     funext t i
     change rSl n i+cut (fromTracks z) i t=z.val t i
     rw[cutFrom];unfold depth;rw[Nat.add_sub_of_le (rowBounds z i t).1] }
 have magogDet (n : ℕ) : (Nat.card (Magog n) : ℤ)=bsum n (rSl n):=by
   rw[Nat.card_congr (magogPaths n)]
   apply ribbonCount
   . intro i j hij
     unfold rSl;omega
   . intro i;unfold rSl;omega
 rw[Nat.card_congr (magogEquiv n)];exact magogDet n
end CountTSSCPP
open Finset BigOperators
namespace OMA.Proof_mo_256498_R2_H3
private abbrev Slice (m : ℕ):=Fin m → ℕ
private def channels (m B : ℕ) : Finset (Slice m) :=(Fintype.piFinset fun _ : Fin m=>range (B+1)).filter StrictAnti
private def pBn (r x d : ℕ) : ℤ :=
 if x ≤ d then (Nat.choose (min r x) (d-x) : ℤ) else 0
private def bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=(Matrix.of (fun i j=>pBn r (x i) (d j))).det
def bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=∑ d ∈ channels m (2*m),bminor r x d
def rSl (n : ℕ) : Slice n:=fun i=>n-1-i.val
private lemma mCh {m B : ℕ} {x : Slice m} :
   x ∈ channels m B ↔ (∀ i,x i ≤ B) ∧ StrictAnti x:=by
 simp[channels,Fintype.mem_piFinset]
private lemma oeRq {k : ℕ} (f g : Fin k ↪o ℕ) (h : Set.range f=Set.range g) :
   f=g:=by
 cases k with
 | zero=>ext i;exact Fin.elim0 i
 | succ m =>
   have hle : ∀ (a b : Fin (m+1) ↪o ℕ),Set.range a=Set.range b → ∀ i : Fin (m+1),a i ≤ b i:=by
     intro a b hab i
     induction i using Fin.induction with
     | zero =>
       obtain ⟨j,hj⟩ : b 0 ∈ Set.range a:=hab ▸ ⟨0,rfl⟩
       rw[← hj];exact a.monotone (Fin.zero_le j)
     | succ i ih =>
       obtain ⟨j,hj⟩ : b i.succ ∈ Set.range a:=hab ▸ ⟨i.succ,rfl⟩
       by_contra hlt;push Not at hlt
       have hji : i.castSucc < j:=by
         by_contra hle;push Not at hle
         have h1 : a j ≤ a i.castSucc:=a.monotone hle
         have h2 : a i.castSucc ≤ b i.castSucc:=ih
         have h3 : b i.castSucc < b i.succ:=b.strictMono Fin.castSucc_lt_succ
         omega
       have hle2 : a i.succ ≤ b i.succ:=(a.monotone (Nat.succ_le_of_lt hji)).trans_eq hj
       exact not_lt_of_ge hle2 hlt
   ext i
   exact le_antisymm (hle f g h i) (hle g f h.symm i)
section PfOn
variable {R : Type*} [CommRing R]
private def sPr (s : Finset ℕ) (a b : ℕ) : R :=
 if a < b then (-1 : R)^((s.filter fun x=>a < x ∧ x < b).card)
 else -(-1 : R)^((s.filter fun x=>b < x ∧ x < a).card)
private lemma sgnPair_comm (s : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
   sPr (R:=R) s b a = -sPr (R:=R) s a b:=by
 unfold sPr
 rcases lt_or_gt_of_ne hab with h | h
 . simp[h,not_lt.mpr h.le]
 . simp[h,not_lt.mpr h.le]
private lemma sgnPair_eq_pow_lt (s : Finset ℕ) {a b : ℕ} (ha : a ∈ s) (_hb : b ∈ s) (hab : a < b) :
   sPr (R:=R) s a b =(-1 : R)^((s.filter (· < a)).card+(s.filter (· < b)).card+1):=by
 unfold sPr;rw[if_pos hab]
 have hpart : (s.filter (· < b)) =insert a ((s.filter (· < a)) ∪ (s.filter fun x=>a < x ∧ x < b)):=by
   ext x;simp only[mem_filter,mem_insert,mem_union]
   constructor
   . intro ⟨hx,hxb⟩
     rcases lt_trichotomy x a with h | h | h
     . exact Or.inr (Or.inl ⟨hx,h⟩)
     . exact Or.inl h
     . exact Or.inr (Or.inr ⟨hx,h,hxb⟩)
   . rintro (rfl | ⟨hx,hxa⟩ | ⟨hx,_,hxb⟩)
     . exact ⟨ha,hab⟩
     . exact ⟨hx,lt_trans hxa hab⟩
     . exact ⟨hx,hxb⟩
 have hdisj : Disjoint (s.filter (· < a)) (s.filter fun x=>a < x ∧ x < b):=by
   rw[disjoint_left];intro x hx1 hx2;simp only[mem_filter] at hx1 hx2;omega
 have hna : a ∉ (s.filter (· < a)) ∪ (s.filter fun x=>a < x ∧ x < b):=by
   simp[mem_union,mem_filter]
 have hcard : (s.filter (· < b)).card =(s.filter (· < a)).card+(s.filter fun x=>a < x ∧ x < b).card+1:=by
   rw[hpart,card_insert_of_notMem hna,card_union_of_disjoint hdisj]
 rw[hcard]
 have heq : (s.filter (· < a)).card +((s.filter (· < a)).card+(s.filter fun x=>a < x ∧ x < b).card+1)+1 =(s.filter fun x=>a < x ∧ x < b).card+2*((s.filter (· < a)).card+1):=by ring
 rw[heq,pow_add,pow_mul,show (-1 : R)^2=1 by ring,one_pow,mul_one]
private lemma card_filter_lt_erase (s : Finset ℕ) (a x : ℕ) (ha : a ∈ s) :
   ((s.erase a).filter (· < x)).card =(s.filter (· < x)).card-(if a < x then 1 else 0):=by
 by_cases hax : a < x
 . rw[if_pos hax]
   have : (s.erase a).filter (· < x)=(s.filter (· < x)).erase a:=by
     ext y;simp[mem_filter,mem_erase,and_comm,and_left_comm]
   rw[this,card_erase_of_mem (mem_filter.mpr ⟨ha,hax⟩)]
 . rw[if_neg hax,Nat.sub_zero];congr 1;ext y;simp only[mem_filter,mem_erase]
   constructor
   . exact fun ⟨⟨_,hy⟩,hyx⟩ => ⟨hy,hyx⟩
   . exact fun ⟨hy,hyx⟩ => ⟨⟨fun e=>hax (e ▸ hyx),hy⟩,hyx⟩
private lemma card_filter_lt_erase2 (s : Finset ℕ) {a b x : ℕ}
   (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
   (((s.erase a).erase b).filter (· < x)).card +(if a < x then 1 else 0)+(if b < x then 1 else 0) =(s.filter (· < x)).card+0:=by
 have h1:=card_filter_lt_erase (s.erase a) b x (mem_erase.mpr ⟨hab.symm,hb⟩)
 have h2:=card_filter_lt_erase s a x ha
 have h1le : (if b < x then 1 else 0) ≤ ((s.erase a).filter (· < x)).card:=by
   split_ifs with h
   . exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm,hb⟩,h⟩⟩
   . omega
 have h2le : (if a < x then 1 else 0) ≤ (s.filter (· < x)).card:=by
   split_ifs with h
   . exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩⟩
   . omega
 omega
private lemma sgnPair_pow_mod2 {α : ℕ} {β : ℕ} (h : α % 2 = β % 2) :
   (-1 : R) ^ α = (-1 : R) ^ β := by
 have hdiv : ∀ n : ℕ,(-1 : R)^n=(-1 : R)^(n % 2):=fun n=>by
   conv_lhs=>rw[← Nat.div_add_mod n 2,pow_add,pow_mul,show (-1 : R)^2=1 by ring,
                   one_pow,one_mul]
 rw[hdiv α,hdiv β,h]
private lemma sgnPair_comm_four (s : Finset ℕ) {a b c d : ℕ}
   (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
   (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
   sPr (R:=R) s a b*sPr (R:=R) ((s.erase a).erase b) c d =sPr (R:=R) s c d*sPr (R:=R) ((s.erase c).erase d) a b:=by
 have hc' : c ∈ (s.erase a).erase b:=mem_erase.mpr ⟨hbc.symm,mem_erase.mpr ⟨hac.symm,hc⟩⟩
 have hd' : d ∈ (s.erase a).erase b:=mem_erase.mpr ⟨hbd.symm,mem_erase.mpr ⟨had.symm,hd⟩⟩
 have ha' : a ∈ (s.erase c).erase d:=mem_erase.mpr ⟨had,mem_erase.mpr ⟨hac,ha⟩⟩
 have hb' : b ∈ (s.erase c).erase d:=mem_erase.mpr ⟨hbd,mem_erase.mpr ⟨hbc,hb⟩⟩
 suffices hmain : ∀ {a b c d : ℕ},a ∈ s → b ∈ s → c ∈ s → d ∈ s →
     a ≠ c → a ≠ d → b ≠ c → b ≠ d → a < b → c < d →
     sPr (R:=R) s a b*sPr (R:=R) ((s.erase a).erase b) c d =sPr (R:=R) s c d*sPr (R:=R) ((s.erase c).erase d) a b by
   rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
   . exact hmain ha hb hc hd hac had hbc hbd h1 h2
   . rw[sgnPair_comm s hcd.symm,sgnPair_comm ((s.erase a).erase b) hcd.symm]
     have hswap : (s.erase c).erase d=(s.erase d).erase c:=erase_right_comm
     rw[hswap]
     have:=hmain ha hb hd hc had hac hbd hbc h1 h2
     linear_combination -this
   . rw[sgnPair_comm s hab.symm,sgnPair_comm ((s.erase c).erase d) hab.symm]
     have hswap : (s.erase a).erase b=(s.erase b).erase a:=erase_right_comm
     rw[hswap]
     have:=hmain hb ha hc hd hbc hbd hac had h1 h2
     linear_combination -this
   . rw[sgnPair_comm s hab.symm,sgnPair_comm s hcd.symm,sgnPair_comm ((s.erase a).erase b) hcd.symm,sgnPair_comm ((s.erase c).erase d) hab.symm];rw[erase_right_comm (s:=s) (a:=a) (b:=b),erase_right_comm (s:=s) (a:=c) (b:=d)]
     have:=hmain hb ha hd hc hbd hbc had hac h1 h2
     linear_combination this
 clear ha hb hc hd hab hac had hbc hbd hcd hc' hd' ha' hb'
 intro a b c d ha hb hc hd hac had hbc hbd hab hcd
 have hc' : c ∈ (s.erase a).erase b:=mem_erase.mpr ⟨hbc.symm,mem_erase.mpr ⟨hac.symm,hc⟩⟩
 have hd' : d ∈ (s.erase a).erase b:=mem_erase.mpr ⟨hbd.symm,mem_erase.mpr ⟨had.symm,hd⟩⟩
 have ha' : a ∈ (s.erase c).erase d:=mem_erase.mpr ⟨had,mem_erase.mpr ⟨hac,ha⟩⟩
 have hb' : b ∈ (s.erase c).erase d:=mem_erase.mpr ⟨hbd,mem_erase.mpr ⟨hbc,hb⟩⟩
 rw[sgnPair_eq_pow_lt s ha hb hab,sgnPair_eq_pow_lt _ hc' hd' hcd,sgnPair_eq_pow_lt s hc hd hcd,sgnPair_eq_pow_lt _ ha' hb' hab,← pow_add,← pow_add]
 apply sgnPair_pow_mod2
 have h1:=card_filter_lt_erase2 s ha hb hab.ne (x:=c)
 have h2:=card_filter_lt_erase2 s ha hb hab.ne (x:=d)
 have h3:=card_filter_lt_erase2 s hc hd hcd.ne (x:=a)
 have h4:=card_filter_lt_erase2 s hc hd hcd.ne (x:=b)
 split_ifs at h1 h2 h3 h4 <;> omega
private lemma sgnPair_swap_ac_bd (s : Finset ℕ) {a b c d : ℕ}
   (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
   (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
   sPr (R:=R) s a c*sPr (R:=R) ((s.erase a).erase c) b d =-sPr (R:=R) s a d*sPr (R:=R) ((s.erase a).erase d) b c:=by
 have hmod_pair : ∀ {t : Finset ℕ} {x y : ℕ},x ∈ t → y ∈ t → x ≠ y →
     sPr (R:=R) t x y =(if x < y then (1 : R) else -1) *(-1 : R)^((t.filter (· < x)).card+(t.filter (· < y)).card+1):=by
   intro t x y hx hy hxy
   rcases lt_or_gt_of_ne hxy with h | h
   . rw[if_pos h,one_mul,sgnPair_eq_pow_lt t hx hy h]
   . rw[if_neg (not_lt.mpr h.le),neg_one_mul,sgnPair_comm t h.ne,sgnPair_eq_pow_lt t hy hx h,add_comm ((t.filter (· < y)).card)]
 have hstep : ∀ {p q r t : ℕ},p ∈ s → q ∈ s → r ∈ s → t ∈ s →
     p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
     sPr (R:=R) s p q*sPr (R:=R) ((s.erase p).erase q) r t =(if p < q then (1 : R) else -1)*(if r < t then (1 : R) else -1) *(-1 : R)^((s.filter (· < p)).card+(s.filter (· < q)).card +(s.filter (· < r)).card+(s.filter (· < t)).card +(if p < r then 1 else 0)+(if q < r then 1 else 0) +(if p < t then 1 else 0)+(if q < t then 1 else 0)):=by
   intro p q r t hp hq hr ht hpq hpr hpt hqr hqt hrt
   have hr' : r ∈ (s.erase p).erase q:=mem_erase.mpr ⟨hqr.symm,mem_erase.mpr ⟨hpr.symm,hr⟩⟩
   have ht' : t ∈ (s.erase p).erase q:=mem_erase.mpr ⟨hqt.symm,mem_erase.mpr ⟨hpt.symm,ht⟩⟩
   have h1:=card_filter_lt_erase2 s hp hq hpq (x:=r)
   have h2:=card_filter_lt_erase2 s hp hq hpq (x:=t)
   rw[hmod_pair hp hq hpq,hmod_pair hr' ht' hrt]
   have hre : (if p < q then (1 : R) else -1)*(-1 : R)^((s.filter (· < p)).card+(s.filter (· < q)).card+1) *((if r < t then (1 : R) else -1)*(-1 : R)^((((s.erase p).erase q).filter (· < r)).card +(((s.erase p).erase q).filter (· < t)).card+1)) =(if p < q then (1 : R) else -1)*(if r < t then (1 : R) else -1) *(-1 : R)^((s.filter (· < p)).card+(s.filter (· < q)).card+1 +((((s.erase p).erase q).filter (· < r)).card +(((s.erase p).erase q).filter (· < t)).card+1)):=by
     rw[pow_add];ring
   rw[hre];congr 1
   apply sgnPair_pow_mod2
   omega
 have hstep1:=hstep ha hc hb hd hac hab had hbc.symm hcd hbd
 have hstep2:=hstep ha hd hb hc had hab hac hbd.symm hcd.symm hbc
 rw[hstep1,show -sPr (R:=R) s a d*sPr (R:=R) ((s.erase a).erase d) b c =-(sPr (R:=R) s a d*sPr (R:=R) ((s.erase a).erase d) b c) by ring,hstep2]
 have hfac : ∀ (P : Prop) [Decidable P],(-1 : R)^(if P then 1 else 0)=if P then -1 else 1 :=fun P _=>by split_ifs <;> simp
 simp only[pow_add,hfac]
 have hcomm_card :
     (s.filter (· < a)).card+(s.filter (· < d)).card +(s.filter (· < b)).card+(s.filter (· < c)).card =
     (s.filter (· < a)).card+(s.filter (· < c)).card +(s.filter (· < b)).card+(s.filter (· < d)).card:=by ring
 rw[show (-1 : R)^(s.filter (· < a)).card*(-1 : R)^(s.filter (· < d)).card *(-1 : R)^(s.filter (· < b)).card*(-1 : R)^(s.filter (· < c)).card =(-1 : R)^(s.filter (· < a)).card*(-1 : R)^(s.filter (· < c)).card *(-1 : R)^(s.filter (· < b)).card*(-1 : R)^(s.filter (· < d)).card by ring]
 have hcb : (if c < b then (-1 : R) else 1) = -(if b < c then (-1 : R) else 1):=by
   rcases lt_or_gt_of_ne hbc with h | h <;> simp[h,not_lt.mpr h.le]
 have hdc : (if d < c then (-1 : R) else 1) = -(if c < d then (-1 : R) else 1):=by
   rcases lt_or_gt_of_ne hcd with h | h <;> simp[h,not_lt.mpr h.le]
 have hdb : (if d < b then (-1 : R) else 1) = -(if b < d then (-1 : R) else 1):=by
   rcases lt_or_gt_of_ne hbd with h | h <;> simp[h,not_lt.mpr h.le]
 rw[hcb,hdc,hdb]
 by_cases h1' : a < c <;> by_cases h2' : a < d <;> by_cases h3' : b < c <;>
   by_cases h4' : b < d <;> by_cases h5' : c < d <;>
   simp only[h1',h2',h3',h4',h5',↓reduceIte] <;> ring
private def pfOn (M : ℕ → ℕ → R) (s : Finset ℕ) : R :=
 if h : s.card=0 then 1
 else if h2 : s.card % 2=1 then 0
 else
   let a:=s.min' (card_pos.mp (by omega))
   let t:=s.erase a
   ∑ b ∈ t.attach,sPr (R:=R) s a b.val*M a b.val*pfOn M (t.erase b.val)
termination_by s.card
decreasing_by
 have hb : b.val ∈ s.erase (s.min' (card_pos.mp (by omega))):=b.property
 have h1 : (s.erase (s.min' (card_pos.mp (by omega)))).card=s.card-1 :=card_erase_of_mem (min'_mem _ _)
 have h2' : ((s.erase (s.min' (card_pos.mp (by omega)))).erase b.val).card =(s.erase (s.min' (card_pos.mp (by omega)))).card-1 :=card_erase_of_mem hb
 omega
private lemma pfEy (M : ℕ → ℕ → R) : pfOn M ∅ = 1:=by
 unfold pfOn;simp
private lemma pfOd (M : ℕ → ℕ → R) {s : Finset ℕ} (h : s.card % 2=1) : pfOn M s=0:=by
 unfold pfOn;have hne : s.card ≠ 0:=by omega
 simp[hne,h]
private lemma pfEm (M : ℕ → ℕ → R) {s : Finset ℕ}
   (hs : s.card ≠ 0) (heven : s.card % 2=0) :
   let m:=s.min' (card_pos.mp (Nat.pos_of_ne_zero hs))
   pfOn M s=∑ b ∈ s.erase m,sPr (R:=R) s m b*M m b*pfOn M ((s.erase m).erase b):=by
 intro m
 conv_lhs=>rw[pfOn]
 simp only[hs,show s.card % 2 ≠ 1 by omega,↓reduceDIte]
 exact sum_attach (s.erase m) (fun b=>sPr (R:=R) s m b*M m b*pfOn M ((s.erase m).erase b))
private lemma pfEa (M : ℕ → ℕ → R)
   (hskew : ∀ x y,M x y = -M y x) :
   ∀ n : ℕ,∀ s : Finset ℕ,s.card=n → s.card % 2=0 → ∀ a ∈ s,pfOn M s=∑ c ∈ s.erase a,sPr (R:=R) s a c*M a c*pfOn M ((s.erase a).erase c):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
   intro s hcard heven a ha
   have hne : s.card ≠ 0:=by
     intro h0;rw[h0] at hcard
     have:=card_pos.mpr ⟨a,ha⟩;omega
   set m:=s.min' (card_pos.mp (Nat.pos_of_ne_zero hne)) with hm_def
   have hm : m ∈ s:=min'_mem _ _
   by_cases ham : a=m
   . rw[ham];exact pfEm M hne heven
   have hma : m < a:=lt_of_le_of_ne (min'_le s a ha) (Ne.symm ham)
   rw[pfEm M hne heven]
   have ha_in_em : a ∈ s.erase m:=mem_erase.mpr ⟨ham,ha⟩
   rw[← sum_erase_add _ _ ha_in_em]
   have hexp : ∀ b ∈ (s.erase m).erase a,pfOn M ((s.erase m).erase b) =∑ c ∈ ((s.erase m).erase b).erase a,sPr (R:=R) ((s.erase m).erase b) a c*M a c *pfOn M ((((s.erase m).erase b).erase a).erase c):=by
     intro b hb
     have hba : b ≠ a:=(mem_erase.mp hb).1
     have hbm : b ≠ m:=(mem_erase.mp (mem_erase.mp hb).2).1
     have hbs : b ∈ s:=(mem_erase.mp (mem_erase.mp hb).2).2
     have hc1 : ((s.erase m).erase b).card=s.card-2:=by
       rw[card_erase_of_mem (mem_erase.mpr ⟨hbm,hbs⟩),card_erase_of_mem hm];omega
     exact ih (s.card-2) (by omega) ((s.erase m).erase b) hc1 (by omega) a
       (mem_erase.mpr ⟨hba.symm,mem_erase.mpr ⟨ham,ha⟩⟩)
   rw[sum_congr rfl fun b hb=>by rw[hexp b hb]]
   simp_rw[mul_sum]
   have hm_in_ea : m ∈ s.erase a:=mem_erase.mpr ⟨Ne.symm ham,hm⟩
   symm;rw[← sum_erase_add _ _ hm_in_ea]
   have hpair_term :
       sPr (R:=R) s a m*M a m*pfOn M ((s.erase a).erase m) =
       sPr (R:=R) s m a*M m a*pfOn M ((s.erase m).erase a):=by
     rw[sgnPair_comm s hma.ne,hskew a m,erase_right_comm];ring
   rw[hpair_term];congr 1
   let U:=(s.erase m).erase a
   have hU : (s.erase a).erase m=U:=erase_right_comm
   rw[hU]
   have hexp_rhs : ∀ c ∈ U,pfOn M ((s.erase a).erase c) =∑ b ∈ U.erase c,sPr (R:=R) ((s.erase a).erase c) m b*M m b *pfOn M ((((s.erase a).erase c).erase m).erase b):=by
     intro c hc
     have hca : c ≠ a:=(mem_erase.mp hc).1
     have hcm : c ≠ m:=(mem_erase.mp (mem_erase.mp hc).2).1
     have hcs : c ∈ s:=(mem_erase.mp (mem_erase.mp hc).2).2
     have hmin_ec : ((s.erase a).erase c).min' (by
         exact ⟨m,mem_erase.mpr ⟨hcm.symm,mem_erase.mpr ⟨Ne.symm ham,hm⟩⟩⟩)=m:=by
       apply le_antisymm (min'_le _ _ (mem_erase.mpr ⟨hcm.symm,mem_erase.mpr ⟨Ne.symm ham,hm⟩⟩))
       exact le_min' _ _ _ fun x hx =>
         min'_le s x (mem_of_mem_erase (mem_of_mem_erase hx))
     have hc1 : ((s.erase a).erase c).card ≠ 0:=by
       intro h0
       have:=card_pos.mpr ⟨m,mem_erase.mpr ⟨hcm.symm,mem_erase.mpr ⟨Ne.symm ham,hm⟩⟩⟩
       omega
     have hc2 : ((s.erase a).erase c).card % 2=0:=by
       rw[card_erase_of_mem (mem_erase.mpr ⟨hca,hcs⟩),card_erase_of_mem ha];omega
     have hmin:=pfEm M hc1 hc2
     dsimp only at hmin
     rw[hmin_ec] at hmin
     rw[hmin]
     have : ((s.erase a).erase c).erase m=U.erase c:=by
       ext x;simp only[U,mem_erase];tauto
     rw[this]
   rw[sum_congr rfl fun c hc=>by rw[hexp_rhs c hc]]
   simp_rw[mul_sum]
   have hidx : ∀ b ∈ U,((s.erase m).erase b).erase a=U.erase b:=fun b _=>by
     ext x;simp only[U,mem_erase];tauto
   have hidx2 : ∀ c ∈ U,((s.erase a).erase c).erase m=U.erase c:=fun c _=>by
     ext x;simp only[U,mem_erase];tauto
   have hcomm_sum :
       ∑ c ∈ U,∑ b ∈ U.erase c,sPr (R:=R) s a c*M a c *(sPr (R:=R) ((s.erase a).erase c) m b*M m b *pfOn M ((((s.erase a).erase c).erase m).erase b)) =
       ∑ b ∈ U,∑ c ∈ U.erase b,sPr (R:=R) s m b*M m b *(sPr (R:=R) ((s.erase m).erase b) a c*M a c *pfOn M ((((s.erase m).erase b).erase a).erase c)):=by
     have h1 : ∀ c ∈ U,∀ b ∈ U.erase c,sPr (R:=R) s a c*M a c *(sPr (R:=R) ((s.erase a).erase c) m b*M m b *pfOn M ((((s.erase a).erase c).erase m).erase b)) =sPr (R:=R) s m b*M m b *(sPr (R:=R) ((s.erase m).erase b) a c*M a c *pfOn M ((((s.erase m).erase b).erase a).erase c)):=by
       intro c hc b hb
       have hbc : b ≠ c:=(mem_erase.mp hb).1
       have hbU : b ∈ U:=(mem_erase.mp hb).2
       have hca : c ≠ a:=(mem_erase.mp hc).1
       have hcm : c ≠ m:=(mem_erase.mp (mem_erase.mp hc).2).1
       have hcs : c ∈ s:=(mem_erase.mp (mem_erase.mp hc).2).2
       have hba : b ≠ a:=(mem_erase.mp hbU).1
       have hbm : b ≠ m:=(mem_erase.mp (mem_erase.mp hbU).2).1
       have hbs : b ∈ s:=(mem_erase.mp (mem_erase.mp hbU).2).2
       have hsgn:=sgnPair_comm_four (R:=R) s hm hbs ha hcs
         hbm.symm hma.ne hcm.symm hba hbc hca.symm
       have hset : (((s.erase a).erase c).erase m).erase b =(((s.erase m).erase b).erase a).erase c:=by
         ext x;simp only[mem_erase];tauto
       rw[hset]
       calc sPr (R:=R) s a c*M a c *
             (sPr (R:=R) ((s.erase a).erase c) m b*M m b *pfOn M ((((s.erase m).erase b).erase a).erase c))
           = (sPr (R:=R) s a c*sPr (R:=R) ((s.erase a).erase c) m b) *(M m b*M a c*pfOn M ((((s.erase m).erase b).erase a).erase c)):=by ring
         _=(sPr (R:=R) s m b*sPr (R:=R) ((s.erase m).erase b) a c) *
               (M m b*M a c*pfOn M ((((s.erase m).erase b).erase a).erase c)):=by rw[← hsgn]
         _=_:=by ring
     rw[sum_congr rfl fun c hc=>sum_congr rfl fun b hb=>h1 c hc b hb]
     have hfeq : ∀ x : ℕ,U.erase x=U.filter (· ≠ x):=fun x=>by
       ext y;simp[mem_erase,mem_filter,and_comm]
     simp_rw[hfeq,sum_filter];rw[sum_comm]
     refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>?_
     by_cases h : c=b
     . subst h;simp
     . simp[h,Ne.symm h]
   rw[hcomm_sum]
   refine sum_congr rfl fun b hb=>?_
   rw[hidx b hb]
private lemma pfOn_eq_zero_of_dup (M : ℕ → ℕ → R)
   (hdiag : ∀ x,M x x=0) (hskew : ∀ x y,M x y = -M y x)
   {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
   (heq : ∀ x ∈ s,M a x=M b x) : pfOn M s=0:=by
 by_cases hodd : s.card % 2=1
 . exact pfOd M hodd
 have heven : s.card % 2=0:=by omega
 have hMab : M a b=0:=by rw[heq b hb,hdiag b]
 rw[pfEa M hskew s.card s rfl heven a ha]
 have hb_in : b ∈ s.erase a:=mem_erase.mpr ⟨hab.symm,hb⟩
 rw[← sum_erase_add _ _ hb_in,hMab,mul_zero,zero_mul,add_zero]
 let U:=(s.erase a).erase b
 have hexp : ∀ c ∈ U,pfOn M ((s.erase a).erase c) =∑ d ∈ U.erase c,sPr (R:=R) ((s.erase a).erase c) b d*M b d *pfOn M (((s.erase a).erase c).erase b |>.erase d):=by
   intro c hc
   have hcb : c ≠ b:=(mem_erase.mp hc).1
   have hca : c ≠ a:=(mem_erase.mp (mem_erase.mp hc).2).1
   have hcs : c ∈ s:=(mem_erase.mp (mem_erase.mp hc).2).2
   have hcard_ec : ((s.erase a).erase c).card % 2=0:=by
     rw[card_erase_of_mem (mem_erase.mpr ⟨hca,hcs⟩),card_erase_of_mem ha]
     have hge : 2 ≤ s.card:=by
       have:=card_le_card (insert_subset ha (singleton_subset_iff.mpr hb));rwa [card_pair hab] at this
     omega
   have h:=pfEa M hskew ((s.erase a).erase c).card ((s.erase a).erase c) rfl hcard_ec b
     (mem_erase.mpr ⟨hcb.symm,mem_erase.mpr ⟨hab.symm,hb⟩⟩)
   rw[h]
   have : ((s.erase a).erase c).erase b=U.erase c:=by ext x;simp only[U,mem_erase];tauto
   rw[this]
 rw[sum_congr rfl fun c hc=>by rw[hexp c hc]]
 simp_rw[mul_sum]
 let F : ℕ → ℕ → R:=fun c d =>
   sPr (R:=R) s a c*M a c *(sPr (R:=R) ((s.erase a).erase c) b d*M b d *pfOn M ((((s.erase a).erase c).erase b).erase d))
 change ∑ c ∈ U,∑ d ∈ U.erase c,F c d=0
 have hanti : ∀ c ∈ U,∀ d ∈ U.erase c,F c d = -F d c:=by
   intro c hc d hd
   have hdc : d ≠ c:=(mem_erase.mp hd).1
   have hdU : d ∈ U:=(mem_erase.mp hd).2
   have hcb : c ≠ b:=(mem_erase.mp hc).1
   have hca : c ≠ a:=(mem_erase.mp (mem_erase.mp hc).2).1
   have hcs : c ∈ s:=(mem_erase.mp (mem_erase.mp hc).2).2
   have hdb : d ≠ b:=(mem_erase.mp hdU).1
   have hda : d ≠ a:=(mem_erase.mp (mem_erase.mp hdU).2).1
   have hds : d ∈ s:=(mem_erase.mp (mem_erase.mp hdU).2).2
   have hsgn:=sgnPair_swap_ac_bd (R:=R) s ha hb hcs hds
     hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm
   have hset : (((s.erase a).erase c).erase b).erase d =(((s.erase a).erase d).erase b).erase c:=by
     ext x;simp only[mem_erase];tauto
   have hmc : M b c=M a c:=(heq c hcs).symm
   have hmd : M b d=M a d:=(heq d hds).symm
   dsimp only[F];rw[hset,hmc,hmd]
   calc sPr (R:=R) s a c*M a c *
         (sPr (R:=R) ((s.erase a).erase c) b d*M a d *pfOn M ((((s.erase a).erase d).erase b).erase c))
       = (sPr (R:=R) s a c*sPr (R:=R) ((s.erase a).erase c) b d) *(M a c*M a d*pfOn M ((((s.erase a).erase d).erase b).erase c)):=by ring
     _=(-sPr (R:=R) s a d*sPr (R:=R) ((s.erase a).erase d) b c) *
           (M a c*M a d*pfOn M ((((s.erase a).erase d).erase b).erase c)):=by rw[hsgn]
     _=_:=by ring
 have hsplit : ∀ c ∈ U,∑ d ∈ U.erase c,F c d =(∑ d ∈ U.filter (c < ·),F c d)+(∑ d ∈ U.filter (· < c),F c d):=by
   intro c _
   have hpart : U.erase c=U.filter (c < ·) ∪ U.filter (· < c):=by
     ext d;simp only[mem_erase,mem_union,mem_filter]
     constructor
     . intro ⟨hdc,hd⟩;rcases lt_or_gt_of_ne hdc with h | h
       . exact Or.inr ⟨hd,h⟩
       . exact Or.inl ⟨hd,h⟩
     . rintro (⟨hd,h⟩ | ⟨hd,h⟩) <;> exact ⟨by omega,hd⟩
   have hdisj : Disjoint (U.filter (c < ·)) (U.filter (· < c)):=by
     rw[disjoint_left];intro d h1 h2;simp only[mem_filter] at h1 h2;omega
   rw[hpart,sum_union hdisj]
 rw[sum_congr rfl hsplit,sum_add_distrib]
 have hswap : (∑ c ∈ U,∑ d ∈ U.filter (· < c),F c d) =-(∑ c ∈ U,∑ d ∈ U.filter (c < ·),F c d):=by
   simp_rw[sum_filter];rw[sum_comm];rw[← sum_neg_distrib]
   refine sum_congr rfl fun d hd=>?_
   rw[← sum_neg_distrib]
   refine sum_congr rfl fun c hc=>?_
   by_cases h : d < c
   . simp only[h,↓reduceIte];exact hanti c hc d (mem_erase.mpr ⟨h.ne,hd⟩)
   . simp[h]
 rw[hswap,add_neg_cancel]
private def bAt (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R) (x y : ℕ) : R :=
 if x=t then (if y=t then 0 else -r y)
 else (if y=t then r x else M x y)
private lemma bordAt_diag (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R)
   (hdiag : ∀ x,M x x=0) (x : ℕ) : bAt t M r x x=0:=by
 unfold bAt;split_ifs <;> simp[hdiag]
private lemma bordAt_skew (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R)
   (hskew : ∀ x y,M x y = -M y x) (x y : ℕ) : bAt t M r x y = -bAt t M r y x:=by
 unfold bAt
 by_cases hx : x=t <;> by_cases hy : y=t <;> simp[hx,hy,hskew x y]
private lemma pfOn_bordAt_eq_M (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R) {u : Finset ℕ} (ht : t ∉ u) :
   pfOn (bAt t M r) u=pfOn M u:=by
 suffices h : ∀ k : ℕ,∀ u : Finset ℕ,u.card=k → t ∉ u → pfOn (bAt t M r) u=pfOn M u from
   h u.card u rfl ht
 intro k;induction k using Nat.strong_induction_on with
 | _ k ih =>
   intro u huk ht
   by_cases h0 : u.card=0
   . rw[card_eq_zero.mp h0,pfEy,pfEy]
   by_cases ho : u.card % 2=1
   . rw[pfOd _ ho,pfOd _ ho]
   rw[pfEm _ h0 (by omega),pfEm _ h0 (by omega)]
   refine sum_congr rfl fun b hb=>?_
   have ha:=min'_mem u (card_pos.mp (Nat.pos_of_ne_zero h0))
   have hbs:=mem_of_mem_erase hb
   have hm : bAt t M r (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b =M (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b:=by
     simp[bAt,show u.min' _ ≠ t from fun e=>ht (e ▸ ha),
           show b ≠ t from fun e=>ht (e ▸ hbs)]
   have hsub : ((u.erase (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).erase b).card < k:=by
     rw[card_erase_of_mem hb,card_erase_of_mem ha];omega
   rw[hm,ih _ hsub _ rfl (fun h=>ht (mem_of_mem_erase (mem_of_mem_erase h)))]
private def wFn (M : ℕ → ℕ → R) (r v : ℕ → R) (x y : ℕ) : R :=M x y+r x*v y-r y*v x
private lemma pfOn_add_wedge (M : ℕ → ℕ → R)
   (hdiag : ∀ x,M x x=0) (hskew : ∀ x y,M x y = -M y x)
   (r v : ℕ → R) :
   ∀ n : ℕ,∀ s : Finset ℕ,s.card=n → s.card % 2=0 →
     ∀ t : ℕ,(∀ x ∈ s,x < t) →
       pfOn (wFn M r v) s-pfOn M s =∑ i ∈ s,(-1 : R)^((s.filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t (s.erase i)):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
   intro s hcard heven t hpos
   by_cases h0 : s.card=0
   . rw[card_eq_zero.mp h0,pfEy,pfEy,sub_self,sum_empty]
   have ht : t ∉ s:=fun h=>lt_irrefl t (hpos t h)
   have hne : s.Nonempty:=card_pos.mp (Nat.pos_of_ne_zero h0)
   set m:=s.min' hne
   have hm : m ∈ s:=min'_mem _ _
   set u:=s.erase m
   have hu_pos : ∀ x ∈ u,x < t:=fun x hx=>hpos x (mem_of_mem_erase hx)
   have hu_t : t ∉ u:=fun h=>ht (mem_of_mem_erase h)
   have hcard_u : u.card=s.card-1:=card_erase_of_mem hm
   have hW_exp:=pfEm (wFn M r v) h0 heven
   have hM_exp:=pfEm M h0 heven
   dsimp only at hW_exp hM_exp;rw[hW_exp,hM_exp]
   have hsub_ih : ∀ b ∈ u,pfOn (wFn M r v) (u.erase b) =pfOn M (u.erase b) +∑ i ∈ u.erase b,(-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)):=by
     intro b hb
     have hc : (u.erase b).card=s.card-2:=by rw[card_erase_of_mem hb,hcard_u];omega
     have h:=ih (s.card-2) (by omega) (u.erase b) hc (by omega) t
       (fun x hx=>hu_pos x (mem_of_mem_erase hx))
     linear_combination h
   have hm_rhs : (-1 : R)^((s.filter (m < ·)).card)*v m *pfOn (bAt t M r) (insert t u) =∑ b ∈ u,sPr (R:=R) s m b*(-r b*v m)*pfOn M (u.erase b):=by
     have ht_in : t ∈ insert t u:=mem_insert_self t u
     have hcard_tu : (insert t u).card % 2=0:=by
       rw[card_insert_of_notMem hu_t,hcard_u];omega
     rw[pfEa (bAt t M r) (bordAt_skew t M r hskew) _ _ rfl hcard_tu t ht_in];rw[erase_insert hu_t,mul_sum]
     refine sum_congr rfl fun b hb=>?_
     have hbt : b ≠ t:=(hu_pos b hb).ne
     have hmb : m < b:=lt_of_le_of_ne (min'_le s b (mem_of_mem_erase hb)) (mem_erase.mp hb).1.symm
     rw[pfOn_bordAt_eq_M t M r (fun h=>hu_t (mem_of_mem_erase h))]
     simp only[bAt,↓reduceIte,hbt]
     have hcm : (s.filter (m < ·)).card=u.card:=by
       congr 1;ext x;simp only[u,mem_filter,mem_erase]
       constructor
       . intro ⟨hxs,hmx⟩;exact ⟨hmx.ne',hxs⟩
       . intro ⟨hxm,hxs⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hxm.symm⟩
     have htb : sPr (R:=R) (insert t u) t b =-(-1 : R)^((u.filter (b < ·)).card):=by
       unfold sPr;rw[if_neg (not_lt.mpr (hu_pos b hb).le)];congr 2;congr 1;ext x;simp only[mem_filter,mem_insert]
       constructor
       . rintro ⟨rfl | hxu,h1,h2⟩
         . omega
         . exact ⟨hxu,h1⟩
       . intro ⟨hxu,h1⟩;exact ⟨Or.inr hxu,h1,hu_pos x hxu⟩
     have hmb_sgn : sPr (R:=R) s m b=(-1 : R)^((u.filter (· < b)).card):=by
       unfold sPr;rw[if_pos hmb];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
       constructor
       . intro ⟨hxs,h1,h2⟩;exact ⟨⟨h1.ne',hxs⟩,h2⟩
       . intro ⟨⟨hxm,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hxm.symm,h2⟩
     have hpart_u : u.card=(u.filter (· < b)).card+(u.filter (b < ·)).card+1:=by
       have h1 : u=insert b (u.filter (· < b) ∪ u.filter (b < ·)):=by
         ext x;simp only[mem_insert,mem_union,mem_filter]
         constructor
         . intro hxu;rcases lt_trichotomy x b with h | h | h
           . exact Or.inr (Or.inl ⟨hxu,h⟩)
           . exact Or.inl h
           . exact Or.inr (Or.inr ⟨hxu,h⟩)
         . rintro (rfl | ⟨hxu,_⟩ | ⟨hxu,_⟩) <;> assumption
       have hdisj : Disjoint (u.filter (· < b)) (u.filter (b < ·)):=by
         rw[disjoint_left];intro x h1 h2;simp only[mem_filter] at h1 h2;omega
       have hnb : b ∉ u.filter (· < b) ∪ u.filter (b < ·):=by simp[mem_union,mem_filter]
       conv_lhs=>rw[h1]
       rw[card_insert_of_notMem hnb,card_union_of_disjoint hdisj]
     rw[hcm,htb,hmb_sgn,hpart_u]
     have hpow : (-1 : R)^((u.filter (· < b)).card+(u.filter (b < ·)).card+1) *(-(-1 : R)^(u.filter (b < ·)).card)=(-1 : R)^(u.filter (· < b)).card:=by
       rw[pow_add,pow_add,pow_one]
       have : (-1 : R)^(u.filter (b < ·)).card*(-1 : R)^(u.filter (b < ·)).card=1:=by
         rw[← pow_add,← two_mul,pow_mul,show (-1 : R)^2=1 by ring,one_pow]
       linear_combination (-1 : R)^(u.filter (· < b)).card*this
     calc (-1 : R)^((u.filter (· < b)).card+(u.filter (b < ·)).card+1)*v m *
           (-(-1 : R)^(u.filter (b < ·)).card * -r b*pfOn M (u.erase b))
         = ((-1 : R)^((u.filter (· < b)).card+(u.filter (b < ·)).card+1) *(-(-1 : R)^(u.filter (b < ·)).card))*(-r b*v m*pfOn M (u.erase b)):=by ring
       _=(-1 : R)^(u.filter (· < b)).card*(-r b*v m)*pfOn M (u.erase b):=by
           rw[hpow];ring
   have hi_rhs : ∀ i ∈ u,(-1 : R)^((s.filter (i < ·)).card)*v i*pfOn (bAt t M r) (insert t (s.erase i)) =sPr (R:=R) s m i*(r m*v i)*pfOn M (u.erase i) +∑ b ∈ u.erase i,sPr (R:=R) s m b*M m b *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i))):=by
     intro i hi
     have hiu : i ∈ u:=hi
     have him : i ≠ m:=(mem_erase.mp hi).1
     have his : i ∈ s:=(mem_erase.mp hi).2
     have hmi : m < i:=lt_of_le_of_ne (min'_le s i his) him.symm
     have hm_in_si : m ∈ insert t (s.erase i):=mem_insert_of_mem (mem_erase.mpr ⟨him.symm,hm⟩)
     have hcard_si : (insert t (s.erase i)).card % 2=0:=by
       rw[card_insert_of_notMem (fun h=>ht (mem_of_mem_erase h)),card_erase_of_mem his];omega
     have hmin_si : (insert t (s.erase i)).min' ⟨m,hm_in_si⟩ = m:=by
       apply le_antisymm (min'_le _ _ hm_in_si)
       refine le_min' _ _ _ fun x hx=>?_
       rcases mem_insert.mp hx with rfl | hxs
       . exact (hpos m hm).le
       . exact min'_le s x (mem_of_mem_erase hxs)
     have hexp_i:=pfEm (bAt t M r) (by simp) hcard_si
     dsimp only at hexp_i;rw[hmin_si] at hexp_i;rw[hexp_i]
     have her_si : (insert t (s.erase i)).erase m=insert t (u.erase i):=by
       ext x;simp only[u,mem_erase,mem_insert]
       constructor
       . rintro ⟨hxm,rfl | ⟨hxi,hxs⟩⟩
         . exact Or.inl rfl
         . exact Or.inr ⟨hxi,hxm,hxs⟩
       . rintro (rfl | ⟨hxi,hxm,hxs⟩)
         . exact ⟨(hpos m hm).ne',Or.inl rfl⟩
         . exact ⟨hxm,Or.inr ⟨hxi,hxs⟩⟩
     rw[her_si,sum_insert (fun h=>hu_t (mem_of_mem_erase h)),mul_add]
     have hs_fi : (s.filter (i < ·)).card=(u.filter (i < ·)).card:=by
       congr 1;ext x;simp only[u,mem_filter,mem_erase]
       constructor
       . intro ⟨hxs,hix⟩;exact ⟨⟨(lt_trans hmi hix).ne',hxs⟩,hix⟩
       . intro ⟨⟨_,hxs⟩,hix⟩;exact ⟨hxs,hix⟩
     congr 1
     ·
       rw[erase_insert (fun h=>hu_t (mem_of_mem_erase h)),pfOn_bordAt_eq_M t M r (fun h=>hu_t (mem_of_mem_erase h))]
       have hmt : m ≠ t:=(hpos m hm).ne
       simp only[bAt,hmt,↓reduceIte]
       have hsg1 : sPr (R:=R) (insert t (s.erase i)) m t=(-1 : R)^(s.card-2):=by
         unfold sPr;rw[if_pos (hpos m hm)];congr 1
         have : (insert t (s.erase i)).filter (fun x=>m < x ∧ x < t)=u.erase i:=by
           ext x;simp only[u,mem_filter,mem_insert,mem_erase]
           constructor
           . rintro ⟨rfl | ⟨hxi,hxs⟩,h1,h2⟩
             . omega
             . exact ⟨hxi,h1.ne',hxs⟩
           . intro ⟨hxi,hxm,hxs⟩
             exact ⟨Or.inr ⟨hxi,hxs⟩,lt_of_le_of_ne (min'_le s x hxs) hxm.symm,hpos x hxs⟩
         rw[this,card_erase_of_mem hi,hcard_u];omega
       have hsg2 : sPr (R:=R) s m i=(-1 : R)^((u.filter (· < i)).card):=by
         unfold sPr;rw[if_pos hmi];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
         constructor
         . intro ⟨hxs,h1,h2⟩;exact ⟨⟨h1.ne',hxs⟩,h2⟩
         . intro ⟨⟨hxm,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hxm.symm,h2⟩
       have hsf : (s.filter (i < ·)).card=(u.filter (i < ·)).card:=hs_fi
       have hpart : (u.filter (i < ·)).card+(u.filter (· < i)).card+1=u.card:=by
         have h1 : u=insert i (u.filter (· < i) ∪ u.filter (i < ·)):=by
           ext x;simp only[mem_insert,mem_union,mem_filter]
           constructor
           . intro hxu;rcases lt_trichotomy x i with h | h | h
             . exact Or.inr (Or.inl ⟨hxu,h⟩)
             . exact Or.inl h
             . exact Or.inr (Or.inr ⟨hxu,h⟩)
           . rintro (rfl | ⟨hxu,_⟩ | ⟨hxu,_⟩) <;> assumption
         have hdisj : Disjoint (u.filter (· < i)) (u.filter (i < ·)):=by
           rw[disjoint_left];intro x h1 h2;simp only[mem_filter] at h1 h2;omega
         have hni : i ∉ u.filter (· < i) ∪ u.filter (i < ·):=by simp[mem_union,mem_filter]
         conv_rhs=>rw[h1]
         rw[card_insert_of_notMem hni,card_union_of_disjoint hdisj];ring
       rw[hsg1,hsg2,hsf]
       have hpow_eq : (-1 : R)^(u.filter (i < ·)).card*(-1 : R)^(s.card-2) =(-1 : R)^(u.filter (· < i)).card:=by
         rw[← pow_add];apply sgnPair_pow_mod2;omega
       calc (-1 : R)^(u.filter (i < ·)).card*v i *
             ((-1 : R)^(s.card-2)*r m*pfOn M (u.erase i))
           = ((-1 : R)^(u.filter (i < ·)).card*(-1 : R)^(s.card-2)) *(r m*v i*pfOn M (u.erase i)):=by ring
         _=(-1 : R)^(u.filter (· < i)).card*(r m*v i)*pfOn M (u.erase i):=by
             rw[hpow_eq];ring
     ·
       rw[mul_sum]
       refine sum_congr rfl fun b hb=>?_
       have hbi : b ≠ i:=(mem_erase.mp hb).1
       have hbu : b ∈ u:=(mem_erase.mp hb).2
       have hbm : b ≠ m:=(mem_erase.mp hbu).1
       have hbs : b ∈ s:=(mem_erase.mp hbu).2
       have hbt : b ≠ t:=(hpos b hbs).ne
       have hmt : m ≠ t:=(hpos m hm).ne
       have hmb : m < b:=lt_of_le_of_ne (min'_le s b hbs) hbm.symm
       have hval : bAt t M r m b=M m b:=by simp[bAt,hmt,hbt]
       have hset : (insert t (u.erase i)).erase b=insert t ((u.erase b).erase i):=by
         ext x;simp only[mem_erase,mem_insert]
         constructor
         . rintro ⟨hxb,rfl | ⟨hxi,hxu⟩⟩
           . exact Or.inl rfl
           . exact Or.inr ⟨hxi,hxb,hxu⟩
         . rintro (rfl | ⟨hxi,hxb,hxu⟩)
           . exact ⟨hbt.symm,Or.inl rfl⟩
           . exact ⟨hxb,Or.inr ⟨hxi,hxu⟩⟩
       rw[hval,hset]
       have hsf : (s.filter (i < ·)).card=(u.filter (i < ·)).card:=hs_fi
       have hsb1 : sPr (R:=R) (insert t (s.erase i)) m b =(-1 : R)^((u.filter (· < b)).card-(if i < b then 1 else 0)):=by
         unfold sPr;rw[if_pos hmb];congr 1
         have : (insert t (s.erase i)).filter (fun x=>m < x ∧ x < b) =(u.filter (· < b)).erase i:=by
           ext x;simp only[u,mem_filter,mem_insert,mem_erase]
           constructor
           . rintro ⟨rfl | ⟨hxi,hxs⟩,h1,h2⟩
             . exact absurd (lt_trans h2 (hpos b hbs)) (lt_irrefl _)
             . exact ⟨hxi,⟨h1.ne',hxs⟩,h2⟩
           . intro ⟨hxi,⟨hxm,hxs⟩,h2⟩
             exact ⟨Or.inr ⟨hxi,hxs⟩,lt_of_le_of_ne (min'_le s x hxs) hxm.symm,h2⟩
         rw[this]
         by_cases hib : i < b
         . rw[if_pos hib,card_erase_of_mem (mem_filter.mpr ⟨hi,hib⟩)]
         . have hni : i ∉ u.filter (· < b):=fun h=>hib (mem_filter.mp h).2
           rw[if_neg hib,Nat.sub_zero,erase_eq_of_notMem hni]
       have hsb2 : sPr (R:=R) s m b=(-1 : R)^((u.filter (· < b)).card):=by
         unfold sPr;rw[if_pos hmb];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
         constructor
         . intro ⟨hxs,h1,h2⟩;exact ⟨⟨h1.ne',hxs⟩,h2⟩
         . intro ⟨⟨hxm,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hxm.symm,h2⟩
       have hfi : ((u.erase b).filter (i < ·)).card =(u.filter (i < ·)).card-(if i < b then 1 else 0):=by
         by_cases hib : i < b
         . rw[if_pos hib]
           have : (u.erase b).filter (i < ·)=(u.filter (i < ·)).erase b:=by
             ext x;simp[mem_filter,mem_erase,and_comm,and_left_comm]
           rw[this,card_erase_of_mem (mem_filter.mpr ⟨hbu,hib⟩)]
         . rw[if_neg hib,Nat.sub_zero];congr 1;ext x;simp only[mem_filter,mem_erase]
           constructor
           . exact fun ⟨⟨_,hx⟩,hix⟩ => ⟨hx,hix⟩
           . exact fun ⟨hx,hix⟩ => ⟨⟨fun e=>hib (e ▸ hix),hx⟩,hix⟩
       rw[hsf,hsb1,hsb2,hfi]
       have hpow_eq : (-1 : R)^(u.filter (i < ·)).card *(-1 : R)^((u.filter (· < b)).card-if i < b then 1 else 0) =(-1 : R)^(u.filter (· < b)).card *(-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0):=by
         rw[← pow_add,← pow_add];apply sgnPair_pow_mod2
         by_cases hib : i < b
         . rw[if_pos hib]
           have h1 : 1 ≤ (u.filter (i < ·)).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hbu,hib⟩⟩
           have h2 : 1 ≤ (u.filter (· < b)).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hib⟩⟩
           omega
         . rw[if_neg hib];omega
       calc (-1 : R)^(u.filter (i < ·)).card*v i *
             ((-1 : R)^((u.filter (· < b)).card-if i < b then 1 else 0)*M m b *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))
           = ((-1 : R)^(u.filter (i < ·)).card *(-1 : R)^((u.filter (· < b)).card-if i < b then 1 else 0)) *(v i*M m b*pfOn (bAt t M r) (insert t ((u.erase b).erase i))):=by ring
         _=((-1 : R)^(u.filter (· < b)).card *
               (-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0)) *
               (v i*M m b*pfOn (bAt t M r) (insert t ((u.erase b).erase i))):=by rw[hpow_eq]
         _=_:=by ring
   have hW_split :
       (∑ b ∈ u,sPr (R:=R) s m b*wFn M r v m b*pfOn (wFn M r v) (u.erase b)) -
       (∑ b ∈ u,sPr (R:=R) s m b*M m b*pfOn M (u.erase b)) =
       (∑ b ∈ u,sPr (R:=R) s m b*(r m*v b)*pfOn M (u.erase b)) +
       (∑ b ∈ u,sPr (R:=R) s m b*(-r b*v m)*pfOn M (u.erase b)) +
       (∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*M m b *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))) +
       (∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*(r m*v b) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))) +
       (∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*(-r b*v m) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))):=by
     have hterm : ∀ b ∈ u,sPr (R:=R) s m b*wFn M r v m b*pfOn (wFn M r v) (u.erase b) -
         sPr (R:=R) s m b*M m b*pfOn M (u.erase b) =
         sPr (R:=R) s m b*(r m*v b)*pfOn M (u.erase b) +
         sPr (R:=R) s m b*(-r b*v m)*pfOn M (u.erase b) +
         (∑ i ∈ u.erase b,sPr (R:=R) s m b*M m b *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))) +
         (∑ i ∈ u.erase b,sPr (R:=R) s m b*(r m*v b) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))) +
         (∑ i ∈ u.erase b,sPr (R:=R) s m b*(-r b*v m) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))):=by
       intro b hb
       rw[hsub_ih b hb];simp only[wFn,← mul_sum];ring
     rw[← sum_sub_distrib,sum_congr rfl hterm];simp only[sum_add_distrib]
   rw[hW_split]
   have hquad1 :
       ∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*(r m*v b) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))=0:=by
     let G : ℕ → ℕ → R:=fun b i =>
       sPr (R:=R) s m b*(r m*v b) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))
     change ∑ b ∈ u,∑ i ∈ u.erase b,G b i=0
     have hanti : ∀ b ∈ u,∀ i ∈ u.erase b,G b i = -G i b:=by
       intro b hb i hi
       have hib : i ≠ b:=(mem_erase.mp hi).1
       have hiu : i ∈ u:=(mem_erase.mp hi).2
       have hbm : b ≠ m:=(mem_erase.mp hb).1
       have hbu : b ∈ s:=(mem_erase.mp hb).2
       have him : i ≠ m:=(mem_erase.mp hiu).1
       have his : i ∈ s:=(mem_erase.mp hiu).2
       have hmb : m < b:=lt_of_le_of_ne (min'_le s b hbu) hbm.symm
       have hmi : m < i:=lt_of_le_of_ne (min'_le s i his) him.symm
       have hset : (u.erase b).erase i=(u.erase i).erase b:=erase_right_comm
       have hsb : sPr (R:=R) s m b=(-1 : R)^((u.filter (· < b)).card):=by
         unfold sPr;rw[if_pos hmb];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
         constructor
         . intro ⟨hx,h1,h2⟩;exact ⟨⟨h1.ne',hx⟩,h2⟩
         . intro ⟨⟨hx,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hx.symm,h2⟩
       have hsi : sPr (R:=R) s m i=(-1 : R)^((u.filter (· < i)).card):=by
         unfold sPr;rw[if_pos hmi];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
         constructor
         . intro ⟨hx,h1,h2⟩;exact ⟨⟨h1.ne',hx⟩,h2⟩
         . intro ⟨⟨hx,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hx.symm,h2⟩
       have hfb : ((u.erase b).filter (i < ·)).card=(u.filter (i < ·)).card-(if i < b then 1 else 0):=by
         by_cases h : i < b
         . rw[if_pos h]
           have : (u.erase b).filter (i < ·)=(u.filter (i < ·)).erase b:=by
             ext x;simp[mem_filter,mem_erase,and_comm,and_left_comm]
           rw[this,card_erase_of_mem (mem_filter.mpr ⟨hb,h⟩)]
         . rw[if_neg h,Nat.sub_zero];congr 1;ext x;simp only[mem_filter,mem_erase]
           exact ⟨fun ⟨⟨_,hx⟩,hix⟩ => ⟨hx,hix⟩,fun ⟨hx,hix⟩ => ⟨⟨fun e=>h (e ▸ hix),hx⟩,hix⟩⟩
       have hfi : ((u.erase i).filter (b < ·)).card=(u.filter (b < ·)).card-(if b < i then 1 else 0):=by
         by_cases h : b < i
         . rw[if_pos h]
           have : (u.erase i).filter (b < ·)=(u.filter (b < ·)).erase i:=by
             ext x;simp[mem_filter,mem_erase,and_comm,and_left_comm]
           rw[this,card_erase_of_mem (mem_filter.mpr ⟨hiu,h⟩)]
         . rw[if_neg h,Nat.sub_zero];congr 1;ext x;simp only[mem_filter,mem_erase]
           exact ⟨fun ⟨⟨_,hx⟩,hbx⟩ => ⟨hx,hbx⟩,fun ⟨hx,hbx⟩ => ⟨⟨fun e=>h (e ▸ hbx),hx⟩,hbx⟩⟩
       have hpart : ∀ x ∈ u,(u.filter (· < x)).card+(u.filter (x < ·)).card+1=u.card:=by
         intro x hx
         have h1 : u=insert x (u.filter (· < x) ∪ u.filter (x < ·)):=by
           ext y;simp only[mem_insert,mem_union,mem_filter]
           constructor
           . intro hy;rcases lt_trichotomy y x with h | h | h
             . exact Or.inr (Or.inl ⟨hy,h⟩)
             . exact Or.inl h
             . exact Or.inr (Or.inr ⟨hy,h⟩)
           . rintro (rfl | ⟨hy,_⟩ | ⟨hy,_⟩) <;> assumption
         have hd : Disjoint (u.filter (· < x)) (u.filter (x < ·)):=by
           rw[disjoint_left];intro y h1 h2;simp only[mem_filter] at h1 h2;omega
         have hn : x ∉ u.filter (· < x) ∪ u.filter (x < ·):=by simp[mem_union,mem_filter]
         conv_rhs=>rw[h1]
         rw[card_insert_of_notMem hn,card_union_of_disjoint hd]
       have hpb:=hpart b hb
       have hpi:=hpart i hiu
       dsimp only[G];rw[hset,hsb,hsi,hfb,hfi]
       have hpow_neg : (-1 : R)^(u.filter (· < b)).card *(-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0) =-((-1 : R)^(u.filter (· < i)).card *(-1 : R)^((u.filter (b < ·)).card-if b < i then 1 else 0)):=by
         have hrhs : -((-1 : R)^(u.filter (· < i)).card *(-1 : R)^((u.filter (b < ·)).card-if b < i then 1 else 0)) =(-1 : R)^((u.filter (· < i)).card+((u.filter (b < ·)).card-if b < i then 1 else 0)+1):=by
           rw[pow_succ,pow_add];ring
         rw[← pow_add,hrhs]
         apply sgnPair_pow_mod2
         rcases lt_or_gt_of_ne hib with h | h
         . rw[if_pos h,if_neg (not_lt.mpr h.le)]
           have : 1 ≤ (u.filter (i < ·)).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
           omega
         . rw[if_neg (not_lt.mpr h.le),if_pos h]
           have : 1 ≤ (u.filter (b < ·)).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨hiu,h⟩⟩
           omega
       calc (-1 : R)^(u.filter (· < b)).card*(r m*v b) *
             ((-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0)*v i *pfOn (bAt t M r) (insert t ((u.erase i).erase b)))
           = ((-1 : R)^(u.filter (· < b)).card *(-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0)) *(r m*v b*v i*pfOn (bAt t M r) (insert t ((u.erase i).erase b))):=by ring
         _ = -((-1 : R)^(u.filter (· < i)).card *
               (-1 : R)^((u.filter (b < ·)).card-if b < i then 1 else 0)) *
               (r m*v b*v i*pfOn (bAt t M r) (insert t ((u.erase i).erase b))):=by rw[hpow_neg]
         _=_:=by ring
     have hsplit : ∀ b ∈ u,∑ i ∈ u.erase b,G b i =(∑ i ∈ u.filter (b < ·),G b i)+(∑ i ∈ u.filter (· < b),G b i):=by
       intro b _
       have hpart : u.erase b=u.filter (b < ·) ∪ u.filter (· < b):=by
         ext i;simp only[mem_erase,mem_union,mem_filter]
         constructor
         . intro ⟨hib,hi⟩;rcases lt_or_gt_of_ne hib with h | h
           . exact Or.inr ⟨hi,h⟩
           . exact Or.inl ⟨hi,h⟩
         . rintro (⟨hi,h⟩ | ⟨hi,h⟩) <;> exact ⟨by omega,hi⟩
       have hd : Disjoint (u.filter (b < ·)) (u.filter (· < b)):=by
         rw[disjoint_left];intro i h1 h2;simp only[mem_filter] at h1 h2;omega
       rw[hpart,sum_union hd]
     rw[sum_congr rfl hsplit,sum_add_distrib]
     have hsw : (∑ b ∈ u,∑ i ∈ u.filter (· < b),G b i) =-(∑ b ∈ u,∑ i ∈ u.filter (b < ·),G b i):=by
       simp_rw[sum_filter];rw[sum_comm,← sum_neg_distrib]
       refine sum_congr rfl fun i hi=>?_
       rw[← sum_neg_distrib]
       refine sum_congr rfl fun b hb=>?_
       by_cases h : i < b
       . simp only[h,↓reduceIte];exact hanti b hb i (mem_erase.mpr ⟨h.ne,hi⟩)
       . simp[h]
     rw[hsw,add_neg_cancel]
   have hquad2 :
       ∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*(-r b*v m) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))=0:=by
     let r' : ℕ → R:=fun x=>if x=t then 0 else r x
     have hswap_bi :
         ∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*(-r b*v m) *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i))) =
         -(∑ i ∈ u,(-1 : R)^((u.filter (i < ·)).card)*v m*v i *(∑ b ∈ u.erase i,sPr (R:=R) (insert (t+1) (insert t (u.erase i))) (t+1) b *bAt (t+1) (bAt t M r) r' (t+1) b *pfOn (bAt (t+1) (bAt t M r) r') (((insert (t+1) (insert t (u.erase i))).erase (t+1)).erase b))):=by
       have hfeq : ∀ x : ℕ,u.erase x=u.filter (· ≠ x):=fun x=>by
         ext y;simp[mem_erase,mem_filter,and_comm]
       rw[← sum_neg_distrib];simp_rw[hfeq,sum_filter,mul_sum,← sum_neg_distrib];rw[sum_comm]
       refine sum_congr rfl fun i hi=>sum_congr rfl fun b hb=>?_
       by_cases hbi : b=i
       . simp[hbi]
       have hib : i ≠ b:=Ne.symm hbi
       rw[if_pos hbi,if_pos hib]
       have hbt : b ≠ t:=(hu_pos b hb).ne
       have hbt1 : b ≠ t+1:=by have:=hu_pos b hb;omega
       have hbm : b ≠ m:=(mem_erase.mp hb).1
       have hbs : b ∈ s:=(mem_erase.mp hb).2
       have hmb : m < b:=lt_of_le_of_ne (min'_le s b hbs) hbm.symm
       have hti_not : t+1 ∉ insert t (u.erase i):=by
         simp only[mem_insert,mem_erase]
         rintro (h | ⟨_,hxu⟩)
         . omega
         . have:=hu_pos (t+1) hxu;omega
       rw[← hfeq b,← hfeq i,erase_insert hti_not]
       have hval : bAt (t+1) (bAt t M r) r' (t+1) b = -r b:=by
         simp[bAt,r',hbt,hbt1]
       have hset : (insert t (u.erase i)).erase b=insert t ((u.erase b).erase i):=by
         ext x;simp only[mem_erase,mem_insert]
         constructor
         . rintro ⟨hxb,rfl | ⟨hxi,hxu⟩⟩
           . exact Or.inl rfl
           . exact Or.inr ⟨hxi,hxb,hxu⟩
         . rintro (rfl | ⟨hxi,hxb,hxu⟩)
           . exact ⟨hbt.symm,Or.inl rfl⟩
           . exact ⟨hxb,Or.inr ⟨hxi,hxu⟩⟩
       have hpf_eq : pfOn (bAt (t+1) (bAt t M r) r') (insert t ((u.erase b).erase i)) =pfOn (bAt t M r) (insert t ((u.erase b).erase i)) :=pfOn_bordAt_eq_M (t+1) (bAt t M r) r' (by
           simp only[mem_insert,mem_erase]
           rintro (h | ⟨_,_,hxu⟩)
           . omega
           . have:=hu_pos (t+1) hxu;omega)
       rw[hval,hset,hpf_eq]
       have hsg1 : sPr (R:=R) s m b=(-1 : R)^((u.filter (· < b)).card):=by
         unfold sPr;rw[if_pos hmb];congr 1;congr 1;ext x;simp only[u,mem_filter,mem_erase]
         constructor
         . intro ⟨hx,h1,h2⟩;exact ⟨⟨h1.ne',hx⟩,h2⟩
         . intro ⟨⟨hx,hxs⟩,h2⟩;exact ⟨hxs,lt_of_le_of_ne (min'_le s x hxs) hx.symm,h2⟩
       have hsg2 : sPr (R:=R) (insert (t+1) (insert t (u.erase i))) (t+1) b =-(-1 : R)^((((u.erase i).filter (b < ·)).card)+1):=by
         unfold sPr;rw[if_neg (not_lt.mpr (by have:=hu_pos b hb;omega))];congr 2
         have : (insert (t+1) (insert t (u.erase i))).filter (fun x=>b < x ∧ x < t+1) =insert t ((u.erase i).filter (b < ·)):=by
           ext x;simp only[mem_filter,mem_insert]
           constructor
           . rintro ⟨rfl | rfl | hxu,h1,h2⟩
             . omega
             . exact Or.inl rfl
             . exact Or.inr ⟨hxu,h1⟩
           . rintro (rfl | ⟨hxu,h1⟩)
             . exact ⟨Or.inr (Or.inl rfl),hu_pos b hb,by omega⟩
             . have:=hu_pos x (mem_of_mem_erase hxu);exact ⟨Or.inr (Or.inr hxu),h1,by omega⟩
         rw[this,card_insert_of_notMem (fun h=>hu_t (mem_of_mem_erase (mem_filter.mp h).1))]
       have hf1 : ((u.erase b).filter (i < ·)).card=(u.filter (i < ·)).card-(if i < b then 1 else 0):=by
         by_cases h : i < b
         . rw[if_pos h]
           have : (u.erase b).filter (i < ·)=(u.filter (i < ·)).erase b:=by
             ext x;simp[mem_filter,mem_erase,and_comm,and_left_comm]
           rw[this,card_erase_of_mem (mem_filter.mpr ⟨hb,h⟩)]
         . rw[if_neg h,Nat.sub_zero];congr 1;ext x;simp only[mem_filter,mem_erase]
           exact ⟨fun ⟨⟨_,hx⟩,hix⟩ => ⟨hx,hix⟩,fun ⟨hx,hix⟩ => ⟨⟨fun e=>h (e ▸ hix),hx⟩,hix⟩⟩
       have hf2 : ((u.erase i).filter (b < ·)).card=(u.filter (b < ·)).card-(if b < i then 1 else 0):=by
         by_cases h : b < i
         . rw[if_pos h]
           have : (u.erase i).filter (b < ·)=(u.filter (b < ·)).erase i:=by
             ext x;simp[mem_filter,mem_erase,and_comm,and_left_comm]
           rw[this,card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)]
         . rw[if_neg h,Nat.sub_zero];congr 1;ext x;simp only[mem_filter,mem_erase]
           exact ⟨fun ⟨⟨_,hx⟩,hbx⟩ => ⟨hx,hbx⟩,fun ⟨hx,hbx⟩ => ⟨⟨fun e=>h (e ▸ hbx),hx⟩,hbx⟩⟩
       have hpart : (u.filter (· < b)).card+(u.filter (b < ·)).card+1=u.card:=by
         have h1 : u=insert b (u.filter (· < b) ∪ u.filter (b < ·)):=by
           ext y;simp only[mem_insert,mem_union,mem_filter]
           constructor
           . intro hy;rcases lt_trichotomy y b with h | h | h
             . exact Or.inr (Or.inl ⟨hy,h⟩)
             . exact Or.inl h
             . exact Or.inr (Or.inr ⟨hy,h⟩)
           . rintro (rfl | ⟨hy,_⟩ | ⟨hy,_⟩) <;> assumption
         have hd : Disjoint (u.filter (· < b)) (u.filter (b < ·)):=by
           rw[disjoint_left];intro y h1 h2;simp only[mem_filter] at h1 h2;omega
         have hn : b ∉ u.filter (· < b) ∪ u.filter (b < ·):=by simp[mem_union,mem_filter]
         conv_rhs=>rw[h1]
         rw[card_insert_of_notMem hn,card_union_of_disjoint hd]
       rw[hsg1,hsg2,hf1,hf2]
       have hpow_eq : (-1 : R)^(u.filter (· < b)).card *(-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0) =-((-1 : R)^(u.filter (i < ·)).card *(-(-1 : R)^(((u.filter (b < ·)).card-if b < i then 1 else 0)+1))):=by
         rw[mul_neg,neg_neg,← pow_add,← pow_add]
         apply sgnPair_pow_mod2
         have hu_odd : u.card % 2=1:=by omega
         rcases lt_or_gt_of_ne hib with h | h
         . rw[if_pos h,if_neg (not_lt.mpr h.le)]
           have : 1 ≤ (u.filter (i < ·)).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
           omega
         . rw[if_neg (not_lt.mpr h.le),if_pos h]
           have : 1 ≤ (u.filter (b < ·)).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
           omega
       calc (-1 : R)^(u.filter (· < b)).card*(-r b*v m) *
             ((-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))
           = ((-1 : R)^(u.filter (· < b)).card *(-1 : R)^((u.filter (i < ·)).card-if i < b then 1 else 0)) *(-r b*v m*v i*pfOn (bAt t M r) (insert t ((u.erase b).erase i))):=by ring
         _ = -((-1 : R)^(u.filter (i < ·)).card *
               (-(-1 : R)^(((u.filter (b < ·)).card-if b < i then 1 else 0)+1))) *
               (-r b*v m*v i*pfOn (bAt t M r) (insert t ((u.erase b).erase i))):=by rw[hpow_eq]
         _=_:=by ring
     rw[hswap_bi,neg_eq_zero]
     refine sum_eq_zero fun i hi=>?_
     have hti_not : t+1 ∉ insert t (u.erase i):=by
       simp only[mem_insert,mem_erase]
       rintro (h | ⟨_,hxu⟩)
       . omega
       . have:=hu_pos (t+1) hxu;omega
     have hS_even : (insert (t+1) (insert t (u.erase i))).card % 2=0:=by
       rw[card_insert_of_notMem hti_not,card_insert_of_notMem (fun h=>hu_t (mem_of_mem_erase h)),card_erase_of_mem hi];omega
     let M2:=bAt (t+1) (bAt t M r) r'
     have hM2_diag : ∀ x,M2 x x=0:=bordAt_diag _ _ _ (bordAt_diag _ _ _ hdiag)
     have hM2_skew : ∀ x y,M2 x y = -M2 y x:=bordAt_skew _ _ _ (bordAt_skew _ _ _ hskew)
     have hexp:=pfEa M2 hM2_skew _ (insert (t+1) (insert t (u.erase i))) rfl hS_even
       (t+1) (mem_insert_self _ _)
     have hzero : pfOn M2 (insert (t+1) (insert t (u.erase i)))=0:=by
       refine pfOn_eq_zero_of_dup M2 hM2_diag hM2_skew
         (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (by omega) ?_
       intro x hx
       rcases mem_insert.mp hx with rfl | hx
       . simp[M2,bAt,r']
       rcases mem_insert.mp hx with rfl | hxu
       . simp[M2,bAt,r']
       have hxt : x ≠ t:=(hu_pos x (mem_of_mem_erase hxu)).ne
       have hxt1 : x ≠ t+1:=by have:=hu_pos x (mem_of_mem_erase hxu);omega
       simp[M2,bAt,r',hxt,hxt1]
     rw[hzero] at hexp;rw[erase_insert hti_not] at hexp
     rw[sum_insert (fun h=>hu_t (mem_of_mem_erase h))] at hexp
     have hM2_t : M2 (t+1) t=0:=by simp[M2,bAt,r']
     rw[hM2_t,mul_zero,zero_mul,zero_add] at hexp
     have hinner_eq : (∑ b ∈ u.erase i,sPr (R:=R) (insert (t+1) (insert t (u.erase i))) (t+1) b *M2 (t+1) b*pfOn M2 (((insert (t+1) (insert t (u.erase i))).erase (t+1)).erase b))=0:=by
       rw[erase_insert hti_not];exact hexp.symm
     change _*(∑ b ∈ u.erase i,sPr (R:=R) (insert (t+1) (insert t (u.erase i))) (t+1) b *M2 (t+1) b*pfOn M2 (((insert (t+1) (insert t (u.erase i))).erase (t+1)).erase b))=0
     rw[hinner_eq,mul_zero]
   rw[hquad1,hquad2,add_zero,add_zero];rw[← sum_erase_add _ _ hm];rw[hm_rhs]
   have hrest : ∑ i ∈ u,(-1 : R)^((s.filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t (s.erase i)) =(∑ b ∈ u,sPr (R:=R) s m b*(r m*v b)*pfOn M (u.erase b)) +(∑ b ∈ u,∑ i ∈ u.erase b,sPr (R:=R) s m b*M m b *((-1 : R)^(((u.erase b).filter (i < ·)).card)*v i *pfOn (bAt t M r) (insert t ((u.erase b).erase i)))):=by
     rw[sum_congr rfl hi_rhs,sum_add_distrib];congr 1
     have hfeq : ∀ x : ℕ,u.erase x=u.filter (· ≠ x):=fun x=>by
       ext y;simp[mem_erase,mem_filter,and_comm]
     simp_rw[hfeq,sum_filter];rw[sum_comm]
     refine sum_congr rfl fun b _=>sum_congr rfl fun i _=>?_
     by_cases h : b=i <;> simp[h,eq_comm]
   rw[hrest];ring
private def eCg (M : ℕ → ℕ → R) (a i : ℕ) (c : R) (x y : ℕ) : R :=wFn M (fun z=>-c*M a z) (fun z=>if z=i then 1 else 0) x y
private lemma pfOn_congr_elem (M : ℕ → ℕ → R)
   (hdiag : ∀ x,M x x=0) (hskew : ∀ x y,M x y = -M y x)
   {s : Finset ℕ} {a i : ℕ} (ha : a ∈ s) (hi : i ∈ s) (hai : a ≠ i) (c : R)
   (heven : s.card % 2=0) :
   pfOn (eCg M a i c) s=pfOn M s:=by
 let t : ℕ := s.sup id+1
 have hpos : ∀ x ∈ s,x < t:=fun x hx=>Nat.lt_succ_of_le (le_sup (f:=id) hx)
 have h:=pfOn_add_wedge M hdiag hskew (fun z=>-c*M a z) (fun z=>if z=i then 1 else 0)
   s.card s rfl heven t hpos
 have hrhs : ∑ j ∈ s,(-1 : R)^((s.filter (j < ·)).card)*(if j=i then (1 : R) else 0) *pfOn (bAt t M (fun z=>-c*M a z)) (insert t (s.erase j))=0:=by
   rw[sum_eq_single i]
   . simp only[↓reduceIte,mul_one]
     have hzero : pfOn (bAt t M (fun z=>-c*M a z)) (insert t (s.erase i))=0:=by
       have hscale : ∀ (k : ℕ) (u : Finset ℕ),u.card=k →
           t ∈ u → (∀ x ∈ u,x ≤ t) →
           pfOn (bAt t M (fun z=>-c*M a z)) u =c*pfOn (bAt t M (fun z=>-M a z)) u:=by
         intro k;induction k using Nat.strong_induction_on with
         | _ k ihk =>
           intro u huk htu hle
           by_cases ho : u.card % 2=1
           . rw[pfOd _ ho,pfOd _ ho,mul_zero]
           have hev : u.card % 2=0:=by omega
           rw[pfEa _ (bordAt_skew _ _ _ hskew) _ u rfl hev t htu,pfEa _ (bordAt_skew _ _ _ hskew) _ u rfl hev t htu,mul_sum]
           refine sum_congr rfl fun b hb=>?_
           have hbt : b ≠ t:=(mem_erase.mp hb).1
           simp only[bAt,↓reduceIte,hbt]
           have hnt : t ∉ (u.erase t).erase b:=fun h=>notMem_erase t u (mem_of_mem_erase h)
           rw[pfOn_bordAt_eq_M t _ _ hnt,pfOn_bordAt_eq_M t _ _ hnt];ring
       rw[hscale _ _ rfl (mem_insert_self t _) (fun x hx=>by
         rcases mem_insert.mp hx with rfl | hxs
         . exact le_rfl
         . exact (hpos x (mem_of_mem_erase hxs)).le)]
       have hdup : pfOn (bAt t M (fun z=>-M a z)) (insert t (s.erase i))=0:=by
         refine pfOn_eq_zero_of_dup _ (bordAt_diag _ _ _ hdiag) (bordAt_skew _ _ _ hskew)
           (mem_insert_of_mem (mem_erase.mpr ⟨hai,ha⟩)) (mem_insert_self t _)
           (hpos a ha).ne ?_
         intro x hx
         rcases mem_insert.mp hx with rfl | hxs
         . simp[bAt,(hpos a ha).ne,hdiag a]
         . have hxt : x ≠ t:=(hpos x (mem_of_mem_erase hxs)).ne
           have hat : a ≠ t:=(hpos a ha).ne
           simp only[bAt,hat,hxt,↓reduceIte,neg_neg]
       rw[hdup,mul_zero]
     rw[hzero,mul_zero]
   . intro j _ hji;simp[hji]
   . intro h;exact absurd hi h
 rw[hrhs] at h;exact sub_eq_zero.mp h
set_option maxHeartbeats 400000 in
private lemma pfOn_sq_eq_det_field {K : Type*} [Field K] :
   ∀ k : ℕ,∀ (M : ℕ → ℕ → K) (s : Finset ℕ),s.card=2*k → (∀ x,M x x=0) → (∀ x y,M x y = -M y x) →
     (pfOn M s)^2=(Matrix.of fun (i j : s)=>M i.1 j.1).det:=by
 intro k
 induction k with
 | zero =>
   intro M s hcard _ _
   have hs : s = ∅ := card_eq_zero.mp hcard
   subst hs;rw[pfEy,one_pow]
   exact (Matrix.det_isEmpty (A:=Matrix.of fun (i j : (∅ : Finset ℕ))=>M i.1 j.1)).symm
 | succ k ih =>
   intro M s hcard hdiag hskew
   have hne : s.card ≠ 0:=by omega
   have heven : s.card % 2=0:=by omega
   have hsn : s.Nonempty:=card_pos.mp (Nat.pos_of_ne_zero hne)
   set m:=s.min' hsn
   have hm : m ∈ s:=min'_mem _ _
   by_cases hrow0 : ∀ b ∈ s.erase m,M m b=0
   . have hpf0 : pfOn M s=0:=by
       rw[pfEm M hne heven]
       exact sum_eq_zero fun b hb=>by rw[hrow0 b hb,mul_zero,zero_mul]
     have hdet0 : (Matrix.of fun (i j : s)=>M i.1 j.1).det=0:=by
       apply Matrix.det_eq_zero_of_row_eq_zero ⟨m,hm⟩
       intro j
       by_cases hj : j.1=m
       . simp[hj,hdiag]
       . exact hrow0 j.1 (mem_erase.mpr ⟨hj,j.2⟩)
     rw[hpf0,hdet0];ring
   push Not at hrow0
   obtain ⟨b,hb,hd⟩ := hrow0
   have hbm : b ≠ m:=(mem_erase.mp hb).1
   have hbs : b ∈ s:=(mem_erase.mp hb).2
   set d : K:=M m b
   set u : Finset ℕ := (s.erase m).erase b
   have hcard_u : u.card=2*k:=by
     rw[card_erase_of_mem hb,card_erase_of_mem hm];omega
   let S : ℕ → ℕ → K:=fun x y =>
     M x y+(M b x*M m y-M m x*M b y) / d
   have hS_diag : ∀ x,S x x=0:=fun x=>by dsimp only[S];rw[hdiag x];ring
   have hS_skew : ∀ x y,S x y = -S y x:=fun x y=>by
     dsimp only[S];rw[hskew x y];ring
   let C : Matrix s s K:=Matrix.of fun x y =>
     if x.1=y.1 then 1
     else if x.1 ∈ u ∧ y.1=b then -M m x.1 / d
     else if x.1 ∈ u ∧ y.1=m then M b x.1 / d
     else 0
   let Ms : Matrix s s K:=Matrix.of fun x y=>M x.1 y.1
   let N : Matrix s s K:=C*Ms*C.transpose
   have hN_apply : ∀ x y : s,N x y =(if x.1=m then if y.1=b then d else 0 else if x.1=b then if y.1=m then -d else 0 else if y.1=m ∨ y.1=b then 0 else S x.1 y.1):=by
     have hCx : ∀ (x : s) (f : s → K),∑ y : s,C x y*f y =f x+(if x.1 ∈ u then (-M m x.1 / d)*f ⟨b,hbs⟩ + (M b x.1 / d)*f ⟨m,hm⟩ else 0):=by
       intro x f
       by_cases hxu : x.1 ∈ u
       . have hxb : x.1 ≠ b:=(mem_erase.mp hxu).1
         have hxm : x.1 ≠ m:=(mem_erase.mp (mem_erase.mp hxu).2).1
         have heq : ∀ y : s,C x y*f y =(if y=x then f x else 0) +(if y=⟨b,hbs⟩ then (-M m x.1 / d)*f ⟨b,hbs⟩ else 0) +(if y=⟨m,hm⟩ then (M b x.1 / d)*f ⟨m,hm⟩ else 0):=by
           intro y
           by_cases h1 : y=x
           . rw[h1]
             have hxb' : x ≠ ⟨b,hbs⟩ := fun e=>hxb (congrArg Subtype.val e)
             have hxm' : x ≠ ⟨m,hm⟩ := fun e=>hxm (congrArg Subtype.val e)
             simp only[C,Matrix.of_apply,↓reduceIte,hxb',hxm',one_mul,add_zero]
           . by_cases h2 : y=⟨b,hbs⟩
             . subst h2
               have hbm' : (⟨b,hbs⟩ : s) ≠ ⟨m,hm⟩ := fun e=>hbm (congrArg Subtype.val e)
               simp only[C,Matrix.of_apply,hxu,hxb,hbm',h1,↓reduceIte,true_and,zero_add,add_zero]
             . by_cases h3 : y=⟨m,hm⟩
               . subst h3;simp only[C,Matrix.of_apply,hxu,hxm,hbm.symm,h1,h2,↓reduceIte,true_and,zero_add]
               . have hyx : x.1 ≠ y.1:=fun e=>h1 (Subtype.ext e.symm)
                 have hyb : y.1 ≠ b:=fun e=>h2 (Subtype.ext e)
                 have hym : y.1 ≠ m:=fun e=>h3 (Subtype.ext e)
                 simp only[C,Matrix.of_apply,hyx,hyb,hym,h1,h2,h3,↓reduceIte,and_false,zero_mul,add_zero]
         simp only[heq,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,hxu];ring
       . have heq : ∀ y : s,C x y*f y=if y=x then f x else 0:=by
           intro y
           by_cases h1 : y=x
           . rw[h1];simp only[C,Matrix.of_apply,↓reduceIte,one_mul]
           . have hyx : x.1 ≠ y.1:=fun e=>h1 (Subtype.ext e.symm)
             simp only[C,Matrix.of_apply,hyx,hxu,h1,↓reduceIte,false_and,zero_mul]
         simp only[heq,sum_ite_eq',mem_univ,↓reduceIte,hxu,add_zero]
     intro x y
     change ∑ z : s,(∑ w : s,C x w*Ms w z)*C y z=_
     have hrew : ∀ z : s,∑ w : s,C x w*Ms w z =M x.1 z.1+(if x.1 ∈ u then -M m x.1 / d*M b z.1+M b x.1 / d*M m z.1 else 0) :=fun z=>hCx x (fun w=>Ms w z)
     simp_rw[hrew]
     rw[show (∑ z : s,(M x.1 z.1+if x.1 ∈ u then -M m x.1 / d*M b z.1+M b x.1 / d*M m z.1 else 0)*C y z) =∑ z : s,C y z*(M x.1 z.1+if x.1 ∈ u then -M m x.1 / d*M b z.1+M b x.1 / d*M m z.1 else 0) by
       exact sum_congr rfl fun _ _=>mul_comm _ _]
     rw[hCx y]
     have hmb_val : M b m = -d:=hskew b m
     have hmm_val : M m m=0:=hdiag m
     have hbb_val : M b b=0:=hdiag b
     by_cases hxm : x.1=m <;> by_cases hxb : x.1=b <;>
       by_cases hym : y.1=m <;> by_cases hyb : y.1=b
     all_goals try exact absurd (hxm.symm.trans hxb) hbm.symm
     all_goals try exact absurd (hym.symm.trans hyb) hbm.symm
     all_goals
       have hmu : m ∉ u:=fun h=>notMem_erase m s (mem_of_mem_erase h)
       have hbu : b ∉ u:=notMem_erase b (s.erase m)
       have hxu : x.1 ∈ u ↔ ¬(x.1=m ∨ x.1=b):=by
         simp only[u,mem_erase];exact ⟨fun ⟨h1,h2,_⟩ => by tauto,fun h=>⟨by tauto,by tauto,x.2⟩⟩
       have hyu : y.1 ∈ u ↔ ¬(y.1=m ∨ y.1=b):=by
         simp only[u,mem_erase];exact ⟨fun ⟨h1,h2,_⟩ => by tauto,fun h=>⟨by tauto,by tauto,y.2⟩⟩
       simp only[hxm,hxb,hym,hyb,hxu,hyu,hmu,hbu,hbm,hbm.symm,or_self,or_true,true_or,not_false_eq_true,↓reduceIte,add_zero,hmm_val,hbb_val,hmb_val,S]
       try rw[show M m b=d from rfl]
       try rw[hskew x.1 m]
       try rw[hskew x.1 b]
       try field_simp[hd]
       try ring
   have hdetC : C.det=1:=by
     let e : (Fin 2 ⊕ u) ≃ s :=
       { toFun:=fun
           | Sum.inl 0=>⟨m,hm⟩
           | Sum.inl 1=>⟨b,hbs⟩
           | Sum.inr x=>⟨x.1,mem_of_mem_erase (mem_of_mem_erase x.2)⟩
         invFun:=fun x =>
           if hx1 : x.1=m then Sum.inl 0
           else if hx2 : x.1=b then Sum.inl 1
           else Sum.inr ⟨x.1,mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,x.2⟩⟩⟩
         left_inv:=by
           rintro (a | ⟨x,hx⟩)
           . fin_cases a
             . simp
             . simp[hbm]
           . have h1 : x ≠ b:=(mem_erase.mp hx).1
             have h2 : x ≠ m:=(mem_erase.mp (mem_erase.mp hx).2).1
             simp[h1,h2]
         right_inv:=by
           intro ⟨x,hx⟩
           by_cases h1 : x=m
           . subst h1;simp
           . by_cases h2 : x=b
             . subst h2;simp[h1]
             . simp[h1,h2] }
     have hre : C.det=(C.submatrix e e).det:=(Matrix.det_reindex_self e.symm C).symm
     rw[hre]
     let B11 : Matrix (Fin 2) (Fin 2) K:=1
     let B21 : Matrix u (Fin 2) K:=Matrix.of fun x a =>
       if a=0 then M b x.1 / d else -M m x.1 / d
     let B22 : Matrix u u K:=1
     have hblk : C.submatrix e e=Matrix.fromBlocks B11 0 B21 B22:=by
       ext (a | x) (c | y)
       . fin_cases a <;> fin_cases c <;>
           simp[C,e,B11,hbm,hbm.symm,
                 show m ∉ u by simp[u],show b ∉ u by simp[u]]
       . have hy1 : y.1 ≠ b:=(mem_erase.mp y.2).1
         have hy2 : y.1 ≠ m:=(mem_erase.mp (mem_erase.mp y.2).2).1
         fin_cases a <;> simp[C,e,hy1,hy2,hy1.symm,hy2.symm,show m ∉ u by simp[u],show b ∉ u by simp[u]]
       . have hx1 : x.1 ≠ b:=(mem_erase.mp x.2).1
         have hx2 : x.1 ≠ m:=(mem_erase.mp (mem_erase.mp x.2).2).1
         fin_cases c <;> simp[C,e,B21,x.2,hx1,hx2,hbm.symm]
       . by_cases hxy : x=y
         . subst hxy;simp[C,e,B22]
         . have h1 : x.1 ≠ y.1:=fun h=>hxy (Subtype.ext h)
           have hy1 : y.1 ≠ b:=(mem_erase.mp y.2).1
           have hy2 : y.1 ≠ m:=(mem_erase.mp (mem_erase.mp y.2).2).1
           simp[C,e,B22,hxy,h1,hy1,hy2]
     rw[hblk,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]
   have hdetN : N.det=d^2*(Matrix.of fun i j : u=>S i.1 j.1).det:=by
     let e : (Fin 2 ⊕ u) ≃ s :=
       { toFun:=fun
           | Sum.inl 0=>⟨m,hm⟩
           | Sum.inl 1=>⟨b,hbs⟩
           | Sum.inr x=>⟨x.1,mem_of_mem_erase (mem_of_mem_erase x.2)⟩
         invFun:=fun x =>
           if hx1 : x.1=m then Sum.inl 0
           else if hx2 : x.1=b then Sum.inl 1
           else Sum.inr ⟨x.1,mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,x.2⟩⟩⟩
         left_inv:=by
           rintro (a | ⟨x,hx⟩)
           . fin_cases a
             . simp
             . simp[hbm]
           . have h1 : x ≠ b:=(mem_erase.mp hx).1
             have h2 : x ≠ m:=(mem_erase.mp (mem_erase.mp hx).2).1
             simp[h1,h2]
         right_inv:=by
           intro ⟨x,hx⟩
           by_cases h1 : x=m
           . subst h1;simp
           . by_cases h2 : x=b
             . subst h2;simp[h1]
             . simp[h1,h2] }
     have hre : N.det=(N.submatrix e e).det:=(Matrix.det_reindex_self e.symm N).symm
     rw[hre]
     let J : Matrix (Fin 2) (Fin 2) K:=Matrix.of ![![0,d],![-d,0]]
     let Su : Matrix u u K:=Matrix.of fun i j=>S i.1 j.1
     have hblk : N.submatrix e e=Matrix.fromBlocks J 0 0 Su:=by
       ext (a | x) (c | y)
       . fin_cases a <;> fin_cases c <;> simp[hN_apply,e,J,hbm,hbm.symm]
       . have hy1 : y.1 ≠ b:=(mem_erase.mp y.2).1
         have hy2 : y.1 ≠ m:=(mem_erase.mp (mem_erase.mp y.2).2).1
         fin_cases a <;> simp[hN_apply,e,hy1,hy2,hbm]
       . have hx1 : x.1 ≠ b:=(mem_erase.mp x.2).1
         have hx2 : x.1 ≠ m:=(mem_erase.mp (mem_erase.mp x.2).2).1
         fin_cases c <;> simp[hN_apply,e,hx1,hx2,hbm,hbm.symm]
       . have hx1 : x.1 ≠ b:=(mem_erase.mp x.2).1
         have hx2 : x.1 ≠ m:=(mem_erase.mp (mem_erase.mp x.2).2).1
         have hy1 : y.1 ≠ b:=(mem_erase.mp y.2).1
         have hy2 : y.1 ≠ m:=(mem_erase.mp (mem_erase.mp y.2).2).1
         simp[hN_apply,e,Su,hx1,hx2,hy1,hy2]
     rw[hblk,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_two];simp[J];ring
   have hdetMs : Ms.det=d^2*(Matrix.of fun i j : u=>S i.1 j.1).det:=by
     have : N.det=Ms.det:=by
       rw[Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hdetC];ring
     rw[← this,hdetN]
   have hpfMs : pfOn M s=sPr (R:=K) s m b*d*pfOn S u:=by
     let step (M' : ℕ → ℕ → K) (x : ℕ) : ℕ → ℕ → K :=eCg (eCg M' b x (-M m x / d)) m x (M b x / d)
     let Nfn (x y : ℕ) : K :=
       if x=m then if y=b then d else 0
       else if x=b then if y=m then -d else 0
       else if y=m ∨ y=b then 0
       else S x y
     have hpf_iter : ∀ (w : Finset ℕ),w ⊆ u →
         pfOn (fun x y =>
           let cx : K:=if x ∈ w then -M m x / d else 0
           let cy : K:=if y ∈ w then -M m y / d else 0
           let dx : K:=if x ∈ w then M b x / d else 0
           let dy : K:=if y ∈ w then M b y / d else 0
           M x y+cx*M b y+dx*M m y+cy*M x b+dy*M x m +(dx*cy-cx*dy)*d) s=pfOn M s:=by
       intro w
       induction w using Finset.induction_on with
       | empty =>
         intro _;congr 1;ext x y;simp
       | @insert z w hzw ihw =>
         intro hw
         have hzu : z ∈ u:=hw (mem_insert_self z w)
         have hzb : z ≠ b:=(mem_erase.mp hzu).1
         have hzm : z ≠ m:=(mem_erase.mp (mem_erase.mp hzu).2).1
         have hzs : z ∈ s:=mem_of_mem_erase (mem_of_mem_erase hzu)
         have hsub : w ⊆ u:=fun x hx=>hw (mem_insert_of_mem hx)
         let Mw : ℕ → ℕ → K:=fun x y =>
           let cx : K:=if x ∈ w then -M m x / d else 0
           let cy : K:=if y ∈ w then -M m y / d else 0
           let dx : K:=if x ∈ w then M b x / d else 0
           let dy : K:=if y ∈ w then M b y / d else 0
           M x y+cx*M b y+dx*M m y+cy*M x b+dy*M x m +(dx*cy-cx*dy)*d
         have hMw_diag : ∀ x,Mw x x=0:=fun x=>by
           dsimp only[Mw];rw[hdiag x,hskew x b,hskew x m];ring
         have hMw_skew : ∀ x y,Mw x y = -Mw y x:=fun x y=>by
           dsimp only[Mw];rw[hskew x y,hskew x b,hskew x m,hskew y b,hskew y m];ring
         have hbw : b ∉ w:=fun h=>(mem_erase.mp (hsub h)).1 rfl
         have hmw : m ∉ w:=fun h=>(mem_erase.mp (mem_of_mem_erase (hsub h))).1 rfl
         have hmb_val : M m b=d:=rfl
         have hbm_val : M b m = -d:=by rw[hskew b m,hmb_val]
         have hMw_bz : ∀ y,Mw b y=M b y-(if y ∈ w then M b y else 0):=by
           intro y;dsimp only[Mw]
           rw[if_neg hbw,if_neg hbw,hdiag b,hbm_val]
           by_cases hy : y ∈ w <;> simp only[hy,↓reduceIte] <;> field_simp[hd] <;> ring
         have hMw_m : ∀ y,Mw m y=M m y-(if y ∈ w then M m y else 0):=by
           intro y;dsimp only[Mw]
           rw[if_neg hmw,if_neg hmw,hdiag m,hmb_val]
           by_cases hy : y ∈ w <;> simp only[hy,↓reduceIte] <;> field_simp[hd] <;> ring
         let M1:=eCg Mw b z (-M m z / d)
         have hM1_eq : pfOn M1 s=pfOn Mw s :=pfOn_congr_elem Mw hMw_diag hMw_skew hbs hzs hzb.symm (-M m z / d) heven
         have hM1_diag : ∀ x,M1 x x=0:=fun x=>by
           dsimp only[M1,eCg,wFn];rw[hMw_diag];ring
         have hM1_skew : ∀ x y,M1 x y = -M1 y x:=fun x y=>by
           dsimp only[M1,eCg,wFn];rw[hMw_skew x y];ring
         let M2:=eCg M1 m z (M b z / d)
         have hM2_eq : pfOn M2 s=pfOn M1 s :=pfOn_congr_elem M1 hM1_diag hM1_skew hm hzs hzm.symm (M b z / d) heven
         have hM2_fn : ∀ x y,M2 x y =(let cx : K:=if x ∈ insert z w then -M m x / d else 0
              let cy : K:=if y ∈ insert z w then -M m y / d else 0
              let dx : K:=if x ∈ insert z w then M b x / d else 0
              let dy : K:=if y ∈ insert z w then M b y / d else 0
              M x y+cx*M b y+dx*M m y+cy*M x b+dy*M x m +(dx*cy-cx*dy)*d):=by
           intro x y
           have hM1_m : ∀ t,M1 m t=Mw m t+(if t=z then -(-M m z / d)*(-d) else 0):=by
             intro t
             dsimp only[M1,eCg,wFn]
             by_cases ht : t=z
             . subst ht;simp only[if_true,if_neg hzm.symm];rw[hMw_bz m,if_neg hmw,hbm_val];ring
             . simp only[ht,if_false,if_neg hzm.symm];ring
           have hM1_val : ∀ u v,M1 u v =Mw u v+(if v=z then -(-M m z / d)*Mw b u else 0) +(if u=z then (-M m z / d)*Mw b v else 0):=by
             intro u v;dsimp only[M1,eCg,wFn];split_ifs <;> ring
           dsimp only[M2]
           change M1 x y+(-(M b z / d)*M1 m x)*(if y=z then 1 else 0) -
               (-(M b z / d)*M1 m y)*(if x=z then 1 else 0)=_
           rw[hM1_val x y,hM1_m x,hM1_m y]
           have hzz_bz : Mw b z=M b z:=by rw[hMw_bz z,if_neg hzw];ring
           have hzz_mz : Mw m z=M m z:=by rw[hMw_m z,if_neg hzw];ring
           by_cases hxz : x=z <;> by_cases hyz : y=z
           . subst hxz;subst hyz;simp only[if_true,mem_insert,true_or,hMw_diag,hdiag,hzw];field_simp[hd];rw[hskew y b,hskew y m];ring
           . subst hxz;simp only[hyz,if_true,if_false,mem_insert,true_or,false_or,hzz_bz,hzz_mz,hzw];rw[hMw_bz y,hMw_m y];dsimp only[Mw];simp only[hzw,if_false]
             by_cases hyw : y ∈ w <;> simp only[hyw,if_true,if_false] <;> field_simp[hd] <;>
               (try rw[hskew x b,hskew x m]) <;> ring
           . subst hyz;simp only[hxz,if_true,if_false,mem_insert,true_or,false_or,hzz_bz,hzz_mz,hzw];rw[hMw_bz x,hMw_m x];dsimp only[Mw];simp only[hzw,if_false]
             by_cases hxw : x ∈ w <;> simp only[hxw,if_true,if_false] <;> field_simp[hd] <;>
               (try rw[hskew x b,hskew x m]) <;> ring
           . simp only[hxz,hyz,if_false,mem_insert,false_or];dsimp only[Mw];ring
         rw[show (fun x y=>_)=M2 from funext fun x=>funext fun y=>(hM2_fn x y).symm,hM2_eq,hM1_eq,ihw hsub]
     have hNfn_eq : pfOn Nfn s=pfOn M s:=by
       have h:=hpf_iter u (Subset.refl u)
       have heq_mat : ∀ x ∈ s,∀ y ∈ s,(let cx : K:=if x ∈ u then -M m x / d else 0
            let cy : K:=if y ∈ u then -M m y / d else 0
            let dx : K:=if x ∈ u then M b x / d else 0
            let dy : K:=if y ∈ u then M b y / d else 0
            M x y+cx*M b y+dx*M m y+cy*M x b+dy*M x m +(dx*cy-cx*dy)*d)=Nfn x y:=by
         intro x hx y hy
         by_cases hxm : x=m <;> by_cases hxb : x=b <;>
           by_cases hym : y=m <;> by_cases hyb : y=b
         all_goals try exact absurd (hxm.symm.trans hxb) hbm.symm
         all_goals try exact absurd (hym.symm.trans hyb) hbm.symm
         all_goals
           have hmu : m ∉ u:=fun h=>notMem_erase m s (mem_of_mem_erase h)
           have hbu : b ∉ u:=notMem_erase b (s.erase m)
           have hxu : x ∈ u ↔ ¬(x=m ∨ x=b):=by
             simp only[u,mem_erase];exact ⟨fun ⟨h1,h2,_⟩ => by tauto,fun h=>⟨by tauto,by tauto,hx⟩⟩
           have hyu : y ∈ u ↔ ¬(y=m ∨ y=b):=by
             simp only[u,mem_erase];exact ⟨fun ⟨h1,h2,_⟩ => by tauto,fun h=>⟨by tauto,by tauto,hy⟩⟩
           simp only[hxm,hxb,hym,hyb,hxu,hyu,hmu,hbu,hbm,hbm.symm,or_self,or_true,true_or,not_false_eq_true,↓reduceIte,Nfn,S,hdiag m,hdiag b,hskew b m]
           try rw[show M m b=d from rfl]
           try rw[hskew x m]
           try rw[hskew x b]
           try field_simp[hd]
           try ring
       rw[← h]
       have hpf_congr : ∀ (n' : ℕ) (w : Finset ℕ),w.card=n' → w ⊆ s →
           pfOn Nfn w=pfOn (fun x y =>
             let cx : K:=if x ∈ u then -M m x / d else 0
             let cy : K:=if y ∈ u then -M m y / d else 0
             let dx : K:=if x ∈ u then M b x / d else 0
             let dy : K:=if y ∈ u then M b y / d else 0
             M x y+cx*M b y+dx*M m y+cy*M x b+dy*M x m +(dx*cy-cx*dy)*d) w:=by
         intro n';induction n' using Nat.strong_induction_on with
         | _ n' ihn =>
           intro w hwc hws
           by_cases hw0 : w.card=0
           . rw[card_eq_zero.mp hw0,pfEy,pfEy]
           by_cases hwo : w.card % 2=1
           . rw[pfOd _ hwo,pfOd _ hwo]
           rw[pfEm _ hw0 (by omega),pfEm _ hw0 (by omega)]
           refine sum_congr rfl fun z hz=>?_
           have hmin:=min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
           rw[(heq_mat _ (hws hmin) _ (hws (mem_of_mem_erase hz))).symm];congr 1;exact ihn _ (by rw[card_erase_of_mem hz,card_erase_of_mem hmin];omega) _ rfl
             (fun x hx=>hws (mem_of_mem_erase (mem_of_mem_erase hx)))
       exact hpf_congr s.card s rfl (Subset.refl s)
     have hpf_N : pfOn Nfn s=sPr (R:=K) s m b*d*pfOn S u:=by
       rw[pfEm Nfn hne heven,sum_eq_single b]
       . have hm_b : Nfn m b=d:=by simp[Nfn]
         rw[hm_b];congr 1
         have hpf_u : ∀ (n' : ℕ) (w : Finset ℕ),w.card=n' → w ⊆ u →
             pfOn Nfn w=pfOn S w:=by
           intro n';induction n' using Nat.strong_induction_on with
           | _ n' ihn =>
             intro w hwc hws
             by_cases hw0 : w.card=0
             . rw[card_eq_zero.mp hw0,pfEy,pfEy]
             by_cases hwo : w.card % 2=1
             . rw[pfOd _ hwo,pfOd _ hwo]
             rw[pfEm _ hw0 (by omega),pfEm _ hw0 (by omega)]
             refine sum_congr rfl fun z hz=>?_
             have hmin:=min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
             have hm_u:=hws hmin
             have hz_u:=hws (mem_of_mem_erase hz)
             have hval : Nfn (w.min' (card_pos.mp (Nat.pos_of_ne_zero hw0))) z =S (w.min' (card_pos.mp (Nat.pos_of_ne_zero hw0))) z:=by
               simp[Nfn,(mem_erase.mp hm_u).1,(mem_erase.mp (mem_of_mem_erase hm_u)).1,(mem_erase.mp hz_u).1,(mem_erase.mp (mem_of_mem_erase hz_u)).1]
             rw[hval];congr 1;exact ihn _ (by rw[card_erase_of_mem hz,card_erase_of_mem hmin];omega) _ rfl
               (fun x hx=>hws (mem_of_mem_erase (mem_of_mem_erase hx)))
         exact hpf_u u.card u rfl (Subset.refl u)
       . intro c hc hcb
         have hm_def : s.min' (card_pos.mp (Nat.pos_of_ne_zero hne))=m:=rfl
         dsimp only[Nfn];rw[hm_def,if_pos rfl,if_neg hcb,mul_zero,zero_mul]
       . intro h;exact absurd hb h
     rw[← hNfn_eq,hpf_N]
   rw[hpfMs,hdetMs]
   have hsgn_sq : (sPr (R:=K) s m b)^2=1:=by
     unfold sPr;split_ifs
     . rw[← pow_mul,mul_comm _ 2,pow_mul,neg_one_sq,one_pow]
     . rw[neg_sq,← pow_mul,mul_comm _ 2,pow_mul,neg_one_sq,one_pow]
   rw[mul_pow,mul_pow,hsgn_sq,one_mul,ih S u hcard_u hS_diag hS_skew]
private lemma pfOn_cast_eq {M : ℕ → ℕ → ℤ} (s : Finset ℕ) :
   ((pfOn M s : ℤ) : ℚ)=pfOn (fun x y=>(M x y : ℚ)) s:=by
 suffices h : ∀ k : ℕ,∀ s : Finset ℕ,s.card=k →
     ((pfOn M s : ℤ) : ℚ)=pfOn (fun x y=>(M x y : ℚ)) s from h s.card s rfl
 intro k;induction k using Nat.strong_induction_on with
 | _ k ih =>
   intro s hcard
   by_cases h0 : s.card=0
   . rw[card_eq_zero.mp h0,pfEy,pfEy];simp
   by_cases ho : s.card % 2=1
   . rw[pfOd _ ho,pfOd _ ho];simp
   rw[pfEm _ h0 (by omega),pfEm _ h0 (by omega)];push_cast
   refine sum_congr rfl fun b hb=>?_
   have hmin:=min'_mem s (card_pos.mp (Nat.pos_of_ne_zero h0))
   have hsg : ((sPr (R:=ℤ) s (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b : ℤ) : ℚ) =sPr (R:=ℚ) s (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b:=by
     unfold sPr;split_ifs <;> push_cast <;> rfl
   rw[hsg,ih _ (by rw[card_erase_of_mem hb,card_erase_of_mem hmin];omega) _ rfl]
private lemma pfOn_sq_eq_det_int {M : ℕ → ℕ → ℤ} {s : Finset ℕ}
   (heven : s.card % 2=0) (hdiag : ∀ x,M x x=0) (hskew : ∀ x y,M x y = -M y x) :
   (pfOn M s)^2=(Matrix.of fun i j : s=>M i.1 j.1).det:=by
 have hk : s.card=2*(s.card / 2):=by omega
 have hq:=pfOn_sq_eq_det_field (K:=ℚ) (s.card / 2) (fun x y=>(M x y : ℚ)) s hk
   (fun x=>by simp[hdiag x]) (fun x y=>by simp[hskew x y])
 rw[← pfOn_cast_eq] at hq
 have hdet : ((Matrix.of fun i j : s=>M i.1 j.1).det : ℚ) =(Matrix.of fun i j : s=>(M i.1 j.1 : ℚ)).det:=by
   have:=(Int.castRingHom ℚ).map_det (Matrix.of fun i j : s=>M i.1 j.1)
   simpa[Matrix.map] using this
 rw[← hdet] at hq;exact_mod_cast hq
private def rowSumA (A : ℕ → ℕ → R) (N i : ℕ) : R :=∑ c ∈ range N,A i c
private def skewA (A : ℕ → ℕ → R) (N i j : ℕ) : R :=∑ c ∈ range N,∑ d ∈ (range N).filter (c < ·),(A i c*A j d-A i d*A j c)
private lemma skewA_diag (A : ℕ → ℕ → R) (N i : ℕ) : skewA A N i i=0:=by
 unfold skewA;refine sum_eq_zero fun c _=>sum_eq_zero fun d _=>by ring
private lemma skewA_skew (A : ℕ → ℕ → R) (N i j : ℕ) : skewA A N i j = -skewA A N j i:=by
 unfold skewA;rw[← sum_neg_distrib]
 refine sum_congr rfl fun c _=>?_
 rw[← sum_neg_distrib]
 refine sum_congr rfl fun d _=>by ring
private lemma skewA_succ (A : ℕ → ℕ → R) (N i j : ℕ) :
   skewA A (N+1) i j=wFn (skewA A N) (rowSumA A N) (fun k=>A k N) i j:=by
 unfold skewA wFn rowSumA;rw[sum_range_succ]
 have hlast : (range (N+1)).filter (N < ·) = ∅ := by
   ext d;simp[mem_filter,mem_range]
 rw[hlast,sum_empty,add_zero]
 have hinner : ∀ c ∈ range N,(range (N+1)).filter (c < ·)=insert N ((range N).filter (c < ·)):=by
   intro c hc;ext d;simp only[mem_filter,mem_range,mem_insert] at hc ⊢;omega
 have hnotN : ∀ c,N ∉ (range N).filter (c < ·):=fun c h=>by
   simp[mem_filter,mem_range] at h
 rw[sum_congr rfl fun c hc=>by rw[hinner c hc,sum_insert (hnotN c)]]
 rw[sum_add_distrib]
 rw[show (∑ x ∈ range N,(A i x*A j N-A i N*A j x)) =(∑ x ∈ range N,A i x)*A j N-(∑ x ∈ range N,A j x)*A i N by
   rw[sum_sub_distrib,← sum_mul];congr 1
   rw[sum_mul];refine sum_congr rfl fun x _=>mul_comm _ _]
 ring
private def mDt (A : ℕ → ℕ → R) (s d : Finset ℕ) : R :=
 if h : s.card=d.card then
   (Matrix.of fun (i j : Fin s.card) => A (s.orderEmbOfFin rfl i) (d.orderEmbOfFin h.symm j)).det
 else 0
private def sumMinors (A : ℕ → ℕ → R) (N : ℕ) (s : Finset ℕ) : R :=∑ d ∈ (range N).powersetCard s.card,mDt A s d
private lemma minorDet_empty (A : ℕ → ℕ → R) : mDt A ∅ ∅ = 1:=by
 unfold mDt;rw[dif_pos rfl];exact Matrix.det_eq_one_of_card_eq_zero (by rw[Fintype.card_fin];rfl)
private lemma minorDet_insert_last (A : ℕ → ℕ → R) {s d : Finset ℕ} {N : ℕ}
   (hs : s.Nonempty) (hcard : s.card=d.card+1) (hd : ∀ x ∈ d,x < N) :
   mDt A s (insert N d) =∑ i ∈ s,(-1 : R)^((s.filter (i < ·)).card)*A i N*mDt A (s.erase i) d:=by
 have hN : N ∉ d:=fun h=>lt_irrefl N (hd N h)
 have hcs : s.card=(insert N d).card:=by rw[card_insert_of_notMem hN,hcard]
 have hpos_s : 0 < s.card:=card_pos.mpr hs
 unfold mDt;rw[dif_pos hcs]
 have hlast_eq : (insert N d).orderEmbOfFin hcs.symm ⟨d.card,by omega⟩ = N:=by
   apply le_antisymm
   . have hmem : (insert N d).orderEmbOfFin hcs.symm ⟨d.card,by omega⟩ ∈ insert N d :=orderEmbOfFin_mem _ _ _
     rcases mem_insert.mp hmem with h | h
     . exact h.le
     . exact (hd _ h).le
   . by_contra hlt
     push Not at hlt
     have hall : ∀ j : Fin s.card,(insert N d).orderEmbOfFin hcs.symm j ∈ d:=by
       intro j
       have hj : (insert N d).orderEmbOfFin hcs.symm j ≤
           (insert N d).orderEmbOfFin hcs.symm ⟨d.card,by omega⟩ :=
         ((insert N d).orderEmbOfFin hcs.symm).monotone (show j.1 ≤ d.card by omega)
       have hmem:=orderEmbOfFin_mem (insert N d) hcs.symm j
       rcases mem_insert.mp hmem with h | h
       . rw[h] at hj;omega
       . exact h
     have : s.card ≤ d.card:=by
       calc s.card=Fintype.card (Fin s.card):=(Fintype.card_fin _).symm
         _ ≤ Fintype.card d:=Fintype.card_le_of_injective
             (fun j : Fin s.card=>(⟨(insert N d).orderEmbOfFin hcs.symm j,hall j⟩ : d))
             (fun j1 j2 he=>by
               have hv : ((insert N d).orderEmbOfFin hcs.symm) j1=((insert N d).orderEmbOfFin hcs.symm) j2 :=
                 congrArg (Subtype.val : ↥d → ℕ) he
               exact ((insert N d).orderEmbOfFin hcs.symm).strictMono.injective hv)
         _=d.card:=Fintype.card_coe d
     omega
 let e_s : Fin (d.card+1) ≃ Fin s.card:=finCongr hcard.symm
 let M : Matrix (Fin (d.card+1)) (Fin (d.card+1)) R:=Matrix.of fun i j =>
   A (s.orderEmbOfFin rfl (e_s i)) ((insert N d).orderEmbOfFin hcs.symm (e_s j))
 have hdet_re : (Matrix.of fun i j : Fin s.card => A (s.orderEmbOfFin rfl i) ((insert N d).orderEmbOfFin hcs.symm j)).det=M.det:=by
   rw[← Matrix.det_reindex_self e_s.symm];congr 1
 change (Matrix.of fun i j : Fin s.card => A (s.orderEmbOfFin rfl i) ((insert N d).orderEmbOfFin hcs.symm j)).det=_
 rw[hdet_re,Matrix.det_succ_column M (Fin.last d.card)]
 have hbij_sum :
     ∑ i : Fin (d.card+1),(-1 : R)^(i.1+(Fin.last d.card).1)*M i (Fin.last d.card) *(M.submatrix i.succAbove (Fin.last d.card).succAbove).det =
     ∑ x ∈ s,(-1 : R)^((s.filter (x < ·)).card)*A x N*mDt A (s.erase x) d:=by
   refine sum_bij (fun (i : Fin (d.card+1)) _=>s.orderEmbOfFin rfl (e_s i)) ?_ ?_ ?_ ?_
   . intro i _;exact orderEmbOfFin_mem s rfl (e_s i)
   . intro i1 _ i2 _ h;exact e_s.injective ((s.orderEmbOfFin rfl).injective h)
   . intro x hx
     have hmem : x ∈ Set.range (s.orderEmbOfFin rfl):=by rw[range_orderEmbOfFin];exact hx
     obtain ⟨k,rfl⟩ := hmem
     exact ⟨e_s.symm k,mem_univ _,by simp⟩
   . intro i _
     have hi_mem : s.orderEmbOfFin rfl (e_s i) ∈ s:=orderEmbOfFin_mem s rfl (e_s i)
     have hcard_er : (s.erase (s.orderEmbOfFin rfl (e_s i))).card=d.card:=by
       rw[card_erase_of_mem hi_mem,hcard];omega
     unfold mDt;rw[dif_pos hcard_er]
     have hM_entry : M i (Fin.last d.card)=A (s.orderEmbOfFin rfl (e_s i)) N:=by
       simp only[M,Matrix.of_apply];congr 1
     have hsign : (-1 : R)^(i.1+(Fin.last d.card).1) =(-1 : R)^((s.filter (s.orderEmbOfFin rfl (e_s i) < ·)).card):=by
       apply sgnPair_pow_mod2
       have hflt : (s.filter (s.orderEmbOfFin rfl (e_s i) < ·)).card =(univ.filter fun k : Fin (d.card+1)=>i < k).card:=by
         symm
         refine card_bij (fun k _=>s.orderEmbOfFin rfl (e_s k)) ?_ ?_ ?_
         . intro k hk
           exact mem_filter.mpr ⟨orderEmbOfFin_mem s rfl (e_s k),(s.orderEmbOfFin rfl).strictMono (show e_s k > e_s i from (mem_filter.mp hk).2)⟩
         . intro k1 _ k2 _ h;exact e_s.injective ((s.orderEmbOfFin rfl).injective h)
         . intro x hx
           obtain ⟨hxs,hlt⟩ := mem_filter.mp hx
           have : x ∈ Set.range (s.orderEmbOfFin rfl):=by rw[range_orderEmbOfFin];exact hxs
           obtain ⟨k,rfl⟩ := this
           exact ⟨e_s.symm k,mem_filter.mpr ⟨mem_univ _,by
             have hlt' : e_s i < k:=(s.orderEmbOfFin rfl).lt_iff_lt.mp hlt
             change i.1 < (e_s.symm k).1;exact hlt'⟩,by simp⟩
       have hfin_card : (univ.filter fun k : Fin (d.card+1)=>i < k).card=d.card-i.1:=by
         have : (univ.filter fun k : Fin (d.card+1)=>i < k)=Ioi i:=by ext k;simp
         rw[this,Fin.card_Ioi];omega
       simp only[Fin.val_last];omega
     rw[hM_entry,hsign];congr 1
     let e_er : Fin d.card ≃ Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card:=finCongr hcard_er.symm
     have hrow_emb : ∀ p : Fin d.card,s.orderEmbOfFin rfl (e_s (i.succAbove p)) =(s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl (e_er p):=by
       let g : Fin d.card → ℕ := fun p=>s.orderEmbOfFin rfl (e_s (i.succAbove p))
       have hg_sm : StrictMono g:=fun p1 p2 hp =>
         (s.orderEmbOfFin rfl).strictMono (show (e_s (i.succAbove p1)).1 < (e_s (i.succAbove p2)).1 from Fin.strictMono_succAbove i hp)
       let e1 : Fin d.card ↪o ℕ := OrderEmbedding.ofStrictMono g hg_sm
       let e2 : Fin d.card ↪o ℕ :=(Fin.castOrderIso hcard_er.symm).toOrderEmbedding.trans ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl)
       have hrange_eq : Set.range e1=Set.range e2:=by
         ext x;constructor
         . rintro ⟨p,rfl⟩
           have hmem_er : g p ∈ s.erase (s.orderEmbOfFin rfl (e_s i)) :=mem_erase.mpr ⟨fun h=>Fin.succAbove_ne i p (e_s.injective ((s.orderEmbOfFin rfl).injective h)),orderEmbOfFin_mem s rfl _⟩
           have : g p ∈ Set.range ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl):=by
             rw[range_orderEmbOfFin];exact hmem_er
           obtain ⟨q,hq⟩ := this
           exact ⟨e_er.symm q,by
             have hq' : ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl) q=e1 p:=hq
             exact (congrArg _ (show Fin.cast hcard_er.symm (e_er.symm q)=q from Fin.ext rfl)).trans hq'⟩
         . rintro ⟨p,rfl⟩
           have hmem_er : e2 p ∈ s.erase (s.orderEmbOfFin rfl (e_s i)) :=orderEmbOfFin_mem (s.erase (s.orderEmbOfFin rfl (e_s i))) rfl _
           have hne : e2 p ≠ s.orderEmbOfFin rfl (e_s i):=(mem_erase.mp hmem_er).1
           have hxs : e2 p ∈ s:=(mem_erase.mp hmem_er).2
           have : e2 p ∈ Set.range (s.orderEmbOfFin rfl):=by rw[range_orderEmbOfFin];exact hxs
           obtain ⟨k,hk⟩ := this
           have hki : e_s.symm k ≠ i:=fun h=>hne (by
             have hk' : k=e_s i:=by rw[← h,Equiv.apply_symm_apply]
             rw[← hk,hk'])
           obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hki
           exact ⟨q,by change g q=e2 p;dsimp only[g];rw[hq,Equiv.apply_symm_apply,hk]⟩
       have huniq:=oeRq e1 e2 hrange_eq
       intro p
       have:=congrArg (fun f : Fin d.card ↪o ℕ => f p) huniq
       exact this
     have hcol_emb : ∀ q : Fin d.card,(insert N d).orderEmbOfFin hcs.symm (e_s ((Fin.last d.card).succAbove q)) =d.orderEmbOfFin rfl q:=by
       let g : Fin d.card → ℕ := fun p =>
         (insert N d).orderEmbOfFin hcs.symm (e_s ((Fin.last d.card).succAbove p))
       have hg_sm : StrictMono g:=fun p1 p2 hp =>
         ((insert N d).orderEmbOfFin hcs.symm).strictMono (show (e_s ((Fin.last d.card).succAbove p1)).1 < (e_s ((Fin.last d.card).succAbove p2)).1 from Fin.strictMono_succAbove (Fin.last d.card) hp)
       let e1 : Fin d.card ↪o ℕ := OrderEmbedding.ofStrictMono g hg_sm
       have hrange_eq : Set.range e1=Set.range (d.orderEmbOfFin rfl):=by
         rw[range_orderEmbOfFin]
         have hsub : Set.range g ⊆ (d : Set ℕ):=by
           rintro _ ⟨p,rfl⟩
           have hlt : g p < N:=by
             rw[← hlast_eq]
             exact ((insert N d).orderEmbOfFin hcs.symm).strictMono (by
               change ((Fin.last d.card).succAbove p).1 < d.card
               rw[Fin.succAbove_last];exact p.2)
           have hmem : g p ∈ insert N d:=orderEmbOfFin_mem (insert N d) hcs.symm _
           rcases mem_insert.mp hmem with h | h
           . rw[h] at hlt;exact absurd hlt (lt_irrefl N)
           . exact h
         exact Set.eq_of_subset_of_card_le hsub (by
           have hc1 : Fintype.card (Set.range (e1 : Fin d.card → ℕ))=d.card:=by
             have h:=Fintype.card_congr (Equiv.ofInjective (e1 : Fin d.card → ℕ) e1.injective)
             rw[Fintype.card_fin] at h;exact h.symm
           have hc2 : Fintype.card ↑(d : Set ℕ)=d.card:=by
             simp[Fintype.card_coe]
           rw[hc2]
           exact le_of_eq hc1.symm)
       have huniq:=oeRq e1 (d.orderEmbOfFin rfl) hrange_eq
       intro q
       have:=congrArg (fun f : Fin d.card ↪o ℕ => f q) huniq
       simpa[e1,g] using this
     rw[← Matrix.det_reindex_self e_er];congr 1;ext p q;simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply,M];rw[hrow_emb (e_er.symm p),hcol_emb (e_er.symm q)];simp only[Equiv.apply_symm_apply]
     have hdeq : (d.orderEmbOfFin rfl) (e_er.symm q)=(d.orderEmbOfFin hcard_er.symm) q:=by
       let e1 : Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card ↪o ℕ := d.orderEmbOfFin hcard_er.symm
       let e2 : Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card ↪o ℕ :=(Fin.castOrderIso hcard_er).toOrderEmbedding.trans (d.orderEmbOfFin rfl)
       have huniq:=oeRq e1 e2 (by
         rw[show Set.range e1=(d : Set ℕ) from range_orderEmbOfFin d hcard_er.symm]
         ext x;simp[e2,range_orderEmbOfFin])
       exact (congrArg (fun f=>f q) huniq).symm
     rw[hdeq]
 exact hbij_sum
private lemma sumMinors_succ (A : ℕ → ℕ → R) (N : ℕ) (s : Finset ℕ) :
   sumMinors A (N+1) s=sumMinors A N s +
     if s.Nonempty then
       ∑ i ∈ s,(-1 : R)^((s.filter (i < ·)).card)*A i N*sumMinors A N (s.erase i)
     else 0:=by
 unfold sumMinors
 by_cases hs : s.Nonempty
 . rw[if_pos hs]
   have hsplit : (range (N+1)).powersetCard s.card =(range N).powersetCard s.card ∪
       (((range N).powersetCard (s.card-1)).image (insert N)):=by
     ext d;simp only[mem_powersetCard,mem_union,mem_image]
     constructor
     . intro ⟨hd_sub,hd_card⟩
       by_cases hNd : N ∈ d
       . right
         refine ⟨d.erase N,⟨?_,?_⟩,insert_erase hNd⟩
         . intro x hx
           have:=hd_sub (mem_of_mem_erase hx)
           simp only[mem_range] at this ⊢
           have hne : x ≠ N:=(mem_erase.mp hx).1
           omega
         . rw[card_erase_of_mem hNd,hd_card]
       . left
         refine ⟨fun x hx=>?_,hd_card⟩
         have:=hd_sub hx
         simp only[mem_range] at this ⊢
         have hne : x ≠ N:=fun e=>hNd (e ▸ hx)
         omega
     . rintro (⟨hd_sub,hd_card⟩ | ⟨e,⟨he_sub,he_card⟩,rfl⟩)
       . exact ⟨fun x hx=>mem_range.mpr (by have:=mem_range.mp (hd_sub hx);omega),hd_card⟩
       . have hN_e : N ∉ e:=fun h=>lt_irrefl N (mem_range.mp (he_sub h))
         refine ⟨fun x hx=>?_,?_⟩
         . rcases mem_insert.mp hx with rfl | hxe
           . exact mem_range.mpr (Nat.lt_succ_self x)
           . exact mem_range.mpr (by have:=mem_range.mp (he_sub hxe);omega)
         . rw[card_insert_of_notMem hN_e,he_card]
           have:=card_pos.mpr hs;omega
   have hdisj : Disjoint ((range N).powersetCard s.card)
       (((range N).powersetCard (s.card-1)).image (insert N)):=by
     rw[disjoint_left];intro d h1 h2
     obtain ⟨e,_,rfl⟩ := mem_image.mp h2
     have:=mem_range.mp ((mem_powersetCard.mp h1).1 (mem_insert_self N e))
     omega
   rw[hsplit,sum_union hdisj,sum_image]
   . congr 1
     have hterm : ∀ e ∈ (range N).powersetCard (s.card-1),mDt A s (insert N e) =∑ i ∈ s,(-1 : R)^((s.filter (i < ·)).card)*A i N*mDt A (s.erase i) e:=by
       intro e he
       obtain ⟨he_sub,he_card⟩ := mem_powersetCard.mp he
       exact minorDet_insert_last A hs (by have:=card_pos.mpr hs;omega)
         (fun x hx=>mem_range.mp (he_sub hx))
     rw[sum_congr rfl hterm,sum_comm]
     refine sum_congr rfl fun i hi=>?_
     rw[← mul_sum,card_erase_of_mem hi]
   . intro e1 he1 e2 he2 h
     have hN1 : N ∉ e1:=fun hN=>lt_irrefl N (mem_range.mp ((mem_powersetCard.mp he1).1 hN))
     have hN2 : N ∉ e2:=fun hN=>lt_irrefl N (mem_range.mp ((mem_powersetCard.mp he2).1 hN))
     have:=congrArg (fun u=>u.erase N) h
     simpa[erase_insert hN1,erase_insert hN2] using this
 . rw[if_neg hs,add_zero]
   have hempty : s = ∅ := not_nonempty_iff_eq_empty.mp hs
   subst hempty;simp[powersetCard_zero]
private theorem stembridge_minor_summation (A : ℕ → ℕ → R) :
   ∀ N : ℕ,∀ s : Finset ℕ,∀ t : ℕ,(∀ x ∈ s,x < t) →
     sumMinors A N s =
       if s.card % 2=0 then pfOn (skewA A N) s
       else pfOn (bAt t (skewA A N) (rowSumA A N)) (insert t s):=by
 intro N
 induction N with
 | zero =>
   intro s t hpos
   by_cases h0 : s.card=0
   . rw[card_eq_zero.mp h0];simp[sumMinors,minorDet_empty,pfEy]
   . have hpow : (range 0).powersetCard s.card = ∅ := by
       simp[powersetCard_eq_empty,Nat.pos_of_ne_zero h0]
     unfold sumMinors;rw[hpow,sum_empty]
     have hsk0 : ∀ x y,skewA A 0 x y=0:=fun x y=>by simp[skewA]
     have hrs0 : ∀ x,rowSumA A 0 x=0:=fun x=>by simp[rowSumA]
     have ht : t ∉ s:=fun h=>lt_irrefl t (hpos t h)
     split_ifs with hev
     . rw[pfEm _ h0 hev]
       exact (sum_eq_zero fun b _=>by simp[hsk0]).symm
     . have hc0 : (insert t s).card ≠ 0:=by simp
       have hc2 : (insert t s).card % 2=0:=by rw[card_insert_of_notMem ht];omega
       rw[pfEm _ hc0 hc2]
       exact (sum_eq_zero fun b _=>by simp[bAt,hsk0,hrs0]).symm
 | succ N ih =>
   intro s t hpos
   have ht : t ∉ s:=fun h=>lt_irrefl t (hpos t h)
   rw[sumMinors_succ]
   by_cases h0 : s.card=0
   . have hs : s = ∅ := card_eq_zero.mp h0
     subst hs;simp[sumMinors,minorDet_empty,pfEy]
   have hs : s.Nonempty:=card_pos.mp (Nat.pos_of_ne_zero h0)
   rw[if_pos hs]
   by_cases hev : s.card % 2=0
   . rw[if_pos hev,ih s t hpos,if_pos hev]
     have hwedge : skewA A (N+1)=wFn (skewA A N) (rowSumA A N) (fun k=>A k N):=by
       ext i j;exact skewA_succ A N i j
     rw[hwedge]
     have hadd:=pfOn_add_wedge (skewA A N) (skewA_diag A N) (skewA_skew A N)
       (rowSumA A N) (fun k=>A k N) s.card s rfl hev t hpos
     have hstep : pfOn (wFn (skewA A N) (rowSumA A N) (fun k=>A k N)) s =pfOn (skewA A N) s +∑ i ∈ s,(-1 : R)^((s.filter (i < ·)).card)*A i N *pfOn (bAt t (skewA A N) (rowSumA A N)) (insert t (s.erase i)):=by
       linear_combination hadd
     rw[hstep];congr 1
     refine sum_congr rfl fun i hi=>?_
     rw[ih (s.erase i) t (fun x hx=>hpos x (mem_of_mem_erase hx))]
     have hodd : (s.erase i).card % 2=1:=by rw[card_erase_of_mem hi];omega
     rw[if_neg (by omega)]
   . rw[if_neg hev,ih s t hpos,if_neg hev]
     let M:=skewA A N
     let r:=rowSumA A N
     let B:=bAt t M r
     let re : ℕ → R:=fun x=>if x=t then -1 else r x
     let ve : ℕ → R:=fun x=>if x=t then 0 else A x N
     have hB_eq : bAt t (skewA A (N+1)) (rowSumA A (N+1))=wFn B re ve:=by
       ext x y
       by_cases hx : x=t <;> by_cases hy : y=t
       . simp[bAt,wFn,B,re,ve,hx,hy]
       . simp only[bAt,wFn,B,re,ve,hx,hy,rowSumA,sum_range_succ,↓reduceIte,mul_zero,sub_zero,neg_one_mul,neg_add_rev];dsimp only[r,rowSumA];ring
       . simp only[bAt,wFn,B,re,ve,hx,hy,rowSumA,sum_range_succ,↓reduceIte,mul_zero,add_zero];dsimp only[r,rowSumA];ring
       . simp only[bAt,wFn,B,re,ve,hx,hy,skewA_succ,↓reduceIte,r,M]
     rw[hB_eq]
     have hts_even : (insert t s).card % 2=0:=by rw[card_insert_of_notMem ht];omega
     have hpos1 : ∀ x ∈ insert t s,x < t+1:=fun x hx=>by
       rcases mem_insert.mp hx with rfl | hxs
       . omega
       . have:=hpos x hxs;omega
     have hadd:=pfOn_add_wedge B (bordAt_diag t M r (skewA_diag A N))
       (bordAt_skew t M r (skewA_skew A N)) re ve _ (insert t s) rfl hts_even (t+1) hpos1
     have hstep : pfOn (wFn B re ve) (insert t s) =pfOn B (insert t s) +∑ i ∈ insert t s,(-1 : R)^(((insert t s).filter (i < ·)).card)*ve i *pfOn (bAt (t+1) B re) (insert (t+1) ((insert t s).erase i)):=by
       linear_combination hadd
     rw[hstep];congr 1;rw[sum_insert ht];simp only[ve,↓reduceIte,mul_zero,zero_mul,zero_add]
     refine sum_congr rfl fun i hi=>?_
     have hit : i ≠ t:=(hpos i hi).ne
     simp only[hit,↓reduceIte]
     rw[ih (s.erase i) t (fun x hx=>hpos x (mem_of_mem_erase hx))]
     have hev_i : (s.erase i).card % 2=0:=by rw[card_erase_of_mem hi];omega
     rw[if_pos hev_i]
     have hred : pfOn (bAt (t+1) B re) (insert (t+1) (insert t (s.erase i))) =-pfOn M (s.erase i):=by
       let B2:=bAt (t+1) B re
       let U:=s.erase i
       have hU_t : t ∉ U:=fun h=>ht (mem_of_mem_erase h)
       have hU_t1 : t+1 ∉ insert t U:=by
         simp only[mem_insert]
         rintro (h | hxu)
         . omega
         . have:=hpos (t+1) (mem_of_mem_erase hxu);omega
       have hcard_all : (insert (t+1) (insert t U)).card % 2=0:=by
         have hUc : U.card % 2=0:=hev_i
         rw[card_insert_of_notMem hU_t1,card_insert_of_notMem hU_t];omega
       let B3:=eCg B2 t (t+1) (-1)
       have hB3_pf : pfOn B3 (insert (t+1) (insert t U))=pfOn B2 (insert (t+1) (insert t U)) :=pfOn_congr_elem B2 (bordAt_diag _ _ _ (bordAt_diag _ _ _ (skewA_diag A N)))
           (bordAt_skew _ _ _ (bordAt_skew _ _ _ (skewA_skew A N)))
           (mem_insert_of_mem (mem_insert_self t U)) (mem_insert_self (t+1) _)
           (by omega) (-1) hcard_all
       rw[← hB3_pf]
       have hB2_skew : ∀ x y,B2 x y = -B2 y x :=bordAt_skew _ _ _ (bordAt_skew _ _ _ (skewA_skew A N))
       rw[pfEa B3 (fun x y=>by
             dsimp only[B3,eCg,wFn]
             rw[hB2_skew x y];ring)
           _ _ rfl hcard_all (t+1) (mem_insert_self _ _)]
       rw[erase_insert hU_t1,sum_eq_single t]
       . have hB3_val : B3 (t+1) t=1:=by simp[B3,eCg,wFn,B2,bAt,B,re]
         have hsgn_val : sPr (R:=R) (insert (t+1) (insert t U)) (t+1) t = -1:=by
           unfold sPr;rw[if_neg (by omega)]
           have : (insert (t+1) (insert t U)).filter (fun x=>t < x ∧ x < t+1) = ∅ := by
             ext x;simp only[mem_filter,notMem_empty,iff_false,not_and];omega
           rw[this,card_empty,pow_zero]
         have hpf_rest : pfOn B3 U=pfOn M U:=by
           have heq_U : ∀ x ∈ U,∀ y ∈ U,B3 x y=M x y:=by
             intro x hx y hy
             have hxt : x ≠ t:=(hpos x (mem_of_mem_erase hx)).ne
             have hyt : y ≠ t:=(hpos y (mem_of_mem_erase hy)).ne
             have hxt1 : x ≠ t+1:=by have:=hpos x (mem_of_mem_erase hx);omega
             have hyt1 : y ≠ t+1:=by have:=hpos y (mem_of_mem_erase hy);omega
             simp[B3,eCg,wFn,B2,bAt,B,hxt,hyt,hxt1,hyt1]
           have hcongr : ∀ k : ℕ,∀ w : Finset ℕ,w.card=k → w ⊆ U → pfOn B3 w=pfOn M w:=by
             intro k;induction k using Nat.strong_induction_on with
             | _ k ihk =>
               intro w hwc hwU
               by_cases hw0 : w.card=0
               . rw[card_eq_zero.mp hw0,pfEy,pfEy]
               by_cases hwo : w.card % 2=1
               . rw[pfOd _ hwo,pfOd _ hwo]
               rw[pfEm _ hw0 (by omega),pfEm _ hw0 (by omega)]
               refine sum_congr rfl fun b hb=>?_
               have hmin:=min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
               rw[heq_U _ (hwU hmin) _ (hwU (mem_of_mem_erase hb))];congr 1;exact ihk _ (by rw[card_erase_of_mem hb,card_erase_of_mem hmin];omega) _ rfl
                 (fun x hx=>hwU (mem_of_mem_erase (mem_of_mem_erase hx)))
           exact hcongr U.card U rfl (Subset.refl U)
         rw[erase_insert hU_t,hsgn_val,hB3_val,hpf_rest];ring
       . intro x hx hxt
         have hxU : x ∈ U:=(mem_insert.mp hx).resolve_left hxt
         have hxt1 : x ≠ t+1:=by have:=hpos x (mem_of_mem_erase hxU);omega
         have hB3_0 : B3 (t+1) x=0:=by simp[B3,eCg,wFn,B2,bAt,B,re,hxt,hxt1]
         rw[hB3_0,mul_zero,zero_mul]
       . intro h;exact absurd (mem_insert_self t U) h
     rw[erase_insert_of_ne hit.symm,hred]
     have hcard_flt : ((insert t s).filter (i < ·)).card=(s.filter (i < ·)).card+1:=by
       have : (insert t s).filter (i < ·)=insert t (s.filter (i < ·)):=by
         ext x;simp only[mem_filter,mem_insert]
         constructor
         . rintro ⟨rfl | hxs,hix⟩
           . exact Or.inl rfl
           . exact Or.inr ⟨hxs,hix⟩
         . rintro (rfl | ⟨hxs,hix⟩)
           . exact ⟨Or.inl rfl,hpos i hi⟩
           . exact ⟨Or.inr hxs,hix⟩
       rw[this,card_insert_of_notMem (fun h=>ht (mem_filter.mp h).1)]
     rw[hcard_flt,pow_succ];ring
end PfOn
private def Aen (i c : ℕ) : ℤ :=
 if i ≤ c then (Nat.choose i (c-i) : ℤ) else 0
private lemma A_entry_eq_zero_of_gt {i c : ℕ} (h : 2*i < c) : Aen i c=0:=by
 unfold Aen;rw[if_pos (by omega)]
 have:=Nat.choose_eq_zero_of_lt (show i < c-i by omega)
 simp[this]
private lemma A_entry_rowSum {i N : ℕ} (hN : 2*i < N) :
   rowSumA Aen N i=(2 : ℤ)^i:=by
 unfold rowSumA
 have hfilt : ∑ c ∈ range N,Aen i c =∑ c ∈ (range N).filter (fun c=>i ≤ c ∧ c ≤ 2*i),Aen i c:=by
   symm;apply sum_subset (filter_subset _ _)
   intro c hc hn
   have : ¬ (i ≤ c ∧ c ≤ 2*i):=fun h=>hn (mem_filter.mpr ⟨hc,h⟩)
   by_cases h1 : i ≤ c
   . exact A_entry_eq_zero_of_gt (by omega)
   . simp[Aen,h1]
 rw[hfilt]
 have hsum : ∑ c ∈ (range N).filter (fun c=>i ≤ c ∧ c ≤ 2*i),Aen i c =∑ k ∈ range (i+1),(Nat.choose i k : ℤ):=by
   refine sum_bij (fun c _=>c-i) ?_ ?_ ?_ ?_
   . intro c hc;obtain ⟨_,h1,h2⟩ := mem_filter.mp hc;exact mem_range.mpr (by omega)
   . intro c1 hc1 c2 hc2 h;obtain ⟨_,h1,_⟩ := mem_filter.mp hc1;obtain ⟨_,h2,_⟩ := mem_filter.mp hc2;omega
   . intro k hk;rw[mem_range] at hk
     exact ⟨i+k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,by omega⟩
   . intro c hc;obtain ⟨_,h1,_⟩ := mem_filter.mp hc;simp[Aen,h1]
 rw[hsum];exact_mod_cast Nat.sum_range_choose i
private lemma bsum_rootSlice_eq_sumMinors (n : ℕ) :
   bsum n (rSl n)=sumMinors Aen (2*n+1) (range n):=by
 unfold bsum sumMinors
 have hcard_rn : (range n).card=n:=card_range n
 refine sum_bij (fun (d : Slice n) _=>univ.image d) ?_ ?_ ?_ ?_
 . intro d hd
   obtain ⟨hbnd,hanti⟩ := mCh.mp hd
   refine mem_powersetCard.mpr ⟨fun x hx=>?_,?_⟩
   . obtain ⟨j,_,rfl⟩ := mem_image.mp hx
     exact mem_range.mpr (Nat.lt_succ_of_le (hbnd j))
   . rw[card_image_of_injective _ hanti.injective,card_univ,Fintype.card_fin,hcard_rn]
 . intro d1 hd1 d2 hd2 heq
   have h1:=(mCh.mp hd1).2
   have h2:=(mCh.mp hd2).2
   have hrev1 : StrictMono (fun j : Fin n=>d1 j.rev):=fun a b h=>h1 (Fin.rev_lt_rev.mpr h)
   have hrev2 : StrictMono (fun j : Fin n=>d2 j.rev):=fun a b h=>h2 (Fin.rev_lt_rev.mpr h)
   have hrng : Set.range (fun j : Fin n=>d1 j.rev)=Set.range (fun j : Fin n=>d2 j.rev):=by
     ext x;constructor
     . rintro ⟨j,rfl⟩
       have : d1 j.rev ∈ univ.image d2:=by rw[← heq];exact mem_image.mpr ⟨j.rev,mem_univ _,rfl⟩
       obtain ⟨k,_,hk⟩ := mem_image.mp this
       exact ⟨k.rev,by simpa using hk⟩
     . rintro ⟨j,rfl⟩
       have : d2 j.rev ∈ univ.image d1:=by rw[heq];exact mem_image.mpr ⟨j.rev,mem_univ _,rfl⟩
       obtain ⟨k,_,hk⟩ := mem_image.mp this
       exact ⟨k.rev,by simpa using hk⟩
   have huniq:=oeRq
     (OrderEmbedding.ofStrictMono _ hrev1) (OrderEmbedding.ofStrictMono _ hrev2) hrng
   funext j
   have:=congrArg (fun f : Fin n ↪o ℕ => f j.rev) huniq
   simpa using this
 . intro s hs
   obtain ⟨hs_sub,hs_card⟩ := mem_powersetCard.mp hs
   rw[hcard_rn] at hs_card
   let d : Slice n:=fun j=>s.orderEmbOfFin hs_card j.rev
   refine ⟨d,mCh.mpr ⟨fun j=>?_,fun a b h=>?_⟩,?_⟩
   . have:=mem_range.mp (hs_sub (orderEmbOfFin_mem s hs_card j.rev));dsimp only[d];omega
   . exact (s.orderEmbOfFin hs_card).strictMono (Fin.rev_lt_rev.mpr h)
   . ext x;constructor
     . intro hx;obtain ⟨j,_,rfl⟩ := mem_image.mp hx;exact orderEmbOfFin_mem s hs_card j.rev
     . intro hx
       have : x ∈ Set.range (s.orderEmbOfFin hs_card):=by rw[range_orderEmbOfFin];exact hx
       obtain ⟨j,rfl⟩ := this
       exact mem_image.mpr ⟨j.rev,mem_univ _,by simp[d]⟩
 . intro d hd
   obtain ⟨_,hanti⟩ := mCh.mp hd
   have hcd : (range n).card=(univ.image d).card:=by
     rw[hcard_rn,card_image_of_injective _ hanti.injective,card_univ,Fintype.card_fin]
   unfold bminor mDt;rw[dif_pos hcd]
   have hrow : ∀ i : Fin (range n).card,(range n).orderEmbOfFin rfl i=i.1:=by
     have he : (Fin.castOrderIso hcard_rn).toOrderEmbedding.trans
         (OrderEmbedding.ofStrictMono (fun j : Fin n=>j.1) fun a b h=>h) =
         (range n).orderEmbOfFin rfl:=by
       apply oeRq
       ext x;constructor
       . rintro ⟨i,rfl⟩
         simp only[RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,range_orderEmbOfFin,mem_coe,mem_range];exact ((Fin.castOrderIso hcard_rn) i).2
       . intro hx
         have : x ∈ Set.range ((range n).orderEmbOfFin rfl):=hx
         rw[range_orderEmbOfFin,mem_coe,mem_range] at this;exact ⟨⟨x,by rw[hcard_rn];exact this⟩,rfl⟩
     intro i
     have h1:=congrArg (fun f : Fin (range n).card ↪o ℕ => f i) he
     exact h1.symm
   have hcol : ∀ j : Fin (range n).card,(univ.image d).orderEmbOfFin hcd.symm j=d (finCongr hcard_rn j).rev:=by
     let g : Fin (range n).card → ℕ := fun j=>d (finCongr hcard_rn j).rev
     have hg_sm : StrictMono g:=fun a b h=>hanti (Fin.rev_lt_rev.mpr (show (finCongr hcard_rn a).1 < (finCongr hcard_rn b).1 from h))
     have he:=oeRq
       ((univ.image d).orderEmbOfFin hcd.symm) (OrderEmbedding.ofStrictMono g hg_sm) (by
         rw[range_orderEmbOfFin];ext x;constructor
         . intro hx;obtain ⟨j,_,rfl⟩ := mem_image.mp hx
           exact ⟨(finCongr hcard_rn).symm j.rev,by simp[g]⟩
         . rintro ⟨j,rfl⟩;exact mem_image.mpr ⟨(finCongr hcard_rn j).rev,mem_univ _,rfl⟩)
     intro j
     exact congrArg (fun f : Fin (range n).card ↪o ℕ => f j) he
   let e_fin : Fin (range n).card ≃ Fin n:=(finCongr hcard_rn).trans Fin.revPerm
   rw[← Matrix.det_reindex_self e_fin.symm];congr 1;ext i j;simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply,Equiv.symm_symm,hrow,hcol]
   have hxi : rSl n (e_fin i)=i.1:=by
     simp[rSl,e_fin,Fin.revPerm,Fin.val_rev];omega
   have hdj : d (e_fin j)=d (finCongr hcard_rn j).rev:=rfl
   have hmin : min n i.1=i.1:=min_eq_right (by omega)
   simp only[pBn,hxi,hdj,hmin,Aen]
private def B_fn (i j : ℕ) : ℤ :=(∑ t ∈ range (2*j-i),(Nat.choose (i+j) t : ℤ)) -
 (∑ t ∈ (range (i+j+1)).filter (fun t=>2*j < i+t),(Nat.choose (i+j) t : ℤ))
private lemma skewA_eq_B {i j N : ℕ} (hi : 2*i < N) (hj : 2*j < N) :
   skewA Aen N i j=B_fn i j:=by
 have hsum_eq : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P],(∑ c ∈ range N,∑ d ∈ (range N).filter (P c),Aen i c*Aen j d) =∑ u ∈ range (i+1),∑ v ∈ (range (j+1)).filter (fun v=>P (i+u) (j+v)),(Nat.choose i u : ℤ)*(Nat.choose j v : ℤ):=by
   intro P _
   have h1 : ∀ c ∈ range N,∑ d ∈ (range N).filter (P c),Aen i c*Aen j d =
       if i ≤ c ∧ c ≤ 2*i then
         ∑ v ∈ (range (j+1)).filter (fun v=>P c (j+v)),(Nat.choose i (c-i) : ℤ)*(Nat.choose j v : ℤ)
       else 0:=by
     intro c _
     by_cases hci : i ≤ c ∧ c ≤ 2*i
     . rw[if_pos hci]
       have hf : ∑ d ∈ (range N).filter (P c),Aen i c*Aen j d =∑ d ∈ (range N).filter (fun d=>P c d ∧ j ≤ d ∧ d ≤ 2*j),Aen i c*Aen j d:=by
         symm;apply sum_subset (fun d hd=>by
           obtain ⟨hr,hp,_⟩ := mem_filter.mp hd;exact mem_filter.mpr ⟨hr,hp⟩)
         intro d hd hn
         obtain ⟨hr,hp⟩ := mem_filter.mp hd
         have : ¬ (j ≤ d ∧ d ≤ 2*j):=fun h=>hn (mem_filter.mpr ⟨hr,hp,h⟩)
         have h0 : Aen j d=0:=by
           by_cases hjd : j ≤ d
           . exact A_entry_eq_zero_of_gt (by omega)
           . simp[Aen,hjd]
         simp[h0]
       rw[hf]
       refine sum_bij (fun d _=>d-j) ?_ ?_ ?_ ?_
       . intro d hd;obtain ⟨_,hp,h1,h2⟩ := mem_filter.mp hd
         refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
         simpa[Nat.add_sub_cancel' h1] using hp
       . intro d1 hd1 d2 hd2 h
         obtain ⟨_,_,h1,_⟩ := mem_filter.mp hd1;obtain ⟨_,_,h2,_⟩ := mem_filter.mp hd2;omega
       . intro v hv;obtain ⟨hr,hp⟩ := mem_filter.mp hv;rw[mem_range] at hr
         exact ⟨j+v,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,by omega,by omega⟩,by omega⟩
       . intro d hd;obtain ⟨_,_,h1,_⟩ := mem_filter.mp hd;simp[Aen,hci.1,h1]
     . rw[if_neg hci]
       have h0 : Aen i c=0:=by
         by_cases h : i ≤ c
         . exact A_entry_eq_zero_of_gt (by omega)
         . simp[Aen,h]
       simp[h0]
   rw[sum_congr rfl h1,← sum_filter]
   refine sum_bij (fun c _=>c-i) ?_ ?_ ?_ ?_
   . intro c hc;obtain ⟨_,h1,h2⟩ := mem_filter.mp hc;exact mem_range.mpr (by omega)
   . intro c1 hc1 c2 hc2 h;obtain ⟨_,h1,_⟩ := mem_filter.mp hc1;obtain ⟨_,h2,_⟩ := mem_filter.mp hc2;omega
   . intro u hu;rw[mem_range] at hu
     exact ⟨i+u,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,by omega⟩
   . intro c hc;obtain ⟨_,h1,_⟩ := mem_filter.mp hc
     simp only[Nat.add_sub_cancel' h1]
 have hvand_fiber : ∀ (S : ℕ → Prop) [DecidablePred S],∑ p ∈ (range (i+1) ×ˢ range (j+1)).filter (fun p=>S (p.1+(j-p.2))),(Nat.choose i p.1 : ℤ)*(Nat.choose j p.2 : ℤ) =∑ t ∈ (range (i+j+1)).filter S,(Nat.choose (i+j) t : ℤ):=by
   intro S _
   rw[← sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1+(j-p.2)) (t:=(range (i+j+1)).filter S) (fun p hp=>by
       obtain ⟨hp_prod,hS⟩ := mem_filter.mp hp
       obtain ⟨hu,hv⟩ := mem_product.mp hp_prod
       have hu' : p.1 ≤ i:=Nat.lt_succ_iff.mp (mem_range.mp hu)
       have hv' : p.2 ≤ j:=Nat.lt_succ_iff.mp (mem_range.mp hv)
       exact mem_filter.mpr ⟨mem_range.mpr (by omega),hS⟩)]
   refine sum_congr rfl fun t ht=>?_
   have ht_le : t ≤ i+j:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)
   have hS : S t:=(mem_filter.mp ht).2
   have hnat : ∑ u ∈ range (t+1),Nat.choose i u*Nat.choose j (t-u)=Nat.choose (i+j) t:=by
     have:=Nat.add_choose_eq i j t
     rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>Nat.choose i a*Nat.choose j b)] at this
     exact this.symm
   have heq_t : ∑ p ∈ ((range (i+1) ×ˢ range (j+1)).filter (fun p=>S (p.1+(j-p.2)))).filter
         (fun p=>p.1+(j-p.2)=t),
         (Nat.choose i p.1 : ℤ)*(Nat.choose j p.2 : ℤ) =
       ∑ u ∈ range (t+1),(Nat.choose i u : ℤ)*(Nat.choose j (t-u) : ℤ):=by
     symm
     rw[show (∑ u ∈ range (t+1),(Nat.choose i u : ℤ)*(Nat.choose j (t-u) : ℤ)) =∑ u ∈ (range (t+1)).filter (fun u=>u ≤ i ∧ t-u ≤ j),(Nat.choose i u : ℤ)*(Nat.choose j (t-u) : ℤ) by
       symm;apply sum_subset (filter_subset _ _)
       intro u hu hn
       have : ¬ (u ≤ i ∧ t-u ≤ j):=fun h=>hn (mem_filter.mpr ⟨hu,h⟩)
       by_cases h1 : u ≤ i
       . simp[Nat.choose_eq_zero_of_lt (show j < t-u by omega)]
       . simp[Nat.choose_eq_zero_of_lt (show i < u by omega)]]
     refine sum_bij (fun u _=>(u,j-(t-u))) ?_ ?_ ?_ ?_
     . intro u hu;obtain ⟨hr,h1,h2⟩ := mem_filter.mp hu;rw[mem_range] at hr
       refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by rwa [show u+(j-(j-(t-u)))=t by omega]⟩,by omega⟩
     . intro u1 _ u2 _ h;exact congrArg Prod.fst h
     . intro p hp
       obtain ⟨hp1,hpt⟩ := mem_filter.mp hp
       obtain ⟨hp_prod,_⟩ := mem_filter.mp hp1
       obtain ⟨hu,hv⟩ := mem_product.mp hp_prod
       have hu' : p.1 ≤ i:=Nat.lt_succ_iff.mp (mem_range.mp hu)
       have hv' : p.2 ≤ j:=Nat.lt_succ_iff.mp (mem_range.mp hv)
       exact ⟨p.1,mem_filter.mpr ⟨mem_range.mpr (by omega),hu',by omega⟩,by ext <;> dsimp;omega⟩
     . intro u hu;obtain ⟨_,_,h2⟩ := mem_filter.mp hu
       simp only[Nat.choose_symm h2]
   rw[heq_t];exact_mod_cast hnat
 have hlt_eq :
     (∑ c ∈ range N,∑ d ∈ (range N).filter (c < ·),Aen i c*Aen j d) =
     ∑ t ∈ range (2*j-i),(Nat.choose (i+j) t : ℤ):=by
   rw[hsum_eq (fun c d=>c < d)]
   have h1 :
       ∑ u ∈ range (i+1),∑ v ∈ (range (j+1)).filter (fun v=>i+u < j+v),(Nat.choose i u : ℤ)*(Nat.choose j v : ℤ) =
       ∑ p ∈ (range (i+1) ×ˢ range (j+1)).filter (fun p=>i+(p.1+(j-p.2)) < 2*j),(Nat.choose i p.1 : ℤ)*(Nat.choose j p.2 : ℤ):=by
     rw[sum_filter,sum_product]
     refine sum_congr rfl fun u _=>?_
     rw[sum_filter]
     refine sum_congr rfl fun v hv=>?_
     have hv' : v ≤ j:=Nat.lt_succ_iff.mp (mem_range.mp hv)
     by_cases h : i+u < j+v <;> by_cases h2 : i+(u+(j-v)) < 2*j
     . simp[h,h2]
     . omega
     . omega
     . simp[h,h2]
   rw[h1,hvand_fiber (fun t=>i+t < 2*j)]
   have hsub : (range (i+j+1)).filter (fun t=>i+t < 2*j) ⊆ range (2*j-i):=fun t ht=>by
     simp only[mem_filter,mem_range] at ht ⊢;omega
   refine sum_subset hsub fun t ht hn=>?_
   simp only[mem_filter,mem_range,not_and,not_lt] at ht hn
   have hge : i+j < t:=by
     by_contra hle;exact not_lt.mpr (hn (by omega)) (by omega)
   simp[Nat.choose_eq_zero_of_lt hge]
 have hgt_eq :
     (∑ c ∈ range N,∑ d ∈ (range N).filter (fun d=>d < c),Aen i c*Aen j d) =
     ∑ t ∈ (range (i+j+1)).filter (fun t=>2*j < i+t),(Nat.choose (i+j) t : ℤ):=by
   rw[hsum_eq (fun c d=>d < c)]
   have h1 :
       ∑ u ∈ range (i+1),∑ v ∈ (range (j+1)).filter (fun v=>j+v < i+u),(Nat.choose i u : ℤ)*(Nat.choose j v : ℤ) =
       ∑ p ∈ (range (i+1) ×ˢ range (j+1)).filter (fun p=>2*j < i+(p.1+(j-p.2))),(Nat.choose i p.1 : ℤ)*(Nat.choose j p.2 : ℤ):=by
     rw[sum_filter,sum_product]
     refine sum_congr rfl fun u _=>?_
     rw[sum_filter]
     refine sum_congr rfl fun v hv=>?_
     have hv' : v ≤ j:=Nat.lt_succ_iff.mp (mem_range.mp hv)
     by_cases h : j+v < i+u <;> by_cases h2 : 2*j < i+(u+(j-v))
     . simp[h,h2]
     . omega
     . omega
     . simp[h,h2]
   rw[h1,hvand_fiber (fun t=>2*j < i+t)]
 unfold skewA B_fn;rw[← hlt_eq,← hgt_eq];simp_rw[sum_sub_distrib];congr 1;simp_rw[sum_filter];rw[sum_comm]
private lemma B_fn_eq_sym (i j : ℕ) :
   B_fn i j =2*(∑ t ∈ range (2*j-i),(Nat.choose (i+j) t : ℤ)) +(if i ≤ 2*j then (Nat.choose (i+j) (2*j-i) : ℤ) else 0) -
     (2 : ℤ)^(i+j):=by
 unfold B_fn
 have htot : ∑ t ∈ range (i+j+1),(Nat.choose (i+j) t : ℤ)=(2 : ℤ)^(i+j):=by
   exact_mod_cast Nat.sum_range_choose (i+j)
 have hpart :
     (∑ t ∈ range (i+j+1),(Nat.choose (i+j) t : ℤ)) =
     (∑ t ∈ range (2*j-i),(Nat.choose (i+j) t : ℤ)) +
     (if i ≤ 2*j then (Nat.choose (i+j) (2*j-i) : ℤ) else 0) +
     (∑ t ∈ (range (i+j+1)).filter (fun t=>2*j < i+t),(Nat.choose (i+j) t : ℤ)):=by
   have hsum_lt : ∑ t ∈ (range (i+j+1)).filter (fun t=>i+t < 2*j),(Nat.choose (i+j) t : ℤ) =∑ t ∈ range (2*j-i),(Nat.choose (i+j) t : ℤ):=by
     have hsub : (range (i+j+1)).filter (fun t=>i+t < 2*j) ⊆ range (2*j-i):=fun t ht=>by
       simp only[mem_filter,mem_range] at ht ⊢;omega
     refine sum_subset hsub fun t ht hn=>?_
     simp only[mem_filter,mem_range,not_and,not_lt] at ht hn
     have hge : i+j < t:=by
       by_contra hle;exact not_lt.mpr (hn (by omega)) (by omega)
     simp[Nat.choose_eq_zero_of_lt hge]
   have h1 : (range (i+j+1)) =(range (i+j+1)).filter (fun t=>i+t ≤ 2*j) ∪
       (range (i+j+1)).filter (fun t=>2*j < i+t):=by
     ext t;simp only[mem_union,mem_filter]
     exact ⟨fun h=>(le_or_gt (i+t) (2*j)).imp (fun le=>⟨h,le⟩) (fun gt=>⟨h,gt⟩),fun h=>h.elim And.left And.left⟩
   have hd1 : Disjoint ((range (i+j+1)).filter (fun t=>i+t ≤ 2*j))
       ((range (i+j+1)).filter (fun t=>2*j < i+t)):=by
     rw[disjoint_left];intro t h1 h2;simp only[mem_filter] at h1 h2;omega
   conv_lhs=>rw[h1]
   rw[sum_union hd1];congr 1
   by_cases hle : i ≤ 2*j
   . rw[if_pos hle]
     by_cases hbd : 2*j-i ≤ i+j
     . have h2 : (range (i+j+1)).filter (fun t=>i+t ≤ 2*j) =insert (2*j-i) ((range (i+j+1)).filter (fun t=>i+t < 2*j)):=by
         ext t;simp only[mem_filter,mem_insert,mem_range]
         constructor
         . rintro ⟨ht,h⟩;rcases eq_or_lt_of_le h with heq | hlt
           . exact Or.inl (by omega)
           . exact Or.inr ⟨ht,hlt⟩
         . rintro (rfl | ⟨ht,hlt⟩)
           . exact ⟨by omega,by omega⟩
           . exact ⟨ht,by omega⟩
       have hnot : (2*j-i) ∉ (range (i+j+1)).filter (fun t=>i+t < 2*j):=by
         simp only[mem_filter];omega
       rw[h2,sum_insert hnot,hsum_lt,add_comm]
     . have hge : i+j < 2*j-i:=by omega
       have heq_f : (range (i+j+1)).filter (fun t=>i+t ≤ 2*j) =(range (i+j+1)).filter (fun t=>i+t < 2*j):=by
         ext t;simp only[mem_filter,mem_range];constructor <;> (rintro ⟨ht,h⟩;exact ⟨ht,by omega⟩)
       rw[heq_f,hsum_lt,Nat.choose_eq_zero_of_lt hge,Nat.cast_zero,add_zero]
   . rw[if_neg hle,add_zero]
     have heq_f : (range (i+j+1)).filter (fun t=>i+t ≤ 2*j)=range (2*j-i):=by
       ext t;simp only[mem_filter,mem_range];omega
     rw[heq_f]
 linarith [htot,hpart]
private lemma B_fn_pascal_step {i j : ℕ} (hi : 1 ≤ i) :
   B_fn i j-2*B_fn (i-1) j =-((if j ≤ 2*i then (Nat.choose (i+j+1) (2*i-j) : ℤ) else 0) +(if j+1 ≤ 2*i then (Nat.choose (i+j) (2*i-j-1) : ℤ) else 0)):=by
 have hsum_pascal : ∀ k m : ℕ,(∑ t ∈ range k,(Nat.choose (m+1) t : ℤ)) =2*(∑ t ∈ range k,(Nat.choose m t : ℤ)) -
       (if 1 ≤ k then (Nat.choose m (k-1) : ℤ) else 0):=by
   intro k m
   induction k with
   | zero=>simp
   | succ k ih =>
     rw[sum_range_succ,sum_range_succ,ih]
     by_cases hk : k=0
     . subst hk;simp
     . have hk1 : 1 ≤ k:=Nat.pos_of_ne_zero hk
       rw[if_pos hk1,if_pos (by omega)]
       have hp : Nat.choose (m+1) k=Nat.choose m (k-1)+Nat.choose m k:=by
         have hk_eq : k=(k-1)+1:=by omega
         conv_lhs=>rw[hk_eq,Nat.choose_succ_succ]
         rw[Nat.succ_eq_add_one,← hk_eq]
       have hpz : (Nat.choose (m+1) k : ℤ)=(Nat.choose m (k-1) : ℤ)+(Nat.choose m k : ℤ):=by
         exact_mod_cast hp
       rw[hpz,show k+1-1=k by omega];ring
 rw[B_fn_eq_sym i j,B_fn_eq_sym (i-1) j]
 have hm : i+j=(i-1+j)+1:=by omega
 have hpow : (2 : ℤ)^(i+j)=2*(2 : ℤ)^(i-1+j):=by rw[hm,pow_succ];ring
 rw[hpow]
 set m:=i-1+j
 rw[hm,hsum_pascal (2*j-i) m]
 by_cases h1 : i+1 ≤ 2*j
 . have h2 : 2*j-(i-1)=(2*j-i)+1:=by omega
   have h3 : 1 ≤ 2*j-i:=by omega
   rw[h2,sum_range_succ,if_pos (show i ≤ 2*j by omega),if_pos (show i-1 ≤ 2*j by omega),
       if_pos h3]
   have hp1 : (Nat.choose (m+1) (2*j-i) : ℤ) =(Nat.choose m (2*j-i-1) : ℤ)+(Nat.choose m (2*j-i) : ℤ):=by
     have hk : 2*j-i=(2*j-i-1)+1:=by omega
     have hnat : Nat.choose (m+1) (2*j-i) =Nat.choose m (2*j-i-1)+Nat.choose m (2*j-i):=by
       conv_lhs=>rw[hk,Nat.choose_succ_succ]
       rw[Nat.succ_eq_add_one,← hk]
     exact_mod_cast hnat
   have hp2 : (Nat.choose (m+1) (2*j-i+1) : ℤ) =(Nat.choose m (2*j-i) : ℤ)+(Nat.choose m (2*j-i+1) : ℤ):=by
     exact_mod_cast Nat.choose_succ_succ m (2*j-i)
   have hsimp_lhs :
       (2*(2*∑ t ∈ range (2*j-i),(Nat.choose m t : ℤ)-(Nat.choose m (2*j-i-1) : ℤ)) +(Nat.choose (m+1) (2*j-i) : ℤ)-2*(2 : ℤ)^m) -
       2*(2*((∑ t ∈ range (2*j-i),(Nat.choose m t : ℤ))+(Nat.choose m (2*j-i) : ℤ)) +(Nat.choose m (2*j-i+1) : ℤ)-(2 : ℤ)^m) =
       -((Nat.choose m (2*j-i-1) : ℤ)+3*(Nat.choose m (2*j-i) : ℤ) +2*(Nat.choose m (2*j-i+1) : ℤ)):=by
     rw[hp1];ring
   rw[hsimp_lhs]
   by_cases hj1 : j ≤ 2*i
   . have hle1 : 2*j-i+1 ≤ m+2:=by omega
     have hsym1 : Nat.choose (m+2) (2*i-j)=Nat.choose (m+2) (2*j-i+1):=by
       rw[show m+2=i+j+1 by omega,← Nat.choose_symm (by omega : 2*j-i+1 ≤ i+j+1)]
       congr 1;omega
     have hp_a : (Nat.choose (m+2) (2*j-i+1) : ℤ) =(Nat.choose m (2*j-i-1) : ℤ)+2*(Nat.choose m (2*j-i) : ℤ) +(Nat.choose m (2*j-i+1) : ℤ):=by
       have e1 : Nat.choose (m+2) (2*j-i+1) =Nat.choose (m+1) (2*j-i)+Nat.choose (m+1) (2*j-i+1) :=Nat.choose_succ_succ (m+1) (2*j-i)
       have e2 : Nat.choose (m+1) (2*j-i) =Nat.choose m (2*j-i-1)+Nat.choose m (2*j-i):=by
         have hk : 2*j-i=(2*j-i-1)+1:=by omega
         conv_lhs=>rw[hk,Nat.choose_succ_succ]
         rw[Nat.succ_eq_add_one,← hk]
       have e3 : Nat.choose (m+1) (2*j-i+1) =Nat.choose m (2*j-i)+Nat.choose m (2*j-i+1) :=Nat.choose_succ_succ m (2*j-i)
       exact_mod_cast (by omega : Nat.choose (m+2) (2*j-i+1) =Nat.choose m (2*j-i-1)+2*Nat.choose m (2*j-i)+Nat.choose m (2*j-i+1))
     rw[if_pos hj1,show m+1+1=m+2 by omega,hsym1,hp_a]
     by_cases hj2 : j+1 ≤ 2*i
     . have hsym2 : Nat.choose (m+1) (2*i-j-1)=Nat.choose (m+1) (2*j-i+1):=by
         rw[show m+1=i+j by omega,← Nat.choose_symm (by omega : 2*j-i+1 ≤ i+j)]
         congr 1;omega
       rw[if_pos hj2,hsym2,hp2];ring
     . rw[if_neg hj2]
       have hz1 : Nat.choose m (2*j-i)=0:=Nat.choose_eq_zero_of_lt (by omega)
       have hz2 : Nat.choose m (2*j-i+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
       rw[hz1,hz2];push_cast;ring
   . have hgt : 2*i < j:=by omega
     have hz0 : Nat.choose m (2*j-i-1)=0:=Nat.choose_eq_zero_of_lt (by omega)
     have hz1 : Nat.choose m (2*j-i)=0:=Nat.choose_eq_zero_of_lt (by omega)
     have hz2 : Nat.choose m (2*j-i+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
     rw[if_neg hj1,if_neg (by omega),hz0,hz1,hz2];simp
 ·
   by_cases h2 : i=2*j
   . subst h2
     have hk0 : 2*j-2*j=0:=by omega
     have hk1 : 2*j-(2*j-1)=1:=by omega
     rw[hk0,sum_range_zero,if_pos (show 2*j ≤ 2*j by omega),
         if_pos (show 2*j-1 ≤ 2*j by omega),if_neg (by omega)]
     have hj_pos : 1 ≤ j:=by omega
     rw[hk1,sum_range_one]
     have hj1 : j ≤ 2*(2*j):=by omega
     have hj2 : j+1 ≤ 2*(2*j):=by omega
     rw[if_pos hj1,if_pos hj2]
     have hs1 : Nat.choose (m+1+1) (2*(2*j)-j)=Nat.choose (m+2) 1:=by
       rw[show m+1+1=m+2 by omega,show 2*(2*j)-j=m+2-1 by omega,
           Nat.choose_symm (by omega : 1 ≤ m+2)]
     have hs2 : Nat.choose (m+1) (2*(2*j)-j-1)=Nat.choose (m+1) 1:=by
       rw[show 2*(2*j)-j-1=m+1-1 by omega,
           Nat.choose_symm (by omega : 1 ≤ m+1)]
     rw[hs1,hs2,Nat.choose_one_right,Nat.choose_one_right,Nat.choose_zero_right,Nat.choose_zero_right,Nat.choose_one_right];push_cast;ring
   ·
     have hk0 : 2*j-i=0:=by omega
     have hk1 : 2*j-(i-1)=0:=by omega
     rw[hk0,hk1,sum_range_zero,if_neg (show ¬ i ≤ 2*j by omega),if_neg (by omega)]
     by_cases h3 : i-1=2*j
     . rw[if_pos (by omega)]
       have hj1 : j ≤ 2*i:=by omega
       have hj2 : j+1 ≤ 2*i:=by omega
       rw[if_pos hj1,if_pos hj2]
       have hs1 : Nat.choose (m+1+1) (2*i-j)=1:=by
         rw[show 2*i-j=m+1+1 by omega,Nat.choose_self]
       have hs2 : Nat.choose (m+1) (2*i-j-1)=1:=by
         rw[show 2*i-j-1=m+1 by omega,Nat.choose_self]
       rw[hs1,hs2,Nat.choose_zero_right];push_cast;ring
     . rw[if_neg (by omega)]
       have h1z : (if j ≤ 2*i then (Nat.choose (m+1+1) (2*i-j) : ℤ) else 0)=0:=by
         split_ifs with h
         . simp[Nat.choose_eq_zero_of_lt (show m+1+1 < 2*i-j by omega)]
         . rfl
       have h2z : (if j+1 ≤ 2*i then (Nat.choose (m+1) (2*i-j-1) : ℤ) else 0)=0:=by
         split_ifs with h
         . simp[Nat.choose_eq_zero_of_lt (show m+1 < 2*i-j-1 by omega)]
         . rfl
       rw[h1z,h2z];ring
private def wMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=Matrix.of fun i j =>
   (if j.1 ≤ 2*i.1 then (Nat.choose (i.1+j.1+1) (2*i.1-j.1) : ℤ) else 0) +
   (if j.1+1 ≤ 2*i.1 then (Nat.choose (i.1+j.1) (2*i.1-j.1-1) : ℤ) else 0)
private lemma B_fn_zero_row (j : ℕ) : B_fn 0 j=if j=0 then 0 else (2 : ℤ)^j:=by
 by_cases hj : j=0
 . subst hj;simp only[B_fn,↓reduceIte,mul_zero,Nat.sub_zero,zero_add,range_zero,sum_empty,zero_sub,neg_eq_zero]
   refine sum_eq_zero fun t ht=>?_
   simp only[mem_filter,mem_range] at ht;omega
 . rw[B_fn_eq_sym 0 j,if_pos (by omega),if_neg hj]
   have hsum : ∑ t ∈ range (2*j),(Nat.choose j t : ℤ)=(2 : ℤ)^j:=by
     have : ∑ t ∈ range (2*j),(Nat.choose j t : ℤ)=∑ t ∈ range (j+1),(Nat.choose j t : ℤ):=by
       symm;apply sum_subset (range_mono (by omega))
       intro t ht hn;rw[mem_range] at ht hn
       simp[Nat.choose_eq_zero_of_lt (show j < t by omega)]
     rw[this];exact_mod_cast Nat.sum_range_choose j
   have hc0 : Nat.choose j (2*j)=0:=Nat.choose_eq_zero_of_lt (by omega)
   simp only[Nat.sub_zero,zero_add,hsum,hc0,Nat.cast_zero,add_zero];ring
private lemma skew_det_eq_zero_of_odd {n : ℕ} (hodd : n % 2=1) (M : Matrix (Fin n) (Fin n) ℤ)
   (hskew : M.transpose = -M) : M.det=0:=by
 have h1 : M.det=(-M).det:=by rw[← hskew,Matrix.det_transpose]
 have h2 : (-M).det=(-1 : ℤ)^n*M.det:=by
   rw[Matrix.det_neg,Fintype.card_fin]
 have hneg : (-1 : ℤ)^n = -1:=by
   rw[show n=2*(n / 2)+1 by omega,pow_succ,pow_mul];norm_num
 rw[h2,hneg] at h1;omega
theorem bsum_sq_eq_det_wMat (n : ℕ) (hn : 1 ≤ n) :
   (bsum n (rSl n))^2=(wMat n).det:=by
 let N:=2*n+1
 let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j=>B_fn i.1 j.1
 let B_bord : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j =>
   bAt n B_fn (fun k=>(2 : ℤ)^k) i.1 j.1
 have hB_skew : B.transpose = -B:=by
   ext i j
   simp only[Matrix.transpose_apply,Matrix.neg_apply,Matrix.of_apply,B]
   have hi : 2*i.1 < N:=by omega
   have hj : 2*j.1 < N:=by omega
   rw[← skewA_eq_B hi hj,← skewA_eq_B hj hi];exact skewA_skew Aen N j.1 i.1
 have hBb_skew : B_bord.transpose = -B_bord:=by
   ext i j
   simp only[Matrix.transpose_apply,Matrix.neg_apply,Matrix.of_apply,B_bord]
   have hx : i.1 < n → 2*i.1 < N:=fun h=>by omega
   have hy : j.1 < n → 2*j.1 < N:=fun h=>by omega
   by_cases h1 : i.1 < n <;> by_cases h2 : j.1 < n
   . simp only[bAt,h1.ne,h2.ne,↓reduceIte];rw[← skewA_eq_B (hx h1) (hy h2),← skewA_eq_B (hy h2) (hx h1)];exact skewA_skew Aen N j.1 i.1
   . simp[bAt,show j.1=n by omega,h1.ne]
   . simp[bAt,show i.1=n by omega,h2.ne]
   . simp[bAt,show i.1=n by omega,show j.1=n by omega]
 let E : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
   if i.1=j.1 then 1 else if i.1=j.1+1 then -2 else 0
 have hdetE : E.det=1:=by
   have htri : E.BlockTriangular OrderDual.toDual:=by
     intro i j hij
     have hlt : i.1 < j.1:=hij
     simp[E,hlt.ne,show i.1 ≠ j.1+1 by omega]
   rw[Matrix.det_of_isLowerTriangular E (by intro i j hij;exact htri hij)]
   refine prod_eq_one fun i _=>by simp[E]
 let M_e0 : Matrix (Fin n) (Fin n) ℤ := wMat n
 let M_pow : Matrix (Fin n) (Fin n) ℤ :=Matrix.updateRow (wMat n) ⟨0,by omega⟩ (fun j=>(2 : ℤ)^j.1)
 let M_B0 : Matrix (Fin n) (Fin n) ℤ :=Matrix.updateRow (wMat n) ⟨0,by omega⟩ (fun j=>B_fn 0 j.1)
 have hrow0 : (fun j : Fin n=>(2 : ℤ)^j.1) =(fun j=>wMat n ⟨0,by omega⟩ j)+(fun j=>B_fn 0 j.1):=by
   ext j
   simp only[Pi.add_apply,wMat,Matrix.of_apply,B_fn_zero_row]
   by_cases hj : j.1=0 <;> simp[hj]
 have hlin : M_pow.det=M_e0.det+M_B0.det:=by
   dsimp only[M_pow,M_e0,M_B0];rw[hrow0,Matrix.det_updateRow_add];congr 1;congr 1;ext i j
   by_cases hi : i=⟨0,by omega⟩
   . subst hi;simp
   . simp[hi]
 let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i=>if i.1=0 then (1 : ℤ) else -1
 have hdetD : D.det=(-1 : ℤ)^(n-1):=by
   rw[Matrix.det_diagonal]
   have hfilt : ∏ i : Fin n,(if i.1=0 then (1 : ℤ) else -1) =∏ i ∈ univ.filter (fun i : Fin n=>i.1 ≠ 0),(-1 : ℤ):=by
     rw[← prod_filter_mul_prod_filter_not univ (fun i : Fin n=>i.1 ≠ 0)]
     have h1 : ∏ i ∈ univ.filter (fun i : Fin n=>i.1 ≠ 0),(if i.1=0 then (1 : ℤ) else -1) =∏ i ∈ univ.filter (fun i : Fin n=>i.1 ≠ 0),(-1 : ℤ) :=prod_congr rfl fun i hi=>if_neg (mem_filter.mp hi).2
     have h2 : ∏ i ∈ univ.filter (fun i : Fin n=>¬ i.1 ≠ 0),(if i.1=0 then (1 : ℤ) else -1)=1 :=prod_eq_one fun i hi=>by have:=(mem_filter.mp hi).2;push Not at this;simp[this]
     rw[h1,h2,mul_one]
   rw[hfilt,prod_const];congr 1
   have hcard0 : (univ.filter (fun i : Fin n=>i.1 ≠ 0))=univ.erase ⟨0,by omega⟩ := by
     ext i;simp[Fin.ext_iff]
   rw[hcard0,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
 have hEB : E*B=D*M_B0:=by
   ext i j
   simp only[Matrix.mul_apply,E,B,D,M_B0,Matrix.of_apply]
   by_cases hi0 : i.1=0
   . have hi_eq : i=⟨0,by omega⟩ := Fin.ext hi0
     rw[hi_eq,sum_eq_single ⟨0,by omega⟩]
     . simp[Matrix.diagonal_apply,Matrix.updateRow_self]
     . intro k _ hk
       have hkne : (0 : ℕ) ≠ k.1:=fun h=>hk (Fin.ext h.symm)
       have hkne2 : (0 : ℕ) ≠ k.1+1:=by omega
       simp[hkne]
     . intro h;exact absurd (mem_univ _) h
   . have hi_ne : i ≠ ⟨0,by omega⟩ := fun h=>hi0 (congrArg Fin.val h)
     have hi1 : 1 ≤ i.1:=Nat.pos_of_ne_zero hi0
     let ip : Fin n:=⟨i.1-1,by omega⟩
     have hne_ip : i ≠ ip:=fun h=>by have:=congrArg Fin.val h;dsimp[ip] at this;omega
     have hsum : ∑ k : Fin n,(if i.1=k.1 then (1 : ℤ) else if i.1=k.1+1 then -2 else 0)*B_fn k.1 j.1 =B_fn i.1 j.1-2*B_fn (i.1-1) j.1:=by
       have hpart : ∀ k : Fin n,(if i.1=k.1 then (1 : ℤ) else if i.1=k.1+1 then -2 else 0)*B_fn k.1 j.1 =(if k=i then B_fn i.1 j.1 else 0)+(if k=ip then -2*B_fn (i.1-1) j.1 else 0):=by
         intro k
         by_cases h1 : k=i
         . subst h1;simp[hne_ip]
         . by_cases h2 : k=ip
           . subst h2
             have hv : ip.1=i.1-1:=rfl
             rw[if_neg h1,if_pos rfl,hv,if_neg (show i.1 ≠ i.1-1 by omega),
                 if_pos (show i.1=i.1-1+1 by omega),zero_add]
           . have hk1 : i.1 ≠ k.1:=fun e=>h1 (Fin.ext e.symm)
             have hk2 : i.1 ≠ k.1+1:=fun e=>h2 (Fin.ext (by dsimp[ip];omega))
             simp[h1,h2,hk1,hk2]
       simp only[hpart,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte];ring
     rw[hsum,B_fn_pascal_step hi1];simp only[Matrix.diagonal_apply,ite_mul,neg_one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,if_neg hi0,Matrix.updateRow_ne hi_ne,wMat,Matrix.of_apply]
 have hdetB : B.det=(-1 : ℤ)^(n-1)*M_B0.det:=by
   have:=congrArg Matrix.det hEB
   rw[Matrix.det_mul,Matrix.det_mul,hdetE,one_mul,hdetD] at this;exact this
 have hdetBb : B_bord.det=(-1 : ℤ)^(n-1)*M_pow.det:=by
   let Eb : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j =>
     if i.1=j.1 then 1 else if i.1 < n ∧ i.1=j.1+1 then -2 else 0
   have hdetEb : Eb.det=1:=by
     rw[Matrix.det_of_isLowerTriangular Eb (by
       intro i j hij;have hlt : i.1 < j.1:=hij
       simp[Eb,hlt.ne,show ¬ (i.1 < n ∧ i.1=j.1+1) by omega])]
     refine prod_eq_one fun i _=>by simp[Eb]
   have hprod_bord:=congrArg Matrix.det (rfl : Eb*B_bord=Eb*B_bord)
   rw[Matrix.det_mul,hdetEb,one_mul] at hprod_bord
   have hlast_col : ∀ i : Fin (n+1),(Eb*B_bord) i (Fin.last n)=if i=0 then 1 else 0:=by
     intro i
     simp only[Matrix.mul_apply,Eb,B_bord,Matrix.of_apply,Fin.val_last]
     by_cases hi0 : i.1=0
     . have hi_eq : i=0:=Fin.ext hi0
       rw[hi_eq,sum_eq_single 0]
       . simp[bAt,show (0 : ℕ) ≠ n by omega]
       . intro k _ hk
         have hkne : (0 : ℕ) ≠ k.1:=fun h=>hk (Fin.ext h.symm)
         have hkne2 : (0 : ℕ) ≠ k.1+1:=by omega
         simp[hkne]
       . intro h;exact absurd (mem_univ _) h
     . have hi_ne : i ≠ 0:=fun h=>hi0 (congrArg Fin.val h)
       rw[if_neg hi_ne]
       by_cases hin : i.1 < n
       . let ip : Fin (n+1):=⟨i.1-1,by omega⟩
         have hne_ip : i ≠ ip:=fun h=>by have:=congrArg Fin.val h;dsimp[ip] at this;omega
         have hsum : ∑ k : Fin (n+1),(if i.1=k.1 then (1 : ℤ) else if i.1 < n ∧ i.1=k.1+1 then -2 else 0) *bAt n B_fn (fun t=>(2 : ℤ)^t) k.1 n =(2 : ℤ)^i.1-2*(2 : ℤ)^(i.1-1):=by
           have hpart : ∀ k : Fin (n+1),(if i.1=k.1 then (1 : ℤ) else if i.1 < n ∧ i.1=k.1+1 then -2 else 0) *bAt n B_fn (fun t=>(2 : ℤ)^t) k.1 n =(if k=i then (2 : ℤ)^i.1 else 0)+(if k=ip then -2*(2 : ℤ)^(i.1-1) else 0):=by
             intro k
             by_cases h1 : k=i
             . subst h1;simp[bAt,hin.ne,hne_ip]
             . by_cases h2 : k=ip
               . subst h2
                 have hv : ip.1=i.1-1:=rfl
                 rw[if_neg h1,if_pos rfl,hv,if_neg (show i.1 ≠ i.1-1 by omega),
                     if_pos ⟨hin,show i.1=i.1-1+1 by omega⟩,zero_add]
                 simp only[bAt,show i.1-1 ≠ n by omega,↓reduceIte]
               . have hk1 : i.1 ≠ k.1:=fun e=>h1 (Fin.ext e.symm)
                 have hk2 : i.1 ≠ k.1+1:=fun e=>h2 (Fin.ext (by dsimp[ip];omega))
                 simp[h1,h2,hk1,hk2]
           simp only[hpart,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte];ring
         rw[hsum,show (2 : ℤ)^i.1=2*(2 : ℤ)^(i.1-1) by
           have he : i.1=(i.1-1)+1:=by omega
           conv_lhs=>rw[he,pow_succ]
           ring]
         ring
       . have hieq : i.1=n:=by omega
         rw[sum_eq_single (Fin.last n)]
         . simp[bAt,hieq]
         . intro k _ hk;have : k.1 ≠ n:=fun h=>hk (Fin.ext h)
           simp[hieq,show n ≠ k.1 from this.symm]
         . intro h;exact absurd (mem_univ _) h
   rw[show B_bord.det=(Eb*B_bord).det by rw[Matrix.det_mul,hdetEb,one_mul]]
   rw[Matrix.det_succ_column (Eb*B_bord) (Fin.last n),sum_eq_single 0]
   . simp only[Fin.val_zero,Fin.val_last,zero_add,hlast_col 0,↓reduceIte,mul_one]
     have hsub_eq : (Eb*B_bord).submatrix (0 : Fin (n+1)).succAbove (Fin.last n).succAbove =Matrix.of fun i j : Fin n =>
           if h : i.1=n-1 then -(2 : ℤ)^j.1
           else (D*M_B0) ⟨i.1+1,by have:=i.2;omega⟩ j:=by
       ext i j
       simp only[Matrix.submatrix_apply,Fin.succAbove_zero,Fin.succAbove_last,Matrix.mul_apply,Eb,B_bord,Matrix.of_apply,D,M_B0]
       by_cases hil : i.1=n-1
       . rw[dif_pos hil,sum_eq_single (Fin.last n)]
         . have hsn : i.succ.1=n:=by have:=i.2;simp only[Fin.val_succ];omega
           simp only[hsn,Fin.val_last,↓reduceIte,bAt,Fin.val_castSucc,j.isLt.ne,one_mul]
         . intro k _ hk
           have hsn : i.succ.1=n:=by have:=i.2;simp only[Fin.val_succ];omega
           have hkn : k.1 ≠ n:=fun h=>hk (Fin.ext h)
           rw[if_neg (by omega : i.succ.1 ≠ k.1),if_neg (by omega : ¬ (i.succ.1 < n ∧ i.succ.1=k.1+1)),zero_mul]
         . intro h;exact absurd (mem_univ _) h
       . rw[dif_neg hil]
         have hlt : i.succ.1 < n:=by simp only[Fin.val_succ];have:=i.2;omega
         let ip : Fin (n+1):=⟨i.1,by omega⟩
         have hne_ip : i.succ ≠ ip:=fun h=>by have:=congrArg Fin.val h;simp[ip] at this
         have hsum : ∑ k : Fin (n+1),(if i.succ.1=k.1 then (1 : ℤ) else if i.succ.1 < n ∧ i.succ.1=k.1+1 then -2 else 0) *bAt n B_fn (fun t=>(2 : ℤ)^t) k.1 j.castSucc.1 =B_fn (i.1+1) j.1-2*B_fn i.1 j.1:=by
           have hpart : ∀ k : Fin (n+1),(if i.succ.1=k.1 then (1 : ℤ) else if i.succ.1 < n ∧ i.succ.1=k.1+1 then -2 else 0) *bAt n B_fn (fun t=>(2 : ℤ)^t) k.1 j.castSucc.1 =(if k=i.succ then B_fn (i.1+1) j.1 else 0)+(if k=ip then -2*B_fn i.1 j.1 else 0):=by
             intro k
             by_cases h1 : k=i.succ
             . subst h1;rw[if_pos rfl,if_pos rfl,if_neg hne_ip,add_zero,one_mul];simp only[bAt,Fin.val_succ,Fin.val_castSucc,if_neg (by omega : i.1+1 ≠ n),if_neg j.isLt.ne]
             . by_cases h2 : k=ip
               . subst h2
                 have hne_si : i.succ.1 ≠ ip.1:=fun e=>by simp[ip] at e
                 have heq_si : i.succ.1=ip.1+1:=by simp[ip]
                 rw[if_neg h1,if_pos rfl,if_neg hne_si,if_pos ⟨hlt,heq_si⟩,zero_add];simp only[bAt,ip,Fin.val_castSucc,if_neg i.isLt.ne,if_neg j.isLt.ne]
               . have hk1 : i.succ.1 ≠ k.1:=fun e=>h1 (Fin.ext e.symm)
                 have hk2 : i.succ.1 ≠ k.1+1:=fun e=>h2 (Fin.ext (by dsimp[ip];simp at e;omega))
                 simp only[h1,h2,hk1,hk2,and_false,↓reduceIte,zero_mul,add_zero]
           simp only[hpart,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte];ring
         rw[hsum,show B_fn (i.1+1) j.1-2*B_fn i.1 j.1 =B_fn (i.1+1) j.1-2*B_fn (i.1+1-1) j.1 from rfl,B_fn_pascal_step (by omega : 1 ≤ i.1+1)]
         have hne0_s : (⟨i.1+1,by omega⟩ : Fin n) ≠ ⟨0,by omega⟩ :=fun h=>by have:=congrArg Fin.val h;dsimp at this;omega
         simp only[Matrix.diagonal_apply,ite_mul,neg_one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,Matrix.updateRow_ne hne0_s,if_neg (show i.1+1 ≠ 0 by omega),
           wMat,Matrix.of_apply]
     rw[hsub_eq]
     let rotEquiv : Equiv.Perm (Fin n) :=Equiv.ofBijective (fun i : Fin n=>(⟨(i.1+1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n)) (by
         have hinj : Function.Injective (fun i : Fin n=>(⟨(i.1+1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n)):=by
           intro a b h;have hv:=congrArg Fin.val h;dsimp at hv
           by_cases ha : a.1+1 < n <;> by_cases hb : b.1+1 < n
           . rw[Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hv;exact Fin.ext (by omega)
           . rw[Nat.mod_eq_of_lt ha,show b.1+1=n by omega,Nat.mod_self] at hv;omega
           . rw[show a.1+1=n by omega,Nat.mod_self,Nat.mod_eq_of_lt hb] at hv;omega
           . exact Fin.ext (by omega)
         exact ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩)
     have hcyc : (Matrix.of fun i j : Fin n =>
           if h : i.1=n-1 then -(2 : ℤ)^j.1
           else (D*M_B0) ⟨i.1+1,by have:=i.2;omega⟩ j) =
         -(M_pow.submatrix rotEquiv id):=by
       ext i j
       simp only[Matrix.of_apply,Matrix.neg_apply,Matrix.submatrix_apply,id_eq,M_pow,M_B0,Matrix.diagonal_mul,D]
       by_cases hil : i.1=n-1
       . rw[dif_pos hil]
         have hmod : (i.1+1) % n=0:=by rw[show i.1+1=n by omega,Nat.mod_self]
         have heq0 : rotEquiv i=⟨0,by omega⟩ := Fin.ext hmod
         rw[heq0,Matrix.updateRow_self]
       . rw[dif_neg hil]
         have hmod : (i.1+1) % n=i.1+1:=Nat.mod_eq_of_lt (by have:=i.2;omega)
         have hne0' : (⟨i.1+1,by have:=i.2;omega⟩ : Fin n) ≠ ⟨0,by omega⟩ :=fun h=>by have:=congrArg Fin.val h;dsimp at this;omega
         have heq_r : rotEquiv i=⟨i.1+1,by have:=i.2;omega⟩ := Fin.ext hmod
         rw[heq_r,Matrix.updateRow_ne hne0',Matrix.updateRow_ne hne0']
         simp only[show i.1+1 ≠ 0 by omega,↓reduceIte,neg_one_mul]
     rw[hcyc,Matrix.det_neg,Fintype.card_fin,Matrix.det_permute]
     have hsign_cyc : Equiv.Perm.sign rotEquiv=(-1 : ℤˣ)^(n-1):=by
       have hfin : rotEquiv=finRotate n:=by
         ext i
         cases n with
         | zero=>omega
         | succ m =>
           simp only[rotEquiv]
           by_cases h : i.1 < m
           . change (i.1+1) % (m+1)=(finRotate (m+1) i).1
             have hilt : i < Fin.last m:=by show i.1 < m;exact h
             rw[finRotate_apply,Nat.mod_eq_of_lt (by omega : i.1+1 < m+1),Fin.val_add_one_of_lt hilt]
           . have hi_eq : i.1=m:=by omega
             change (i.1+1) % (m+1)=(finRotate (m+1) i).1
             rw[finRotate_apply,show i.1+1=m+1 by omega,Nat.mod_self,
                 show i=Fin.last m from Fin.ext hi_eq]
             simp[Fin.add_def]
       rw[hfin];exact sign_finRotate n
     rw[hsign_cyc]
     have hpow_tot : (-1 : ℤ)^n*(-1 : ℤ)^n*((-1 : ℤ)^(n-1))=(-1 : ℤ)^(n-1):=by
       have hnn : (-1 : ℤ)^n*(-1 : ℤ)^n=1:=by
         rw[← pow_add,← two_mul,pow_mul];norm_num
       rw[hnn,one_mul]
     push_cast;linear_combination M_pow.det*hpow_tot
   . intro i _ hi;simp[hlast_col i,hi]
   . intro h;exact absurd (mem_univ _) h
 rw[bsum_rootSlice_eq_sumMinors]
 have hstem:=stembridge_minor_summation Aen (2*n+1) (range n) n (fun x hx=>mem_range.mp hx)
 rw[hstem]
 by_cases hev : n % 2=0
 . rw[card_range,if_pos hev]
   have hsq:=pfOn_sq_eq_det_int (M:=skewA Aen (2*n+1)) (s:=range n)
     (by rw[card_range];exact hev) (skewA_diag _ _) (skewA_skew _ _)
   rw[hsq]
   have hdet_eq : (Matrix.of fun i j : range n=>skewA Aen (2*n+1) i.1 j.1).det=B.det:=by
     let e : Fin n ≃ range n :=
       { toFun:=fun i=>⟨i.1,mem_range.mpr i.2⟩
         invFun:=fun i=>⟨i.1,mem_range.mp i.2⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[← Matrix.det_reindex_self e.symm];congr 1;ext i j
     have hi_lt : (e.symm.symm i).1 < n:=mem_range.mp (e.symm.symm i).2
     have hj_lt : (e.symm.symm j).1 < n:=mem_range.mp (e.symm.symm j).2
     exact skewA_eq_B (by omega) (by omega)
   rw[hdet_eq,hdetB]
   have hBb_zero : B_bord.det=0:=skew_det_eq_zero_of_odd (by omega) B_bord hBb_skew
   have hpow_zero : M_pow.det=0:=by
     have hneg1 : (-1 : ℤ)^(n-1) = -1:=by
       rw[show n-1=2*(n / 2-1)+1 by omega,pow_succ,pow_mul];norm_num
     rw[hdetBb,hneg1] at hBb_zero;omega
   have hMB0 : M_B0.det = -M_e0.det:=by linarith [hlin,hpow_zero]
   have hneg1 : (-1 : ℤ)^(n-1) = -1:=by
     rw[show n-1=2*(n / 2-1)+1 by omega,pow_succ,pow_mul];norm_num
   rw[hneg1,hMB0];ring
 . have hodd : n % 2=1:=by omega
   rw[card_range,if_neg hev]
   have hsq:=pfOn_sq_eq_det_int
     (M:=bAt n (skewA Aen (2*n+1)) (rowSumA Aen (2*n+1)))
     (s:=insert n (range n))
     (by rw[card_insert_of_notMem (by simp),card_range];omega)
     (bordAt_diag _ _ _ (skewA_diag _ _)) (bordAt_skew _ _ _ (skewA_skew _ _))
   rw[hsq]
   have hdet_eq : (Matrix.of fun (i j : ↥(insert n (range n))) => bAt n (skewA Aen (2*n+1)) (rowSumA Aen (2*n+1)) i.1 j.1).det =B_bord.det:=by
     have hmem_iff : ∀ k : ℕ,k ∈ insert n (range n) ↔ k < n+1:=fun k=>by
       simp[mem_insert,mem_range];omega
     let e : Fin (n+1) ≃ ↥(insert n (range n)) :=
       { toFun:=fun i=>⟨i.1,(hmem_iff i.1).mpr i.2⟩
         invFun:=fun i=>⟨i.1,(hmem_iff i.1).mp i.2⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[← Matrix.det_reindex_self e.symm];congr 1;ext i j;simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply,Equiv.symm_symm,Equiv.coe_fn_mk,B_bord,e,bAt]
     by_cases hi : i.1=n <;> by_cases hj : j.1=n
     . simp[hi,hj]
     . simp[hi,hj,A_entry_rowSum (by omega : 2*j.1 < 2*n+1)]
     . simp[hi,hj,A_entry_rowSum (by omega : 2*i.1 < 2*n+1)]
     . simp only[hi,hj,↓reduceIte]
       have hi_lt : i.1 < n:=by have:=i.2;omega
       have hj_lt : j.1 < n:=by have:=j.2;omega
       exact skewA_eq_B (i:=i.1) (j:=j.1) (N:=2*n+1) (by omega) (by omega)
   rw[hdet_eq,hdetBb]
   have hB_zero : B.det=0:=skew_det_eq_zero_of_odd hodd B hB_skew
   have hpos1 : (-1 : ℤ)^(n-1)=1:=by
     rw[show n-1=2*(n / 2) by omega,pow_mul];norm_num
   have hMB0_zero : M_B0.det=0:=by
     rw[hdetB,hpos1,one_mul] at hB_zero;exact hB_zero
   rw[hpos1,one_mul,hlin,hMB0_zero,add_zero]
end OMA.Proof_mo_256498_R2_H3
namespace R2H3Part4
open Finset Matrix Polynomial
def dFt {n : ℕ} : Fin (n+1) → Fin (n+2):=Fin.succ
def dLt {n : ℕ} : Fin (n+1) → Fin (n+2):=Fin.castSucc
def mIx {n : ℕ} : Fin n → Fin (n+2):=fun i=>i.castSucc.succ
def splitEnds (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n+2) where
 toFun:=fun x=>match x with
   | Sum.inl 0=>0
   | Sum.inl 1=>Fin.last (n+1)
   | Sum.inr i=>mIx i
 invFun:=fun k =>
   if h0 : k=0 then Sum.inl 0
   else if hL : k=Fin.last (n+1) then Sum.inl 1
   else Sum.inr ⟨k.1-1,by
     have h1 : k.1 ≠ 0:=fun h=>h0 (Fin.ext h)
     have h2 : k.1 ≠ n+1:=fun h=>hL (Fin.ext h)
     omega⟩
 left_inv:=by
   rintro (a | i)
   . fin_cases a
     . simp
     . simp[Fin.ext_iff]
   . have h1 : mIx i ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx i ≠ Fin.last (n+1):=by
       intro h
       have:=congrArg Fin.val h
       simp[mIx,Fin.last] at this;omega
     simp[mIx]
 right_inv:=by
   intro k
   by_cases h0 : k=0
   . simp[h0]
   . by_cases hL : k=Fin.last (n+1)
     . simp[hL]
     . simp only[h0,hL,↓reduceDIte]
       apply Fin.ext
       have h1 : k.1 ≠ 0:=fun h=>h0 (Fin.ext h)
       simp only[mIx,Fin.val_succ,Fin.val_castSucc];omega
lemma adjugate_zero_zero {R : Type*} [CommRing R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.adjugate 0 0=(M.submatrix dFt dFt).det:=by
 rw[Matrix.adjugate_apply];rw[Matrix.det_succ_row_zero];rw[Finset.sum_eq_single (0 : Fin (n+2))]
 . rw[Fin.val_zero,pow_zero,one_mul,Matrix.updateRow_self,Pi.single_eq_same,one_mul];congr 1
 . intro j _ hj
   simp[Matrix.updateRow_self,Pi.single_eq_of_ne hj]
 . intro h;exact absurd (Finset.mem_univ _) h
lemma adjugate_last_last {R : Type*} [CommRing R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.adjugate (Fin.last (n+1)) (Fin.last (n+1))=(M.submatrix dLt dLt).det:=by
 rw[Matrix.adjugate_apply];rw[Matrix.det_succ_row _ (Fin.last (n+1))];rw[Finset.sum_eq_single (Fin.last (n+1))]
 . simp only[Matrix.updateRow_self,Pi.single_eq_same,Fin.val_last]
   have hsign : (-1 : R)^((n+1)+(n+1))=1:=by
     rw[← two_mul,pow_mul,neg_one_sq,one_pow]
   rw[hsign,one_mul,one_mul];congr 1
   ext i j
   simp[dLt,Matrix.submatrix_apply,Fin.succAbove_last]
 . intro j _ hj
   simp[Matrix.updateRow_self,Pi.single_eq_of_ne hj]
 . intro h;exact absurd (Finset.mem_univ _) h
lemma adjugate_zero_last {R : Type*} [CommRing R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.adjugate 0 (Fin.last (n+1))=(-1 : R)^(n+1)*(M.submatrix dLt dFt).det:=by
 rw[Matrix.adjugate_apply];rw[Matrix.det_succ_row _ (Fin.last (n+1))];rw[Finset.sum_eq_single (0 : Fin (n+2))]
 . simp only[Matrix.updateRow_self,Pi.single_eq_same,Fin.val_last,Fin.val_zero,add_zero,mul_one];congr 2
   ext i j
   simp[dLt,dFt,Matrix.submatrix_apply,Fin.succAbove_last,Fin.succAbove_zero]
 . intro j _ hj
   simp[Matrix.updateRow_self,Pi.single_eq_of_ne hj]
 . intro h;exact absurd (Finset.mem_univ _) h
lemma adjugate_last_zero {R : Type*} [CommRing R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.adjugate (Fin.last (n+1)) 0=(-1 : R)^(n+1)*(M.submatrix dFt dLt).det:=by
 rw[Matrix.adjugate_apply];rw[Matrix.det_succ_row_zero];rw[Finset.sum_eq_single (Fin.last (n+1))]
 . simp only[Matrix.updateRow_self,Pi.single_eq_same,Fin.val_last,mul_one];congr 2
   ext i j
   simp[dFt,dLt,Matrix.submatrix_apply,Fin.succAbove_last]
 . intro j _ hj
   simp[Matrix.updateRow_self,Pi.single_eq_of_ne hj]
 . intro h;exact absurd (Finset.mem_univ _) h
lemma desnanot_jacobi_mul_det {R : Type*} [CommRing R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.det*(M.det*(M.submatrix mIx mIx).det) =
   M.det*((M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det - (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det):=by
 let A:=M.adjugate
 let e:=splitEnds n
 let B : Matrix (Fin (n+2)) (Fin (n+2)) R:=Matrix.of fun i j =>
   if j=0 then A i 0
   else if j=Fin.last (n+1) then A i (Fin.last (n+1))
   else if i=j then 1 else 0
 have hB_block : B.submatrix e e =Matrix.fromBlocks
       (Matrix.of ![![A 0 0,A 0 (Fin.last (n+1))],![A (Fin.last (n+1)) 0,A (Fin.last (n+1)) (Fin.last (n+1))]])
       0
       (Matrix.of fun i (c : Fin 2)=>if c=0 then A (mIx i) 0 else A (mIx i) (Fin.last (n+1)))
       1:=by
   ext (a | i) (b | j)
   . fin_cases a <;> fin_cases b <;>
       simp[B,e,splitEnds,Matrix.of_apply,Matrix.submatrix_apply]
   . have h1 : mIx j ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx j ≠ Fin.last (n+1):=by
       intro h;have:=congrArg Fin.val h;simp[mIx,Fin.last] at this;omega
     fin_cases a
     . have h3 : (0 : Fin (n+2)) ≠ mIx j:=h1.symm
       simp[B,e,splitEnds,Matrix.of_apply,h1,h2,h3]
     . have h3 : Fin.last (n+1) ≠ mIx j:=h2.symm
       simp[B,e,splitEnds,Matrix.of_apply,h1,h2,h3]
   . fin_cases b <;> simp[B,e,splitEnds,Matrix.of_apply,Matrix.submatrix_apply]
   . have h1 : mIx j ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx j ≠ Fin.last (n+1):=by
       intro h;have:=congrArg Fin.val h;simp[mIx,Fin.last] at this;omega
     have hinj : mIx i=mIx j ↔ i=j:=by
       simp[mIx,Fin.ext_iff]
     simp[B,e,splitEnds,h1,h2,hinj,Matrix.one_apply]
 have hdetB : B.det =(M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
     (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det:=by
   have hperm : B.det=(B.submatrix e e).det:=(Matrix.det_submatrix_equiv_self e B).symm
   rw[hperm,hB_block,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,Matrix.det_fin_two];simp only[Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,A,adjugate_zero_zero,adjugate_last_last,adjugate_zero_last,adjugate_last_zero]
   have hsq : (-1 : R)^(n+1)*(-1 : R)^(n+1)=1:=by
     rw[← mul_pow,neg_one_mul,neg_neg,one_pow]
   calc (M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
         ((-1 : R)^(n+1)*(M.submatrix dLt dFt).det) *((-1 : R)^(n+1)*(M.submatrix dFt dLt).det)
       = (M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
         ((-1 : R)^(n+1)*(-1 : R)^(n+1)) *((M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det):=by ring
     _=(M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
         (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det:=by
         rw[hsq,one_mul]
 have hMA : M*A=M.det • (1 : Matrix (Fin (n+2)) (Fin (n+2)) R):=Matrix.mul_adjugate M
 have hMB_entry : ∀ i j : Fin (n+2),(M*B) i j =
     if j=0 then (if i=0 then M.det else 0)
     else if j=Fin.last (n+1) then (if i=Fin.last (n+1) then M.det else 0)
     else M i j:=by
   intro i j
   by_cases hj0 : j=0
   . subst hj0
     have hcol : (M*B) i 0=(M*A) i 0:=by
       simp only[Matrix.mul_apply];refine Finset.sum_congr rfl fun k _=>by simp[B]
     rw[hcol,hMA];simp[Matrix.one_apply]
   . by_cases hjL : j=Fin.last (n+1)
     . subst hjL
       have hcol : (M*B) i (Fin.last (n+1))=(M*A) i (Fin.last (n+1)):=by
         simp only[Matrix.mul_apply];refine Finset.sum_congr rfl fun k _=>by simp[B,hj0]
       rw[hcol,hMA];simp[hj0,Matrix.one_apply]
     . simp only[hj0,hjL,↓reduceIte,Matrix.mul_apply];rw[Finset.sum_eq_single j]
       . simp[B,hj0,hjL]
       . intro k _ hkj;simp[B,hj0,hjL,hkj]
       . intro h;exact absurd (Finset.mem_univ _) h
 have hMB_block : (M*B).submatrix e e =Matrix.fromBlocks
       (Matrix.of ![![M.det,0],![0,M.det]])
       (Matrix.of fun (a : Fin 2) j=>M (e (Sum.inl a)) (mIx j))
       0
       (M.submatrix mIx mIx):=by
   ext (a | i) (b | j)
   . fin_cases a <;> fin_cases b
     . change (M*B) 0 0=M.det
       exact (hMB_entry 0 0).trans (if_pos rfl)
     . change (M*B) 0 (Fin.last (n+1))=0
       rw[hMB_entry 0 (Fin.last (n+1))];simp[Fin.ext_iff]
     . change (M*B) (Fin.last (n+1)) 0=0
       rw[hMB_entry (Fin.last (n+1)) 0];simp[Fin.ext_iff]
     . change (M*B) (Fin.last (n+1)) (Fin.last (n+1))=M.det
       rw[hMB_entry (Fin.last (n+1)) (Fin.last (n+1))];simp
   . have h1 : mIx j ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx j ≠ Fin.last (n+1):=by
       intro h;have:=congrArg Fin.val h;simp[mIx,Fin.last] at this;omega
     fin_cases a <;> simp[Matrix.submatrix_apply,hMB_entry,e,splitEnds,h1,h2]
   . have h1 : mIx i ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx i ≠ Fin.last (n+1):=by
       intro h;have:=congrArg Fin.val h;simp[mIx,Fin.last] at this;omega
     fin_cases b
     . simp[Matrix.submatrix_apply,hMB_entry,e,splitEnds,h1]
     . simp[Matrix.submatrix_apply,hMB_entry,e,splitEnds,h2]
   . have h1 : mIx j ≠ 0:=Fin.succ_ne_zero _
     have h2 : mIx j ≠ Fin.last (n+1):=by
       intro h;have:=congrArg Fin.val h;simp[mIx,Fin.last] at this;omega
     simp[Matrix.submatrix_apply,hMB_entry,e,splitEnds,h1,h2]
 have hdetMB : (M*B).det=M.det*(M.det*(M.submatrix mIx mIx).det):=by
   have hperm : (M*B).det=((M*B).submatrix e e).det:=(Matrix.det_submatrix_equiv_self e (M*B)).symm
   rw[hperm,hMB_block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two];simp only[Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,sub_zero,mul_assoc]
 rw[← hdetMB,Matrix.det_mul,hdetB]
theorem desnanot_jacobi {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
   (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
   M.det*(M.submatrix mIx mIx).det =
   (M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
   (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det:=by
 let P : Matrix (Fin (n+2)) (Fin (n+2)) R[X]:=Matrix.scalar (Fin (n+2)) X-M.map C
 have hP_det_ne : P.det ≠ 0:=by
   have hch : P.det=M.charpoly:=rfl
   rw[hch];exact M.charpoly_monic.ne_zero
 have hmul:=desnanot_jacobi_mul_det P
 have heq : P.det*(P.submatrix mIx mIx).det =(P.submatrix dFt dFt).det*(P.submatrix dLt dLt).det -
     (P.submatrix dLt dFt).det*(P.submatrix dFt dLt).det :=
   mul_left_cancel₀ hP_det_ne hmul
 have hev:=congrArg (Polynomial.evalRingHom (0 : R)) heq
 have hmap : ∀ {k : ℕ} (f g : Fin k → Fin (n+2)),(P.submatrix f g).map (Polynomial.evalRingHom (0 : R)) = -(M.submatrix f g):=by
   intro k f g
   ext i j
   simp only[Matrix.map_apply,Matrix.submatrix_apply,P,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.neg_apply,Polynomial.coe_evalRingHom]
   split_ifs <;> simp
 have hdet_ev : ∀ {k : ℕ} (f g : Fin k → Fin (n+2)),Polynomial.evalRingHom (0 : R) (P.submatrix f g).det=(-1 : R)^k*(M.submatrix f g).det:=by
   intro k f g
   rw[RingHom.map_det,show (Polynomial.evalRingHom (0 : R)).mapMatrix (P.submatrix f g) =(P.submatrix f g).map (Polynomial.evalRingHom (0 : R)) from rfl,hmap,Matrix.det_neg,Fintype.card_fin]
 have hP0 : Polynomial.evalRingHom (0 : R) P.det=(-1 : R)^(n+2)*M.det:=by
   have h1:=hdet_ev id id
   simpa using h1
 simp only[map_mul,map_sub,hP0,hdet_ev] at hev
 have hsign1 : (-1 : R)^(n+2)*(-1 : R)^n=1:=by
   rw[← pow_add,show n+2+n=2*(n+1) by omega,pow_mul,neg_one_sq,one_pow]
 have hsign2 : (-1 : R)^(n+1)*(-1 : R)^(n+1)=1:=by
   rw[← pow_add,show n+1+(n+1)=2*(n+1) by omega,pow_mul,neg_one_sq,one_pow]
 calc M.det*(M.submatrix mIx mIx).det
     = ((-1 : R)^(n+2)*(-1 : R)^n)*(M.det*(M.submatrix mIx mIx).det):=by
       rw[hsign1,one_mul]
   _=((-1 : R)^(n+2)*M.det)*((-1 : R)^n*(M.submatrix mIx mIx).det):=by ring
   _=((-1 : R)^(n+1)*(M.submatrix dFt dFt).det) *
         ((-1 : R)^(n+1)*(M.submatrix dLt dLt).det) -
       ((-1 : R)^(n+1)*(M.submatrix dLt dFt).det) *((-1 : R)^(n+1)*(M.submatrix dFt dLt).det):=hev
   _=((-1 : R)^(n+1)*(-1 : R)^(n+1)) *
         ((M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det - (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det):=by ring
   _=(M.submatrix dFt dFt).det*(M.submatrix dLt dLt).det -
       (M.submatrix dLt dFt).det*(M.submatrix dFt dLt).det:=by
       rw[hsign2,one_mul]
def invFact (k : ℤ) : ℚ :=
 if k < 0 then 0 else ((k.toNat.factorial : ℚ))⁻¹
def kMt (n : ℕ) (x y : ℤ) : Matrix (Fin n) (Fin n) ℚ :=Matrix.of fun i j =>
   (((x+y+(i.1 : ℤ)+(j.1 : ℤ)-1).toNat.factorial : ℚ)) *invFact (x+2*(i.1 : ℤ)-(j.1 : ℤ)) *invFact (y+2*(j.1 : ℤ)-(i.1 : ℤ))
def rsQ (a : ℤ) (k : ℕ) : ℚ :=∏ r ∈ Finset.range k,((a+(r : ℤ) : ℤ) : ℚ)
def kTm (x y : ℤ) (i : ℕ) : ℚ :=((i.factorial : ℚ)*((x+y+(i : ℤ)-1).toNat.factorial : ℚ) *rsQ (2*x+y+2*(i : ℤ)) i*rsQ (x+2*y+2*(i : ℤ)) i) /
 (((x+2*(i : ℤ)).toNat.factorial : ℚ)*((y+2*(i : ℤ)).toNat.factorial : ℚ))
def kFm (n : ℕ) (x y : ℤ) : ℚ :=
 if n=0 then 1
 else if x < 0 ∨ y < 0 then 0
 else ∏ i ∈ Finset.range n,kTm x y i
lemma risingQ_pos {a : ℤ} (ha : 0 < a) (k : ℕ) : 0 < rsQ a k:=by
 unfold rsQ
 refine Finset.prod_pos fun r _=>?_
 have : (0 : ℤ) < a+(r : ℤ):=by omega
 exact_mod_cast this
lemma kratTerm_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) (i : ℕ) :
   0 < kTm x y i:=by
 unfold kTm
 have h1 : (0 : ℚ) < (i.factorial : ℚ):=by exact_mod_cast Nat.factorial_pos i
 have h2 : (0 : ℚ) < ((x+y+(i : ℤ)-1).toNat.factorial : ℚ):=by
   exact_mod_cast Nat.factorial_pos _
 have h3 : (0 : ℚ) < rsQ (2*x+y+2*(i : ℤ)) i:=by
   cases i with
   | zero=>simp[rsQ]
   | succ k=>exact risingQ_pos (by omega) _
 have h4 : (0 : ℚ) < rsQ (x+2*y+2*(i : ℤ)) i:=by
   cases i with
   | zero=>simp[rsQ]
   | succ k=>exact risingQ_pos (by omega) _
 have h5 : (0 : ℚ) < ((x+2*(i : ℤ)).toNat.factorial : ℚ):=by
   exact_mod_cast Nat.factorial_pos _
 have h6 : (0 : ℚ) < ((y+2*(i : ℤ)).toNat.factorial : ℚ):=by
   exact_mod_cast Nat.factorial_pos _
 positivity
lemma kratFormula_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) (n : ℕ) :
   0 < kFm n x y:=by
 unfold kFm
 by_cases hn : n=0
 . simp[hn]
 . have hnot : ¬ (x < 0 ∨ y < 0):=by omega
   simp only[hn,hnot,↓reduceIte]
   exact Finset.prod_pos fun i _=>kratTerm_pos hx hy hxy i
lemma kratMat_det_of_neg {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hneg : x < 0 ∨ y < 0) :
   (kMt n x y).det=0:=by
 rcases hneg with hx | hy
 . refine Matrix.det_eq_zero_of_row_eq_zero ⟨0,by omega⟩ fun j=>?_
   simp only[kMt,Matrix.of_apply,invFact]
   have hlt : x+2*((0 : ℕ) : ℤ)-(j.1 : ℤ) < 0:=by push_cast;omega
   simp only[hlt,↓reduceIte,mul_zero,zero_mul]
 . refine Matrix.det_eq_zero_of_column_eq_zero ⟨0,by omega⟩ fun i=>?_
   simp only[kMt,Matrix.of_apply,invFact]
   have hlt : y+2*((0 : ℕ) : ℤ)-(i.1 : ℤ) < 0:=by push_cast;omega
   simp only[hlt,↓reduceIte,mul_zero]
lemma kratMat_submatrix_mid (n : ℕ) (x y : ℤ) :
   (kMt (n+2) x y).submatrix mIx mIx=kMt n (x+1) (y+1):=by
 ext i j
 simp only[Matrix.submatrix_apply,kMt,Matrix.of_apply,mIx,Fin.val_succ,Fin.val_castSucc]
 have h1 : x+y+((i.1+1 : ℕ) : ℤ)+((j.1+1 : ℕ) : ℤ)-1 =(x+1)+(y+1)+(i.1 : ℤ)+(j.1 : ℤ)-1:=by push_cast;ring
 have h2 : x+2*((i.1+1 : ℕ) : ℤ)-((j.1+1 : ℕ) : ℤ) =(x+1)+2*(i.1 : ℤ)-(j.1 : ℤ):=by push_cast;ring
 have h3 : y+2*((j.1+1 : ℕ) : ℤ)-((i.1+1 : ℕ) : ℤ) =(y+1)+2*(j.1 : ℤ)-(i.1 : ℤ):=by push_cast;ring
 rw[h1,h2,h3]
lemma kratMat_submatrix_dropFirst_dropFirst (n : ℕ) (x y : ℤ) :
   (kMt (n+2) x y).submatrix dFt dFt=kMt (n+1) (x+1) (y+1):=by
 ext i j
 simp only[Matrix.submatrix_apply,kMt,Matrix.of_apply,dFt,Fin.val_succ]
 have h1 : x+y+((i.1+1 : ℕ) : ℤ)+((j.1+1 : ℕ) : ℤ)-1 =(x+1)+(y+1)+(i.1 : ℤ)+(j.1 : ℤ)-1:=by push_cast;ring
 have h2 : x+2*((i.1+1 : ℕ) : ℤ)-((j.1+1 : ℕ) : ℤ) =(x+1)+2*(i.1 : ℤ)-(j.1 : ℤ):=by push_cast;ring
 have h3 : y+2*((j.1+1 : ℕ) : ℤ)-((i.1+1 : ℕ) : ℤ) =(y+1)+2*(j.1 : ℤ)-(i.1 : ℤ):=by push_cast;ring
 rw[h1,h2,h3]
lemma kratMat_submatrix_dropLast_dropLast (n : ℕ) (x y : ℤ) :
   (kMt (n+2) x y).submatrix dLt dLt=kMt (n+1) x y:=by
 ext i j
 simp only[Matrix.submatrix_apply,kMt,Matrix.of_apply,dLt,Fin.val_castSucc]
lemma kratMat_submatrix_dropFirst_dropLast (n : ℕ) (x y : ℤ) :
   (kMt (n+2) x y).submatrix dFt dLt=kMt (n+1) (x+2) (y-1):=by
 ext i j
 simp only[Matrix.submatrix_apply,kMt,Matrix.of_apply,dFt,dLt,Fin.val_succ,Fin.val_castSucc]
 have h1 : x+y+((i.1+1 : ℕ) : ℤ)+(j.1 : ℤ)-1 =(x+2)+(y-1)+(i.1 : ℤ)+(j.1 : ℤ)-1:=by push_cast;ring
 have h2 : x+2*((i.1+1 : ℕ) : ℤ)-(j.1 : ℤ) =(x+2)+2*(i.1 : ℤ)-(j.1 : ℤ):=by push_cast;ring
 have h3 : y+2*(j.1 : ℤ)-((i.1+1 : ℕ) : ℤ) =(y-1)+2*(j.1 : ℤ)-(i.1 : ℤ):=by push_cast;ring
 rw[h1,h2,h3]
lemma kratMat_submatrix_dropLast_dropFirst (n : ℕ) (x y : ℤ) :
   (kMt (n+2) x y).submatrix dLt dFt=kMt (n+1) (x-1) (y+2):=by
 ext i j
 simp only[Matrix.submatrix_apply,kMt,Matrix.of_apply,dFt,dLt,Fin.val_succ,Fin.val_castSucc]
 have h1 : x+y+(i.1 : ℤ)+((j.1+1 : ℕ) : ℤ)-1 =(x-1)+(y+2)+(i.1 : ℤ)+(j.1 : ℤ)-1:=by push_cast;ring
 have h2 : x+2*(i.1 : ℤ)-((j.1+1 : ℕ) : ℤ) =(x-1)+2*(i.1 : ℤ)-(j.1 : ℤ):=by push_cast;ring
 have h3 : y+2*((j.1+1 : ℕ) : ℤ)-(i.1 : ℤ) =(y+2)+2*(j.1 : ℤ)-(i.1 : ℤ):=by push_cast;ring
 rw[h1,h2,h3]
lemma risingQ_succ_left (a : ℤ) (k : ℕ) :
   rsQ a (k+1)=(a : ℚ)*rsQ (a+1) k:=by
 unfold rsQ;rw[Finset.prod_range_succ'];simp only[Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one];rw[mul_comm];congr 1
 refine Finset.prod_congr rfl fun r _=>?_
 push_cast;ring
lemma tnFs {z : ℤ} (hz : 0 ≤ z) :
   (((z+1).toNat.factorial : ℚ))=((z : ℚ)+1)*((z.toNat.factorial : ℚ)):=by
 have h1 : (z+1).toNat=z.toNat+1:=by omega
 rw[h1,Nat.factorial_succ];push_cast
 have h2 : (z.toNat : ℚ)=(z : ℚ):=by exact_mod_cast Int.toNat_of_nonneg hz
 rw[h2]
lemma kratTerm_ratio {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) (n : ℕ) :
   kTm x y (n+1) / kTm (x+1) (y+1) n =
   ((n : ℚ)+1)*(2*(x : ℚ)+(y : ℚ)+2*(n : ℚ)+2) *((x : ℚ)+2*(y : ℚ)+2*(n : ℚ)+2) /
   (((x : ℚ)+(y : ℚ)+(n : ℚ)+1)*((x : ℚ)+2*(n : ℚ)+2) *((y : ℚ)+2*(n : ℚ)+2)):=by
 unfold kTm
 have hfac_n : ((n+1).factorial : ℚ)=((n : ℚ)+1)*(n.factorial : ℚ):=by
   rw[Nat.factorial_succ];push_cast;ring
 have hfac_xy : (((x+1+(y+1)+(n : ℤ)-1).toNat.factorial : ℚ)) =((x : ℚ)+(y : ℚ)+(n : ℚ)+1)*(((x+y+((n+1 : ℕ) : ℤ)-1).toNat.factorial : ℚ)):=by
   have heq : x+1+(y+1)+(n : ℤ)-1=(x+y+((n+1 : ℕ) : ℤ)-1)+1:=by push_cast;ring
   rw[heq,tnFs (by omega)];push_cast;ring
 have hfac_x : (((x+2*((n+1 : ℕ) : ℤ)).toNat.factorial : ℚ)) =((x : ℚ)+2*(n : ℚ)+2)*(((x+1+2*(n : ℤ)).toNat.factorial : ℚ)):=by
   have heq : x+2*((n+1 : ℕ) : ℤ)=(x+1+2*(n : ℤ))+1:=by push_cast;ring
   rw[heq,tnFs (by omega)];push_cast;ring
 have hfac_y : (((y+2*((n+1 : ℕ) : ℤ)).toNat.factorial : ℚ)) =((y : ℚ)+2*(n : ℚ)+2)*(((y+1+2*(n : ℤ)).toNat.factorial : ℚ)):=by
   have heq : y+2*((n+1 : ℕ) : ℤ)=(y+1+2*(n : ℤ))+1:=by push_cast;ring
   rw[heq,tnFs (by omega)];push_cast;ring
 have hr1 : rsQ (2*x+y+2*((n+1 : ℕ) : ℤ)) (n+1) =(2*(x : ℚ)+(y : ℚ)+2*(n : ℚ)+2)*rsQ (2*(x+1)+(y+1)+2*(n : ℤ)) n:=by
   rw[risingQ_succ_left]
   have h1 : (2*x+y+2*((n+1 : ℕ) : ℤ))+1=2*(x+1)+(y+1)+2*(n : ℤ):=by
     push_cast;ring
   rw[h1];push_cast;ring
 have hr2 : rsQ (x+2*y+2*((n+1 : ℕ) : ℤ)) (n+1) =((x : ℚ)+2*(y : ℚ)+2*(n : ℚ)+2)*rsQ ((x+1)+2*(y+1)+2*(n : ℤ)) n:=by
   rw[risingQ_succ_left]
   have h1 : (x+2*y+2*((n+1 : ℕ) : ℤ))+1=(x+1)+2*(y+1)+2*(n : ℤ):=by
     push_cast;ring
   rw[h1];push_cast;ring
 rw[hfac_n,hfac_xy,hfac_x,hfac_y,hr1,hr2]
 have hpos1 : (n.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos n).ne'
 have hpos2 : (((x+y+((n+1 : ℕ) : ℤ)-1).toNat.factorial : ℚ)) ≠ 0:=by
   exact_mod_cast (Nat.factorial_pos _).ne'
 have hpos3 : (((x+1+2*(n : ℤ)).toNat.factorial : ℚ)) ≠ 0:=by
   exact_mod_cast (Nat.factorial_pos _).ne'
 have hpos4 : (((y+1+2*(n : ℤ)).toNat.factorial : ℚ)) ≠ 0:=by
   exact_mod_cast (Nat.factorial_pos _).ne'
 have hpos5 : rsQ (2*(x+1)+(y+1)+2*(n : ℤ)) n ≠ 0 :=(risingQ_pos (by omega) n).ne'
 have hpos6 : rsQ ((x+1)+2*(y+1)+2*(n : ℤ)) n ≠ 0 :=(risingQ_pos (by omega) n).ne'
 have hpos7 : (x : ℚ)+(y : ℚ)+(n : ℚ)+1 ≠ 0:=by
   have : (0 : ℤ) < x+y+(n : ℤ)+1:=by omega
   exact_mod_cast this.ne'
 have hpos8 : (x : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
   have : (0 : ℤ) < x+2*(n : ℤ)+2:=by omega
   exact_mod_cast this.ne'
 have hpos9 : (y : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
   have : (0 : ℤ) < y+2*(n : ℤ)+2:=by omega
   exact_mod_cast this.ne'
 field_simp[hpos1,hpos2,hpos3,hpos4,hpos5,hpos6,hpos7,hpos8,hpos9]
lemma kratFormula_ratio2 {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) (n : ℕ) :
   (kFm (n+1) (x+2) (y-1)*kFm (n+1) (x-1) (y+2)) /
     (kFm (n+1) (x+1) (y+1)*kFm (n+1) x y) =
   ((x : ℚ)+(y : ℚ))*(x : ℚ)*(y : ℚ) /
     (((x : ℚ)+(y : ℚ)+(n : ℚ)+1)*((x : ℚ)+2*(n : ℚ)+2) *((y : ℚ)+2*(n : ℚ)+2)):=by
 by_cases hx0 : x=0
 . subst hx0
   have h0 : kFm (n+1) (-1) (y+2)=0:=by simp[kFm]
   simp[h0]
 . by_cases hy0 : y=0
   . subst hy0
     have h0 : kFm (n+1) (x+2) (-1)=0:=by simp[kFm]
     simp[h0]
   . have hx1 : 1 ≤ x:=by omega
     have hy1 : 1 ≤ y:=by omega
     induction n with
     | zero =>
       have hnot1 : ¬ (x+2 < 0 ∨ y-1 < 0):=by omega
       have hnot2 : ¬ (x-1 < 0 ∨ y+2 < 0):=by omega
       have hnot3 : ¬ (x+1 < 0 ∨ y+1 < 0):=by omega
       have hnot4 : ¬ (x < 0 ∨ y < 0):=by omega
       simp only[kFm,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,hnot1,hnot2,hnot3,hnot4,kTm,rsQ,Nat.cast_zero,mul_zero,add_zero]
       have hxy1 : ((x+y+1).toNat.factorial : ℚ)=((x : ℚ)+(y : ℚ)+1)*((x+y).toNat.factorial : ℚ):=by
         have:=tnFs (z:=x+y) (by omega);push_cast at this;exact this
       have hxy0 : ((x+y).toNat.factorial : ℚ)=((x : ℚ)+(y : ℚ))*((x+y-1).toNat.factorial : ℚ):=by
         have:=tnFs (z:=x+y-1) (by omega)
         simpa[sub_add_cancel] using this
       have hx2 : ((x+2).toNat.factorial : ℚ)=((x : ℚ)+2)*((x+1).toNat.factorial : ℚ):=by
         have:=tnFs (z:=x+1) (by omega)
         push_cast at this
         rw[show x+1+1=x+2 by ring] at this
         rw[this];ring
       have hx0' : ((x).toNat.factorial : ℚ)=(x : ℚ)*((x-1).toNat.factorial : ℚ):=by
         have:=tnFs (z:=x-1) (by omega)
         simpa[sub_add_cancel] using this
       have hy2 : ((y+2).toNat.factorial : ℚ)=((y : ℚ)+2)*((y+1).toNat.factorial : ℚ):=by
         have:=tnFs (z:=y+1) (by omega)
         push_cast at this
         rw[show y+1+1=y+2 by ring] at this
         rw[this];ring
       have hy0' : ((y).toNat.factorial : ℚ)=(y : ℚ)*((y-1).toNat.factorial : ℚ):=by
         have:=tnFs (z:=y-1) (by omega)
         simpa[sub_add_cancel] using this
       simp only[Finset.prod_range_succ,Finset.prod_range_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,Nat.cast_zero,add_zero,mul_zero]
       have ha : x+2+(y-1)-1=x+y:=by ring
       have hb : x-1+(y+2)-1=x+y:=by ring
       have hc : x+1+(y+1)-1=x+y+1:=by ring
       rw[ha,hb,hc,hxy1,hxy0,hx2,hx0',hy2,hy0']
       have hne1 : ((x+y-1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne2 : ((x+1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne3 : ((x-1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne4 : ((y+1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne5 : ((y-1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne6 : (x : ℚ)+(y : ℚ)+1 ≠ 0:=by
         have : (0 : ℤ) < x+y+1:=by omega
         exact_mod_cast this.ne'
       have hne7 : (x : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < x+2:=by omega
         exact_mod_cast this.ne'
       have hne8 : (y : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < y+2:=by omega
         exact_mod_cast this.ne'
       have hne9 : (x : ℚ) ≠ 0:=by exact_mod_cast hx0
       have hne10 : (y : ℚ) ≠ 0:=by exact_mod_cast hy0
       have hne11 : (x : ℚ)+(y : ℚ) ≠ 0:=by
         have : (0 : ℤ) < x+y:=by omega
         exact_mod_cast this.ne'
       field_simp[hne1,hne2,hne3,hne4,hne5,hne6,hne7,hne8,hne9,hne10,hne11]
     | succ n ih =>
       have hpeel : ∀ (a b : ℤ),0 ≤ a → 0 ≤ b →
           kFm (n+2) a b=kFm (n+1) a b*kTm a b (n+1):=by
         intro a b ha hb
         have hnot : ¬ (a < 0 ∨ b < 0):=by omega
         simp only[kFm,Nat.add_eq_zero_iff,one_ne_zero,OfNat.ofNat_ne_zero,and_false,↓reduceIte,hnot,Finset.prod_range_succ]
       rw[hpeel (x+2) (y-1) (by omega) (by omega),hpeel (x-1) (y+2) (by omega) (by omega),hpeel (x+1) (y+1) (by omega) (by omega),hpeel x y hx hy]
       have hsplit :
           (kFm (n+1) (x+2) (y-1)*kTm (x+2) (y-1) (n+1) *(kFm (n+1) (x-1) (y+2)*kTm (x-1) (y+2) (n+1))) /
           (kFm (n+1) (x+1) (y+1)*kTm (x+1) (y+1) (n+1) *(kFm (n+1) x y*kTm x y (n+1))) =
           ((kFm (n+1) (x+2) (y-1)*kFm (n+1) (x-1) (y+2)) / (kFm (n+1) (x+1) (y+1)*kFm (n+1) x y)) *
           ((kTm (x+2) (y-1) (n+1)*kTm (x-1) (y+2) (n+1)) / (kTm (x+1) (y+1) (n+1)*kTm x y (n+1))):=by ring
       rw[hsplit,ih]
       set m : ℕ := n+1
       have hterm_ratio :
           (kTm (x+2) (y-1) m*kTm (x-1) (y+2) m) /
             (kTm (x+1) (y+1) m*kTm x y m) =
           (((x : ℚ)+(y : ℚ)+(m : ℚ))*((x : ℚ)+2*(m : ℚ))*((y : ℚ)+2*(m : ℚ))) /
           (((x : ℚ)+(y : ℚ)+(m : ℚ)+1)*((x : ℚ)+2*(m : ℚ)+2) *((y : ℚ)+2*(m : ℚ)+2)):=by
         unfold kTm
         have hr1a : 2*(x+2)+(y-1)+2*(m : ℤ)=2*(x+1)+(y+1)+2*(m : ℤ):=by ring
         have hr1b : 2*(x-1)+(y+2)+2*(m : ℤ)=2*x+y+2*(m : ℤ):=by ring
         have hr2a : (x+2)+2*(y-1)+2*(m : ℤ)=x+2*y+2*(m : ℤ):=by ring
         have hr2b : (x-1)+2*(y+2)+2*(m : ℤ)=(x+1)+2*(y+1)+2*(m : ℤ):=by ring
         have ha : x+2+(y-1)+(m : ℤ)-1=x+y+(m : ℤ):=by ring
         have hb : x-1+(y+2)+(m : ℤ)-1=x+y+(m : ℤ):=by ring
         have hc : x+1+(y+1)+(m : ℤ)-1=x+y+(m : ℤ)+1:=by ring
         rw[hr1a,hr1b,hr2a,hr2b,ha,hb,hc]
         have hxy1 : ((x+y+(m : ℤ)+1).toNat.factorial : ℚ) =((x : ℚ)+(y : ℚ)+(m : ℚ)+1)*((x+y+(m : ℤ)).toNat.factorial : ℚ):=by
           have:=tnFs (z:=x+y+(m : ℤ)) (by omega)
           push_cast at this ⊢;exact this
         have hxy0 : ((x+y+(m : ℤ)).toNat.factorial : ℚ) =((x : ℚ)+(y : ℚ)+(m : ℚ))*((x+y+(m : ℤ)-1).toNat.factorial : ℚ):=by
           have:=tnFs (z:=x+y+(m : ℤ)-1) (by omega)
           simpa[sub_add_cancel] using this
         have hx2 : ((x+2+2*(m : ℤ)).toNat.factorial : ℚ) =((x : ℚ)+2*(m : ℚ)+2)*((x+1+2*(m : ℤ)).toNat.factorial : ℚ):=by
           have heq : x+2+2*(m : ℤ)=(x+1+2*(m : ℤ))+1:=by ring
           rw[heq,tnFs (by omega)];push_cast;ring
         have hx0' : ((x+2*(m : ℤ)).toNat.factorial : ℚ) =((x : ℚ)+2*(m : ℚ))*((x-1+2*(m : ℤ)).toNat.factorial : ℚ):=by
           have heq : x+2*(m : ℤ)=(x-1+2*(m : ℤ))+1:=by ring
           rw[heq,tnFs (by omega)];push_cast;ring
         have hy2 : ((y+2+2*(m : ℤ)).toNat.factorial : ℚ) =((y : ℚ)+2*(m : ℚ)+2)*((y+1+2*(m : ℤ)).toNat.factorial : ℚ):=by
           have heq : y+2+2*(m : ℤ)=(y+1+2*(m : ℤ))+1:=by ring
           rw[heq,tnFs (by omega)];push_cast;ring
         have hy0' : ((y+2*(m : ℤ)).toNat.factorial : ℚ) =((y : ℚ)+2*(m : ℚ))*((y-1+2*(m : ℤ)).toNat.factorial : ℚ):=by
           have heq : y+2*(m : ℤ)=(y-1+2*(m : ℤ))+1:=by ring
           rw[heq,tnFs (by omega)];push_cast;ring
         rw[hxy1,hxy0,hx2,hx0',hy2,hy0']
         have hne_m : (m.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos m).ne'
         have hne_r1 : rsQ (2*(x+1)+(y+1)+2*(m : ℤ)) m ≠ 0:=(risingQ_pos (by omega) m).ne'
         have hne_r2 : rsQ (2*x+y+2*(m : ℤ)) m ≠ 0:=(risingQ_pos (by omega) m).ne'
         have hne_r3 : rsQ (x+2*y+2*(m : ℤ)) m ≠ 0:=(risingQ_pos (by omega) m).ne'
         have hne_r4 : rsQ ((x+1)+2*(y+1)+2*(m : ℤ)) m ≠ 0:=(risingQ_pos (by omega) m).ne'
         have hne_f1 : ((x+y+(m : ℤ)-1).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne_f2 : ((x+1+2*(m : ℤ)).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne_f3 : ((x-1+2*(m : ℤ)).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne_f4 : ((y+1+2*(m : ℤ)).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne_f5 : ((y-1+2*(m : ℤ)).toNat.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
         have hne_p1 : (x : ℚ)+(y : ℚ)+(m : ℚ) ≠ 0:=by
           have : (0 : ℤ) < x+y+(m : ℤ):=by omega
           exact_mod_cast this.ne'
         have hne_p2 : (x : ℚ)+(y : ℚ)+(m : ℚ)+1 ≠ 0:=by
           have : (0 : ℤ) < x+y+(m : ℤ)+1:=by omega
           exact_mod_cast this.ne'
         have hne_p3 : (x : ℚ)+2*(m : ℚ) ≠ 0:=by
           have : (0 : ℤ) < x+2*(m : ℤ):=by omega
           exact_mod_cast this.ne'
         have hne_p4 : (x : ℚ)+2*(m : ℚ)+2 ≠ 0:=by
           have : (0 : ℤ) < x+2*(m : ℤ)+2:=by omega
           exact_mod_cast this.ne'
         have hne_p5 : (y : ℚ)+2*(m : ℚ) ≠ 0:=by
           have : (0 : ℤ) < y+2*(m : ℤ):=by omega
           exact_mod_cast this.ne'
         have hne_p6 : (y : ℚ)+2*(m : ℚ)+2 ≠ 0:=by
           have : (0 : ℤ) < y+2*(m : ℤ)+2:=by omega
           exact_mod_cast this.ne'
         field_simp[hne_m,hne_r1,hne_r2,hne_r3,hne_r4,hne_f1,hne_f2,hne_f3,hne_f4,hne_f5,hne_p1,hne_p2,hne_p3,hne_p4,hne_p5,hne_p6]
       rw[hterm_ratio]
       have hne_a : (x : ℚ)+(y : ℚ)+(n : ℚ)+1 ≠ 0:=by
         have : (0 : ℤ) < x+y+(n : ℤ)+1:=by omega
         exact_mod_cast this.ne'
       have hne_b : (x : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < x+2*(n : ℤ)+2:=by omega
         exact_mod_cast this.ne'
       have hne_c : (y : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < y+2*(n : ℤ)+2:=by omega
         exact_mod_cast this.ne'
       have hne_d : (x : ℚ)+(y : ℚ)+((n+1 : ℕ) : ℚ)+1 ≠ 0:=by
         have : (0 : ℤ) < x+y+((n+1 : ℕ) : ℤ)+1:=by omega
         exact_mod_cast this.ne'
       have hne_e : (x : ℚ)+2*((n+1 : ℕ) : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < x+2*((n+1 : ℕ) : ℤ)+2:=by omega
         exact_mod_cast this.ne'
       have hne_f : (y : ℚ)+2*((n+1 : ℕ) : ℚ)+2 ≠ 0:=by
         have : (0 : ℤ) < y+2*((n+1 : ℕ) : ℤ)+2:=by omega
         exact_mod_cast this.ne'
       have hm_cast : (m : ℚ)=(n : ℚ)+1:=by simp[m]
       rw[hm_cast];field_simp[hne_a,hne_b,hne_c,hne_d,hne_e,hne_f];ring
lemma kratFormula_dodgson {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) (n : ℕ) :
   kFm (n+2) x y*kFm n (x+1) (y+1) =
   kFm (n+1) (x+1) (y+1)*kFm (n+1) x y -
   kFm (n+1) (x+2) (y-1)*kFm (n+1) (x-1) (y+2):=by
 have hden_ne : kFm (n+1) (x+1) (y+1)*kFm (n+1) x y ≠ 0 :=mul_ne_zero (kratFormula_pos (by omega) (by omega) (by omega) (n+1)).ne'
     (kratFormula_pos hx hy hxy (n+1)).ne'
 have hr1 : (kFm (n+2) x y*kFm n (x+1) (y+1)) /
     (kFm (n+1) (x+1) (y+1)*kFm (n+1) x y) =
     kTm x y (n+1) / kTm (x+1) (y+1) n:=by
   have hnot1 : ¬ (x < 0 ∨ y < 0):=by omega
   have hnot2 : ¬ (x+1 < 0 ∨ y+1 < 0):=by omega
   have hf1 : kFm (n+2) x y=kFm (n+1) x y*kTm x y (n+1):=by
     simp[kFm,hnot1,Finset.prod_range_succ]
   have hf2 : kFm (n+1) (x+1) (y+1)=kFm n (x+1) (y+1)*kTm (x+1) (y+1) n:=by
     by_cases hn0 : n=0
     . subst hn0;simp[kFm,hnot2]
     . simp[kFm,hnot2,hn0,Finset.prod_range_succ]
   rw[hf1,hf2]
   have h1 : kFm (n+1) x y ≠ 0:=(kratFormula_pos hx hy hxy (n+1)).ne'
   have h2 : kFm n (x+1) (y+1) ≠ 0:=(kratFormula_pos (by omega) (by omega) (by omega) n).ne'
   have h3 : kTm (x+1) (y+1) n ≠ 0:=(kratTerm_pos (by omega) (by omega) (by omega) n).ne'
   field_simp[h1,h2,h3]
 have hsum : (kFm (n+2) x y*kFm n (x+1) (y+1)) /
       (kFm (n+1) (x+1) (y+1)*kFm (n+1) x y) +
     (kFm (n+1) (x+2) (y-1)*kFm (n+1) (x-1) (y+2)) /
       (kFm (n+1) (x+1) (y+1)*kFm (n+1) x y)=1:=by
   rw[hr1,kratTerm_ratio hx hy hxy n,kratFormula_ratio2 hx hy hxy n]
   have hne1 : (x : ℚ)+(y : ℚ)+(n : ℚ)+1 ≠ 0:=by
     have : (0 : ℤ) < x+y+(n : ℤ)+1:=by omega
     exact_mod_cast this.ne'
   have hne2 : (x : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
     have : (0 : ℤ) < x+2*(n : ℤ)+2:=by omega
     exact_mod_cast this.ne'
   have hne3 : (y : ℚ)+2*(n : ℚ)+2 ≠ 0:=by
     have : (0 : ℤ) < y+2*(n : ℤ)+2:=by omega
     exact_mod_cast this.ne'
   field_simp[hne1,hne2,hne3];ring
 rw[← add_div,div_eq_one_iff_eq hden_ne] at hsum;linarith
theorem det_kratMat_eq_kratFormula :
   ∀ (n : ℕ) (x y : ℤ),1 ≤ x+y → (kMt n x y).det=kFm n x y:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro x y hxy
   match n with
   | 0=>simp[kFm]
   | 1 =>
     by_cases hneg : x < 0 ∨ y < 0
     . rw[kratMat_det_of_neg le_rfl hneg];simp[kFm,hneg]
     . simp only[kMt,Matrix.det_fin_one,Matrix.of_apply,Fin.val_zero,Nat.cast_zero,add_zero,mul_zero,sub_zero,invFact,kFm,one_ne_zero,hneg,↓reduceIte,Finset.prod_range_one,kTm,rsQ,Finset.prod_range_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one]
       have hx : ¬ x < 0:=fun h=>hneg (Or.inl h)
       have hy : ¬ y < 0:=fun h=>hneg (Or.inr h)
       simp only[hx,hy,↓reduceIte];ring
   | m+2 =>
     by_cases hneg : x < 0 ∨ y < 0
     . rw[kratMat_det_of_neg (by omega) hneg];simp[kFm,hneg]
     . have hx : 0 ≤ x:=by omega
       have hy : 0 ≤ y:=by omega
       have hdj:=desnanot_jacobi (kMt (m+2) x y)
       rw[kratMat_submatrix_mid,kratMat_submatrix_dropFirst_dropFirst,kratMat_submatrix_dropLast_dropLast,kratMat_submatrix_dropLast_dropFirst,kratMat_submatrix_dropFirst_dropLast] at hdj;rw[ih m (by omega) (x+1) (y+1) (by omega),ih (m+1) (by omega) (x+1) (y+1) (by omega),ih (m+1) (by omega) x y hxy,ih (m+1) (by omega) (x-1) (y+2) (by omega),ih (m+1) (by omega) (x+2) (y-1) (by omega)] at hdj
       have hform:=kratFormula_dodgson hx hy hxy m
       have hmid_ne : kFm m (x+1) (y+1) ≠ 0 :=(kratFormula_pos (by omega) (by omega) (by omega) m).ne'
       have hmul_eq : (kMt (m+2) x y).det*kFm m (x+1) (y+1) =kFm (m+2) x y*kFm m (x+1) (y+1):=by
         linarith [hdj,hform]
       exact mul_right_cancel₀ hmid_ne hmul_eq
def wMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=Matrix.of fun i j =>
   (if j.1 ≤ 2*i.1 then (Nat.choose (i.1+j.1+1) (2*i.1-j.1) : ℤ) else 0) +
   (if j.1+1 ≤ 2*i.1 then (Nat.choose (i.1+j.1) (2*i.1-j.1-1) : ℤ) else 0)
lemma wMat_eq_scale_kratMat (n : ℕ) (i j : Fin n) :
   ((wMat n i j : ℤ) : ℚ)=(3*(i.1 : ℚ)+1)*kMt n 0 1 i j:=by
 simp only[wMat,kMt,Matrix.of_apply,invFact]
 have ha : (0 : ℤ)+1+(i.1 : ℤ)+(j.1 : ℤ)-1=((i.1+j.1 : ℕ) : ℤ):=by push_cast;ring
 rw[ha,Int.toNat_natCast]
 by_cases h1 : j.1 ≤ 2*i.1
 . by_cases h2 : i.1 ≤ 2*j.1+1
   . have hnot1 : ¬ (0+2*(i.1 : ℤ)-(j.1 : ℤ) < 0):=by omega
     have hnot2 : ¬ (1+2*(j.1 : ℤ)-(i.1 : ℤ) < 0):=by omega
     have ht1 : (0+2*(i.1 : ℤ)-(j.1 : ℤ)).toNat=2*i.1-j.1:=by omega
     have ht2 : (1+2*(j.1 : ℤ)-(i.1 : ℤ)).toNat=2*j.1+1-i.1:=by omega
     simp only[h1,hnot1,hnot2,↓reduceIte,ht1,ht2]
     have hchoose1 : (Nat.choose (i.1+j.1+1) (2*i.1-j.1) : ℚ) =((i.1+j.1+1).factorial : ℚ) /
           (((2*i.1-j.1).factorial : ℚ)*((2*j.1+1-i.1).factorial : ℚ)):=by
       have hle : 2*i.1-j.1 ≤ i.1+j.1+1:=by omega
       have hsub : i.1+j.1+1-(2*i.1-j.1)=2*j.1+1-i.1:=by omega
       rw[Nat.choose_eq_factorial_div_factorial hle,Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle) (by exact_mod_cast (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'),hsub];push_cast;rfl
     by_cases h3 : j.1+1 ≤ 2*i.1
     . simp only[h3,↓reduceIte]
       have hchoose2 : (Nat.choose (i.1+j.1) (2*i.1-j.1-1) : ℚ) =((i.1+j.1).factorial : ℚ) /
             (((2*i.1-j.1-1).factorial : ℚ)*((2*j.1+1-i.1).factorial : ℚ)):=by
         have hle : 2*i.1-j.1-1 ≤ i.1+j.1:=by omega
         have hsub : i.1+j.1-(2*i.1-j.1-1)=2*j.1+1-i.1:=by omega
         rw[Nat.choose_eq_factorial_div_factorial hle,Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle) (by exact_mod_cast (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'),hsub];push_cast;rfl
       push_cast;rw[hchoose1,hchoose2]
       have hf1 : ((i.1+j.1+1).factorial : ℚ) =((i.1 : ℚ)+(j.1 : ℚ)+1)*((i.1+j.1).factorial : ℚ):=by
         rw[Nat.factorial_succ];push_cast;ring
       have hf2 : ((2*i.1-j.1).factorial : ℚ) =(2*(i.1 : ℚ)-(j.1 : ℚ))*((2*i.1-j.1-1).factorial : ℚ):=by
         have heq : 2*i.1-j.1=(2*i.1-j.1-1)+1:=by omega
         conv_lhs=>rw[heq,Nat.factorial_succ]
         push_cast
         have hsub : ((2*i.1-j.1-1 : ℕ) : ℚ)=2*(i.1 : ℚ)-(j.1 : ℚ)-1:=by
           have : (2*i.1-j.1-1)+j.1+1=2*i.1:=by omega
           have hq : ((2*i.1-j.1-1 : ℕ) : ℚ)+(j.1 : ℚ)+1=2*(i.1 : ℚ):=by exact_mod_cast this
           linarith
         rw[hsub];ring
       rw[hf1,hf2]
       have hne1 : ((2*i.1-j.1-1).factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne2 : ((2*j.1+1-i.1).factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne3 : (2*(i.1 : ℚ)-(j.1 : ℚ)) ≠ 0:=by
         have : (0 : ℤ) < 2*(i.1 : ℤ)-(j.1 : ℤ):=by omega
         exact_mod_cast this.ne'
       have hne3' : (i.1 : ℚ)*2-(j.1 : ℚ) ≠ 0:=fun h=>hne3 (by linarith)
       field_simp[hne1,hne2,hne3,hne3'];ring
     ·
       have heq : j.1=2*i.1:=by omega
       simp only[heq];push_cast
       have hsub1 : 2*i.1-2*i.1=0:=by omega
       have hsub2 : 2*(2*i.1)+1-i.1=3*i.1+1:=by omega
       have hadd : i.1+2*i.1=3*i.1:=by omega
       rw[hsub1,hsub2,hadd,Nat.choose_zero_right];rw[if_neg (by omega : ¬ (2*i.1+1 ≤ 2*i.1))]
       have hf : ((3*i.1+1).factorial : ℚ)=(3*(i.1 : ℚ)+1)*((3*i.1).factorial : ℚ):=by
         rw[Nat.factorial_succ];push_cast;ring
       rw[hf]
       have hne1 : ((3*i.1).factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
       have hne2 : (3*(i.1 : ℚ)+1) ≠ 0:=by positivity
       simp only[Nat.factorial_zero,Nat.cast_one,inv_one,mul_one,add_zero];field_simp[hne1,hne2]
   ·
     have hlt : 1+2*(j.1 : ℤ)-(i.1 : ℤ) < 0:=by omega
     have hc1 : Nat.choose (i.1+j.1+1) (2*i.1-j.1)=0 :=Nat.choose_eq_zero_of_lt (by omega)
     have hc2 : Nat.choose (i.1+j.1) (2*i.1-j.1-1)=0 :=Nat.choose_eq_zero_of_lt (by omega)
     simp[hlt,hc1,hc2]
 ·
   have hnot3 : ¬ (j.1+1 ≤ 2*i.1):=by omega
   have hlt : 0+2*(i.1 : ℤ)-(j.1 : ℤ) < 0:=by omega
   simp only[h1,hnot3,hlt,↓reduceIte,add_zero,mul_zero,zero_mul,Int.cast_zero]
lemma det_wMat_ratio (n : ℕ) :
   (wMat (n+1)).det*((∏ r ∈ Finset.range (n+1),(n+1+r : ℕ) : ℕ) : ℤ)^2 =
   (wMat n).det*((∏ r ∈ Finset.range (n+1),(2*n+1+r : ℕ) : ℕ) : ℤ)^2:=by
 suffices hq :
     ((wMat (n+1)).det : ℚ)*((∏ r ∈ Finset.range (n+1),(n+1+r : ℕ) : ℕ) : ℚ)^2 =
     ((wMat n).det : ℚ)*((∏ r ∈ Finset.range (n+1),(2*n+1+r : ℕ) : ℕ) : ℚ)^2 by
   exact_mod_cast hq
 have hdet_w : ∀ m : ℕ,((wMat m).det : ℚ) =(∏ i ∈ Finset.range m,(3*(i : ℚ)+1))*kFm m 0 1:=by
   intro m
   have hmap : ((wMat m).map (Int.castRingHom ℚ)) =Matrix.diagonal (fun i : Fin m=>(3*(i.1 : ℚ)+1))*kMt m 0 1:=by
     ext i j
     simp[Matrix.diagonal_mul,wMat_eq_scale_kratMat]
   have h1 : ((wMat m).det : ℚ)=((wMat m).map (Int.castRingHom ℚ)).det:=by
     rw[show (wMat m).map (Int.castRingHom ℚ)=(Int.castRingHom ℚ).mapMatrix (wMat m) from rfl,← RingHom.map_det];rfl
   rw[h1,hmap,Matrix.det_mul,Matrix.det_diagonal,det_kratMat_eq_kratFormula m 0 1 (by omega)];congr 1
   exact Fin.prod_univ_eq_prod_range (fun i=>(3*(i : ℚ)+1)) m
 rw[hdet_w (n+1),hdet_w n]
 have hnot : ¬ ((0 : ℤ) < 0 ∨ (1 : ℤ) < 0):=by omega
 have hstep : kFm (n+1) 0 1=kFm n 0 1*kTm 0 1 n:=by
   by_cases hn0 : n=0
   . subst hn0;simp[kFm]
   . simp[kFm,hn0,Finset.prod_range_succ]
 rw[hstep,Finset.prod_range_succ]
 suffices h1 :
     (3*(n : ℚ)+1)*kTm 0 1 n *((∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ)))^2 =
     ((∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ)))^2 by
   have hcast1 : ((∏ r ∈ Finset.range (n+1),(n+1+r : ℕ) : ℕ) : ℚ) =∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ):=by push_cast;rfl
   have hcast2 : ((∏ r ∈ Finset.range (n+1),(2*n+1+r : ℕ) : ℕ) : ℚ) =∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ):=by push_cast;rfl
   rw[hcast1,hcast2];linear_combination (∏ i ∈ Finset.range n,(3*(i : ℚ)+1))*kFm n 0 1*h1
 have hprod_fac : ∀ a k : ℕ,(a.factorial : ℚ)*(∏ r ∈ Finset.range k,((a+1+r : ℕ) : ℚ))=((a+k).factorial : ℚ):=by
   intro a k
   induction k with
   | zero=>simp
   | succ k ih =>
     rw[Finset.prod_range_succ,← mul_assoc,ih,← add_assoc,Nat.factorial_succ];push_cast;ring
 have hr1 : rsQ (2*0+1+2*(n : ℤ)) n =∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ):=by
   unfold rsQ
   refine Finset.prod_congr rfl fun r _=>by push_cast;ring
 have hr2 : rsQ (0+2*1+2*(n : ℤ)) n =∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ):=by
   unfold rsQ
   refine Finset.prod_congr rfl fun r _=>by push_cast;ring
 have hris_top1 : ∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ) =(3*(n : ℚ)+1)*∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ):=by
   rw[Finset.prod_range_succ,mul_comm];push_cast;ring
 have hris_top2 : ∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ) =(2*(n : ℚ)+1)*∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ):=by
   rw[Finset.prod_range_succ'];simp only[add_zero];rw[mul_comm];congr 1
   . push_cast;ring
   . refine Finset.prod_congr rfl fun r _=>by push_cast;ring
 have hbot : (n.factorial : ℚ)*(∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ)) =((2*n+1).factorial : ℚ):=by
   simpa[two_mul,add_assoc] using hprod_fac n (n+1)
 have hfac_2n1 : ((2*n+1).factorial : ℚ)=(2*(n : ℚ)+1)*((2*n).factorial : ℚ):=by
   rw[Nat.factorial_succ];push_cast;ring
 unfold kTm
 have h01 : ((0 : ℤ)+1+(n : ℤ)-1).toNat=n:=by omega
 have h02 : ((0 : ℤ)+2*(n : ℤ)).toNat=2*n:=by omega
 have h03 : ((1 : ℤ)+2*(n : ℤ)).toNat=2*n+1:=by omega
 rw[h01,h02,h03,hr1,hr2]
 have hne1 : ((2*n).factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
 have hne2 : (2*(n : ℚ)+1) ≠ 0:=by positivity
 have hne3 : (n.factorial : ℚ) ≠ 0:=by exact_mod_cast (Nat.factorial_pos _).ne'
 rw[hfac_2n1]
 have hbot_sq : (n.factorial : ℚ)^2*(∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ))^2 =((2*(n : ℚ)+1)*((2*n).factorial : ℚ))^2:=by
   rw[← mul_pow,hbot,hfac_2n1]
 have htop_sq : (∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ))^2 =(3*(n : ℚ)+1)*(2*(n : ℚ)+1) *(∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ)) *(∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ)):=by
   calc (∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ))^2
       = (∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ)) *(∏ r ∈ Finset.range (n+1),((2*n+1+r : ℕ) : ℚ)):=sq _
     _=((3*(n : ℚ)+1)*∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ)) *
         ((2*(n : ℚ)+1)*∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ)) :=
         congrArg₂ (· * ·) hris_top1 hris_top2
     _=_:=by ring
 rw[htop_sq]
 have hlhs : (3*(n : ℚ)+1) *((n.factorial : ℚ)*(n.factorial : ℚ) *(∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ)) *(∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ)) / (((2*n).factorial : ℚ)*((2*(n : ℚ)+1)*((2*n).factorial : ℚ)))) *(∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ))^2 =(3*(n : ℚ)+1)*(∏ r ∈ Finset.range n,((2*n+1+r : ℕ) : ℚ)) *(∏ r ∈ Finset.range n,((2*n+2+r : ℕ) : ℚ)) *((n.factorial : ℚ)^2*(∏ r ∈ Finset.range (n+1),((n+1+r : ℕ) : ℚ))^2) /
       (((2*n).factorial : ℚ)*((2*(n : ℚ)+1)*((2*n).factorial : ℚ))):=by ring
 rw[hlhs,hbot_sq];field_simp[hne1,hne2]
end R2H3Part4
namespace CountTSSCPP
open OMA.S_mo_256498
theorem empty : Nat.card (SelfComplementary (2*0))=1:=by
 rw[Nat.card_eq_one_iff_unique]
 constructor
 . constructor
   intro a b
   apply Subtype.ext
   apply Subtype.ext
   ext p
   exact Fin.elim0 p.val.1
 . exact ⟨⟨⟨∅,by simp⟩,fun p=>Fin.elim0 p.val.1⟩⟩
theorem square (n : ℕ) :
   (Nat.card (SelfComplementary (2*n)) : ℤ)^2=(R2H3Part4.wMat n).det:=by
 cases n with
 | zero=>rw[empty,Nat.cast_one,one_pow,Matrix.det_isEmpty]
 | succ n =>
   rw[ordinary];exact OMA.Proof_mo_256498_R2_H3.bsum_sq_eq_det_wMat (n+1) (by omega)
theorem adjacent (n : ℕ) :
   Nat.card (SelfComplementary (2*(n+1)))*(n+1).ascFactorial (n+1) =
   Nat.card (SelfComplementary (2*n))*(2*n+1).ascFactorial (n+1):=by
 rw[Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
 apply Int.ofNat_inj.mp
 rw[Nat.cast_mul,Nat.cast_mul]
 apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
 rw[mul_pow,mul_pow,square,square];exact R2H3Part4.det_wMat_ratio n
lemma move (n : ℕ) :
   (∏ k ∈ range (n+1),(n+1+k).factorial) =(n+1).ascFactorial (n+1)*((∏ k ∈ range n,(n+k).factorial)*(2*n).factorial):=by
 rw[Nat.ascFactorial_eq_prod_range,show 2*n=n+n by omega,
   ← prod_range_succ (fun k=>(n+k).factorial) n,← prod_mul_distrib]
 exact prod_congr rfl fun k _=>by
   rw[show n+1+k=n+k+1 by omega,Nat.factorial_succ]
theorem formula (n : ℕ) :
   Nat.card (SelfComplementary (2*n))*(∏ k ∈ range n,(n+k).factorial) =∏ k ∈ range n,(3*k+1).factorial:=by
 induction n with
 | zero=>rw[empty];simp
 | succ n ih =>
   rw[move,← mul_assoc,adjacent,prod_range_succ (fun k=>(3*k+1).factorial) n,← ih]
   have last : (2*n).factorial*(2*n+1).ascFactorial (n+1)=(3*n+1).factorial:=by
     rw[Nat.factorial_mul_ascFactorial,show 2*n+(n+1)=3*n+1 by omega]
   rw[← last];ac_rfl
end CountTSSCPP
namespace OMA.Proof_mo_256498_R3_H2
open OMA.S_mo_256498 Polynomial Finset BigOperators
open scoped Classical
section QuantumCorr
open Function
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma quantum (m : ℕ) : orbitEnumerator m=(
 let Slice (m : ℕ):=Fin m → ℕ
 let channels (m B : ℕ) : Finset (Slice m) :=(Fintype.piFinset fun _ : Fin m=>range (B+1)).filter StrictAnti
 let starts (m : ℕ) : Finset (Slice m) :=(channels m (m+m)).filter fun x=>∀ i,x i ≤ m → x i=m-i.val
 let gaussian : ℕ → ℕ → ℤ[X] :=Nat.rec (motive:=fun _=>ℕ → ℤ[X]) (fun j=>if j=0 then 1 else 0)
     (fun _ p j=>Nat.casesOn j 1 (fun k=>X^(k+1)*p (k+1)+p k))
 let stair (j : ℕ):=∑ k ∈ range j,(k+1)
 let kernel (m x d : ℕ) : ℤ[X] :=
   if x ≤ m then (if x=d then 1 else 0)
   else if d ≤ m then 0
   else X^(d-m+stair (x-m-1))*gaussian (d-m-1) (x-m-1)
 let qpSum (m : ℕ) : ℤ[X] :=∑ x ∈ starts m,∑ d ∈ channels m (m+m),(Matrix.of fun i j=>kernel m (x i) (d j)).det
 qpSum m):=by
 let cell {m : ℕ} (i t : Fin m) (r : ℕ) (hb : i.val+r+t.val < m) : Orbit m :=⟨(i,⟨i.val+r,by omega⟩,⟨i.val+r+t.val,hb⟩),by
     constructor <;> simp only[Fin.le_def] <;> omega⟩
 let seen {m : ℕ} (P : PlanePartition m) (i t : Fin m) (r : ℕ) : Prop :=∃ hb : i.val+r+t.val < m,cell i t r hb ∈ P.val
 have earlier {m : ℕ} {P : PlanePartition m} {i t i' t' : Fin m}
     {r r' : ℕ} (h : seen P i t r)
     (h1 : i' ≤ i) (h2 : i'.val+r' ≤ i.val+r)
     (h3 : i'.val+r'+t'.val ≤ i.val+r+t.val) : seen P i' t' r':=by
   obtain ⟨hb,hc⟩ := h
   exact ⟨h3.trans_lt hb,P.property _ hc _ h1 h2 h3⟩
 have finiteRow {m : ℕ} (P : PlanePartition m) (i t : Fin m) :
     ∃ r,¬ seen P i t r:=by
   refine ⟨m,?_⟩
   rintro ⟨hb,_⟩
   omega
 let height {m : ℕ} (P : PlanePartition m) (i t : Fin m) : ℕ :=Nat.find (finiteRow P i t)
 have below {m : ℕ} {P : PlanePartition m} {i t : Fin m} {r : ℕ} :
     r < height P i t ↔ seen P i t r:=by
   constructor
   . intro h
     exact of_not_not (Nat.find_min (finiteRow P i t) h)
   . intro hr
     by_contra! h
     apply Nat.find_spec (finiteRow P i t)
     exact earlier hr le_rfl (Nat.add_le_add_left h _) (by change i.val+height P i t+t.val ≤ _;omega)
 let Paths (m : ℕ) :=
   {h : Fin m → Fin m → ℕ //
    (∀ i t,0 < h i t → i.val+h i t+t.val ≤ m) ∧
    (∀ i j t,i ≤ j → 0 < h j t → j.val+h j t ≤ i.val+h i t) ∧
    (∀ i s t,s ≤ t → h i t ≤ h i s ∧ h i s+s.val ≤ h i t+t.val)}
 let pack {m : ℕ} (P : PlanePartition m) : Paths m:=by
   refine ⟨height P,?_,?_,?_⟩
   . intro i t hp
     obtain ⟨hb,_⟩ := below.mp (show height P i t-1 < height P i t by omega)
     omega
   . intro i j t hij hp
     have hb:=below.mp (show height P j t-1 < height P j t by omega)
     have e : j.val+(height P j t-1)-i.val < height P i t:=by
       exact below.mpr (earlier hb hij (by omega) (by omega))
     omega
   . intro i s t hst
     constructor
     . by_contra! h
       exact (lt_irrefl _) (below.mpr (earlier (below.mp h) (le_refl i) le_rfl (show i.val+height P i s+s.val ≤ _ by omega)))
     . by_contra! h
       have hb:=below.mp (show height P i t+(t.val-s.val) < height P i s by omega)
       have e : height P i t < height P i t :=below.mpr (earlier hb le_rfl (by omega) (by omega))
       exact (lt_irrefl _) e
 let gap {m : ℕ} (p : Orbit m) : Fin m :=⟨p.val.2.2.val-p.val.2.1.val,by omega⟩
 let place {m : ℕ} (p : Orbit m) : ℕ :=p.val.2.1.val-p.val.1.val
 have recoverCell {m : ℕ} (p : Orbit m) :
     ∃ hb,cell p.val.1 (gap p) (place p) hb=p:=by
   have h1:=p.property.1
   have h2:=p.property.2
   refine ⟨by simp only[gap,place];omega,?_⟩
   apply Subtype.ext
   refine Prod.ext rfl ?_
   apply Prod.ext <;> apply Fin.ext <;> simp only[cell,gap,place] <;> omega
 have cellCoords {m : ℕ} (i t : Fin m) (r : ℕ) (hb : i.val+r+t.val < m) :
     gap (cell i t r hb)=t ∧ place (cell i t r hb)=r:=by
   constructor
   . apply Fin.ext;simp only[gap,cell];omega
   . simp only[place,cell];omega
 let unpack {m : ℕ} (h : Paths m) : PlanePartition m:=by
   refine ⟨univ.filter (fun p : Orbit m=>place p < h.val p.val.1 (gap p)),?_⟩
   intro p hp q h1 h2 h3
   have he:=(mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univ _,?_⟩
   have hl:=h.property.2.1 _ _ (gap p) h1 (by omega)
   have ep : p.val.1.val+place p=p.val.2.1.val:=Nat.add_sub_of_le p.property.1
   have eq : q.val.1.val+place q=q.val.2.1.val:=Nat.add_sub_of_le q.property.1
   have sp : p.val.2.1.val+(gap p).val=p.val.2.2.val:=Nat.add_sub_of_le p.property.2
   have sq : q.val.2.1.val+(gap q).val=q.val.2.2.val:=Nat.add_sub_of_le q.property.2
   rcases le_total (gap q) (gap p) with hs | hs
   . have:=(h.property.2.2 q.val.1 _ _ hs).1
     omega
   . have:=(h.property.2.2 q.val.1 _ _ hs).2
     omega
 have unpack_mem {m : ℕ} (h : Paths m) (p : Orbit m) :
     p ∈ (unpack h).val ↔ place p < h.val p.val.1 (gap p):=by
   simp[unpack]
 have pack_mem {m : ℕ} (P : PlanePartition m) (p : Orbit m) :
     place p < (pack P).val p.val.1 (gap p) ↔ p ∈ P.val:=by
   change place p < height P p.val.1 (gap p) ↔ _
   obtain ⟨hb,he⟩ := recoverCell p
   rw[below]
   constructor
   . rintro ⟨_,hc⟩
     rwa [he] at hc
   . intro hp
     exact ⟨hb,he.symm ▸ hp⟩
 let pathsEquiv (m : ℕ) : PlanePartition m ≃ Paths m:={
   toFun:=pack
   invFun:=unpack
   left_inv:=by
     intro P
     apply Subtype.ext
     exact Finset.ext (fun p=>(unpack_mem (pack P) p).trans (pack_mem P p))
   right_inv:=by
     intro h
     apply Subtype.ext
     funext i t
     change height (unpack h) i t=h.val i t
     have e {a b : ℕ} (hf : ∀ r,r < a ↔ r < b) : a=b:=by
       have h1:=hf a
       have h2:=hf b
       omega
     apply e
     intro r
     rw[below]
     constructor
     . rintro ⟨hb,hc⟩
       obtain ⟨ht,hr⟩ := cellCoords i t r hb
       rw[unpack_mem,ht,hr] at hc;exact hc
     . intro hr
       have hb : i.val+r+t.val < m:=by
         have:=h.property.1 i t (by omega)
         omega
       obtain ⟨ht,he⟩ := cellCoords i t r hb
       refine ⟨hb,?_⟩
       rw[unpack_mem,ht,he]
       exact hr }
 have area {m : ℕ} (P : PlanePartition m) :
     P.val.card=∑ i : Fin m,∑ t : Fin m,(pack P).val i t:=by
   let split:=fun p : Orbit m=>(p.val.1,gap p)
   have hm : Set.MapsTo split (↑P.val) (↑(univ : Finset (Fin m × Fin m))) :=fun _ _=>mem_univ _
   rw[card_eq_sum_card_fiberwise hm,Fintype.sum_prod_type]
   apply sum_congr rfl
   intro i _
   apply sum_congr rfl
   intro t _
   conv=>rhs;rw[← card_range ((pack P).val i t)]
   apply Finset.card_bij (fun p _=>place p)
   . intro p hp
     obtain ⟨hm,he⟩ := mem_filter.mp hp
     have hv:=(pack_mem P p).mpr hm
     obtain ⟨h1,h2⟩ := Prod.mk.inj (show (p.val.1,gap p)=(i,t) from he)
     rw[h1,h2] at hv;exact mem_range.mpr hv
   . intro p hp q hq e
     have hf : (p.val.1,gap p)=(q.val.1,gap q) :=(mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
     obtain ⟨h1,h2⟩ := Prod.mk.inj hf
     have ha:=p.property.1
     have hb:=p.property.2
     have hc:=q.property.1
     have hd:=q.property.2
     have ho:=congrArg Fin.val h2
     simp only[gap] at ho;unfold place at e
     apply Subtype.ext
     refine Prod.ext h1 ?_
     apply Prod.ext <;> apply Fin.ext <;> omega
   . intro r hr
     have hlt : r < height P i t:=mem_range.mp hr
     obtain ⟨hb,hp⟩ := below.mp hlt
     obtain ⟨h1,h2⟩ := cellCoords i t r hb
     exact ⟨cell i t r hb,mem_filter.mpr ⟨hp,Prod.ext rfl h1⟩,h2⟩
 let choices (b x : ℕ) : Finset ℕ := Icc x (if b < x then x+1 else x)
 have memChoices {b x y : ℕ} :
     y ∈ choices b x ↔ x ≤ y ∧ y ≤ x+1 ∧ (x ≤ b → y=x):=by
   unfold choices;rw[mem_Icc]
   split <;> omega
 let oneTrack : ℕ → ℕ → ℕ → ℕ → ℤ[X] :=Nat.rec (motive:=fun _=>ℕ → ℕ → ℕ → ℤ[X])
     (fun _ x d=>if x=d then 1 else 0)
     (fun _ p b x d=>X^(x-b)*∑ y ∈ choices b x,p (b+1) y d)
 have track0 (b x d : ℕ) : oneTrack 0 b x d=if x=d then 1 else 0:=rfl
 have trackS (r b x d : ℕ) : oneTrack (r+1) b x d =X^(x-b)*∑ y ∈ choices b x,oneTrack r (b+1) y d:=rfl
 let Slice (m : ℕ):=Fin m → ℕ
 let minor {m : ℕ} (r b : ℕ) (x d : Slice m) : ℤ[X] :=(Matrix.of (fun i j=>oneTrack r b (x i) (d j))).det
 let advance {m : ℕ} (b : ℕ) (x : Slice m) : Finset (Slice m) :=(Fintype.piFinset (fun i=>choices b (x i))).filter StrictAnti
 have memAdvance {m b : ℕ} {x y : Slice m} :
     y ∈ advance b x ↔ (∀ i,y i ∈ choices b (x i)) ∧ StrictAnti y:=by
   unfold advance;rw[mem_filter,Fintype.mem_piFinset]
 have collision {m b : ℕ} {x y : Slice m} (hx : StrictAnti x)
     (hc : ∀ i,y i ∈ choices b (x i)) (hy : ¬StrictAnti y) (r : ℕ) (d : Slice m) :
     minor r (b+1) y d=0:=by
   unfold StrictAnti at hy
   push Not at hy
   obtain ⟨i,j,hij,hij'⟩ := hy
   have he : y i=y j:=by
     have hi:=memChoices.mp (hc i)
     have hj:=memChoices.mp (hc j)
     have:=hx hij
     omega
   unfold minor
   apply Matrix.det_zero_of_row_eq hij.ne
   funext k
   simp[he]
 have expandMinor {m : ℕ} (r b : ℕ) (x d : Slice m) (hx : StrictAnti x) :
     minor (r+1) b x d =X^(∑ i,(x i-b))*∑ y ∈ advance b x,minor r (b+1) y d:=by
   let F:=(Matrix.detRowAlternating (n:=Fin m) (R:=ℤ[X])).toMultilinearMap
   let v:=fun (_ : Fin m) (a : ℕ) (j : Fin m)=>oneTrack r (b+1) a (d j)
   let u:=fun i=>choices b (x i)
   have he : minor (r+1) b x d =F (fun i=>(X : ℤ[X])^(x i-b) • ∑ a ∈ u i,v i a):=by
     unfold minor
     change Matrix.det _=Matrix.det (Matrix.of _)
     congr 1
     ext i j : 1
     simp[trackS,Finset.sum_apply,u,v]
   rw[he,F.map_smul_univ,F.map_sum_finset,prod_pow_eq_pow_sum,smul_eq_mul];congr 1;unfold advance;symm
   apply sum_subset (filter_subset _ _)
   intro y hy hn
   exact collision hx (Fintype.mem_piFinset.mp hy) (fun h=>hn (mem_filter.mpr ⟨hy,h⟩)) r d
 have initialMinor {m : ℕ} (b : ℕ) (x d : Slice m)
     (hx : StrictAnti x) (hd : StrictAnti d) :
     minor 0 b x d=if x=d then 1 else 0:=by
   unfold minor
   split
   . rename_i h
     subst d
     have he : Matrix.of (fun i j=>oneTrack 0 b (x i) (x j))=1:=by
       ext i j : 1
       simp[track0,Matrix.one_apply,hx.injective.eq_iff]
     rw[he,Matrix.det_one]
   . rename_i hne
     rw[Matrix.det_apply']
     refine sum_eq_zero fun σ _=>?_
     have hdiff : ∃ i,x (σ i) ≠ d i:=by
       by_contra! h
       have hm : StrictMono σ := by
         intro i j hij
         apply hx.lt_iff_gt.mp
         rw[h,h];exact hd hij
       have hi : (⇑σ)=id:=le_antisymm hm.le_id hm.id_le
       exact hne (funext fun i=>by simpa only [hi,id_eq] using h i)
     obtain ⟨i,hi⟩ := hdiff
     rw[prod_eq_zero (mem_univ i) (by simp[track0,hi]),mul_zero]
 let channels (m B : ℕ) : Finset (Slice m) :=(Fintype.piFinset fun _ : Fin m=>range (B+1)).filter StrictAnti
 have mCh {m B : ℕ} {x : Slice m} :
     x ∈ channels m B ↔ (∀ i,x i ≤ B) ∧ StrictAnti x:=by
   unfold channels;rw[mem_filter,Fintype.mem_piFinset]
   simp
 let minorSum {m : ℕ} (r b : ℕ) (x : Slice m) : ℤ[X] :=∑ d ∈ channels m (b+r),minor r b x d
 have startMinorSum {m : ℕ} (b : ℕ) (x : Slice m) (hx : StrictAnti x) :
     minorSum 0 b x=if (∀ i,x i ≤ b) then 1 else 0:=by
   unfold minorSum;simp only[add_zero]
   trans ∑ d ∈ channels m b,if x=d then (1 : ℤ[X]) else 0
   . exact sum_congr rfl fun d hd=>initialMinor b x d hx (mCh.mp hd).2
   . erw[sum_ite_eq]
     by_cases h : ∀ i,x i ≤ b
     . have hm : x ∈ channels m (b):=mCh.mpr ⟨h,hx⟩
       rw[if_pos hm,if_pos h]
     . have hm : x ∉ channels m (b):=fun e=>h (mCh.mp e).1
       rw[if_neg hm,if_neg h]
 have expandSum {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
     minorSum (r+1) b x =X^(∑ i,(x i-b))*∑ y ∈ advance b x,minorSum r (b+1) y:=by
   unfold minorSum;simp_rw[expandMinor r b x _ hx]
   rw[← mul_sum,sum_comm,show b+(r+1)=b+1+r by omega]
 let Strip (m r : ℕ) :=
   {h : Fin m → ℕ → ℕ //
     (∀ i t,0 < h i t → h i t+t ≤ r) ∧
     (∀ i j t,i < j → 0 < h j t → h j t < h i t) ∧
     (∀ i t,h i (t+1) ≤ h i t ∧ h i t ≤ h i (t+1)+1)}
 have outside {m r : ℕ} (h : Strip m r) (i : Fin m) {t : ℕ}
     (ht : r ≤ t) : h.val i t=0:=by
   by_contra! he
   have:=h.property.1 i t (by omega)
   omega
 let shortCode {m r : ℕ} (h : Strip m r) (i : Fin m) (t : Fin r) :
     Fin (r+1):=⟨h.val i t.val,by
   by_cases hh : 0 < h.val i t.val
   . have:=h.property.1 i t.val hh
     omega
   . omega⟩
 let stripFintype (m r : ℕ) : Fintype (Strip m r) :=Fintype.ofInjective shortCode (by
     intro f g h
     apply Subtype.ext
     funext i t
     by_cases ht : t < r
     . exact congrArg Fin.val (congrFun (congrFun h i) ⟨t,ht⟩)
     . rw[outside f i (by omega : r ≤ t),outside g i (by omega : r ≤ t)])
 let tailStrip {m r : ℕ} (h : Strip m (r+1)) : Strip m r:=by
   refine ⟨fun i t=>h.val i (t+1),?_,?_,fun i t=>h.property.2.2 i (t+1)⟩
   . intro i t hp
     have:=h.property.1 i (t+1) hp
     change h.val i (t+1)+t ≤ r
     omega
   . exact fun i j t=>h.property.2.1 i j (t+1)
 let mass {m r : ℕ} (h : Strip m r) : ℕ :=∑ t ∈ range r,∑ i,h.val i t
 have massStep {m r : ℕ} (h : Strip m (r+1)) :
     mass h=(∑ i,h.val i 0)+mass (tailStrip h):=by
   unfold mass;rw[sum_range_succ',add_comm]
 let begins {m : ℕ} (r b : ℕ) (x : Slice m) : Finset (Strip m r) :=univ.filter fun h=>∀ i,h.val i 0=x i-b
 have memBegins {m r b : ℕ} {x : Slice m} {h : Strip m r} :
     h ∈ begins r b x ↔ ∀ i,h.val i 0=x i-b:=by simp[begins]
 let liftNext {m r : ℕ} (b : ℕ) (x : Slice m) (g : Strip m r) : Slice m :=fun i=>if x i ≤ b then x i else b+1+g.val i 0
 have chop {m r b : ℕ} {x : Slice m} (hx : StrictAnti x)
     (h : Strip m (r+1)) (hh : h ∈ begins (r+1) b x) :
     liftNext b x (tailStrip h) ∈ advance b x ∧
     tailStrip h ∈ begins r (b+1) (liftNext b x (tailStrip h)):=by
   rw[memAdvance,memBegins]
   have hi:=memBegins.mp hh
   refine ⟨⟨?_,?_⟩,?_⟩
   . intro i
     have:=h.property.2.2 i 0
     have hh':=hi i
     rw[memChoices];simp only[liftNext,tailStrip]
     split <;> omega
   . intro i j hij
     have hs:=hx hij
     have ha:=h.property.2.2 i 0
     have hb:=h.property.2.2 j 0
     have hc:=h.property.2.1 i j (0+1) hij
     have hi':=hi i
     have hj':=hi j
     simp only[liftNext,tailStrip]
     by_cases hp : 0 < h.val j (0+1)
     . specialize hc hp
       split_ifs <;> omega
     . split_ifs <;> omega
   . intro i
     have:=h.property.2.2 i 0
     have hi':=hi i
     simp only[liftNext,tailStrip]
     split <;> omega
 let prepend {m r b : ℕ} {x y : Slice m} (hx : StrictAnti x)
     (hy : y ∈ advance b x) (g : Strip m r) (hg : g ∈ begins r (b+1) y) :
     Strip m (r+1):=by
   have hc:=(memAdvance.mp hy).1
   have hv:=memBegins.mp hg
   refine ⟨fun i t=>Nat.casesOn t (x i-b) (g.val i),?_,?_,?_⟩
   . intro i t
     cases t with
     | zero =>
       have:=memChoices.mp (hc i)
       have he:=hv i
       have hb:=g.property.1 i 0
       have hg' : g.val i 0 ≤ r:=by
         by_cases hh : 0 < g.val i 0
         . exact hb hh
         . omega
       change 0 < x i-b → x i-b+0 ≤ r+1
       omega
     | succ t =>
       intro hp
       have:=g.property.1 i t hp
       change g.val i t+(t+1) ≤ r+1
       omega
   . intro i j t hij
     cases t with
     | zero =>
       change 0 < x j-b → x j-b < x i-b
       have:=hx hij
       omega
     | succ t=>exact g.property.2.1 i j t hij
   . intro i t
     cases t with
     | zero =>
       have:=memChoices.mp (hc i)
       have he:=hv i
       change g.val i 0 ≤ x i-b ∧ x i-b ≤ g.val i 0+1
       omega
     | succ t=>exact g.property.2.2 i t
 have unlift {m r b : ℕ} {x y : Slice m} (hy : y ∈ advance b x)
     (g : Strip m r) (hg : g ∈ begins r (b+1) y) :
     liftNext b x g=y:=by
   funext i
   have:=memChoices.mp ((memAdvance.mp hy).1 i)
   have he:=memBegins.mp hg i
   unfold liftNext
   split <;> omega
 have countStep {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
     (∑ h ∈ begins (r+1) b x,(X:ℤ[X])^(mass h)) =
     X^(∑ i,(x i-b))*∑ y ∈ advance b x,∑ g ∈ begins r (b+1) y,X^(mass g):=by
   rw[sum_sigma' (σ := fun _=>Strip m r),mul_sum]
   apply Finset.sum_bij (fun h _=>Sigma.mk (β := fun _ : Slice m=>Strip m r) (liftNext b x (tailStrip h)) (tailStrip h))
   . exact fun h hh=>mem_sigma.mpr (chop hx h hh)
   . intro h hh g hg he
     have ht : tailStrip h=tailStrip g:=congrArg (fun z=>z.2) he
     apply Subtype.ext
     funext i t
     cases t with
     | zero=>exact (memBegins.mp hh i).trans (memBegins.mp hg i).symm
     | succ t=>exact congrArg (fun z : Strip m r=>z.val i t) ht
   . rintro ⟨y,g⟩ h
     obtain ⟨hy,hg⟩ := mem_sigma.mp h
     refine ⟨prepend hx hy g hg,memBegins.mpr (fun i=>rfl),?_⟩
     change Sigma.mk (β := fun _ : Slice m=>Strip m r) (liftNext b x g) g=⟨y,g⟩
     rw[unlift hy g hg]
   . intro h hh
     rw[massStep,pow_add];simp_rw[memBegins.mp hh]
 have countZero {m : ℕ} (b : ℕ) (x : Slice m) :
     (∑ h ∈ begins 0 b x,(X:ℤ[X])^(mass h)) =
     if (∀ i,x i ≤ b) then 1 else 0:=by
   split
   . rename_i hb
     let z : Strip m 0:=⟨fun _ _=>0,by simp⟩
     have hz : begins 0 b x={z}:=by
       ext g
       rw[mem_singleton,memBegins]
       constructor
       . intro _
         apply Subtype.ext
         funext i t
         exact outside g i (Nat.zero_le _)
       . rintro rfl i
         exact (Nat.sub_eq_zero_of_le (hb i)).symm
     simp[hz,mass]
   . rename_i hne
     have he : begins 0 b x = ∅ := by
       apply eq_empty_of_forall_notMem
       intro g hg
       apply hne
       intro i
       have hz:=outside g i (Nat.le_refl 0)
       have:=memBegins.mp hg i
       omega
     rw[he,sum_empty]
 have lindstrom {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
     (∑ h ∈ begins r b x,(X:ℤ[X])^(mass h))=minorSum r b x:=by
   induction r generalizing b x with
   | zero=>rw[countZero,startMinorSum b x hx]
   | succ r ih =>
     rw[countStep r b x hx,expandSum r b x hx];congr 1
     exact sum_congr rfl fun y hy=>ih (b+1) y (memAdvance.mp hy).2
 have spread {m r : ℕ} (h : Strip m r) {i j : Fin m} (t : ℕ)
     (hij : i ≤ j) (hp : 0 < h.val j t) :
     j.val+h.val j t ≤ i.val+h.val i t:=by
   cases m with
   | zero=>exact Fin.elim0 i
   | succ m=>induction j using Fin.induction with
     | zero =>
       have he : i=0:=le_antisymm hij (Fin.zero_le _)
       rw[he]
     | succ j ih =>
       rcases hij.eq_or_lt with he|hl
       . rw[he]
       have h1:=h.property.2.1 j.castSucc j.succ t Fin.castSucc_lt_succ hp
       have hs : j.succ.val=j.castSucc.val+1:=rfl
       have h2:=ih (by omega) (by omega)
       omega
 have spaceTime {m r : ℕ} (h : Strip m r) (i : Fin m) {s t : ℕ} (hst : s ≤ t) :
     h.val i t ≤ h.val i s ∧ h.val i s+s ≤ h.val i t+t:=by
   induction t,hst using Nat.le_induction with
   | base=>exact ⟨le_rfl,le_rfl⟩
   | succ t _ ih =>
     have:=h.property.2.2 i t
     omega
 let stripPaths {m : ℕ} (h : Strip m m) : Paths m:=by
   refine ⟨fun i t=>h.val i t.val,?_,?_,?_⟩
   . intro i t hp
     have hi:=i.isLt
     let z : Fin m:=⟨0,by omega⟩
     change 0 < h.val i t.val at hp
     have hz:=spread h t.val (show z ≤ i from Nat.zero_le _) hp
     have he : z.val=0:=rfl
     have:=h.property.1 z t.val (by omega)
     change i.val+h.val i t.val+t.val ≤ m
     omega
   . exact fun _ _ t hij hp=>spread h t.val hij hp
   . exact fun i _ _ hst=>spaceTime h i hst
 let pathStrip {m : ℕ} (h : Paths m) : Strip m m:=by
   refine ⟨fun i t=>if ht : t < m then h.val i ⟨t,ht⟩ else 0,?_,?_,?_⟩
   . intro i t
     dsimp only
     split
     . rename_i ht
       intro hp
       have : i.val+h.val i ⟨t,ht⟩ + t ≤ m:=h.property.1 i ⟨t,ht⟩ hp
       omega
     . simp
   . intro i j t hij
     dsimp only
     split
     . rename_i ht
       intro hp
       have:=h.property.2.1 i j ⟨t,ht⟩ hij.le hp
       omega
     . simp
   . intro i t
     dsimp only
     by_cases ht : t < m
     . rw[dif_pos ht]
       by_cases ht' : t+1 < m
       . rw[dif_pos ht']
         have h1:=h.property.2.2 i ⟨t,ht⟩ ⟨t+1,ht'⟩ (Nat.le_succ t)
         simp only at h1;omega
       . rw[dif_neg ht']
         by_cases hp : 0 < h.val i ⟨t,ht⟩
         . have : i.val+h.val i ⟨t,ht⟩ + t ≤ m:=h.property.1 i ⟨t,ht⟩ hp
           omega
         . omega
     . rw[dif_neg ht,dif_neg (by omega : ¬ t+1 < m)]
       simp
 let equivStrip (m : ℕ) : Paths m ≃ Strip m m:={
   toFun:=pathStrip
   invFun:=stripPaths
   left_inv h:=by
     apply Subtype.ext
     funext i t
     simp[stripPaths,pathStrip]
   right_inv h:=by
     apply Subtype.ext
     funext i t
     simp only[stripPaths,pathStrip]
     split
     . rfl
     . exact (outside h i (by omega : m ≤ t)).symm }
 let starts (m : ℕ) : Finset (Slice m) :=(channels m (m+m)).filter fun x=>∀ i,x i ≤ m → x i=m-i.val
 let firstRow {m : ℕ} (h : Strip m m) : Slice m :=fun i=>if h.val i 0=0 then m-i.val else m+h.val i 0
 have firstRow_valid {m : ℕ} (h : Strip m m) :
     firstRow h ∈ starts m ∧ h ∈ begins m m (firstRow h):=by
   unfold starts;rw[mem_filter,mCh,memBegins];unfold firstRow
   refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
   . intro i
     split
     . omega
     . have:=h.property.1 i 0 (by omega)
       omega
   . intro i j hij
     dsimp only
     by_cases hp : 0 < h.val j 0
     . have:=h.property.2.1 i j 0 hij hp
       split_ifs <;> omega
     . split_ifs <;> omega
   . intro i
     split <;> omega
   . intro i
     split <;> omega
 have weightsFromStrips (m : ℕ) :
     orbitEnumerator m=∑ h : Strip m m,(X:ℤ[X])^(mass h):=by
   unfold orbitEnumerator
   refine @Fintype.sum_equiv _ _ ℤ[X] (Fintype.ofFinite (PlanePartition m))
     (stripFintype m m) _ ((pathsEquiv m).trans (equivStrip m)) _ _ ?_
   intro P
   apply congrArg (fun d : ℕ => (X:ℤ[X])^d)
   rw[area,sum_comm]
   change _=∑ t ∈ range m,∑ i,(pathStrip (pack P)).val i t
   rw[← Fin.sum_univ_eq_sum_range (fun t=>∑ i,(pathStrip (pack P)).val i t)]
   simp[pathStrip]
 have allMinors (m : ℕ) :
     orbitEnumerator m=∑ x ∈ starts m,minorSum m m x:=by
   rw[weightsFromStrips];symm
   trans ∑ x ∈ starts m,∑ h ∈ begins m m x,(X:ℤ[X])^(mass h)
   . apply sum_congr rfl
     intro x hx
     exact (lindstrom m m x (mCh.mp (mem_filter.mp hx).1).2).symm
   symm
   rw[sum_sigma' (σ := fun _=>Strip m m)]
   apply Finset.sum_bij (fun h _=>Sigma.mk (β := fun _ : Slice m=>Strip m m) (firstRow h) h)
   . exact fun h _=>mem_sigma.mpr (firstRow_valid h)
   . exact fun _ _ _ _ he=>congrArg (fun z=>z.2) he
   . rintro ⟨x,h⟩ hx
     obtain ⟨ha,hb⟩ := mem_sigma.mp hx
     change x ∈ starts m at ha
     change h ∈ begins m m x at hb
     have e : firstRow h=x:=by
       funext i
       have hi:=memBegins.mp hb i
       have hc : x i ≤ m → x i=m-i.val:=(mem_filter.mp ha).2 i
       unfold firstRow
       split
       . exact (hc (by omega)).symm
       . omega
     refine ⟨h,mem_univ _,?_⟩
     rw[e]
   . exact fun _ _=>rfl
 let gaussian : ℕ → ℕ → ℤ[X] :=Nat.rec (motive:=fun _=>ℕ → ℤ[X]) (fun j=>if j=0 then 1 else 0)
     (fun _ p j=>Nat.casesOn j 1 (fun k=>X^(k+1)*p (k+1)+p k))
 have gauss0 (j : ℕ) : gaussian 0 j=if j=0 then 1 else 0:=rfl
 have gaussZ (n : ℕ) : gaussian (n+1) 0=1:=rfl
 have gaussS (n j : ℕ) : gaussian (n+1) (j+1) =X^(j+1)*gaussian n (j+1)+gaussian n j:=rfl
 let stair (j : ℕ):=∑ k ∈ range j,(k+1)
 have frozen {b x : ℕ} (hx : x ≤ b) (r d : ℕ) :
     oneTrack r b x d=if x=d then 1 else 0:=by
   induction r generalizing b with
   | zero=>rfl
   | succ r ih =>
     have e : choices b x={x}:=by ext a;rw[memChoices,mem_singleton];omega
     rw[trackS,e,sum_singleton,Nat.sub_eq_zero_of_le hx,pow_zero,one_mul];exact ih (by omega)
 have tooEarly {x d : ℕ} (he : d < x) (r b : ℕ) :
     oneTrack r b x d=0:=by
   induction r generalizing x b with
   | zero=>simp[track0,he.ne']
   | succ r ih =>
     rw[trackS]
     suffices (∑ y ∈ choices b x,oneTrack r (b+1) y d)=0 by rw[this,mul_zero]
     exact sum_eq_zero fun y hy=>ih (he.trans_le (memChoices.mp hy).1) (b+1)
 have singleStep (r b j d : ℕ) :
     oneTrack (r+1) b (b+1+j) d =X^(1+j)*(oneTrack r (b+1) (b+1+j) d+oneTrack r (b+1) (b+1+j+1) d):=by
   have hc : choices b (b+1+j)={b+1+j,b+1+j+1}:=by
     ext a;rw[memChoices,mem_insert,mem_singleton];omega
   rw[trackS,hc,sum_insert (by simp),sum_singleton,show b+1+j-b=1+j by omega]
 have evaluateTrack (r b j n : ℕ) (hr : n < r) :
     oneTrack r b (b+1+j) (b+1+n) =X^(n+1+stair j)*gaussian n j:=by
   induction n generalizing j b r with
   | zero =>
     cases r with
     | zero=>omega
     | succ r =>
       cases j with
       | zero =>
         rw[singleStep,tooEarly (by omega : b+1+0 < b+1+0+1),frozen (by omega : b+1+0 ≤ b+1)];simp[stair,gauss0]
       | succ j =>
         erw[tooEarly (by omega : b+1+0 < b+1+(j+1)) (r+1) b]
         simp[gauss0]
   | succ n ih =>
     cases r with
     | zero=>omega
     | succ r =>
       rw[singleStep,show b+1+(n+1)=b+1+1+n by omega]
       cases j with
       | zero =>
         rw[frozen (by omega : b+1+0 ≤ b+1),if_neg (by omega),
            show b+1+0+1=b+1+1+0 by omega,ih r (b+1) 0 (by omega)]
         have hz : gaussian n 0=1:=by cases n <;> simp[gauss0,gaussZ]
         simp[stair,gaussZ,hz,pow_succ];ring
       | succ j =>
         rw[show b+1+(j+1)+1=b+1+1+(j+1) by omega,show b+1+(j+1)=b+1+1+j by omega,
           ih r (b+1) j (by omega),ih r (b+1) (j+1) (by omega),gaussS]
         have he : stair (j+1)=stair j+(j+1):=sum_range_succ _ _
         rw[he,show 1+(j+1)=j+1+1 by omega]
         simp only[pow_add];ring
 let kernel (m x d : ℕ) : ℤ[X] :=
   if x ≤ m then (if x=d then 1 else 0)
   else if d ≤ m then 0
   else X^(d-m+stair (x-m-1))*gaussian (d-m-1) (x-m-1)
 have kernel_eq (m x d : ℕ) (hd : d ≤ m+m) :
     oneTrack m m x d=kernel m x d:=by
   unfold kernel
   split
   . rename_i hx;exact frozen hx _ _
   . split
     . exact tooEarly (by omega) _ _
     . have he:=evaluateTrack m m (x-m-1) (d-m-1) (by omega)
       rw[show m+1+(x-m-1)=x by omega,show m+1+(d-m-1)=d by omega,
         show d-m-1+1=d-m by omega] at he
       exact he
 let qpSum (m : ℕ) : ℤ[X] :=∑ x ∈ starts m,∑ d ∈ channels m (m+m),(Matrix.of fun i j=>kernel m (x i) (d j)).det
 have qpascal_sum (m : ℕ) : orbitEnumerator m=qpSum m:=by
   unfold qpSum;rw[allMinors]
   apply sum_congr rfl
   intro x _
   unfold minorSum
   apply sum_congr rfl
   intro d hd
   unfold minor;congr 1
   ext i j : 1
   exact kernel_eq m (x i) (d j) ((mCh.mp hd).1 j)
 exact qpascal_sum m
end QuantumCorr
section Part1
open OMA.Proof_mo_256498_R2_H3
variable {R : Type*} [CommRing R]
lemma n1m2 {a b : ℕ} (h : a % 2=b % 2) :
   (-1 : R)^a=(-1 : R)^b:=by
 have h1 : (-1 : R)^a=(-1 : R)^(a % 2):=by
   conv_lhs=>rw[← Nat.div_add_mod a 2]
   rw[pow_add,pow_mul];norm_num
 have h2 : (-1 : R)^b=(-1 : R)^(b % 2):=by
   conv_lhs=>rw[← Nat.div_add_mod b 2]
   rw[pow_add,pow_mul];norm_num
 rw[h1,h2,h]
noncomputable def gaussian : ℕ → ℕ → ℤ[X] :=Nat.rec (motive:=fun _=>ℕ → ℤ[X]) (fun j=>if j=0 then 1 else 0)
   (fun _ p j=>Nat.casesOn j 1 (fun k=>X^(k+1)*p (k+1)+p k))
def qbN1 (a b : ℕ) : ℤ :=
 if a % 2=0 ∧ b % 2=1 then 0 else (Nat.choose (a / 2) (b / 2) : ℤ)
lemma gaussian_eval_neg_one (a b : ℕ) :
   (gaussian a b).eval (-1)=qbN1 a b:=by
 induction a generalizing b with
 | zero =>
   cases b with
   | zero=>simp[gaussian,qbN1]
   | succ k =>
     simp only[gaussian,qbN1,Nat.zero_mod,true_and]
     change (0 : ℤ[X]).eval (-1)=_
     rw[eval_zero]
     by_cases hk : (k+1) % 2=1
     . simp[hk]
     . simp only[hk,↓reduceIte,Nat.zero_div]
       have hpos : 0 < (k+1) / 2:=by omega
       simp[Nat.choose_eq_zero_of_lt hpos]
 | succ a ih =>
   cases b with
   | zero =>
     simp[gaussian,qbN1]
   | succ k =>
     change (X^(k+1)*gaussian a (k+1)+gaussian a k).eval (-1)=qbN1 (a+1) (k+1)
     rw[eval_add,eval_mul,eval_pow,eval_X,ih (k+1),ih k];unfold qbN1
     rcases Nat.even_or_odd a with ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
     rcases Nat.even_or_odd k with ⟨s,rfl⟩ | ⟨s,rfl⟩
     . have h1 : (r+r) % 2=0:=by omega
       have h2 : (s+s+1) % 2=1:=by omega
       have h3 : (s+s) % 2=0:=by omega
       have h4 : (r+r+1) % 2=1:=by omega
       simp only[h1,h2,h3,h4,show (0 : ℕ) ≠ 1 by omega,show (1 : ℕ) ≠ 0 by omega,
         and_self,and_false,false_and,↓reduceIte,mul_zero,zero_add]
       have hd1 : (r+r) / 2=r:=by omega
       have hd2 : (s+s) / 2=s:=by omega
       have hd3 : (r+r+1) / 2=r:=by omega
       have hd4 : (s+s+1) / 2=s:=by omega
       rw[hd1,hd2,hd3,hd4]
     . have h1 : (r+r) % 2=0:=by omega
       have h2 : (2*s+1+1) % 2=0:=by omega
       have h3 : (2*s+1) % 2=1:=by omega
       have h4 : (r+r+1) % 2=1:=by omega
       simp only[h1,h2,h3,h4,show (0 : ℕ) ≠ 1 by omega,show (1 : ℕ) ≠ 0 by omega,
         and_self,and_false,false_and,↓reduceIte,add_zero]
       have hp : (-1 : ℤ)^(2*s+1+1)=1:=by
         rw[show 2*s+1+1=2*(s+1) by omega,pow_mul];norm_num
       rw[hp,one_mul]
       have hd1 : (r+r) / 2=r:=by omega
       have hd2 : (2*s+1+1) / 2=s+1:=by omega
       have hd3 : (r+r+1) / 2=r:=by omega
       rw[hd1,hd2,hd3]
     . have h1 : (2*r+1) % 2=1:=by omega
       have h2 : (2*r+1+1) % 2=0:=by omega
       have h3 : (s+s+1) % 2=1:=by omega
       simp only[h1,h2,h3,show (1 : ℕ) ≠ 0 by omega,and_self,false_and,↓reduceIte]
       have hp : (-1 : ℤ)^(s+s+1) = -1:=by
         rw[show s+s+1=2*s+1 by omega,pow_succ,pow_mul];norm_num
       have hd1 : (2*r+1) / 2=r:=by omega
       have hd2 : (s+s+1) / 2=s:=by omega
       have hd3 : (s+s) / 2=s:=by omega
       rw[hp,hd1,hd2,hd3];ring
     . have h1 : (2*r+1) % 2=1:=by omega
       have h2 : (2*r+1+1) % 2=0:=by omega
       have h3 : (2*s+1+1) % 2=0:=by omega
       simp only[h1,h2,h3,show (1 : ℕ) ≠ 0 by omega,show (0 : ℕ) ≠ 1 by omega,
         and_false,false_and,↓reduceIte]
       have hp : (-1 : ℤ)^(2*s+1+1)=1:=by
         rw[show 2*s+1+1=2*(s+1) by omega,pow_mul];norm_num
       have hd1 : (2*r+1) / 2=r:=by omega
       have hd2 : (2*s+1+1) / 2=s+1:=by omega
       have hd3 : (2*s+1) / 2=s:=by omega
       have hd4 : (2*r+1+1) / 2=r+1:=by omega
       rw[hp,one_mul,hd1,hd2,hd3,hd4,Nat.choose_succ_succ r s];push_cast;ring
def stair (j : ℕ) : ℕ := ∑ k ∈ range j,(k+1)
lemma stair_succ (j : ℕ) : stair (j+1)=stair j+(j+1):=by
 unfold stair;exact sum_range_succ (fun k=>k+1) j
lemma stair_double (r : ℕ) : stair (2*r)=r*(2*r+1):=by
 induction r with
 | zero=>simp[stair]
 | succ r ih =>
   rw[show 2*(r+1)=2*r+1+1 by omega,stair_succ,stair_succ,ih]
   ring
lemma stair_double_succ (r : ℕ) : stair (2*r+1)=(r+1)*(2*r+1):=by
 rw[stair_succ,stair_double];ring
def Kmat (i j : ℕ) : ℤ :=(-1 : ℤ)^(j+1+stair i)*qbN1 j i
lemma Kmat_even_even (r c : ℕ) : Kmat (2*r) (2*c)=(-1 : ℤ)^(r+1)*(Nat.choose c r : ℤ):=by
 unfold Kmat qbN1
 have h1 : (2*c) % 2=0:=by omega
 have h2 : (2*r) % 2=0:=by omega
 simp only[h1,h2,show (0 : ℕ) ≠ 1 by omega,and_false,↓reduceIte,
   Nat.mul_div_right _ (by omega : 0 < 2)]
 congr 1;rw[stair_double]
 exact n1m2 (by
   have : r*(2*r+1)=2*(r*r)+r:=by ring
   omega)
lemma Kmat_even_odd (r c : ℕ) : Kmat (2*r) (2*c+1)=(-1 : ℤ)^r*(Nat.choose c r : ℤ):=by
 unfold Kmat qbN1
 have h1 : (2*c+1) % 2=1:=by omega
 have hd : (2*c+1) / 2=c:=by omega
 have hd2 : (2*r) / 2=r:=by omega
 simp only[h1,show (1 : ℕ) ≠ 0 by omega,false_and,↓reduceIte,hd,hd2]
 congr 1;rw[stair_double]
 exact n1m2 (by
   have : r*(2*r+1)=2*(r*r)+r:=by ring
   omega)
lemma Kmat_odd_even (r c : ℕ) : Kmat (2*r+1) (2*c)=0:=by
 unfold Kmat qbN1
 have h1 : (2*c) % 2=0:=by omega
 have h2 : (2*r+1) % 2=1:=by omega
 simp[h1,h2]
lemma Kmat_odd_odd (r c : ℕ) : Kmat (2*r+1) (2*c+1)=(-1 : ℤ)^(r+1)*(Nat.choose c r : ℤ):=by
 unfold Kmat qbN1
 have h1 : (2*c+1) % 2=1:=by omega
 have hd1 : (2*c+1) / 2=c:=by omega
 have hd2 : (2*r+1) / 2=r:=by omega
 simp only[h1,show (1 : ℕ) ≠ 0 by omega,false_and,↓reduceIte,hd1,hd2]
 congr 1;rw[stair_double_succ]
 exact n1m2 (by
   have : (r+1)*(2*r+1)=2*(r*r+r)+(r+1):=by ring
   omega)
lemma pfOn_congr_eq (M1 M2 : ℕ → ℕ → R) (s : Finset ℕ)
   (h : ∀ x ∈ s,∀ y ∈ s,M1 x y=M2 x y) :
   pfOn M1 s=pfOn M2 s:=by
 suffices ∀ k : ℕ,∀ s : Finset ℕ,s.card=k →
     (∀ x ∈ s,∀ y ∈ s,M1 x y=M2 x y) → pfOn M1 s=pfOn M2 s from
   this s.card s rfl h
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
   intro s hcard h
   by_cases h0 : s.card=0
   . rw[card_eq_zero.mp h0,pfEy,pfEy]
   by_cases ho : s.card % 2=1
   . unfold pfOn;simp[h0,ho]
   conv_lhs=>rw[pfOn]
   conv_rhs=>rw[pfOn]
   simp only[h0,ho,↓reduceDIte]
   refine sum_congr rfl fun b _=>?_
   have ha : s.min' (card_pos.mp (Nat.pos_of_ne_zero h0)) ∈ s:=min'_mem _ _
   have hb : b.1 ∈ s:=mem_of_mem_erase b.2
   rw[h _ ha _ hb];congr 1
   have hc1 : (s.erase (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).card=s.card-1 :=card_erase_of_mem ha
   have hc2 : ((s.erase (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).erase b.1).card =(s.erase (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).card-1 :=card_erase_of_mem b.2
   refine ih _ (by omega) _ rfl fun x hx y hy =>
     h x (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy))
def scC (M : ℕ → ℕ → R) (i : ℕ) (c : R) (x y : ℕ) : R :=(if x=i then c else 1)*(if y=i then c else 1)*M x y
lemma scaleCongr_diag (M : ℕ → ℕ → R) (hdiag : ∀ x,M x x=0) (i : ℕ) (c : R) (x : ℕ) :
   scC M i c x x=0:=by
 simp[scC,hdiag]
lemma scaleCongr_skew (M : ℕ → ℕ → R) (hskew : ∀ x y,M x y = -M y x) (i : ℕ) (c : R) (x y : ℕ) :
   scC M i c x y = -scC M i c y x:=by
 simp only[scC,hskew x y];ring
lemma pfOn_scale (M : ℕ → ℕ → R) (hskew : ∀ x y,M x y = -M y x)
   {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (c : R) (heven : s.card % 2=0) :
   pfOn (scC M i c) s=c*pfOn M s:=by
 rw[pfEa (scC M i c) (scaleCongr_skew M hskew i c) s.card s rfl heven i hi,pfEa M hskew s.card s rfl heven i hi,mul_sum]
 refine sum_congr rfl fun b hb=>?_
 have hbi : b ≠ i:=(mem_erase.mp hb).1
 have hsub : pfOn (scC M i c) ((s.erase i).erase b)=pfOn M ((s.erase i).erase b):=by
   refine pfOn_congr_eq _ _ _ fun x hx y hy=>?_
   have hxi : x ≠ i:=(mem_erase.mp (mem_of_mem_erase hx)).1
   have hyi : y ≠ i:=(mem_erase.mp (mem_of_mem_erase hy)).1
   simp[scC,hxi,hyi]
 rw[hsub];simp only[scC,↓reduceIte,hbi];ring
def lcR (A : ℕ → ℕ → R) (i : ℕ) (t : Finset ℕ) (f : ℕ → R) (x c : ℕ) : R :=
 if x=i then A i c+∑ a ∈ t,f a*A a c else A x c
lemma skewA_elemCongr (A : ℕ → ℕ → R) (N a i : ℕ) (c : R) (x y : ℕ) :
   eCg (skewA A N) a i c x y =skewA (fun z col=>if z=i then A i col+c*A a col else A z col) N x y:=by
 unfold eCg wFn skewA
 by_cases hxi : x=i <;> by_cases hyi : y=i
 . subst x;subst y;simp only[↓reduceIte]
   have h1 : ∀ p q : ℕ,(A i p+c*A a p)*(A i q+c*A a q) -
       (A i q+c*A a q)*(A i p+c*A a p)=0:=fun p q=>by ring
   have h2 : ∀ p q : ℕ,A i p*A i q-A i q*A i p=0:=fun p q=>by ring
   simp only[h1,h2,sum_const_zero];ring
 . subst x;simp only[↓reduceIte,hyi,mul_zero,mul_one,add_zero];rw[neg_mul,sub_neg_eq_add]
   rw[show c*∑ p ∈ range N,∑ q ∈ (range N).filter (p < ·),(A a p*A y q-A a q*A y p) =∑ p ∈ range N,∑ q ∈ (range N).filter (p < ·),(c*(A a p*A y q-A a q*A y p)) by
     rw[mul_sum];refine sum_congr rfl fun p _=>by rw[mul_sum]]
   rw[← sum_add_distrib]
   refine sum_congr rfl fun p _=>?_
   rw[← sum_add_distrib]
   refine sum_congr rfl fun q _=>by ring
 . subst y;simp only[↓reduceIte,hxi,mul_zero,mul_one,sub_zero]
   rw[show -c*∑ p ∈ range N,∑ q ∈ (range N).filter (p < ·),(A a p*A x q-A a q*A x p) =∑ p ∈ range N,∑ q ∈ (range N).filter (p < ·),(-c*(A a p*A x q-A a q*A x p)) by
     rw[mul_sum];refine sum_congr rfl fun p _=>by rw[mul_sum]]
   rw[← sum_add_distrib]
   refine sum_congr rfl fun p _=>?_
   rw[← sum_add_distrib]
   refine sum_congr rfl fun q _=>by ring
 . simp[hxi,hyi]
lemma skewA_scaleCongr (A : ℕ → ℕ → R) (N i : ℕ) (c : R) (x y : ℕ) :
   scC (skewA A N) i c x y =skewA (fun z col=>if z=i then c*A i col else A z col) N x y:=by
 unfold scC skewA
 by_cases hxi : x=i <;> by_cases hyi : y=i
 . subst x;subst y;simp only[↓reduceIte]
   have h1 : ∀ p q : ℕ,A i p*A i q-A i q*A i p=0:=fun p q=>by ring
   have h2 : ∀ p q : ℕ,c*A i p*(c*A i q)-c*A i q*(c*A i p)=0:=fun p q=>by ring
   simp[h1,h2]
 . subst x;simp only[↓reduceIte,hyi,mul_one,mul_sum]
   refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by ring
 . subst y;simp only[↓reduceIte,hxi,one_mul,mul_sum]
   refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by ring
 . simp[hxi,hyi]
lemma pfOn_skewA_linCombRow (A : ℕ → ℕ → R) (N : ℕ) {s t : Finset ℕ} {i : ℕ}
   (hi : i ∈ s) (hts : t ⊆ s) (hit : i ∉ t) (heven : s.card % 2=0) (f : ℕ → R) :
   pfOn (skewA (lcR A i t f) N) s=pfOn (skewA A N) s:=by
 induction t using Finset.induction_on with
 | empty =>
   refine pfOn_congr_eq _ _ s fun x _ y _=>?_
   congr 1;ext z col;by_cases h : z=i <;> simp[lcR,h]
 | @insert a t hat ih =>
   have ha : a ∈ s:=hts (mem_insert_self a t)
   have hai : a ≠ i:=fun h=>hit (h ▸ mem_insert_self a t)
   have hts' : t ⊆ s:=Subset.trans (subset_insert a t) hts
   have hit' : i ∉ t:=fun h=>hit (mem_insert_of_mem h)
   have hrow : lcR A i (insert a t) f =(fun z col=>if z=i then lcR A i t f i col+f a*lcR A i t f a col else lcR A i t f z col):=by
     ext z col
     by_cases hzi : z=i
     . subst z;simp only[lcR,↓reduceIte,hai,sum_insert hat];ring
     . simp[lcR,hzi]
   rw[hrow]
   have hcongr : skewA (fun z col=>if z=i then lcR A i t f i col+f a*lcR A i t f a col else lcR A i t f z col) N =eCg (skewA (lcR A i t f) N) a i (f a):=by
     ext x y;exact (skewA_elemCongr _ N a i (f a) x y).symm
   rw[hcongr,pfOn_congr_elem _ (skewA_diag _ N) (skewA_skew _ N) ha hi hai (f a) heven];exact ih hts' hit'
def lcM (M : ℕ → ℕ → R) (i : ℕ) (t : Finset ℕ) (f : ℕ → R) (x y : ℕ) : R :=
 if x=i ∧ y=i then 0
 else if x=i then M i y+∑ a ∈ t,f a*M a y
 else if y=i then M x i+∑ a ∈ t,f a*M x a
 else M x y
lemma linCombMat_diag (M : ℕ → ℕ → R) (hdiag : ∀ x,M x x=0) (i : ℕ) (t : Finset ℕ) (f : ℕ → R)
   (x : ℕ) : lcM M i t f x x=0:=by
 unfold lcM;by_cases h : x=i <;> simp[h,hdiag]
lemma linCombMat_skew (M : ℕ → ℕ → R) (hskew : ∀ x y,M x y = -M y x) (i : ℕ) (t : Finset ℕ)
   (f : ℕ → R) (x y : ℕ) : lcM M i t f x y = -lcM M i t f y x:=by
 unfold lcM
 by_cases hxi : x=i <;> by_cases hyi : y=i
 . simp[hxi,hyi]
 . simp only[hxi,hyi,and_false,false_and,↓reduceIte,hskew i y,neg_add_rev,neg_neg,← sum_neg_distrib];rw[add_comm];congr 1
   refine sum_congr rfl fun a _=>by rw[hskew a y];ring
 . simp only[hxi,hyi,and_false,false_and,↓reduceIte,hskew x i,neg_add_rev,neg_neg,← sum_neg_distrib];rw[add_comm];congr 1
   refine sum_congr rfl fun a _=>by rw[hskew x a];ring
 . simp[hxi,hyi,hskew x y]
lemma pfOn_linCombMat (M : ℕ → ℕ → R) (hdiag : ∀ x,M x x=0) (hskew : ∀ x y,M x y = -M y x)
   {s t : Finset ℕ} {i : ℕ} (hi : i ∈ s) (hts : t ⊆ s) (hit : i ∉ t) (heven : s.card % 2=0)
   (f : ℕ → R) :
   pfOn (lcM M i t f) s=pfOn M s:=by
 induction t using Finset.induction_on with
 | empty =>
   refine pfOn_congr_eq _ _ s fun x _ y _=>?_
   unfold lcM
   by_cases hxi : x=i <;> by_cases hyi : y=i
   . subst x;subst y;simp[hdiag]
   . subst x;simp[hyi]
   . subst y;simp[hxi]
   . simp[hxi,hyi]
 | @insert a t hat ih =>
   have ha : a ∈ s:=hts (mem_insert_self a t)
   have hai : a ≠ i:=fun h=>hit (h ▸ mem_insert_self a t)
   have hts' : t ⊆ s:=Subset.trans (subset_insert a t) hts
   have hit' : i ∉ t:=fun h=>hit (mem_insert_of_mem h)
   have hstep : lcM M i (insert a t) f=eCg (lcM M i t f) a i (f a):=by
     ext x y
     unfold eCg wFn
     by_cases hxi : x=i <;> by_cases hyi : y=i
     . subst x;subst y;simp only[lcM,↓reduceIte,and_self];ring
     . subst x
       have hay : lcM M i t f a y=M a y:=by
         unfold lcM;simp[hai,hyi]
       have hiy : lcM M i t f i y=M i y+∑ b ∈ t,f b*M b y:=by
         unfold lcM;simp[hyi]
       have hlhs : lcM M i (insert a t) f i y=M i y+(f a*M a y+∑ b ∈ t,f b*M b y):=by
         unfold lcM;simp[hyi,sum_insert hat]
       rw[hlhs,hiy];dsimp only;rw[hay];simp only[hyi,↓reduceIte,mul_zero,mul_one];ring
     . subst y
       have hax : lcM M i t f a x=M a x:=by
         unfold lcM;simp[hai,hxi]
       have hxi' : lcM M i t f x i=M x i+∑ b ∈ t,f b*M x b:=by
         unfold lcM;simp[hxi]
       have hlhs : lcM M i (insert a t) f x i=M x i+(f a*M x a+∑ b ∈ t,f b*M x b):=by
         unfold lcM;simp[hxi,sum_insert hat]
       rw[hlhs,hxi'];dsimp only;rw[hax];simp only[hxi,↓reduceIte,mul_zero,mul_one,hskew x a];ring
     . simp[lcM,hxi,hyi]
   rw[hstep,pfOn_congr_elem _ (linCombMat_diag M hdiag i t f) (linCombMat_skew M hskew i t f) ha hi hai (f a) heven];exact ih hts' hit'
def invEO (E O : Finset ℕ) : ℕ :=((E ×ˢ O).filter fun p=>p.2 < p.1).card
lemma sgnPair_union_odd_even (E O : Finset ℕ) (hdisj : Disjoint E O)
   {e o : ℕ} (he : e ∈ E) (ho : o ∈ O) (homin : ∀ x ∈ O,o ≤ x) :
   let E':=E.erase e
   let O':=O.erase o
   let j:=(E.filter (· < e)).card
   sPr (R:=R) (E ∪ O) o e*(-1 : R)^(invEO E' O') =(-1 : R)^(j+E.card+invEO E O):=by
 intro E' O' j
 have heo : e ≠ o:=fun h=>Finset.disjoint_left.mp hdisj he (h ▸ ho)
 have hinv : invEO E O=invEO E' O'+(E.filter (o < ·)).card+(O'.filter (· < e)).card:=by
   unfold invEO
   have hsplit : (E ×ˢ O).filter (fun p=>p.2 < p.1) =((E' ×ˢ O').filter (fun p=>p.2 < p.1)) ∪
       (((E.filter (o < ·)).image (fun x=>(x,o))) ∪ ((O'.filter (· < e)).image (fun y=>(e,y)))):=by
     ext ⟨x,y⟩
     simp only[mem_filter,mem_product,mem_union,mem_image,mem_erase,E',O']
     constructor
     . rintro ⟨⟨hxE,hyO⟩,hlt⟩
       by_cases hyo : y=o
       . subst hyo;exact Or.inr (Or.inl ⟨x,⟨hxE,hlt⟩,rfl⟩)
       . by_cases hxe : x=e
         . subst hxe;exact Or.inr (Or.inr ⟨y,⟨⟨hyo,hyO⟩,hlt⟩,rfl⟩)
         . exact Or.inl ⟨⟨⟨hxe,hxE⟩,⟨hyo,hyO⟩⟩,hlt⟩
     . rintro (⟨⟨⟨_,hxE⟩,⟨_,hyO⟩⟩,hlt⟩ | ⟨x',⟨hxE,hlt⟩,hEq⟩ | ⟨y',⟨⟨_,hyO⟩,hlt⟩,hEq⟩)
       . exact ⟨⟨hxE,hyO⟩,hlt⟩
       . cases hEq;exact ⟨⟨hxE,ho⟩,hlt⟩
       . cases hEq;exact ⟨⟨he,hyO⟩,hlt⟩
   rw[hsplit]
   have hd1 : Disjoint ((E' ×ˢ O').filter (fun p=>p.2 < p.1))
       (((E.filter (o < ·)).image (fun x=>(x,o))) ∪ ((O'.filter (· < e)).image (fun y=>(e,y)))):=by
     rw[disjoint_left]
     rintro ⟨x,y⟩ h1 h2
     simp only[mem_filter,mem_product,mem_erase,E',O'] at h1;simp only[mem_union,mem_image,mem_filter,mem_erase,O'] at h2
     rcases h2 with ⟨x',_,hEq⟩ | ⟨y',_,hEq⟩
     . cases hEq;exact h1.1.2.1 rfl
     . cases hEq;exact h1.1.1.1 rfl
   have hd2 : Disjoint ((E.filter (o < ·)).image (fun x=>(x,o)))
       ((O'.filter (· < e)).image (fun y=>(e,y))):=by
     rw[disjoint_left]
     rintro ⟨x,y⟩ h1 h2
     simp only[mem_image,mem_filter,mem_erase,O'] at h1 h2
     obtain ⟨x',_,hEq1⟩ := h1
     obtain ⟨y',⟨⟨hyo,_⟩,_⟩,hEq2⟩ := h2
     cases hEq1;cases hEq2;exact hyo rfl
   rw[card_union_of_disjoint hd1,card_union_of_disjoint hd2,card_image_of_injective _ (fun a b h=>by injection h),card_image_of_injective _ (fun a b h=>by injection h),add_assoc]
 have hoE : o ∉ E:=fun h=>Finset.disjoint_left.mp hdisj h ho
 have hEpart : (E.filter (· < o)).card+(E.filter (o < ·)).card=E.card:=by
   rw[← card_union_of_disjoint]
   . congr 1;ext x;simp only[mem_union,mem_filter]
     constructor
     . rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
     . intro hx
       have hxo : x ≠ o:=fun h=>hoE (h ▸ hx)
       rcases lt_or_gt_of_ne hxo with h | h
       . exact Or.inl ⟨hx,h⟩
       . exact Or.inr ⟨hx,h⟩
   . rw[disjoint_left];intro x h1 h2;simp only[mem_filter] at h1 h2;omega
 unfold sPr
 rcases lt_or_gt_of_ne heo.symm with hoe | heo_lt
 . rw[if_pos hoe,← pow_add]
   have hflt : ((E ∪ O).filter fun x=>o < x ∧ x < e).card =(E.filter fun x=>o < x ∧ x < e).card+(O'.filter (· < e)).card:=by
     rw[← card_union_of_disjoint]
     . congr 1;ext x;simp only[mem_filter,mem_union,mem_erase,O']
       constructor
       . rintro ⟨hxE | hxO,h1,h2⟩
         . exact Or.inl ⟨hxE,h1,h2⟩
         . exact Or.inr ⟨⟨h1.ne',hxO⟩,h2⟩
       . rintro (⟨hxE,h1,h2⟩ | ⟨⟨hxo,hxO⟩,h2⟩)
         . exact ⟨Or.inl hxE,h1,h2⟩
         . exact ⟨Or.inr hxO,lt_of_le_of_ne (homin x hxO) (Ne.symm hxo),h2⟩
     . rw[disjoint_left];intro x h1 h2;simp only[mem_filter,mem_erase,O'] at h1 h2;exact Finset.disjoint_left.mp hdisj h1.1 h2.1.2
   have hj_split : j=(E.filter (· < o)).card+(E.filter fun x=>o < x ∧ x < e).card:=by
     dsimp only[j];rw[← card_union_of_disjoint]
     . congr 1;ext x;simp only[mem_union,mem_filter]
       constructor
       . intro ⟨hx,hxe⟩
         have hxo : x ≠ o:=fun h=>hoE (h ▸ hx)
         rcases lt_or_gt_of_ne hxo with h | h
         . exact Or.inl ⟨hx,h⟩
         . exact Or.inr ⟨hx,h,hxe⟩
       . rintro (⟨hx,hxo⟩ | ⟨hx,_,hxe⟩)
         . exact ⟨hx,hxo.trans hoe⟩
         . exact ⟨hx,hxe⟩
     . rw[disjoint_left];intro x h1 h2;simp only[mem_filter] at h1 h2;omega
   rw[hflt];exact n1m2 (by omega)
 . rw[if_neg (not_lt.mpr heo_lt.le)]
   have hneg : -(-1 : R)^(((E ∪ O).filter fun x=>e < x ∧ x < o).card)*(-1 : R)^invEO E' O' =(-1 : R)^(1+((E ∪ O).filter fun x=>e < x ∧ x < o).card+invEO E' O'):=by
     rw[pow_add,pow_add,pow_one];ring
   rw[hneg]
   have hO0 : (O'.filter (· < e)).card=0:=by
     rw[card_eq_zero,filter_eq_empty_iff]
     intro x hx;simp only[mem_erase,O'] at hx
     have:=homin x hx.2;omega
   have hflt : ((E ∪ O).filter fun x=>e < x ∧ x < o).card =(E.filter fun x=>e < x ∧ x < o).card:=by
     congr 1;ext x;simp only[mem_filter,mem_union]
     constructor
     . rintro ⟨hxE | hxO,h1,h2⟩
       . exact ⟨hxE,h1,h2⟩
       . have:=homin x hxO;omega
     . intro ⟨hxE,h1,h2⟩;exact ⟨Or.inl hxE,h1,h2⟩
   have hlo_split : (E.filter (· < o)).card =j+1+(E.filter fun x=>e < x ∧ x < o).card:=by
     dsimp only[j]
     have hsub : E.filter (· < o) =(E.filter (· < e)) ∪ ({e} ∪ (E.filter fun x=>e < x ∧ x < o)):=by
       ext x;simp only[mem_filter,mem_union,mem_singleton]
       constructor
       . intro ⟨hx,hxo⟩
         rcases lt_trichotomy x e with h | rfl | h
         . exact Or.inl ⟨hx,h⟩
         . exact Or.inr (Or.inl rfl)
         . exact Or.inr (Or.inr ⟨hx,h,hxo⟩)
       . rintro (⟨hx,hxe⟩ | rfl | ⟨hx,_,hxo⟩)
         . exact ⟨hx,hxe.trans heo_lt⟩
         . exact ⟨he,heo_lt⟩
         . exact ⟨hx,hxo⟩
     rw[hsub,card_union_of_disjoint,card_union_of_disjoint,card_singleton,add_assoc]
     . rw[disjoint_left];intro x h1 h2;simp only[mem_singleton,mem_filter] at h1 h2;omega
     . rw[disjoint_left];intro x h1 h2;simp only[mem_filter,mem_union,mem_singleton] at h1 h2
       rcases h2 with rfl | ⟨_,h2,_⟩ <;> omega
   rw[hflt];exact n1m2 (by omega)
lemma oeM {s : Finset ℕ} {k : ℕ} (hs : s.card=k+1) (i : Fin k) :
   (s.erase (s.min' (card_pos.mp (by omega)))).orderEmbOfFin
       (by rw[card_erase_of_mem (min'_mem _ _),hs];rfl) i =
     s.orderEmbOfFin hs i.succ:=by
 set m:=s.min' (card_pos.mp (by omega))
 have hm : m ∈ s:=min'_mem _ _
 have h1 : s.orderEmbOfFin hs 0=m:=by
   apply le_antisymm
   . have hm_range : m ∈ Set.range (s.orderEmbOfFin hs):=by rw[range_orderEmbOfFin];exact hm
     obtain ⟨j,hj⟩ := hm_range
     exact (s.orderEmbOfFin hs).monotone (Fin.zero_le j) |>.trans_eq hj
   . exact min'_le s _ (orderEmbOfFin_mem s hs 0)
 have hstrict : StrictMono (fun i : Fin k=>s.orderEmbOfFin hs i.succ) :=(s.orderEmbOfFin hs).strictMono.comp (fun a b h=>Fin.succ_lt_succ_iff.mpr h)
 let emb : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin k=>s.orderEmbOfFin hs i.succ) hstrict
 have huniq : emb=(s.erase m).orderEmbOfFin (by rw[card_erase_of_mem hm,hs];rfl) :=orderEmbOfFin_unique' (s:=s.erase m) (by rw[card_erase_of_mem hm,hs];rfl) fun idx=>by
     rw[mem_erase]
     refine ⟨?_,orderEmbOfFin_mem s hs idx.succ⟩
     change s.orderEmbOfFin hs idx.succ ≠ m
     rw[← h1];exact ((s.orderEmbOfFin hs).strictMono (Fin.succ_pos idx)).ne'
 exact (congrArg (fun f=>f i) huniq).symm
lemma oeSA {s : Finset ℕ} {k : ℕ} (hs : s.card=k+1)
   (j : Fin (k+1)) (i : Fin k) :
   (s.erase (s.orderEmbOfFin hs j)).orderEmbOfFin
       (by rw[card_erase_of_mem (orderEmbOfFin_mem s hs j),hs];rfl) i =
     s.orderEmbOfFin hs (j.succAbove i):=by
 have hstrict : StrictMono (fun i : Fin k=>s.orderEmbOfFin hs (j.succAbove i)) :=(s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove j)
 let emb : Fin k ↪o ℕ :=OrderEmbedding.ofStrictMono (fun i : Fin k=>s.orderEmbOfFin hs (j.succAbove i)) hstrict
 have huniq : emb=(s.erase (s.orderEmbOfFin hs j)).orderEmbOfFin
     (by rw[card_erase_of_mem (orderEmbOfFin_mem s hs j),hs];rfl) :=
   orderEmbOfFin_unique' (s:=s.erase (s.orderEmbOfFin hs j))
     (by rw[card_erase_of_mem (orderEmbOfFin_mem s hs j),hs];rfl) fun idx=>by
     rw[mem_erase]
     refine ⟨?_,orderEmbOfFin_mem s hs _⟩
     exact (s.orderEmbOfFin hs).injective.ne (Fin.succAbove_ne j idx)
 exact (congrArg (fun f=>f i) huniq).symm
lemma cflOE {s : Finset ℕ} {k : ℕ} (hs : s.card=k) (j : Fin k) :
   (s.filter (· < s.orderEmbOfFin hs j)).card=j.1:=by
 have hbij : s.filter (· < s.orderEmbOfFin hs j) =(univ.filter (· < j)).image (s.orderEmbOfFin hs):=by
   ext x;simp only[mem_filter,mem_image,mem_univ,true_and]
   constructor
   . intro ⟨hxs,hlt⟩
     have hx' : x ∈ Set.range (s.orderEmbOfFin hs):=by rw[range_orderEmbOfFin];exact hxs
     obtain ⟨i,rfl⟩ := hx'
     exact ⟨i,(s.orderEmbOfFin hs).lt_iff_lt.mp hlt,rfl⟩
   . rintro ⟨i,hij,rfl⟩
     exact ⟨orderEmbOfFin_mem s hs i,(s.orderEmbOfFin hs).strictMono hij⟩
 rw[hbij,card_image_of_injective _ (s.orderEmbOfFin hs).injective]
 rw[show (univ.filter (· < j) : Finset (Fin k))=Finset.Iio j by ext;simp]
 exact Fin.card_Iio j
theorem pfOn_zero_odd_general (M : ℕ → ℕ → R) (hskew : ∀ x y,M x y = -M y x) :
   ∀ k : ℕ,∀ E O : Finset ℕ,Disjoint E O →
     ∀ (hE : E.card=k) (hO : O.card=k),
     (∀ x ∈ O,∀ y ∈ O,M x y=0) →
     pfOn M (E ∪ O) =(-1 : R)^(invEO E O+k*(k+1) / 2) *(Matrix.of fun i j : Fin k=>M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).det:=by
 intro k
 induction k with
 | zero =>
   intro E O _ hE hO _
   have hE0 : E = ∅ := card_eq_zero.mp hE
   have hO0 : O = ∅ := card_eq_zero.mp hO
   subst hE0;subst hO0;simp[invEO,pfEy]
 | succ k ih =>
   intro E O hdisj hE hO hOO
   have hcardEO : (E ∪ O).card=2*(k+1):=by
     rw[card_union_of_disjoint hdisj,hE,hO];omega
   have heven : (E ∪ O).card % 2=0:=by omega
   set o0:=O.min' (card_pos.mp (by omega))
   have ho0O : o0 ∈ O:=min'_mem _ _
   have ho0EO : o0 ∈ E ∪ O:=mem_union_right E ho0O
   have ho0_eq : O.orderEmbOfFin hO 0=o0:=by
     apply le_antisymm
     . have hx' : o0 ∈ Set.range (O.orderEmbOfFin hO):=by rw[range_orderEmbOfFin];exact ho0O
       obtain ⟨j,hj⟩ := hx'
       exact (O.orderEmbOfFin hO).monotone (Fin.zero_le j) |>.trans_eq hj
     . exact min'_le O _ (orderEmbOfFin_mem O hO 0)
   rw[pfEa M hskew _ (E ∪ O) rfl heven o0 ho0EO]
   have her : (E ∪ O).erase o0=E ∪ O.erase o0:=by
     ext x;simp only[mem_erase,mem_union]
     constructor
     . rintro ⟨hxo,hxE | hxO⟩
       . exact Or.inl hxE
       . exact Or.inr ⟨hxo,hxO⟩
     . rintro (hxE | ⟨hxo,hxO⟩)
       . exact ⟨fun h=>Finset.disjoint_left.mp hdisj hxE (h ▸ ho0O),Or.inl hxE⟩
       . exact ⟨hxo,Or.inr hxO⟩
   rw[her,sum_union (Disjoint.mono_right (erase_subset o0 O) hdisj)]
   have hzeroO : ∑ c ∈ O.erase o0,sPr (R:=R) (E ∪ O) o0 c*M o0 c*pfOn M ((E ∪ O.erase o0).erase c)=0 :=sum_eq_zero fun c hc=>by rw[hOO o0 ho0O c (mem_of_mem_erase hc),mul_zero,zero_mul]
   rw[hzeroO,add_zero]
   have hEimg : E=univ.image (E.orderEmbOfFin hE):=by
     ext x;simp only[mem_image,mem_univ,true_and]
     constructor
     . intro hx
       have : x ∈ Set.range (E.orderEmbOfFin hE):=by rw[range_orderEmbOfFin];exact hx
       exact this
     . rintro ⟨j,rfl⟩;exact orderEmbOfFin_mem E hE j
   have hEsum : ∑ c ∈ E,sPr (R:=R) (E ∪ O) o0 c*M o0 c*pfOn M ((E ∪ O.erase o0).erase c) =∑ j : Fin (k+1),sPr (R:=R) (E ∪ O) o0 (E.orderEmbOfFin hE j) *M o0 (E.orderEmbOfFin hE j)*pfOn M ((E ∪ O.erase o0).erase (E.orderEmbOfFin hE j)):=by
     conv_lhs=>arg 1;rw[hEimg]
     rw[sum_image (fun a _ b _ h=>(E.orderEmbOfFin hE).injective h)]
   rw[hEsum];rw[Matrix.det_succ_row_zero,mul_sum]
   refine sum_congr rfl fun j _=>?_
   set e:=E.orderEmbOfFin hE j
   have heE : e ∈ E:=orderEmbOfFin_mem E hE j
   have hdisj' : Disjoint (E.erase e) (O.erase o0) :=Disjoint.mono (erase_subset e E) (erase_subset o0 O) hdisj
   have hE' : (E.erase e).card=k:=by rw[card_erase_of_mem heE,hE];rfl
   have hO' : (O.erase o0).card=k:=by rw[card_erase_of_mem ho0O,hO];rfl
   have her2 : (E ∪ O.erase o0).erase e=E.erase e ∪ O.erase o0:=by
     ext x;simp only[mem_erase,mem_union]
     constructor
     . rintro ⟨hxe,hxE | ⟨hxo,hxO⟩⟩
       . exact Or.inl ⟨hxe,hxE⟩
       . exact Or.inr ⟨hxo,hxO⟩
     . rintro (⟨hxe,hxE⟩ | ⟨hxo,hxO⟩)
       . exact ⟨hxe,Or.inl hxE⟩
       . exact ⟨fun h=>Finset.disjoint_left.mp hdisj (h ▸ heE) hxO,Or.inr ⟨hxo,hxO⟩⟩
   rw[her2,ih (E.erase e) (O.erase o0) hdisj' hE' hO' (fun x hx y hy=>hOO x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))]
   have hsubm : (Matrix.of fun i' j' : Fin k => M ((O.erase o0).orderEmbOfFin hO' i') ((E.erase e).orderEmbOfFin hE' j')) =(Matrix.of fun i j : Fin (k+1) => M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).submatrix Fin.succ j.succAbove:=by
     ext i' j'
     simp only[Matrix.of_apply,Matrix.submatrix_apply];rw[oeM hO i',oeSA hE j j']
   rw[hsubm]
   have hsgn:=sgnPair_union_odd_even (R:=R) E O hdisj heE ho0O (fun x hx=>min'_le O x hx)
   rw[cflOE hE j,hE] at hsgn
   have hpow_eq : sPr (R:=R) (E ∪ O) o0 e*(-1 : R)^(invEO (E.erase e) (O.erase o0)+k*(k+1) / 2) =(-1 : R)^(invEO E O+(k+1)*(k+1+1) / 2)*(-1 : R)^j.1:=by
     rw[pow_add,← mul_assoc,hsgn,← pow_add,← pow_add]
     have htri : (k+1)*(k+1+1) / 2=k*(k+1) / 2+(k+1):=by
       have h1 : 2 ∣ k*(k+1):=(Nat.even_mul_succ_self k).two_dvd
       obtain ⟨t,ht⟩ := h1
       have h2 : (k+1)*(k+1+1)=2*(t+(k+1)):=by linarith
       rw[ht,h2,Nat.mul_div_right _ (by omega : 0 < 2),Nat.mul_div_right _ (by omega : 0 < 2)]
     exact n1m2 (by omega)
   simp only[Matrix.of_apply,ho0_eq]
   calc sPr (R:=R) (E ∪ O) o0 e*M o0 e *
         ((-1 : R)^(invEO (E.erase e) (O.erase o0)+k*(k+1) / 2) *((Matrix.of fun i j : Fin (k+1) => M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).submatrix Fin.succ j.succAbove).det)
       = (sPr (R:=R) (E ∪ O) o0 e*(-1 : R)^(invEO (E.erase e) (O.erase o0)+k*(k+1) / 2)) *M o0 e*((Matrix.of fun i j : Fin (k+1) => M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).submatrix Fin.succ j.succAbove).det:=by ring
     _=((-1 : R)^(invEO E O+(k+1)*(k+1+1) / 2)*(-1 : R)^j.1) *
         M o0 e*((Matrix.of fun i j : Fin (k+1) => M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).submatrix Fin.succ j.succAbove).det:=by
           rw[hpow_eq]
     _=(-1 : R)^(invEO E O+(k+1)*(k+1+1) / 2) *
         ((-1 : R)^(j : ℕ)*M o0 e *((Matrix.of fun i j : Fin (k+1) => M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)).submatrix Fin.succ j.succAbove).det):=by ring
lemma card_lt_pairs (n : ℕ) :
   ((range n ×ˢ range n).filter fun q=>q.2 < q.1).card=n*(n-1) / 2:=by
 induction n with
 | zero=>simp
 | succ m ihm =>
   have hsplit : (range (m+1) ×ˢ range (m+1)).filter (fun q=>q.2 < q.1) =((range m ×ˢ range m).filter (fun q=>q.2 < q.1)) ∪
       ((range m).image (fun b=>(m,b))):=by
     ext ⟨a,b⟩;simp only[mem_filter,mem_product,mem_union,mem_image,mem_range]
     constructor
     . rintro ⟨⟨ha,hb⟩,hlt⟩
       by_cases ham : a=m
       . subst ham;exact Or.inr ⟨b,by omega,rfl⟩
       . exact Or.inl ⟨⟨by omega,by omega⟩,hlt⟩
     . rintro (⟨⟨ha,hb⟩,hlt⟩ | ⟨b',hb',hEq⟩)
       . exact ⟨⟨by omega,by omega⟩,hlt⟩
       . cases hEq;exact ⟨⟨by omega,by omega⟩,hb'⟩
   have hdisj : Disjoint ((range m ×ˢ range m).filter (fun q=>q.2 < q.1))
       ((range m).image (fun b=>(m,b))):=by
     rw[disjoint_left];rintro ⟨a,b⟩ h1 h2;simp only[mem_filter,mem_product,mem_range,mem_image] at h1 h2
     obtain ⟨b',_,hEq⟩ := h2;cases hEq;omega
   rw[hsplit,card_union_of_disjoint hdisj,ihm,card_image_of_injective _ (fun a b h=>by injection h),card_range]
   cases m with
   | zero=>simp
   | succ k =>
     have h1 : 2 ∣ k*(k+1):=(Nat.even_mul_succ_self k).two_dvd
     obtain ⟨t,ht⟩ := h1
     have h2 : (k+1)*(k+1-1)=2*t:=by rw[show k+1-1=k by omega];linarith
     have h3 : (k+1+1)*(k+1+1-1)=2*(t+(k+1)):=by
       rw[show k+1+1-1=k+1 by omega];linarith
     rw[h2,h3,Nat.mul_div_right _ (by omega : 0 < 2),Nat.mul_div_right _ (by omega : 0 < 2)]
lemma pfOn_zero_odd_range (M : ℕ → ℕ → ℤ) (hskew : ∀ x y,M x y = -M y x) (n : ℕ)
   (hOO : ∀ i < n,∀ j < n,M (2*i+1) (2*j+1)=0) :
   pfOn M (range (2*n)) =(Matrix.of fun i j : Fin n=>-M (2*i.1+1) (2*j.1)).det:=by
 let E : Finset ℕ := (range n).image (fun i=>2*i)
 let O : Finset ℕ := (range n).image (fun i=>2*i+1)
 have hdisj : Disjoint E O:=by
   rw[disjoint_left];intro x hxE hxO;simp only[mem_image,mem_range,E,O] at hxE hxO
   obtain ⟨a,_,rfl⟩ := hxE;obtain ⟨b,_,h⟩ := hxO;omega
 have hE : E.card=n:=by
   rw[card_image_of_injective _ (fun a b h=>by omega),card_range]
 have hO : O.card=n:=by
   rw[card_image_of_injective _ (fun a b h=>by omega),card_range]
 have hU : E ∪ O=range (2*n):=by
   ext x;simp only[mem_union,mem_image,mem_range,E,O]
   constructor
   . rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) <;> omega
   . intro hx
     rcases Nat.even_or_odd x with ⟨a,rfl⟩ | ⟨a,rfl⟩
     . exact Or.inl ⟨a,by omega,by omega⟩
     . exact Or.inr ⟨a,by omega,by omega⟩
 have hOO' : ∀ x ∈ O,∀ y ∈ O,M x y=0:=by
   intro x hx y hy
   simp only[mem_image,mem_range,O] at hx hy
   obtain ⟨i,hi,rfl⟩ := hx;obtain ⟨j,hj,rfl⟩ := hy
   exact hOO i hi j hj
 rw[← hU,pfOn_zero_odd_general M hskew n E O hdisj hE hO hOO']
 have hembE : ∀ j : Fin n,E.orderEmbOfFin hE j=2*j.1:=by
   let emb : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono (fun j : Fin n=>2*j.1)
     (fun a b h=>by change 2*a.1 < 2*b.1;omega)
   have huniq : emb=E.orderEmbOfFin hE :=orderEmbOfFin_unique' hE (fun j=>mem_image.mpr ⟨j.1,mem_range.mpr j.2,rfl⟩)
   intro j;exact (congrArg (fun f=>f j) huniq).symm
 have hembO : ∀ i : Fin n,O.orderEmbOfFin hO i=2*i.1+1:=by
   let emb : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin n=>2*i.1+1)
     (fun a b h=>by change 2*a.1+1 < 2*b.1+1;omega)
   have huniq : emb=O.orderEmbOfFin hO :=orderEmbOfFin_unique' hO (fun i=>mem_image.mpr ⟨i.1,mem_range.mpr i.2,rfl⟩)
   intro i;exact (congrArg (fun f=>f i) huniq).symm
 have hinv : invEO E O=n*(n-1) / 2:=by
   unfold invEO
   have hbij : (E ×ˢ O).filter (fun p=>p.2 < p.1) =(((range n ×ˢ range n).filter fun q=>q.2 < q.1).image fun q=>(2*q.1,2*q.2+1)):=by
     ext ⟨x,y⟩;simp only[mem_filter,mem_product,mem_image,mem_range,E,O]
     constructor
     . rintro ⟨⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,hlt⟩
       exact ⟨(a,b),⟨⟨ha,hb⟩,by omega⟩,rfl⟩
     . rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hlt⟩,hEq⟩
       cases hEq;exact ⟨⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,by omega⟩
   rw[hbij,card_image_of_injective _ (fun p1 p2 h=>by
     have h1 : 2*p1.1=2*p2.1:=congrArg Prod.fst h
     have h2 : 2*p1.2+1=2*p2.2+1:=congrArg Prod.snd h
     exact Prod.ext (by omega) (by omega)),card_lt_pairs]
 have hmat : (Matrix.of fun i j : Fin n=>-M (2*i.1+1) (2*j.1)) =-(Matrix.of fun i j : Fin n=>M (O.orderEmbOfFin hO i) (E.orderEmbOfFin hE j)):=by
   ext i j;simp[hembE,hembO]
 rw[hmat,Matrix.det_neg,Fintype.card_fin,hinv];congr 1
 have hsum : n*(n-1) / 2+n*(n+1) / 2=n*n:=by
   cases n with
   | zero=>simp
   | succ m =>
     have h1 : 2 ∣ m*(m+1):=(Nat.even_mul_succ_self m).two_dvd
     obtain ⟨t,ht⟩ := h1
     have h2 : (m+1)*(m+1-1)=2*t:=by rw[show m+1-1=m by omega];linarith
     have h3 : (m+1)*(m+1+1)=2*(t+m+1):=by linarith
     rw[h2,h3,Nat.mul_div_right _ (by omega : 0 < 2),Nat.mul_div_right _ (by omega : 0 < 2)];nlinarith
 rw[hsum]
 exact n1m2 (by
   rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
   . have : (k+k)*(k+k)=2*(2*k*k):=by ring
     omega
   . have : (2*k+1)*(2*k+1)=2*(2*k*k+2*k)+1:=by ring
     omega)
lemma asc (k : ℕ) :
   ∑ j ∈ range (k+1),(-1 : ℤ)^j*(Nat.choose k j : ℤ)=if k=0 then 1 else 0:=by
 have h:=add_pow (-1 : ℤ) 1 k
 simp only[neg_add_cancel,one_pow,mul_one] at h
 have hsum : ∑ j ∈ range (k+1),(-1 : ℤ)^j*(Nat.choose k j : ℤ)=(0 : ℤ)^k:=by
   rw[h]
 rw[hsum]
 cases k <;> simp
lemma ascp (i j : ℕ) (hi : 1 ≤ i) :
   ∑ k ∈ range j,(-1 : ℤ)^k*(Nat.choose i k : ℤ) =
     if j=0 then 0 else (-1 : ℤ)^(j-1)*(Nat.choose (i-1) (j-1) : ℤ):=by
 induction j with
 | zero=>simp
 | succ m ih =>
   rw[sum_range_succ,ih]
   cases m with
   | zero=>simp
   | succ r =>
     simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
     have hpas : Nat.choose i (r+1)=Nat.choose (i-1) r+Nat.choose (i-1) (r+1):=by
       cases i with
       | zero=>omega
       | succ a=>simpa[Nat.add_sub_cancel] using Nat.choose_succ_succ a r
     rw[hpas];push_cast;rw[pow_succ];ring
lemma bis (i d : ℕ) :
   ∑ r ∈ range (d+1),(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) =
     if d=i then 1 else 0:=by
 by_cases hdi : d < i
 . rw[if_neg (by omega)]
   refine sum_eq_zero fun r hr=>?_
   rw[mem_range] at hr;rw[Nat.choose_eq_zero_of_lt (by omega : r < i)];simp
 push_neg at hdi
 have hre : ∑ r ∈ range (d+1),(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) =(Nat.choose d i : ℤ)*∑ k ∈ range (d-i+1),(-1 : ℤ)^k*(Nat.choose (d-i) k : ℤ):=by
   rw[mul_sum]
   have hsplit : range (d+1)=range i ∪ Ico i (d+1):=by
     ext x;simp only[mem_union,mem_range,mem_Ico];omega
   rw[hsplit,sum_union (by rw[disjoint_left];intro x h1 h2;simp at h1 h2;omega)]
   have h0 : ∑ r ∈ range i,(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ)=0 :=sum_eq_zero fun r hr=>by rw[Nat.choose_eq_zero_of_lt (mem_range.mp hr)];simp
   rw[h0,zero_add]
   have hbij : Ico i (d+1)=(range (d-i+1)).image (· + i):=by
     ext x;simp only[mem_Ico,mem_image,mem_range]
     constructor
     . intro ⟨h1,h2⟩;exact ⟨x-i,by omega,by omega⟩
     . rintro ⟨k,hk,rfl⟩;omega
   rw[hbij,sum_image (fun a _ b _ h=>by omega)]
   refine sum_congr rfl fun k hk=>?_
   have hki : k+i ≤ d:=by rw[mem_range] at hk;omega
   have hch : Nat.choose d (k+i)*Nat.choose (k+i) i =Nat.choose d i*Nat.choose (d-i) k:=by
     have h1:=Nat.choose_mul (n:=d) (by omega : i ≤ k+i)
     rw[show k+i-i=k by omega] at h1
     exact h1
   have hchZ : (Nat.choose (k+i) i : ℤ)*(Nat.choose d (k+i) : ℤ) =(Nat.choose d i : ℤ)*(Nat.choose (d-i) k : ℤ):=by
     have:=congrArg (Nat.cast : ℕ → ℤ) hch
     push_cast at this;linarith
   have hp : (-1 : ℤ)^(k+i+i)=(-1 : ℤ)^k :=n1m2 (by omega)
   rw[hp,mul_assoc,hchZ];ring
 rw[hre,asc]
 by_cases heq : d=i
 . subst heq;simp
 . have hne : d-i ≠ 0:=by omega
   simp[heq,hne]
lemma vmSum (a b N : ℕ) (ha : a < N) (hb : b < N) :
   ∑ k ∈ range N,(Nat.choose a k : ℤ)*(Nat.choose b k : ℤ)=(Nat.choose (a+b) b : ℤ):=by
 have hsub : ∑ k ∈ range N,(Nat.choose a k : ℤ)*(Nat.choose b k : ℤ) =∑ k ∈ range (a+1),(Nat.choose a k : ℤ)*(Nat.choose b k : ℤ):=by
   symm;refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
   rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : a < k)];simp
 rw[hsub]
 have hv:=Nat.add_choose_eq a b b
 rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>a.choose i*b.choose j) b] at hv
 have hnat : ∑ k ∈ range (a+1),a.choose k*b.choose k=(a+b).choose b:=by
   have h1 : ∑ k ∈ range (a+1),a.choose k*b.choose k =∑ k ∈ range (b+1),a.choose k*b.choose (b-k):=by
     have hmin : ∑ k ∈ range (a+1),a.choose k*b.choose k =∑ k ∈ range (b+1),a.choose k*b.choose k:=by
       by_cases hab : a ≤ b
       . refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
         rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : a < k)];simp
       . symm;refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
         rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : b < k)];simp
     rw[hmin]
     refine sum_congr rfl fun k hk=>?_
     rw[mem_range] at hk;rw[Nat.choose_symm (by omega : k ≤ b)]
   rw[h1,← hv]
 have hcast:=congrArg (Nat.cast : ℕ → ℤ) hnat
 push_cast at hcast;exact hcast
def Mq (n i c : ℕ) : ℤ :=
 if c < 2*n then (if c=2*n-1-i then (-1 : ℤ)^i else 0)
 else Kmat i (c-2*n)
def M1 (n i c : ℕ) : ℤ :=
 if i % 2=0 then Mq n i c else Mq n (i-1) c+Mq n i c
def M2 (n i c : ℕ) : ℤ :=
 if i % 2=0 then Mq n i c
 else ∑ r ∈ Ico (i / 2) n,(-1 : ℤ)^(i / 2+1)*(Nat.choose r (i / 2) : ℤ)*M1 n (2*r+1) c
lemma pfOn_skewA_M1_eq_Mq (n : ℕ) :
   pfOn (skewA (M1 n) (4*n)) (range (2*n))=pfOn (skewA (Mq n) (4*n)) (range (2*n)):=by
 let stage : ℕ → ℕ → ℕ → ℤ := fun k i c =>
   if i % 2=1 ∧ i < 2*k then Mq n (i-1) c+Mq n i c else Mq n i c
 suffices h : ∀ k ≤ n,pfOn (skewA (stage k) (4*n)) (range (2*n)) =pfOn (skewA (Mq n) (4*n)) (range (2*n)) by
   have hn:=h n le_rfl
   rw[← hn]
   refine pfOn_congr_eq _ _ (range (2*n)) fun x hx y hy=>?_
   rw[mem_range] at hx hy;unfold skewA
   refine sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
   have hxm : ∀ col,M1 n x col=stage n x col:=fun col=>by
     simp only[M1,stage]
     rcases Nat.even_or_odd x with ⟨r,rfl⟩ | ⟨r,rfl⟩
     . have : (r+r) % 2=0:=by omega
       simp[this]
     . have : (2*r+1) % 2=1:=by omega
       simp[this,hx]
   have hym : ∀ col,M1 n y col=stage n y col:=fun col=>by
     simp only[M1,stage]
     rcases Nat.even_or_odd y with ⟨r,rfl⟩ | ⟨r,rfl⟩
     . have : (r+r) % 2=0:=by omega
       simp[this]
     . have : (2*r+1) % 2=1:=by omega
       simp[this,hy]
   rw[hxm c,hxm d,hym c,hym d]
 intro k
 induction k with
 | zero =>
   intro _;refine pfOn_congr_eq _ _ _ fun x _ y _=>?_
   congr 1;ext z col;simp[stage]
 | succ k ih =>
   intro hk
   have hstep : stage (k+1)=(fun z col =>
       if z=2*k+1 then stage k (2*k+1) col+1*stage k (2*k) col
       else stage k z col):=by
     ext z col
     by_cases hz : z=2*k+1
     . subst z
       have h1 : (2*k+1) % 2=1:=by omega
       have h2 : (2*k) % 2=0:=by omega
       simp only[stage,h1,h2,↓reduceIte,show ¬ (2*k+1 < 2*k) by omega,
         show 2*k+1 < 2*(k+1) by omega,show (0 : ℕ) ≠ 1 by omega,
         and_self,and_false,false_and,Nat.add_sub_cancel,one_mul]
       ring
     . simp only[stage,hz,↓reduceIte]
       by_cases hodd : z % 2=1
       . have hiff : z < 2*(k+1) ↔ z < 2*k:=by omega
         simp[hodd,hiff]
       . simp[hodd]
   rw[hstep]
   have hcongr : skewA (fun z col =>
       if z=2*k+1 then stage k (2*k+1) col+1*stage k (2*k) col
       else stage k z col) (4*n) =
       eCg (skewA (stage k) (4*n)) (2*k) (2*k+1) 1:=by
     ext x y;exact (skewA_elemCongr (stage k) (4*n) (2*k) (2*k+1) 1 x y).symm
   rw[hcongr,pfOn_congr_elem _ (skewA_diag _ _) (skewA_skew _ _) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega) 1 (by rw[card_range];omega)];exact ih (by omega)
lemma pfOn_skewA_M2_eq_M1 (n : ℕ) :
   pfOn (skewA (M2 n) (4*n)) (range (2*n)) =(∏ j ∈ range n,(-1 : ℤ)^(j+1))*pfOn (skewA (M1 n) (4*n)) (range (2*n)):=by
 let stage : ℕ → ℕ → ℕ → ℤ := fun k i c =>
   if i % 2=1 ∧ i < 2*k then
     ∑ r ∈ Ico (i / 2) n,(-1 : ℤ)^(i / 2+1)*(Nat.choose r (i / 2) : ℤ)*M1 n (2*r+1) c
   else M1 n i c
 suffices h : ∀ k ≤ n,pfOn (skewA (stage k) (4*n)) (range (2*n)) =(∏ j ∈ range k,(-1 : ℤ)^(j+1))*pfOn (skewA (M1 n) (4*n)) (range (2*n)) by
   have hn:=h n le_rfl
   rw[← hn]
   refine pfOn_congr_eq _ _ (range (2*n)) fun x hx y hy=>?_
   rw[mem_range] at hx hy;unfold skewA
   refine sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
   have hxm : ∀ col,M2 n x col=stage n x col:=fun col=>by
     simp only[M2,M1,stage]
     rcases Nat.even_or_odd x with ⟨r,rfl⟩ | ⟨r,rfl⟩
     . have : (r+r) % 2=0:=by omega
       simp[this]
     . have : (2*r+1) % 2=1:=by omega
       simp[this,hx]
   have hym : ∀ col,M2 n y col=stage n y col:=fun col=>by
     simp only[M2,M1,stage]
     rcases Nat.even_or_odd y with ⟨r,rfl⟩ | ⟨r,rfl⟩
     . have : (r+r) % 2=0:=by omega
       simp[this]
     . have : (2*r+1) % 2=1:=by omega
       simp[this,hy]
   rw[hxm c,hxm d,hym c,hym d]
 intro k
 induction k with
 | zero =>
   intro _;simp only[prod_range_zero,one_mul]
   refine pfOn_congr_eq _ _ _ fun x _ y _=>?_
   congr 1;ext z col;simp[stage]
 | succ k ih =>
   intro hk
   let mid : ℕ → ℕ → ℤ := fun z col =>
     if z=2*k+1 then (-1 : ℤ)^(k+1)*stage k (2*k+1) col else stage k z col
   let t : Finset ℕ := (Ioo k n).image (fun r=>2*r+1)
   let f : ℕ → ℤ := fun z=>(-1 : ℤ)^(k+1)*(Nat.choose (z / 2) k : ℤ)
   have hstep : stage (k+1)=lcR mid (2*k+1) t f:=by
     ext z col
     by_cases hz : z=2*k+1
     . subst z
       have h1 : (2*k+1) % 2=1:=by omega
       have hd : (2*k+1) / 2=k:=by omega
       simp only[stage,lcR,mid,h1,hd,↓reduceIte,
         show 2*k+1 < 2*(k+1) by omega,show ¬ (2*k+1 < 2*k) by omega,
         and_self,and_false]
       have hsum_t : ∑ a ∈ t,f a*(if a=2*k+1 then (-1 : ℤ)^(k+1)*M1 n (2*k+1) col else stage k a col) =∑ r ∈ Ioo k n,(-1 : ℤ)^(k+1)*(Nat.choose r k : ℤ)*M1 n (2*r+1) col:=by
         unfold t
         rw[sum_image (fun a _ b _ h=>by omega)]
         refine sum_congr rfl fun r hr=>?_
         rw[mem_Ioo] at hr
         have hne : 2*r+1 ≠ 2*k+1:=by omega
         have hdr : (2*r+1) / 2=r:=by omega
         have hst : stage k (2*r+1) col=M1 n (2*r+1) col:=by
           simp[stage,show ¬ (2*r+1 < 2*k) by omega]
         rw[if_neg hne,hst];simp[f,hdr]
       rw[hsum_t]
       have hico : Ico k n=insert k (Ioo k n):=by
         ext r;simp only[mem_Ico,mem_insert,mem_Ioo];omega
       rw[hico,sum_insert (by simp[mem_Ioo]),Nat.choose_self,Nat.cast_one,mul_one]
     . simp only[stage,lcR,mid,hz,↓reduceIte]
       by_cases hodd : z % 2=1
       . have hiff : z < 2*(k+1) ↔ z < 2*k:=by omega
         simp[hodd,hiff]
       . simp[hodd]
   rw[hstep]
   have hts : t ⊆ range (2*n):=by
     intro a ha;simp only[t,mem_image,mem_Ioo] at ha
     obtain ⟨r,⟨_,hrn⟩,rfl⟩ := ha;exact mem_range.mpr (by omega)
   have hit : 2*k+1 ∉ t:=by
     intro h;simp only[t,mem_image,mem_Ioo] at h
     obtain ⟨r,⟨hrk,_⟩,heq⟩ := h;omega
   rw[pfOn_skewA_linCombRow mid (4*n) (mem_range.mpr (by omega)) hts hit (by rw[card_range];omega) f]
   have hsc : skewA mid (4*n)=scC (skewA (stage k) (4*n)) (2*k+1) ((-1 : ℤ)^(k+1)):=by
     ext x y;exact (skewA_scaleCongr (stage k) (4*n) (2*k+1) ((-1 : ℤ)^(k+1)) x y).symm
   rw[hsc,pfOn_scale _ (skewA_skew _ _) (mem_range.mpr (by omega)) _ (by rw[card_range];omega),ih (by omega),prod_range_succ];ring
lemma M2_even (n j c : ℕ) : M2 n (2*j) c=Mq n (2*j) c:=by
 simp[M2]
lemma M2_odd_hi_even (n i d : ℕ) (hi : i < n) (hd : d < n) :
   M2 n (2*i+1) (2*n+2*d)=if d=i then 1 else 0:=by
 have h1 : (2*i+1) % 2=1:=by omega
 have h2 : (2*i+1) / 2=i:=by omega
 simp only[M2,h1,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,h2]
 have hterm : ∀ r ∈ Ico i n,(-1 : ℤ)^(i+1)*(Nat.choose r i : ℤ)*M1 n (2*r+1) (2*n+2*d) =(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ):=by
   intro r _
   have hrodd : (2*r+1) % 2=1:=by omega
   have hsub : 2*n+2*d-2*n=2*d:=by omega
   simp only[M1,hrodd,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,Nat.add_sub_cancel,
     Mq,show ¬ (2*n+2*d < 2*n) by omega,hsub,Kmat_even_even,Kmat_odd_even,add_zero]
   have hp : (-1 : ℤ)^(i+1)*(-1 : ℤ)^(r+1)=(-1 : ℤ)^(r+i):=by
     rw[← pow_add];exact n1m2 (by omega)
   calc (-1 : ℤ)^(i+1)*↑(r.choose i)*((-1 : ℤ)^(r+1)*↑(d.choose r))
       = ((-1 : ℤ)^(i+1)*(-1 : ℤ)^(r+1))*↑(r.choose i)*↑(d.choose r):=by ring
     _=(-1 : ℤ)^(r+i)*↑(r.choose i)*↑(d.choose r):=by rw[hp]
 rw[sum_congr rfl hterm,← bis i d]
 have hzero1 : ∀ r ∈ Ico i n,r ∉ range (d+1) →
     (-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ)=0:=by
   intro r _ hr;rw[mem_range] at hr
   rw[Nat.choose_eq_zero_of_lt (by omega : d < r)];simp
 have hzero2 : ∀ r ∈ range (d+1),r ∉ Ico i n →
     (-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ)=0:=by
   intro r hr hri;rw[mem_range] at hr;rw[mem_Ico] at hri
   have : r < i:=by omega
   rw[Nat.choose_eq_zero_of_lt this];simp
 have hs1 : ∑ r ∈ Ico i n ∩ range (d+1),(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) =∑ r ∈ Ico i n,(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) :=sum_subset inter_subset_left fun r hr hnot=>hzero1 r hr (fun hd'=>hnot (mem_inter.mpr ⟨hr,hd'⟩))
 have hs2 : ∑ r ∈ Ico i n ∩ range (d+1),(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) =∑ r ∈ range (d+1),(-1 : ℤ)^(r+i)*(Nat.choose r i : ℤ)*(Nat.choose d r : ℤ) :=sum_subset inter_subset_right fun r hr hnot=>hzero2 r hr (fun hi'=>hnot (mem_inter.mpr ⟨hi',hr⟩))
 rw[← hs1,hs2]
lemma M2_odd_hi_odd (n i d : ℕ) (hi : i < n) :
   M2 n (2*i+1) (2*n+2*d+1)=0:=by
 have h1 : (2*i+1) % 2=1:=by omega
 have h2 : (2*i+1) / 2=i:=by omega
 simp only[M2,h1,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,h2]
 refine sum_eq_zero fun r _=>?_
 have hrodd : (2*r+1) % 2=1:=by omega
 have hsub : 2*n+2*d+1-2*n=2*d+1:=by omega
 simp only[M1,hrodd,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,Nat.add_sub_cancel,
   Mq,show ¬ (2*n+2*d+1 < 2*n) by omega,hsub,Kmat_even_odd,Kmat_odd_odd]
 rw[pow_succ];ring
lemma M2_even_hi_even (n j d : ℕ) :
   M2 n (2*j) (2*n+2*d)=(-1 : ℤ)^(j+1)*(Nat.choose d j : ℤ):=by
 have hsub : 2*n+2*d-2*n=2*d:=by omega
 simp[M2,Mq,show ¬ (2*n+2*d < 2*n) by omega,hsub,Kmat_even_even]
lemma M2_even_hi_odd (n j d : ℕ) :
   M2 n (2*j) (2*n+2*d+1)=(-1 : ℤ)^j*(Nat.choose d j : ℤ):=by
 have hsub : 2*n+2*d+1-2*n=2*d+1:=by omega
 simp[M2,Mq,show ¬ (2*n+2*d+1 < 2*n) by omega,hsub,Kmat_even_odd]
lemma skewA_split_half (A : ℕ → ℕ → ℤ) (m i j : ℕ) :
   skewA A (2*m) i j =skewA A m i j +((∑ c ∈ range m,A i c)*(∑ d ∈ range m,A j (m+d)) - (∑ d ∈ range m,A i (m+d))*(∑ c ∈ range m,A j c)) +skewA (fun x k=>A x (m+k)) m i j:=by
 unfold skewA
 have hrange : range (2*m)=range m ∪ (range m).image (m + ·):=by
   ext x;simp only[mem_union,mem_range,mem_image]
   constructor
   . intro hx
     by_cases h : x < m
     . exact Or.inl h
     . exact Or.inr ⟨x-m,by omega,by omega⟩
   . rintro (h | ⟨k,hk,rfl⟩) <;> omega
 have hdisj : Disjoint (range m) ((range m).image (m + ·)):=by
   rw[disjoint_left];intro x h1 h2;simp only[mem_range,mem_image] at h1 h2
   obtain ⟨k,_,rfl⟩ := h2;omega
 rw[hrange,sum_union hdisj,sum_image (fun a _ b _ h=>by omega)]
 have hhi : ∑ k ∈ range m,∑ d ∈ (range m ∪ (range m).image (m + ·)).filter (m+k < ·),(A i (m+k)*A j d-A i d*A j (m+k)) =∑ k ∈ range m,∑ l ∈ (range m).filter (k < ·),(A i (m+k)*A j (m+l)-A i (m+l)*A j (m+k)):=by
   refine sum_congr rfl fun k _=>?_
   have hf : (range m ∪ (range m).image (m + ·)).filter (m+k < ·) =((range m).filter (k < ·)).image (m + ·):=by
     ext x;simp only[mem_filter,mem_union,mem_range,mem_image]
     constructor
     . rintro ⟨hx | ⟨l,hl,rfl⟩,hlt⟩
       . omega
       . exact ⟨l,⟨hl,by omega⟩,rfl⟩
     . rintro ⟨l,⟨hl,hkl⟩,rfl⟩
       exact ⟨Or.inr ⟨l,hl,rfl⟩,by omega⟩
   rw[hf,sum_image (fun a _ b _ h=>by omega)]
 have hlo : ∑ c ∈ range m,∑ d ∈ (range m ∪ (range m).image (m + ·)).filter (c < ·),(A i c*A j d-A i d*A j c) =(∑ c ∈ range m,∑ d ∈ (range m).filter (c < ·),(A i c*A j d-A i d*A j c)) +((∑ c ∈ range m,A i c)*(∑ d ∈ range m,A j (m+d)) - (∑ d ∈ range m,A i (m+d))*(∑ c ∈ range m,A j c)):=by
   have hinner : ∀ c ∈ range m,∑ d ∈ (range m ∪ (range m).image (m + ·)).filter (c < ·),(A i c*A j d-A i d*A j c) =(∑ d ∈ (range m).filter (c < ·),(A i c*A j d-A i d*A j c)) +∑ l ∈ range m,(A i c*A j (m+l)-A i (m+l)*A j c):=by
     intro c hc;rw[mem_range] at hc
     have hf : (range m ∪ (range m).image (m + ·)).filter (c < ·) =(range m).filter (c < ·) ∪ (range m).image (m + ·):=by
       ext x;simp only[mem_filter,mem_union,mem_range,mem_image]
       constructor
       . rintro ⟨hx | ⟨l,hl,rfl⟩,hlt⟩
         . exact Or.inl ⟨hx,hlt⟩
         . exact Or.inr ⟨l,hl,rfl⟩
       . rintro (⟨hx,hlt⟩ | ⟨l,hl,rfl⟩)
         . exact ⟨Or.inl hx,hlt⟩
         . exact ⟨Or.inr ⟨l,hl,rfl⟩,by omega⟩
     rw[hf,sum_union (Disjoint.mono_left (filter_subset _ _) hdisj),sum_image (fun a _ b _ h=>by omega)]
   rw[sum_congr rfl hinner,sum_add_distrib];congr 1;simp_rw[sum_sub_distrib,← mul_sum,← sum_mul];rw[← mul_sum]
 rw[hhi,hlo]
def Ufn (i j : ℕ) : ℤ := if i < j then 1 else if j < i then -1 else 0
def Xfn (i j : ℕ) : ℤ :=(-1 : ℤ)^i*(Nat.choose j i : ℤ)+(-1 : ℤ)^j*(Nat.choose i j : ℤ)-1
lemma skewA_paired_zero (f g : ℕ → ℤ) (n : ℕ)
   (hf : ∀ d < n,f (2*d)+f (2*d+1)=0)
   (hg : ∀ d < n,g (2*d)+g (2*d+1)=0)
   (hpair : ∀ d < n,f (2*d)*g (2*d+1)-f (2*d+1)*g (2*d)=0) :
   ∑ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(f c*g d-f d*g c)=0:=by
 have hsplit_sum : ∀ (m : ℕ) (h : ℕ → ℤ),∑ x ∈ range (2*m),h x =∑ a ∈ range m,(h (2*a)+h (2*a+1)):=by
   intro m h
   induction m with
   | zero=>simp
   | succ m ihm =>
     rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
       sum_range_succ,add_assoc]
 rw[hsplit_sum n]
 refine sum_eq_zero fun a ha=>?_
 rw[mem_range] at ha
 have hsum_hi : ∀ x,x ∈ ({2*a,2*a+1} : Finset ℕ) →
     ∑ d ∈ (range (2*n)).filter (2*a+1 < ·),(f x*g d-f d*g x)=0:=by
   intro x _
   have hfhi : (range (2*n)).filter (2*a+1 < ·) =((Ico (a+1) n).image (2 * ·)) ∪ ((Ico (a+1) n).image (2 * · + 1)):=by
     ext d;simp only[mem_filter,mem_range,mem_union,mem_image,mem_Ico]
     constructor
     . intro ⟨hd,hgt⟩
       rcases Nat.even_or_odd d with ⟨b,rfl⟩ | ⟨b,rfl⟩
       . exact Or.inl ⟨b,⟨by omega,by omega⟩,by omega⟩
       . exact Or.inr ⟨b,⟨by omega,by omega⟩,by omega⟩
     . rintro (⟨b,⟨h1,h2⟩,rfl⟩ | ⟨b,⟨h1,h2⟩,rfl⟩) <;> omega
   have hdisj : Disjoint ((Ico (a+1) n).image (2 * ·)) ((Ico (a+1) n).image (2 * · + 1)):=by
     rw[disjoint_left];intro d h1 h2;simp only[mem_image] at h1 h2
     obtain ⟨b1,_,rfl⟩ := h1;obtain ⟨b2,_,hEq⟩ := h2;omega
   rw[hfhi,sum_union hdisj,sum_image (fun u _ v _ h=>by omega),sum_image (fun u _ v _ h=>by omega),← sum_add_distrib]
   refine sum_eq_zero fun b hb=>?_
   rw[mem_Ico] at hb
   have hgb:=hg b hb.2
   calc f x*g (2*b)-f (2*b)*g x+(f x*g (2*b+1)-f (2*b+1)*g x)
       = f x*(g (2*b)+g (2*b+1))-(f (2*b)+f (2*b+1))*g x:=by ring
     _=0:=by rw[hgb,hf b hb.2];ring
 have h1 : (range (2*n)).filter (2*a < ·) =insert (2*a+1) ((range (2*n)).filter (2*a+1 < ·)):=by
   ext d;simp only[mem_filter,mem_range,mem_insert];omega
 rw[h1,sum_insert (by simp),hsum_hi (2*a) (by simp),hsum_hi (2*a+1) (by simp),add_zero,add_zero];exact hpair a ha
lemma M2_odd_lo_block (n i d : ℕ) (hd : d < n) :
   M2 n (2*i+1) (2*d)+M2 n (2*i+1) (2*d+1)=0:=by
 have h1 : (2*i+1) % 2=1:=by omega
 have h2 : (2*i+1) / 2=i:=by omega
 simp only[M2,h1,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,h2,← sum_add_distrib]
 refine sum_eq_zero fun r hr=>?_
 rw[mem_Ico] at hr
 have hrodd : (2*r+1) % 2=1:=by omega
 have hlt1 : 2*d < 2*n:=by omega
 have hlt2 : 2*d+1 < 2*n:=by omega
 simp only[M1,hrodd,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,Nat.add_sub_cancel,
   Mq,hlt1,hlt2]
 have hp1 : (-1 : ℤ)^(2*r)=1:=by rw[pow_mul];norm_num
 have hp2 : (-1 : ℤ)^(2*r+1) = -1:=by rw[pow_succ,pow_mul];norm_num
 rw[hp1,hp2]
 by_cases hrd : r=n-1-d
 . have he1 : 2*d=2*n-1-(2*r+1):=by omega
   have he2 : 2*d+1=2*n-1-2*r:=by omega
   have hn1 : 2*d ≠ 2*n-1-2*r:=by omega
   have hn2 : 2*d+1 ≠ 2*n-1-(2*r+1):=by omega
   rw[if_neg hn1,if_pos he1,if_pos he2,if_neg hn2];ring
 . have hn1 : 2*d ≠ 2*n-1-2*r:=by omega
   have hn2 : 2*d ≠ 2*n-1-(2*r+1):=by omega
   have hn3 : 2*d+1 ≠ 2*n-1-2*r:=by omega
   have hn4 : 2*d+1 ≠ 2*n-1-(2*r+1):=by omega
   simp[hn1,hn2,hn3,hn4]
lemma M2_odd_lo_even (n i d : ℕ) (hi : i < n) (hd : d < n) :
   M2 n (2*i+1) (2*d) =-((-1 : ℤ)^(i+1)*(Nat.choose (n-1-d) i : ℤ)):=by
 have h1 : (2*i+1) % 2=1:=by omega
 have h2 : (2*i+1) / 2=i:=by omega
 simp only[M2,h1,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,h2]
 have hlt : 2*d < 2*n:=by omega
 have hterm : ∀ r ∈ Ico i n,(-1 : ℤ)^(i+1)*(Nat.choose r i : ℤ)*M1 n (2*r+1) (2*d) =
       if r=n-1-d then -((-1 : ℤ)^(i+1)*(Nat.choose (n-1-d) i : ℤ)) else 0:=by
   intro r hr;rw[mem_Ico] at hr
   have hrodd : (2*r+1) % 2=1:=by omega
   simp only[M1,hrodd,show (1 : ℕ) ≠ 0 by omega,↓reduceIte,Nat.add_sub_cancel,Mq,hlt]
   have hp2 : (-1 : ℤ)^(2*r+1) = -1:=by rw[pow_succ,pow_mul];norm_num
   by_cases hrd : r=n-1-d
   . subst hrd
     have he1 : 2*d=2*n-1-(2*(n-1-d)+1):=by omega
     have hn1 : 2*d ≠ 2*n-1-2*(n-1-d):=by omega
     rw[if_neg hn1,if_pos he1,if_pos rfl,hp2];ring
   . have hn1 : 2*d ≠ 2*n-1-2*r:=by omega
     have hn2 : 2*d ≠ 2*n-1-(2*r+1):=by omega
     simp[hrd,hn1,hn2]
 rw[sum_congr rfl hterm,sum_ite_eq']
 by_cases hmem : n-1-d ∈ Ico i n
 . simp[hmem]
 . simp only[hmem,↓reduceIte];rw[mem_Ico] at hmem
   have hlt_i : n-1-d < i:=by omega
   rw[Nat.choose_eq_zero_of_lt hlt_i];simp
lemma M2_odd_lo_odd (n i d : ℕ) (hi : i < n) (hd : d < n) :
   M2 n (2*i+1) (2*d+1) =(-1 : ℤ)^(i+1)*(Nat.choose (n-1-d) i : ℤ):=by
 have hb:=M2_odd_lo_block n i d hd
 rw[M2_odd_lo_even n i d hi hd] at hb;linarith
lemma B2_even_even (n i j : ℕ) (hi : i < n) (hj : j < n) :
   skewA (M2 n) (4*n) (2*i) (2*j) = -Ufn i j:=by
 rw[show 4*n=2*(2*n) by omega,skewA_split_half]
 have hhihi : skewA (fun x k=>M2 n x (2*n+k)) (2*n) (2*i) (2*j)=0:=by
   unfold skewA
   refine skewA_paired_zero (fun k=>M2 n (2*i) (2*n+k)) (fun k=>M2 n (2*j) (2*n+k)) n ?_ ?_ ?_
   . intro d _;rw[show 2*n+(2*d+1)=2*n+2*d+1 by omega,
       M2_even_hi_even,M2_even_hi_odd,pow_succ];ring
   . intro d _;rw[show 2*n+(2*d+1)=2*n+2*d+1 by omega,
       M2_even_hi_even,M2_even_hi_odd,pow_succ];ring
   . intro d _;rw[show 2*n+(2*d+1)=2*n+2*d+1 by omega,
       M2_even_hi_even,M2_even_hi_odd,M2_even_hi_even,M2_even_hi_odd,pow_succ,pow_succ];ring
 have hsum_hi : ∀ k,∑ d ∈ range (2*n),M2 n (2*k) (2*n+d)=0:=by
   intro k
   have hpair : ∀ m,∑ d ∈ range (2*m),M2 n (2*k) (2*n+d) =∑ d ∈ range m,(M2 n (2*k) (2*n+2*d)+M2 n (2*k) (2*n+2*d+1)):=by
     intro m;induction m with
     | zero=>simp
     | succ m ihm =>
       rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
         sum_range_succ,add_assoc]
       ring
   rw[hpair n]
   refine sum_eq_zero fun d _=>?_
   rw[M2_even_hi_even,M2_even_hi_odd,pow_succ];ring
 rw[hhihi,hsum_hi i,hsum_hi j,mul_zero,zero_mul,sub_zero,add_zero,add_zero];unfold skewA
 have hval : ∀ k c,c < 2*n → M2 n (2*k) c=if c=2*n-1-2*k then 1 else 0:=by
   intro k c hc
   have hp : (-1 : ℤ)^(2*k)=1:=by rw[pow_mul];norm_num
   simp[M2,Mq,hc,hp]
 have hsum : ∑ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i) c*M2 n (2*j) d-M2 n (2*i) d*M2 n (2*j) c) =(if 2*n-1-2*i < 2*n-1-2*j then (1 : ℤ) else 0) -
     (if 2*n-1-2*j < 2*n-1-2*i then (1 : ℤ) else 0):=by
   have ht : ∀ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i) c*M2 n (2*j) d-M2 n (2*i) d*M2 n (2*j) c) =(if c=2*n-1-2*i then (if c < 2*n-1-2*j then (1 : ℤ) else 0) else 0) -
       (if c=2*n-1-2*j then (if c < 2*n-1-2*i then (1 : ℤ) else 0) else 0):=by
     intro c hc;rw[mem_range] at hc
     rw[sum_sub_distrib];congr 1
     . rw[hval i c hc]
       by_cases hci : c=2*n-1-2*i
       . simp only[hci,↓reduceIte,one_mul]
         rw[sum_congr rfl fun d hd=>hval j d (mem_range.mp (mem_filter.mp hd).1)]
         simp[mem_filter,mem_range,show 2*n-1-2*j < 2*n by omega]
       . simp[hci]
     . rw[hval j c hc]
       by_cases hcj : c=2*n-1-2*j
       . simp only[hcj,↓reduceIte,mul_one]
         rw[sum_congr rfl fun d hd=>hval i d (mem_range.mp (mem_filter.mp hd).1)]
         simp[mem_filter,mem_range,show 2*n-1-2*i < 2*n by omega]
       . simp[hcj]
   rw[sum_congr rfl ht,sum_sub_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega))]
 rw[hsum];unfold Ufn
 by_cases hij : i < j
 . have h1 : ¬ (2*n-1-2*i < 2*n-1-2*j):=by omega
   have h2 : 2*n-1-2*j < 2*n-1-2*i:=by omega
   simp[hij,h1,h2]
 . by_cases hji : j < i
   . have h1 : 2*n-1-2*i < 2*n-1-2*j:=by omega
     have h2 : ¬ (2*n-1-2*j < 2*n-1-2*i):=by omega
     simp[hij,hji,h1,h2]
   . have heq : i=j:=by omega
     subst heq;simp
lemma B2_odd_odd (n i j : ℕ) (hi : i < n) (hj : j < n) :
   skewA (M2 n) (4*n) (2*i+1) (2*j+1)=Ufn i j:=by
 rw[show 4*n=2*(2*n) by omega,skewA_split_half]
 have hlolo : skewA (M2 n) (2*n) (2*i+1) (2*j+1)=0:=by
   unfold skewA
   refine skewA_paired_zero (M2 n (2*i+1)) (M2 n (2*j+1)) n
     (fun d hd=>M2_odd_lo_block n i d hd)
     (fun d hd=>M2_odd_lo_block n j d hd) ?_
   intro d hd
   rw[M2_odd_lo_even n i d hi hd,M2_odd_lo_odd n i d hi hd,M2_odd_lo_even n j d hj hd,M2_odd_lo_odd n j d hj hd];ring
 have hsum_lo : ∀ k < n,∑ c ∈ range (2*n),M2 n (2*k+1) c=0:=by
   intro k _
   have hpair : ∀ m,∑ c ∈ range (2*m),M2 n (2*k+1) c =∑ d ∈ range m,(M2 n (2*k+1) (2*d)+M2 n (2*k+1) (2*d+1)):=by
     intro m;induction m with
     | zero=>simp
     | succ m ihm =>
       rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
         sum_range_succ,add_assoc]
   rw[hpair n]
   exact sum_eq_zero fun d hd=>M2_odd_lo_block n k d (mem_range.mp hd)
 rw[hlolo,hsum_lo i hi,hsum_lo j hj,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
 have hval : ∀ k < n,∀ c < 2*n,M2 n (2*k+1) (2*n+c)=if c=2*k then 1 else 0:=by
   intro k hk c hc
   rcases Nat.even_or_odd c with ⟨d,rfl⟩ | ⟨d,rfl⟩
   . rw[show d+d=2*d by omega,M2_odd_hi_even n k d hk (by omega)]
     by_cases hdk : d=k
     . subst hdk;simp
     . simp[hdk,show 2*d ≠ 2*k by omega]
   . rw[show 2*n+(2*d+1)=2*n+2*d+1 by omega,M2_odd_hi_odd n k d hk]
     simp[show 2*d+1 ≠ 2*k by omega]
 unfold skewA
 have ht : ∀ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i+1) (2*n+c)*M2 n (2*j+1) (2*n+d) - M2 n (2*i+1) (2*n+d)*M2 n (2*j+1) (2*n+c)) =(if c=2*i then (if c < 2*j then (1 : ℤ) else 0) else 0) -
     (if c=2*j then (if c < 2*i then (1 : ℤ) else 0) else 0):=by
   intro c hc;rw[mem_range] at hc
   rw[sum_sub_distrib];congr 1
   . rw[hval i hi c hc]
     by_cases hci : c=2*i
     . simp only[hci,↓reduceIte,one_mul]
       rw[sum_congr rfl fun d hd=>hval j hj d (mem_range.mp (mem_filter.mp hd).1)]
       simp[mem_filter,mem_range,show 2*j < 2*n by omega]
     . simp[hci]
   . rw[hval j hj c hc]
     by_cases hcj : c=2*j
     . simp only[hcj,↓reduceIte,mul_one]
       rw[sum_congr rfl fun d hd=>hval i hi d (mem_range.mp (mem_filter.mp hd).1)]
       simp[mem_filter,mem_range,show 2*i < 2*n by omega]
     . simp[hcj]
 rw[sum_congr rfl ht,sum_sub_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega))];unfold Ufn
 by_cases hij : i < j
 . simp[hij,show 2*i < 2*j by omega,show ¬ (2*j < 2*i) by omega]
 . by_cases hji : j < i
   . simp[hij,hji,show ¬ (2*i < 2*j) by omega,show 2*j < 2*i by omega]
   . have heq : i=j:=by omega
     subst heq;simp
lemma B2_odd_even (n i j : ℕ) (hi : i < n) (hj : j < n) :
   skewA (M2 n) (4*n) (2*i+1) (2*j)=Xfn i j:=by
 rw[show 4*n=2*(2*n) by omega,skewA_split_half]
 have hlolo : skewA (M2 n) (2*n) (2*i+1) (2*j)=(-1 : ℤ)^i*(Nat.choose j i : ℤ):=by
   unfold skewA
   have hev : ∀ c < 2*n,M2 n (2*j) c=if c=2*n-1-2*j then 1 else 0:=by
     intro c hc;have hp : (-1 : ℤ)^(2*j)=1:=by rw[pow_mul];norm_num
     simp[M2,Mq,hc,hp]
   set p:=2*n-1-2*j
   have hp_lt : p < 2*n:=by omega
   have hsplit : ∑ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i+1) c*M2 n (2*j) d-M2 n (2*i+1) d*M2 n (2*j) c) =(∑ c ∈ (range (2*n)).filter (· < p),M2 n (2*i+1) c) -
       (∑ d ∈ (range (2*n)).filter (p < ·),M2 n (2*i+1) d):=by
     have ht : ∀ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i+1) c*M2 n (2*j) d-M2 n (2*i+1) d*M2 n (2*j) c) =(if c < p then M2 n (2*i+1) c else 0) -
         (if c=p then ∑ d ∈ (range (2*n)).filter (p < ·),M2 n (2*i+1) d else 0):=by
       intro c hc;rw[mem_range] at hc
       rw[sum_sub_distrib];congr 1
       . rw[sum_congr rfl fun d hd=>by rw[hev d (mem_range.mp (mem_filter.mp hd).1)]]
         rw[← mul_sum,sum_ite_eq'];simp only[mem_filter,mem_range,hp_lt,true_and]
         by_cases hcp : c < p <;> simp[hcp]
       . rw[hev c hc]
         by_cases hcp : c=p
         . subst hcp;simp
         . simp[hcp]
     rw[sum_congr rfl ht,sum_sub_distrib,sum_ite_eq',if_pos (mem_range.mpr hp_lt)];congr 1;rw[sum_filter]
   rw[hsplit]
   set b:=n-1-j
   have hp_eq : p=2*b+1:=by omega
   have hlt_sum : ∑ c ∈ (range (2*n)).filter (· < p),M2 n (2*i+1) c =M2 n (2*i+1) (2*b):=by
     have hf : (range (2*n)).filter (· < p)=insert (2*b) (range (2*b)):=by
       ext x;simp only[mem_filter,mem_range,mem_insert];omega
     rw[hf,sum_insert (by simp)]
     have hpre : ∀ m ≤ n,∑ c ∈ range (2*m),M2 n (2*i+1) c=0:=by
       intro m;induction m with
       | zero=>intro _;simp
       | succ m ihm =>
         intro hm
         rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,
           ihm (by omega),zero_add,M2_odd_lo_block n i m (by omega)]
     rw[hpre b (by omega),add_zero]
   have hgt_sum : ∑ d ∈ (range (2*n)).filter (p < ·),M2 n (2*i+1) d=0:=by
     have hf : (range (2*n)).filter (p < ·) =((Ico (b+1) n).image (2 * ·)) ∪ ((Ico (b+1) n).image (2 * · + 1)):=by
       ext x;simp only[mem_filter,mem_range,mem_union,mem_image,mem_Ico]
       constructor
       . intro ⟨hx,hgt⟩
         rcases Nat.even_or_odd x with ⟨r,rfl⟩ | ⟨r,rfl⟩
         . exact Or.inl ⟨r,⟨by omega,by omega⟩,by omega⟩
         . exact Or.inr ⟨r,⟨by omega,by omega⟩,by omega⟩
       . rintro (⟨r,⟨h1,h2⟩,rfl⟩ | ⟨r,⟨h1,h2⟩,rfl⟩) <;> omega
     have hdisj : Disjoint ((Ico (b+1) n).image (2 * ·)) ((Ico (b+1) n).image (2 * · + 1)):=by
       rw[disjoint_left];intro x h1 h2;simp only[mem_image] at h1 h2
       obtain ⟨r1,_,rfl⟩ := h1;obtain ⟨r2,_,hEq⟩ := h2;omega
     rw[hf,sum_union hdisj,sum_image (fun u _ v _ h=>by omega),sum_image (fun u _ v _ h=>by omega),← sum_add_distrib]
     exact sum_eq_zero fun r hr=>M2_odd_lo_block n i r (mem_Ico.mp hr).2
   rw[hlt_sum,hgt_sum,sub_zero,M2_odd_lo_even n i b hi (by omega),
     show n-1-b=j by omega,pow_succ]
   ring
 have hcross : (∑ c ∈ range (2*n),M2 n (2*i+1) c)*(∑ d ∈ range (2*n),M2 n (2*j) (2*n+d)) -
     (∑ d ∈ range (2*n),M2 n (2*i+1) (2*n+d))*(∑ c ∈ range (2*n),M2 n (2*j) c) = -1:=by
   have hlo_odd : ∑ c ∈ range (2*n),M2 n (2*i+1) c=0:=by
     have hpre : ∀ m ≤ n,∑ c ∈ range (2*m),M2 n (2*i+1) c=0:=by
       intro m;induction m with
       | zero=>intro _;simp
       | succ m ihm =>
         intro hm
         rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,
           ihm (by omega),zero_add,M2_odd_lo_block n i m (by omega)]
     exact hpre n le_rfl
   have hhi_odd : ∑ d ∈ range (2*n),M2 n (2*i+1) (2*n+d)=1:=by
     have hval : ∀ d ∈ range (2*n),M2 n (2*i+1) (2*n+d)=if d=2*i then 1 else 0:=by
       intro d hd;rw[mem_range] at hd
       rcases Nat.even_or_odd d with ⟨r,rfl⟩ | ⟨r,rfl⟩
       . rw[show r+r=2*r by omega,M2_odd_hi_even n i r hi (by omega)]
         by_cases hri : r=i
         . subst hri;simp
         . simp[hri,show 2*r ≠ 2*i by omega]
       . rw[show 2*n+(2*r+1)=2*n+2*r+1 by omega,M2_odd_hi_odd n i r hi]
         simp[show 2*r+1 ≠ 2*i by omega]
     rw[sum_congr rfl hval,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
   have hlo_even : ∑ c ∈ range (2*n),M2 n (2*j) c=1:=by
     have hval : ∀ c ∈ range (2*n),M2 n (2*j) c=if c=2*n-1-2*j then 1 else 0:=by
       intro c hc;rw[mem_range] at hc
       have hp : (-1 : ℤ)^(2*j)=1:=by rw[pow_mul];norm_num
       simp[M2,Mq,hc,hp]
     rw[sum_congr rfl hval,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
   rw[hlo_odd,hhi_odd,hlo_even];ring
 have hhihi : skewA (fun x k=>M2 n x (2*n+k)) (2*n) (2*i+1) (2*j) =(-1 : ℤ)^j*(Nat.choose i j : ℤ):=by
   unfold skewA
   have hval : ∀ c < 2*n,M2 n (2*i+1) (2*n+c)=if c=2*i then 1 else 0:=by
     intro c hc
     rcases Nat.even_or_odd c with ⟨r,rfl⟩ | ⟨r,rfl⟩
     . rw[show r+r=2*r by omega,M2_odd_hi_even n i r hi (by omega)]
       by_cases hri : r=i
       . subst hri;simp
       . simp[hri,show 2*r ≠ 2*i by omega]
     . rw[show 2*n+(2*r+1)=2*n+2*r+1 by omega,M2_odd_hi_odd n i r hi]
       simp[show 2*r+1 ≠ 2*i by omega]
   have ht : ∀ c ∈ range (2*n),∑ d ∈ (range (2*n)).filter (c < ·),(M2 n (2*i+1) (2*n+c)*M2 n (2*j) (2*n+d) - M2 n (2*i+1) (2*n+d)*M2 n (2*j) (2*n+c)) =(if c=2*i then ∑ d ∈ (range (2*n)).filter (2*i < ·),M2 n (2*j) (2*n+d) else 0) -
       (if c < 2*i then M2 n (2*j) (2*n+c) else 0):=by
     intro c hc;rw[mem_range] at hc
     rw[sum_sub_distrib];congr 1
     . rw[hval c hc]
       by_cases hci : c=2*i
       . subst hci;simp
       . simp[hci]
     . rw[sum_congr rfl fun d hd=>by rw[hval d (mem_range.mp (mem_filter.mp hd).1)]]
       rw[← sum_mul,sum_ite_eq']
       simp only[mem_filter,mem_range,show 2*i < 2*n by omega,true_and]
       by_cases hci : c < 2*i <;> simp[hci]
   rw[sum_congr rfl ht,sum_sub_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
   have hlt0 : ∑ c ∈ range (2*n),(if c < 2*i then M2 n (2*j) (2*n+c) else 0)=0:=by
     rw[← sum_filter]
     have hf : (range (2*n)).filter (· < 2*i)=range (2*i):=by
       ext x;simp only[mem_filter,mem_range];omega
     rw[hf]
     have hpre : ∀ m,∑ c ∈ range (2*m),M2 n (2*j) (2*n+c)=0:=by
       intro m;induction m with
       | zero=>simp
       | succ m ihm =>
         rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
           zero_add,show 2*n+(2*m+1)=2*n+2*m+1 by omega,
           M2_even_hi_even,M2_even_hi_odd,pow_succ];ring
     exact hpre i
   have hgt : ∑ d ∈ (range (2*n)).filter (2*i < ·),M2 n (2*j) (2*n+d) =M2 n (2*j) (2*n+2*i+1):=by
     have hf : (range (2*n)).filter (2*i < ·) =insert (2*i+1) (((Ico (i+1) n).image (2 * ·)) ∪ ((Ico (i+1) n).image (2 * · + 1))):=by
       ext x;simp only[mem_filter,mem_range,mem_insert,mem_union,mem_image,mem_Ico]
       constructor
       . intro ⟨hx,hgt⟩
         by_cases h1 : x=2*i+1
         . exact Or.inl h1
         . rcases Nat.even_or_odd x with ⟨r,rfl⟩ | ⟨r,rfl⟩
           . exact Or.inr (Or.inl ⟨r,⟨by omega,by omega⟩,by omega⟩)
           . exact Or.inr (Or.inr ⟨r,⟨by omega,by omega⟩,by omega⟩)
       . rintro (rfl | ⟨r,⟨h1,h2⟩,rfl⟩ | ⟨r,⟨h1,h2⟩,rfl⟩) <;> omega
     have hdisj : Disjoint ((Ico (i+1) n).image (2 * ·)) ((Ico (i+1) n).image (2 * · + 1)):=by
       rw[disjoint_left];intro x h1 h2;simp only[mem_image] at h1 h2
       obtain ⟨r1,_,rfl⟩ := h1;obtain ⟨r2,_,hEq⟩ := h2;omega
     have hnotmem : 2*i+1 ∉ ((Ico (i+1) n).image (2 * ·)) ∪ ((Ico (i+1) n).image (2 * · + 1)):=by
       simp only[mem_union,mem_image,mem_Ico];push_neg
       exact ⟨fun r _=>by omega,fun r hr=>by omega⟩
     rw[hf,sum_insert hnotmem,sum_union hdisj,sum_image (fun u _ v _ h=>by omega),sum_image (fun u _ v _ h=>by omega),← sum_add_distrib]
     have htail : ∑ r ∈ Ico (i+1) n,(M2 n (2*j) (2*n+2*r)+M2 n (2*j) (2*n+(2*r+1)))=0 :=sum_eq_zero fun r _=>by
         rw[show 2*n+(2*r+1)=2*n+2*r+1 by omega,
           M2_even_hi_even,M2_even_hi_odd,pow_succ];ring
     rw[htail,add_zero,show 2*n+(2*i+1)=2*n+2*i+1 by omega]
   rw[hlt0,sub_zero,hgt,M2_even_hi_odd]
 rw[hlolo,hcross,hhihi];unfold Xfn;ring
def Lfn (i j : ℕ) : ℤ := (-1 : ℤ)^j*(Nat.choose i j : ℤ)
def R2mat (n k x p : ℕ) : ℤ :=
 if x % 2=1 ∧ n-k ≤ x / 2 ∧ x / 2 < n then
   let i:=x / 2
   if p % 2=1 ∧ p / 2 ≤ i then -Lfn i (p / 2)
   else if p=2*i then 1
   else if 1 ≤ i ∧ p=2*(i-1) then -1
   else 0
 else if x=p then 1 else 0
def B3s (n k x y : ℕ) : ℤ :=∑ p ∈ range (2*n),∑ q ∈ range (2*n),R2mat n k x p*R2mat n k y q*skewA (M2 n) (4*n) p q
lemma B3stage_diag (n k x : ℕ) : B3s n k x x=0:=by
 have hsym : B3s n k x x = -B3s n k x x:=by
   unfold B3s
   conv_lhs=>rw[Finset.sum_comm]
   rw[← sum_neg_distrib]
   refine sum_congr rfl fun p _=>?_
   rw[← sum_neg_distrib]
   refine sum_congr rfl fun q _=>?_
   rw[show skewA (M2 n) (4*n) q p = -skewA (M2 n) (4*n) p q from skewA_skew _ _ q p];ring
 omega
lemma B3stage_skew (n k x y : ℕ) : B3s n k x y = -B3s n k y x:=by
 unfold B3s;rw[Finset.sum_comm,← sum_neg_distrib]
 refine sum_congr rfl fun p _=>?_
 rw[← sum_neg_distrib]
 refine sum_congr rfl fun q _=>?_
 rw[skewA_skew];ring
lemma pfOn_B3stage_eq_B2 (n : ℕ) :
   ∀ k ≤ n,pfOn (B3s n k) (range (2*n)) =(∏ j ∈ Ico (n-k) n,(-1 : ℤ)^(j+1))*pfOn (skewA (M2 n) (4*n)) (range (2*n)):=by
 intro k
 induction k with
 | zero =>
   intro _
   simp only[Nat.sub_zero,Ico_self,prod_empty,one_mul]
   refine pfOn_congr_eq _ _ (range (2*n)) fun x hx y hy=>?_
   unfold B3s
   have hR0 : ∀ z p,R2mat n 0 z p=if z=p then 1 else 0:=fun z p=>by
     simp only[R2mat,Nat.sub_zero];split_ifs with h <;> first | omega | rfl
   simp_rw[hR0]
   rw[sum_eq_single x (fun p _ hpx=>by simp[Ne.symm hpx]) (fun h=>absurd hx h)]
   rw[sum_eq_single y (fun q _ hqy=>by simp[Ne.symm hqy]) (fun h=>absurd hy h)]
   simp
 | succ k ih =>
   intro hk
   set i:=n-(k+1)
   have hi_lt : i < n:=by omega
   have hi_eq : n-k=i+1:=by omega
   let mid : ℕ → ℕ → ℤ := scC (B3s n k) (2*i+1) ((-1 : ℤ)^(i+1))
   let t : Finset ℕ :=((range i).image (fun r=>2*r+1)) ∪ ({2*i} ∪ (if 1 ≤ i then {2*(i-1)} else ∅))
   let f : ℕ → ℤ := fun a =>
     if a % 2=1 then -Lfn i (a / 2)
     else if a=2*i then 1
     else if 1 ≤ i ∧ a=2*(i-1) then -1
     else 0
   have hts : t ⊆ range (2*n):=by
     intro a ha;simp only[t,mem_union,mem_image,mem_range,mem_singleton] at ha
     rcases ha with ⟨r,hr,rfl⟩ | rfl | ha3
     . exact mem_range.mpr (by omega)
     . exact mem_range.mpr (by omega)
     . split_ifs at ha3 with h1i
       . rw[mem_singleton] at ha3;subst ha3;exact mem_range.mpr (by omega)
       . exact absurd ha3 (notMem_empty _)
   have hit : 2*i+1 ∉ t:=by
     intro ha;simp only[t,mem_union,mem_image,mem_range,mem_singleton] at ha
     rcases ha with ⟨r,hr,hEq⟩ | hEq | ha3
     . omega
     . omega
     . split_ifs at ha3 with h1i
       . rw[mem_singleton] at ha3;omega
       . exact absurd ha3 (notMem_empty _)
   have hRrow : ∀ p ∈ range (2*n),R2mat n (k+1) (2*i+1) p =(-1 : ℤ)^(i+1)*R2mat n k (2*i+1) p+∑ a ∈ t,f a*R2mat n k a p:=by
     intro p hp;rw[mem_range] at hp
     have hRk_unmod : ∀ a ∈ t,R2mat n k a p=if a=p then 1 else 0:=by
       intro a ha
       simp only[t,mem_union,mem_image,mem_range,mem_singleton] at ha
       rcases ha with ⟨r,hr,rfl⟩ | rfl | ha3
       . simp[R2mat,show ¬ (n-k ≤ (2*r+1) / 2) by omega]
       . simp[R2mat]
       . split_ifs at ha3 with h1i
         . rw[mem_singleton] at ha3;subst ha3;simp[R2mat]
         . exact absurd ha3 (notMem_empty _)
     have hsum_t : ∑ a ∈ t,f a*R2mat n k a p=if p ∈ t then f p else 0:=by
       rw[sum_congr rfl fun a ha=>by rw[hRk_unmod a ha]]
       simp_rw[mul_ite,mul_one,mul_zero];rw[sum_ite_eq']
     rw[hsum_t]
     have hRk_self : R2mat n k (2*i+1) p=if 2*i+1=p then 1 else 0:=by
       simp[R2mat,show ¬ (n-k ≤ (2*i+1) / 2) by omega]
     rw[hRk_self]
     have h1 : (2*i+1) % 2=1:=by omega
     have h2 : (2*i+1) / 2=i:=by omega
     simp only[R2mat,h1,h2,show n-(k+1) ≤ i by omega,hi_lt,and_self,↓reduceIte]
     by_cases hp1 : p=2*i+1
     . subst hp1
       have hnot : 2*i+1 ∉ t:=hit
       simp only[h1,h2,le_rfl,and_self,↓reduceIte,hnot,add_zero,mul_one,Lfn,Nat.choose_self,Nat.cast_one,mul_one];rw[pow_succ];ring
     . simp only[Ne.symm hp1,↓reduceIte,mul_zero,zero_add]
       by_cases hpt : p ∈ t
       . simp only[hpt,↓reduceIte,f]
         by_cases hpodd : p % 2=1
         . have hple : p / 2 ≤ i:=by
             simp only[t,mem_union,mem_image,mem_range,mem_singleton] at hpt
             rcases hpt with ⟨r,hr,rfl⟩ | hEq | ha3
             . omega
             . omega
             . split_ifs at ha3 with h1i
               . rw[mem_singleton] at ha3;omega
               . exact absurd ha3 (notMem_empty _)
           simp[hpodd,hple]
         . simp[hpodd]
       . simp only[hpt,↓reduceIte]
         have hn1 : ¬ (p % 2=1 ∧ p / 2 ≤ i):=by
           rintro ⟨hpodd,hple⟩
           have hlt : p / 2 < i:=by omega
           apply hpt
           simp only[t,mem_union,mem_image,mem_range];exact Or.inl ⟨p / 2,hlt,by omega⟩
         have hn2 : p ≠ 2*i:=fun h=>hpt (by simp[t,h])
         have hn3 : ¬ (1 ≤ i ∧ p=2*(i-1)):=fun ⟨h1i,hEq⟩ =>
           hpt (by simp[t,h1i,hEq])
         simp[hn1,hn2,hn3]
   have hRother : ∀ z p,z ≠ 2*i+1 → R2mat n (k+1) z p=R2mat n k z p:=by
     intro z p hz
     unfold R2mat
     split_ifs <;> first | rfl | omega
   have hEq : pfOn (B3s n (k+1)) (range (2*n)) =pfOn (lcM mid (2*i+1) t f) (range (2*n)):=by
     refine pfOn_congr_eq _ _ (range (2*n)) fun x hx y hy=>?_
     by_cases hxi : x=2*i+1 <;> by_cases hyi : y=2*i+1
     . subst x;subst y;simp[B3stage_diag,lcM]
     . subst x
       have hmid_a : ∀ a ∈ t,mid a y=B3s n k a y:=by
         intro a ha
         have hai : a ≠ 2*i+1:=fun h=>hit (h ▸ ha)
         simp[mid,scC,hai,hyi]
       have hmid_i : mid (2*i+1) y=(-1 : ℤ)^(i+1)*B3s n k (2*i+1) y:=by
         simp[mid,scC,hyi]
       have hlhs_lin : lcM mid (2*i+1) t f (2*i+1) y =(-1 : ℤ)^(i+1)*B3s n k (2*i+1) y+∑ a ∈ t,f a*B3s n k a y:=by
         unfold lcM;rw[if_neg (by simp[hyi]),if_pos rfl,hmid_i]
         congr 1;exact sum_congr rfl fun a ha=>by rw[hmid_a a ha]
       rw[hlhs_lin];unfold B3s;simp_rw[hRother y _ hyi]
       trans (∑ p ∈ range (2*n),∑ q ∈ range (2*n),(((-1 : ℤ)^(i+1)*R2mat n k (2*i+1) p+∑ a ∈ t,f a*R2mat n k a p) *R2mat n k y q*skewA (M2 n) (4*n) p q))
       . refine sum_congr rfl fun p hp=>sum_congr rfl fun q _=>by rw[hRrow p hp]
       simp_rw[add_mul,sum_mul,sum_add_distrib];congr 1
       . rw[mul_sum];refine sum_congr rfl fun p _=>by
           rw[mul_sum];refine sum_congr rfl fun q _=>by ring
       . trans ∑ p ∈ range (2*n),∑ a ∈ t,∑ q ∈ range (2*n),f a*(R2mat n k a p*R2mat n k y q*skewA (M2 n) (4*n) p q)
         . refine sum_congr rfl fun p _=>?_
           rw[Finset.sum_comm]
           refine sum_congr rfl fun a _=>sum_congr rfl fun q _=>by ring
         . rw[Finset.sum_comm]
           refine sum_congr rfl fun a _=>?_
           rw[mul_sum];refine sum_congr rfl fun p _=>by rw[mul_sum]
     . subst y
       have hmid_a : ∀ a ∈ t,mid x a=B3s n k x a:=by
         intro a ha
         have hai : a ≠ 2*i+1:=fun h=>hit (h ▸ ha)
         simp[mid,scC,hai,hxi]
       have hmid_i : mid x (2*i+1)=(-1 : ℤ)^(i+1)*B3s n k x (2*i+1):=by
         simp[mid,scC,hxi]
       have hlhs_lin : lcM mid (2*i+1) t f x (2*i+1) =(-1 : ℤ)^(i+1)*B3s n k x (2*i+1)+∑ a ∈ t,f a*B3s n k x a:=by
         unfold lcM;rw[if_neg (by simp[hxi]),if_neg hxi,if_pos rfl,hmid_i]
         congr 1;exact sum_congr rfl fun a ha=>by rw[hmid_a a ha]
       rw[hlhs_lin];unfold B3s;simp_rw[hRother x _ hxi]
       trans (∑ p ∈ range (2*n),∑ q ∈ range (2*n),(R2mat n k x p*((-1 : ℤ)^(i+1)*R2mat n k (2*i+1) q+∑ a ∈ t,f a*R2mat n k a q) *skewA (M2 n) (4*n) p q))
       . refine sum_congr rfl fun p _=>sum_congr rfl fun q hq=>by rw[hRrow q hq]
       simp_rw[mul_add,add_mul,mul_sum,sum_mul,sum_add_distrib];congr 1
       . refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by ring
       . trans ∑ p ∈ range (2*n),∑ a ∈ t,∑ q ∈ range (2*n),f a*(R2mat n k x p*R2mat n k a q*skewA (M2 n) (4*n) p q)
         . refine sum_congr rfl fun p _=>?_
           rw[Finset.sum_comm]
           refine sum_congr rfl fun a _=>sum_congr rfl fun q _=>by ring
         . rw[Finset.sum_comm]
     . simp only[lcM,hxi,hyi,and_false,↓reduceIte,mid,scC,one_mul];unfold B3s
       refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by
         rw[hRother x p hxi,hRother y q hyi]
   rw[hEq,pfOn_linCombMat mid (scaleCongr_diag _ (B3stage_diag n k) _ _) (scaleCongr_skew _ (B3stage_skew n k) _ _) (mem_range.mpr (by omega)) hts hit (by rw[card_range];omega) f,pfOn_scale _ (B3stage_skew n k) (mem_range.mpr (by omega)) _ (by rw[card_range];omega),ih (by omega)]
   have hico : Ico i n=insert i (Ico (i+1) n):=by
     ext r;simp only[mem_Ico,mem_insert];omega
   rw[← hi_eq] at hico;rw[hico,prod_insert (by simp[mem_Ico];omega),mul_assoc]
lemma B3_odd_even (n i j : ℕ) (hi : i < n) (hj : j < n) :
   B3s n n (2*i+1) (2*j) =-((Nat.choose (i+j) j : ℤ)-if i=j+1 then 1 else 0):=by
 unfold B3s
 have hRj : ∀ q,R2mat n n (2*j) q=if 2*j=q then 1 else 0:=fun q=>by
   simp[R2mat]
 simp_rw[hRj]
 have hqsum : ∀ p,∑ q ∈ range (2*n),R2mat n n (2*i+1) p*(if 2*j=q then 1 else 0) *skewA (M2 n) (4*n) p q=R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*j):=by
   intro p
   rw[sum_eq_single (2*j) (fun q _ hqj=>by simp[Ne.symm hqj]) (fun h=>absurd (mem_range.mpr (by omega)) h)]
   simp
 simp_rw[hqsum]
 have hsplit : ∑ p ∈ range (2*n),R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*j) =(∑ r ∈ range n,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*j)) +(∑ r ∈ range n,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*j)):=by
   have hpre : ∀ m,∑ p ∈ range (2*m),R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*j) =(∑ r ∈ range m,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*j)) +(∑ r ∈ range m,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*j)):=by
     intro m;induction m with
     | zero=>simp
     | succ m ihm =>
       rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
         sum_range_succ,sum_range_succ];ring
   exact hpre n
 rw[hsplit]
 have hodd : ∑ r ∈ range n,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*j) =-(if i=j then (1 : ℤ) else 0)-(Nat.choose (i+j) j : ℤ)+(if i=0 then 1 else 0):=by
   have hterm : ∀ r ∈ range n,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*j) =-Lfn i r*Xfn r j:=by
     intro r hr;rw[mem_range] at hr
     rw[B2_odd_even n r j hr hj]
     have h1 : (2*i+1) % 2=1:=by omega
     have h2 : (2*i+1) / 2=i:=by omega
     have h3 : (2*r+1) % 2=1:=by omega
     have h4 : (2*r+1) / 2=r:=by omega
     simp only[R2mat,h1,h2,h3,h4,Nat.sub_self,Nat.zero_le,hi,and_self,↓reduceIte]
     by_cases hri : r ≤ i
     . simp[hri]
     . simp only[hri,↓reduceIte,show 2*r+1 ≠ 2*i by omega,
         show ¬ (1 ≤ i ∧ 2*r+1=2*(i-1)) by omega,zero_mul,Lfn]
       rw[Nat.choose_eq_zero_of_lt (by omega : i < r)];simp
   rw[sum_congr rfl hterm]
   have h3 : ∑ r ∈ range n,-Lfn i r*Xfn r j =-(∑ r ∈ range n,(Nat.choose i r : ℤ)*(Nat.choose j r : ℤ)) -
       (∑ r ∈ range n,(-1 : ℤ)^(r+j)*(Nat.choose r j : ℤ)*(Nat.choose i r : ℤ)) +
       (∑ r ∈ range n,(-1 : ℤ)^r*(Nat.choose i r : ℤ)):=by
     rw[← sum_neg_distrib,← sum_sub_distrib,← sum_add_distrib]
     refine sum_congr rfl fun r _=>?_
     unfold Lfn Xfn
     have hp1 : (-1 : ℤ)^r*(-1 : ℤ)^r=1:=by
       rw[← pow_add];exact n1m2 (by omega) |>.trans (pow_zero _)
     have hp2 : (-1 : ℤ)^r*(-1 : ℤ)^j=(-1 : ℤ)^(r+j):=(pow_add _ _ _).symm
     calc -((-1 : ℤ)^r*↑(i.choose r))*((-1 : ℤ)^r*↑(j.choose r)+(-1 : ℤ)^j*↑(r.choose j)-1)
         = -(((-1 : ℤ)^r*(-1 : ℤ)^r)*(↑(i.choose r)*↑(j.choose r))) -
           (((-1 : ℤ)^r*(-1 : ℤ)^j)*↑(r.choose j)*↑(i.choose r)) +
           (-1 : ℤ)^r*↑(i.choose r):=by ring
       _ = -(↑(i.choose r)*↑(j.choose r)) -
           (-1 : ℤ)^(r+j)*↑(r.choose j)*↑(i.choose r) +
           (-1 : ℤ)^r*↑(i.choose r):=by rw[hp1,hp2];ring
   rw[h3,vmSum i j n hi hj]
   have hinv_s : ∑ r ∈ range n,(-1 : ℤ)^(r+j)*(Nat.choose r j : ℤ)*(Nat.choose i r : ℤ) =
       if i=j then 1 else 0:=by
     rw[← bis j i]
     symm;refine sum_subset (range_mono (by omega)) fun r _ hr=>?_
     rw[mem_range] at hr;rw[Nat.choose_eq_zero_of_lt (by omega : i < r)];simp
   have halt_s : ∑ r ∈ range n,(-1 : ℤ)^r*(Nat.choose i r : ℤ)=if i=0 then 1 else 0:=by
     rw[← asc i]
     symm;refine sum_subset (range_mono (by omega)) fun r _ hr=>?_
     rw[mem_range] at hr;rw[Nat.choose_eq_zero_of_lt (by omega : i < r)];simp
   rw[hinv_s,halt_s];ring
 have heven : ∑ r ∈ range n,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*j) =(if i=j then (1 : ℤ) else 0)+(if i=j+1 then 1 else 0)-(if i=0 then 1 else 0):=by
   have hterm : ∀ r ∈ range n,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*j) =(if r=i then -Ufn i j else 0)+(if 1 ≤ i ∧ r=i-1 then Ufn (i-1) j else 0):=by
     intro r hr;rw[mem_range] at hr
     rw[B2_even_even n r j hr hj]
     have h1 : (2*i+1) % 2=1:=by omega
     have h2 : (2*i+1) / 2=i:=by omega
     have h3 : (2*r) % 2=0:=by omega
     simp only[R2mat,h1,h2,h3,Nat.sub_self,Nat.zero_le,hi,and_self,
       show (0 : ℕ) ≠ 1 by omega,false_and,↓reduceIte]
     by_cases hri : r=i
     . subst hri;simp[show ¬ (1 ≤ r ∧ r=r-1) by omega]
     . simp only[hri,show 2*r ≠ 2*i by omega,↓reduceIte,zero_add]
       by_cases h1i : 1 ≤ i
       . by_cases hrp : r=i-1
         . subst hrp;simp[h1i]
         . simp[h1i,hrp,show 2*r ≠ 2*(i-1) by omega]
       . simp[h1i]
   rw[sum_congr rfl hterm,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hi)]
   have h2 : ∑ r ∈ range n,(if 1 ≤ i ∧ r=i-1 then Ufn (i-1) j else 0) =
       if 1 ≤ i then Ufn (i-1) j else 0:=by
     by_cases h1i : 1 ≤ i
     . simp only[h1i,true_and,↓reduceIte,sum_ite_eq',mem_range,show i-1 < n by omega]
     . simp[h1i]
   rw[h2];unfold Ufn
   by_cases hi0 : i=0
   . subst hi0;by_cases hj0 : j=0 <;> simp[hj0] <;> split_ifs <;> omega
   . have h1i : 1 ≤ i:=by omega
     simp only[h1i,hi0,↓reduceIte,sub_zero]
     rcases lt_trichotomy i j with hij | rfl | hji
     . simp[hij,show ¬ (j < i) by omega,show i-1 < j by omega,show i ≠ j by omega,
         show i ≠ j+1 by omega]
     . simp[show i-1 < i by omega,show i ≠ i+1 by omega]
     . by_cases hij1 : i=j+1
       . subst hij1;simp[show ¬ (j+1 < j) by omega,show j < j+1 by omega]
       . simp[show ¬ (i < j) by omega,hji,show ¬ (i-1 < j) by omega,
           show j < i-1 by omega,show i ≠ j by omega,hij1]
 rw[hodd,heven];ring
lemma B3_odd_odd (n i j : ℕ) (hi : i < n) (hj : j < n) :
   B3s n n (2*i+1) (2*j+1)=0:=by
 unfold B3s;rw[Finset.sum_comm]
 have hsplit_q : ∀ g : ℕ → ℤ,∑ q ∈ range (2*n),g q =(∑ k ∈ range n,g (2*k+1))+(∑ k ∈ range n,g (2*k)):=by
   intro g
   have hpre : ∀ m,∑ q ∈ range (2*m),g q =(∑ k ∈ range m,g (2*k+1))+(∑ k ∈ range m,g (2*k)):=by
     intro m;induction m with
     | zero=>simp
     | succ m ihm =>
       rw[show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ihm,
         sum_range_succ,sum_range_succ];ring
   exact hpre n
 rw[hsplit_q]
 have hinner_even : ∀ k < n,∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k) *skewA (M2 n) (4*n) p (2*k) =R2mat n n (2*j+1) (2*k) *(-((Nat.choose (i+k) k : ℤ)-if i=k+1 then 1 else 0)):=by
   intro k hk
   have h1 : ∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k) *skewA (M2 n) (4*n) p (2*k) =R2mat n n (2*j+1) (2*k) *∑ p ∈ range (2*n),R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*k):=by
     rw[mul_sum];refine sum_congr rfl fun p _=>by ring
   rw[h1];congr 1
   have hbe:=B3_odd_even n i k hi hk
   unfold B3s at hbe
   have hRk : ∀ q,R2mat n n (2*k) q=if 2*k=q then 1 else 0:=fun q=>by simp[R2mat]
   simp_rw[hRk] at hbe
   have hq1 : ∀ p,∑ q ∈ range (2*n),R2mat n n (2*i+1) p*(if 2*k=q then 1 else 0) *skewA (M2 n) (4*n) p q=R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*k):=by
     intro p
     rw[sum_eq_single (2*k) (fun q _ hqk=>by simp[Ne.symm hqk]) (fun h=>absurd (mem_range.mpr (by omega)) h)]
     simp
   simp_rw[hq1] at hbe;exact hbe
 have hinner_odd : ∀ k < n,∑ p ∈ range (2*n),R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*k+1) =-(if i=0 then (1 : ℤ) else (-1 : ℤ)^i*(Nat.choose (k+1) i : ℤ) +(-1 : ℤ)^k*(Nat.choose (i-1) k : ℤ)):=by
   intro k hk
   rw[hsplit_q]
   have hLU : ∑ r ∈ range n,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*k+1) =-(if i=0 then (if 0 < k then (1 : ℤ) else 0) else (-1 : ℤ)^k*((Nat.choose (i-1) k : ℤ)-(if k=0 then 0 else (Nat.choose (i-1) (k-1) : ℤ)))):=by
     have ht : ∀ r ∈ range n,R2mat n n (2*i+1) (2*r+1)*skewA (M2 n) (4*n) (2*r+1) (2*k+1) =-Lfn i r*Ufn r k:=by
       intro r hr;rw[mem_range] at hr
       rw[B2_odd_odd n r k hr hk]
       have h1 : (2*i+1) % 2=1:=by omega
       have h2 : (2*i+1) / 2=i:=by omega
       have h3 : (2*r+1) % 2=1:=by omega
       have h4 : (2*r+1) / 2=r:=by omega
       simp only[R2mat,h1,h2,h3,h4,Nat.sub_self,Nat.zero_le,hi,and_self,↓reduceIte]
       by_cases hri : r ≤ i
       . simp[hri]
       . simp only[hri,↓reduceIte,show 2*r+1 ≠ 2*i by omega,
           show ¬ (1 ≤ i ∧ 2*r+1=2*(i-1)) by omega,zero_mul,Lfn]
         rw[Nat.choose_eq_zero_of_lt (by omega : i < r)];simp
     rw[sum_congr rfl ht]
     by_cases hi0 : i=0
     . subst hi0
       rw[sum_eq_single 0 (fun r _ hr0=>by simp[Lfn,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]) (fun h=>absurd (mem_range.mpr (by omega)) h)]
       simp[Lfn,Ufn];split_ifs <;> omega
     . have h1i : 1 ≤ i:=by omega
       simp only[hi0,↓reduceIte]
       have hsplit3 : ∑ r ∈ range n,-Lfn i r*Ufn r k =-(∑ r ∈ range k,(-1 : ℤ)^r*(Nat.choose i r : ℤ)) +(∑ r ∈ Ico (k+1) n,(-1 : ℤ)^r*(Nat.choose i r : ℤ)):=by
         have hr1 : range n=range k ∪ insert k (Ico (k+1) n):=by
           ext r;simp only[mem_union,mem_range,mem_insert,mem_Ico];omega
         rw[hr1,sum_union (by rw[disjoint_left];intro r h1 h2;simp at h1 h2;omega),sum_insert (by simp[mem_Ico])]
         have hk0 : -Lfn i k*Ufn k k=0:=by simp[Ufn]
         rw[hk0,zero_add]
         have hlt : ∑ r ∈ range k,-Lfn i r*Ufn r k =-(∑ r ∈ range k,(-1 : ℤ)^r*(Nat.choose i r : ℤ)):=by
           rw[← sum_neg_distrib];refine sum_congr rfl fun r hr=>?_
           rw[mem_range] at hr;simp[Lfn,Ufn,hr]
         have hgt : ∑ r ∈ Ico (k+1) n,-Lfn i r*Ufn r k =∑ r ∈ Ico (k+1) n,(-1 : ℤ)^r*(Nat.choose i r : ℤ):=by
           refine sum_congr rfl fun r hr=>?_
           rw[mem_Ico] at hr;simp[Lfn,Ufn,show ¬ (r < k) by omega,show k < r by omega]
         rw[hlt,hgt]
       rw[hsplit3]
       have htot : ∑ r ∈ range n,(-1 : ℤ)^r*(Nat.choose i r : ℤ)=0:=by
         have h:=asc i
         simp only[hi0,↓reduceIte] at h
         rw[← h];symm;refine sum_subset (range_mono (by omega)) fun r _ hr=>?_
         rw[mem_range] at hr;rw[Nat.choose_eq_zero_of_lt (by omega : i < r)];simp
       have htail : ∑ r ∈ Ico (k+1) n,(-1 : ℤ)^r*(Nat.choose i r : ℤ) =-(∑ r ∈ range (k+1),(-1 : ℤ)^r*(Nat.choose i r : ℤ)):=by
         have hr2 : range n=range (k+1) ∪ Ico (k+1) n:=by
           ext r;simp only[mem_union,mem_range,mem_Ico];omega
         rw[hr2,sum_union (by rw[disjoint_left];intro r h1 h2;simp at h1 h2;omega)] at htot;linarith
       rw[htail,ascp i k h1i,ascp i (k+1) h1i];simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       by_cases hk0 : k=0
       . subst hk0;simp
       . simp only[hk0,↓reduceIte]
         have hp : (-1 : ℤ)^k = -((-1 : ℤ)^(k-1)):=by
           conv_lhs=>rw[show k=(k-1)+1 by omega,pow_succ]
           ring
         rw[hp];ring
   have hImSTX : ∑ r ∈ range n,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*k+1) =-(if i=0 then (if k=0 then (1 : ℤ) else 0) else (-1 : ℤ)^i*(Nat.choose (k+1) i : ℤ) +(-1 : ℤ)^k*(if k=0 then 0 else (Nat.choose (i-1) (k-1) : ℤ))):=by
     have ht : ∀ r ∈ range n,R2mat n n (2*i+1) (2*r)*skewA (M2 n) (4*n) (2*r) (2*k+1) =(if r=i then -Xfn k i else 0)+(if 1 ≤ i ∧ r=i-1 then Xfn k (i-1) else 0):=by
       intro r hr;rw[mem_range] at hr
       rw[skewA_skew,B2_odd_even n k r hk hr]
       have h1 : (2*i+1) % 2=1:=by omega
       have h2 : (2*i+1) / 2=i:=by omega
       have h3 : (2*r) % 2=0:=by omega
       simp only[R2mat,h1,h2,h3,Nat.sub_self,Nat.zero_le,hi,and_self,
         show (0 : ℕ) ≠ 1 by omega,false_and,↓reduceIte]
       by_cases hri : r=i
       . subst hri;simp[show ¬ (1 ≤ r ∧ r=r-1) by omega]
       . simp only[hri,show 2*r ≠ 2*i by omega,↓reduceIte,zero_add]
         by_cases h1i : 1 ≤ i
         . by_cases hrp : r=i-1
           . subst hrp;simp[h1i]
           . simp[h1i,hrp,show 2*r ≠ 2*(i-1) by omega]
         . simp[h1i]
     rw[sum_congr rfl ht,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hi)]
     have h2 : ∑ r ∈ range n,(if 1 ≤ i ∧ r=i-1 then Xfn k (i-1) else 0) =
         if 1 ≤ i then Xfn k (i-1) else 0:=by
       by_cases h1i : 1 ≤ i
       . simp only[h1i,true_and,↓reduceIte,sum_ite_eq',mem_range,show i-1 < n by omega]
       . simp[h1i]
     rw[h2]
     by_cases hi0 : i=0
     . subst hi0;simp only[show ¬ (1 ≤ (0 : ℕ)) by omega,↓reduceIte,add_zero,Xfn,pow_zero,
         Nat.choose_zero_right,Nat.cast_one,one_mul]
       cases k with
       | zero=>simp
       | succ m=>simp[Nat.choose_eq_zero_of_lt (Nat.succ_pos m)]
     . have h1i : 1 ≤ i:=by omega
       simp only[h1i,hi0,↓reduceIte];unfold Xfn
       have hp : (-1 : ℤ)^i = -((-1 : ℤ)^(i-1)):=by
         conv_lhs=>rw[show i=(i-1)+1 by omega,pow_succ]
         ring
       have hch1 : Nat.choose (k+1) i=Nat.choose k (i-1)+Nat.choose k i:=by
         cases i with
         | zero=>omega
         | succ a=>simpa[Nat.add_sub_cancel] using Nat.choose_succ_succ k a
       rw[hch1];push_cast
       cases k with
       | zero =>
         simp only[↓reduceIte,pow_zero,one_mul,Nat.choose_zero_right,Nat.cast_one];rw[hp];ring
       | succ m =>
         have hch2 : Nat.choose i (m+1)=Nat.choose (i-1) m+Nat.choose (i-1) (m+1):=by
           cases i with
           | zero=>omega
           | succ a=>simpa[Nat.add_sub_cancel] using Nat.choose_succ_succ a m
         simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[hch2];push_cast;rw[hp];ring
   rw[hLU,hImSTX]
   by_cases hi0 : i=0
   . subst hi0;cases k <;> simp
   . simp only[hi0,↓reduceIte];ring
 have hpart1 : ∑ k ∈ range n,∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k+1) *skewA (M2 n) (4*n) p (2*k+1) =
     if i=0 then (if j=0 then (1 : ℤ) else 0)
     else (Nat.choose (i-1+j) j : ℤ)+(if i=j then 1 else 0)-(if i=j+1 then 1 else 0):=by
   have ht : ∀ k ∈ range n,∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k+1) *skewA (M2 n) (4*n) p (2*k+1) =Lfn j k*(if i=0 then (1 : ℤ) else (-1 : ℤ)^i*(Nat.choose (k+1) i : ℤ) +(-1 : ℤ)^k*(Nat.choose (i-1) k : ℤ)):=by
     intro k hk;rw[mem_range] at hk
     have hfactor : ∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k+1) *skewA (M2 n) (4*n) p (2*k+1) =R2mat n n (2*j+1) (2*k+1) *∑ p ∈ range (2*n),R2mat n n (2*i+1) p*skewA (M2 n) (4*n) p (2*k+1):=by
       rw[mul_sum];refine sum_congr rfl fun p _=>by ring
     rw[hfactor,hinner_odd k hk]
     have hRj : R2mat n n (2*j+1) (2*k+1) = -Lfn j k:=by
       have h1 : (2*j+1) % 2=1:=by omega
       have h2 : (2*j+1) / 2=j:=by omega
       have h3 : (2*k+1) % 2=1:=by omega
       have h4 : (2*k+1) / 2=k:=by omega
       simp only[R2mat,h1,h2,h3,h4,Nat.sub_self,Nat.zero_le,hj,and_self,↓reduceIte]
       by_cases hkj : k ≤ j
       . simp[hkj]
       . simp only[hkj,↓reduceIte,show 2*k+1 ≠ 2*j by omega,
           show ¬ (1 ≤ j ∧ 2*k+1=2*(j-1)) by omega,Lfn]
         rw[Nat.choose_eq_zero_of_lt (by omega : j < k)];simp
     rw[hRj];ring
   rw[sum_congr rfl ht]
   by_cases hi0 : i=0
   . subst hi0;simp only[↓reduceIte,mul_one]
     have h:=asc j
     rw[← h];symm;refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
     rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : j < k)];simp
   . simp only[hi0,↓reduceIte]
     have h1i : 1 ≤ i:=by omega
     have hsplit2 : ∑ k ∈ range n,Lfn j k*((-1 : ℤ)^i*(Nat.choose (k+1) i : ℤ) +(-1 : ℤ)^k*(Nat.choose (i-1) k : ℤ)) =(∑ k ∈ range n,(-1 : ℤ)^(k+i)*(Nat.choose k i : ℤ)*(Nat.choose j k : ℤ)) -
         (∑ k ∈ range n,(-1 : ℤ)^(k+(i-1))*(Nat.choose k (i-1) : ℤ)*(Nat.choose j k : ℤ)) +
         (∑ k ∈ range n,(Nat.choose (i-1) k : ℤ)*(Nat.choose j k : ℤ)):=by
       rw[← sum_sub_distrib,← sum_add_distrib]
       refine sum_congr rfl fun k _=>?_
       unfold Lfn
       have hpas : Nat.choose (k+1) i=Nat.choose k (i-1)+Nat.choose k i:=by
         cases i with
         | zero=>omega
         | succ a=>simpa[Nat.add_sub_cancel] using Nat.choose_succ_succ k a
       rw[hpas];push_cast
       have hp1 : (-1 : ℤ)^k*(-1 : ℤ)^k=1:=by
         rw[← pow_add];exact n1m2 (by omega) |>.trans (pow_zero _)
       have hp2 : (-1 : ℤ)^k*(-1 : ℤ)^i=(-1 : ℤ)^(k+i):=(pow_add _ _ _).symm
       have hp3 : (-1 : ℤ)^(k+i) = -((-1 : ℤ)^(k+(i-1))):=by
         conv_lhs=>rw[show k+i=(k+(i-1))+1 by omega,pow_succ]
         ring
       calc (-1 : ℤ)^k*↑(j.choose k) *
             ((-1 : ℤ)^i*(↑(k.choose (i-1))+↑(k.choose i))+(-1 : ℤ)^k*↑((i-1).choose k))
           = ((-1 : ℤ)^k*(-1 : ℤ)^i)*↑(k.choose i)*↑(j.choose k) +((-1 : ℤ)^k*(-1 : ℤ)^i)*↑(k.choose (i-1))*↑(j.choose k) +((-1 : ℤ)^k*(-1 : ℤ)^k)*(↑((i-1).choose k)*↑(j.choose k)):=by ring
         _=(-1 : ℤ)^(k+i)*↑(k.choose i)*↑(j.choose k) -
             (-1 : ℤ)^(k+(i-1))*↑(k.choose (i-1))*↑(j.choose k) +
             ↑((i-1).choose k)*↑(j.choose k):=by rw[hp1,hp2,hp3];ring
     rw[hsplit2,vmSum (i-1) j n (by omega) hj]
     have hs1 : ∑ k ∈ range n,(-1 : ℤ)^(k+i)*(Nat.choose k i : ℤ)*(Nat.choose j k : ℤ) =
         if j=i then 1 else 0:=by
       rw[← bis i j];symm
       refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
       rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : j < k)];simp
     have hs2 : ∑ k ∈ range n,(-1 : ℤ)^(k+(i-1))*(Nat.choose k (i-1) : ℤ)*(Nat.choose j k : ℤ) =
         if j=i-1 then 1 else 0:=by
       rw[← bis (i-1) j];symm
       refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
       rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : j < k)];simp
     rw[hs1,hs2]
     have hiff1 : (j=i) ↔ (i=j):=eq_comm
     have hiff2 : (j=i-1) ↔ (i=j+1):=by omega
     simp only[hiff1,hiff2];ring
 have hpart2 : ∑ k ∈ range n,∑ p ∈ range (2*n),R2mat n n (2*i+1) p*R2mat n n (2*j+1) (2*k) *skewA (M2 n) (4*n) p (2*k) =-(if i=0 then (if j=0 then (1 : ℤ) else 0) else (Nat.choose (i-1+j) j : ℤ)+(if i=j then 1 else 0)-(if i=j+1 then 1 else 0)):=by
   rw[sum_congr rfl fun k hk=>hinner_even k (mem_range.mp hk)]
   have ht : ∀ k ∈ range n,R2mat n n (2*j+1) (2*k)*(-((Nat.choose (i+k) k : ℤ)-if i=k+1 then 1 else 0)) =(if k=j then -((Nat.choose (i+j) j : ℤ)-if i=j+1 then 1 else 0) else 0) +(if 1 ≤ j ∧ k=j-1 then ((Nat.choose (i+(j-1)) (j-1) : ℤ)-if i=j then 1 else 0) else 0):=by
     intro k hk;rw[mem_range] at hk
     have h1 : (2*j+1) % 2=1:=by omega
     have h2 : (2*j+1) / 2=j:=by omega
     have h3 : (2*k) % 2=0:=by omega
     simp only[R2mat,h1,h2,h3,Nat.sub_self,Nat.zero_le,hj,and_self,
       show (0 : ℕ) ≠ 1 by omega,false_and,↓reduceIte]
     by_cases hkj : k=j
     . subst hkj;simp[show ¬ (1 ≤ k ∧ k=k-1) by omega]
     . simp only[hkj,show 2*k ≠ 2*j by omega,↓reduceIte,zero_add]
       by_cases h1j : 1 ≤ j
       . by_cases hkp : k=j-1
         . subst hkp;simp[h1j,show j-1+1=j by omega]
         . simp[h1j,hkp,show 2*k ≠ 2*(j-1) by omega]
       . simp[h1j]
   rw[sum_congr rfl ht,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hj)]
   have h2 : ∑ k ∈ range n,(if 1 ≤ j ∧ k=j-1 then ((Nat.choose (i+(j-1)) (j-1) : ℤ)-if i=j then 1 else 0) else 0) =
       if 1 ≤ j then ((Nat.choose (i+(j-1)) (j-1) : ℤ)-if i=j then 1 else 0) else 0:=by
     by_cases h1j : 1 ≤ j
     . simp only[h1j,true_and,↓reduceIte,sum_ite_eq',mem_range,show j-1 < n by omega]
     . simp[h1j]
   rw[h2]
   by_cases hi0 : i=0
   . subst hi0;by_cases hj0 : j=0 <;> simp[hj0] <;> split_ifs <;> omega
   . by_cases hj0 : j=0
     . subst hj0;simp[hi0,show ¬ (1 ≤ (0 : ℕ)) by omega]
     . have h1j : 1 ≤ j:=by omega
       have hpas : Nat.choose (i+j) j=Nat.choose (i-1+j) j+Nat.choose (i+(j-1)) (j-1):=by
         cases i with
         | zero=>omega
         | succ a =>
           cases j with
           | zero=>omega
           | succ b =>
             rw[show a+1+(b+1)=(a+b+1)+1 by omega,
               show a+1-1+(b+1)=a+b+1 by omega,
               show a+1+(b+1-1)=a+b+1 by omega,
               show b+1-1=b by omega]
             simpa[add_comm] using Nat.choose_succ_succ (a+b+1) b
       simp only[hi0,h1j,↓reduceIte];rw[hpas];push_cast;ring
 rw[hpart1,hpart2];ring
theorem pfOn_skewA_Mq_eq_det_LLT_sub_ST (n : ℕ) :
   pfOn (skewA (Mq n) (4*n)) (range (2*n)) =(Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℤ)-if i.1=j.1+1 then 1 else 0).det:=by
 have h1:=pfOn_B3stage_eq_B2 n n le_rfl
 rw[Nat.sub_self,show Ico 0 n=range n by ext;simp] at h1
 rw[pfOn_skewA_M2_eq_M1 n,pfOn_skewA_M1_eq_Mq n] at h1
 have hsq : (∏ j ∈ range n,(-1 : ℤ)^(j+1))*(∏ j ∈ range n,(-1 : ℤ)^(j+1))=1:=by
   rw[← prod_mul_distrib]
   refine prod_eq_one fun j _=>?_
   rw[← pow_add];exact (n1m2 (by omega)).trans (pow_zero _)
 have hpf_eq : pfOn (B3s n n) (range (2*n))=pfOn (skewA (Mq n) (4*n)) (range (2*n)):=by
   rw[h1,← mul_assoc,hsq,one_mul]
 rw[← hpf_eq,pfOn_zero_odd_range (B3s n n) (B3stage_skew n n) n (fun i hi j hj=>B3_odd_odd n i j hi hj)]
 congr 1;ext i j;simp only[Matrix.of_apply];rw[B3_odd_even n i.1 j.1 i.2 j.2,neg_neg]
def starts (m : ℕ) : Finset (Slice m) :=(channels m (m+m)).filter fun x=>∀ i,x i ≤ m → x i=m-i.val
noncomputable def kernel (m x d : ℕ) : ℤ[X] :=
 if x ≤ m then (if x=d then 1 else 0)
 else if d ≤ m then 0
 else X^(d-m+stair (x-m-1))*gaussian (d-m-1) (x-m-1)
noncomputable def qpSum (m : ℕ) : ℤ[X] :=∑ x ∈ starts m,∑ d ∈ channels m (m+m),(Matrix.of fun i j=>kernel m (x i) (d j)).det
def kN1 (m x d : ℕ) : ℤ :=
 if x ≤ m then (if x=d then 1 else 0)
 else if d ≤ m then 0
 else Kmat (x-m-1) (d-m-1)
lemma kernel_eval_neg_one (m x d : ℕ) :
   (kernel m x d).eval (-1)=kN1 m x d:=by
 unfold kernel kN1
 split_ifs with h1 h2 h3
 . simp
 . simp
 . simp
 . rw[eval_mul,eval_pow,eval_X,gaussian_eval_neg_one];unfold Kmat
   have hd : d-m=(d-m-1)+1:=by omega
   rw[hd,Nat.add_sub_cancel]
lemma qpSum_eval_neg_one (m : ℕ) :
   (qpSum m).eval (-1) =∑ x ∈ starts m,∑ d ∈ channels m (m+m),(Matrix.of fun i j=>kN1 m (x i) (d j)).det:=by
 unfold qpSum
 have hev : ∀ p : ℤ[X],p.eval (-1)=evalRingHom (-1) p:=fun _=>rfl
 rw[hev,map_sum]
 refine sum_congr rfl fun x _=>?_
 rw[map_sum]
 refine sum_congr rfl fun d _=>?_
 refine (RingHom.map_det (evalRingHom (-1)) (Matrix.of fun i j=>kernel m (x i) (d j))).trans ?_
 congr 1;ext i j;simp only[RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply];exact kernel_eval_neg_one m (x i) (d j)
lemma oeEq {s : Finset ℕ} {a b : ℕ} (ha : s.card=a) (hb : s.card=b)
   (i : Fin a) (j : Fin b) (hij : i.1=j.1) :
   s.orderEmbOfFin ha i=s.orderEmbOfFin hb j:=by
 subst ha;subst hb;congr 1;exact Fin.ext hij
lemma oeSAe {s : Finset ℕ} {k : ℕ} (hs : s.card=k+1) (i0 : Fin (k+1))
   {r0 : ℕ} (hr : s.orderEmbOfFin hs i0=r0) (hs' : (s.erase r0).card=k) (i : Fin k) :
   (s.erase r0).orderEmbOfFin hs' i=s.orderEmbOfFin hs (i0.succAbove i):=by
 subst hr;exact oeSA hs i0 i
lemma oeMe {s : Finset ℕ} {k : ℕ} (hs : s.card=k+1)
   (hne : s.Nonempty) {c0 : ℕ} (hc : s.min' hne=c0) (hs' : (s.erase c0).card=k) (j : Fin k) :
   (s.erase c0).orderEmbOfFin hs' j=s.orderEmbOfFin hs j.succ:=by
 subst hc;exact oeM hs j
lemma mem_channels_iff {m B : ℕ} {x : Slice m} :
   x ∈ channels m B ↔ (∀ i,x i ≤ B) ∧ StrictAnti x:=by
 simp[channels,Fintype.mem_piFinset,Nat.lt_succ_iff]
lemma mem_starts_iff {m : ℕ} {x : Slice m} :
   x ∈ starts m ↔ ((∀ i,x i ≤ m+m) ∧ StrictAnti x) ∧ (∀ i,x i ≤ m → x i=m-i.1):=by
 simp[starts,mem_channels_iff]
def slOf (m : ℕ) (S : Finset ℕ) (i : Fin m) : ℕ :=
 if h : i.1 < S.card then m+1+S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩
 else m-i.1
lemma sliceOfSubset_mem_starts (m : ℕ) {S : Finset ℕ} (hS : S ⊆ range m) :
   slOf m S ∈ starts m:=by
 have hcard : S.card ≤ m:=by
   have:=card_le_card hS;rw[card_range] at this;exact this
 rw[mem_starts_iff]
 refine ⟨⟨?_,?_⟩,?_⟩
 . intro i;unfold slOf
   split_ifs with h
   . have hmem:=orderEmbOfFin_mem S rfl ⟨S.card-1-i.1,by omega⟩
     have hlt:=mem_range.mp (hS hmem)
     omega
   . omega
 . intro i j hij;unfold slOf
   by_cases hi : i.1 < S.card <;> by_cases hj : j.1 < S.card
   . simp only[hi,hj,↓reduceDIte]
     have hlt : (⟨S.card-1-j.1,by omega⟩ : Fin S.card) < ⟨S.card-1-i.1,by omega⟩ := by
       change S.card-1-j.1 < S.card-1-i.1;omega
     have:=(S.orderEmbOfFin rfl).strictMono hlt
     omega
   . simp only[hi,hj,↓reduceDIte];omega
   . omega
   . simp only[hi,hj,↓reduceDIte];omega
 . intro i hle;unfold slOf at hle ⊢
   by_cases hi : i.1 < S.card
   . simp only[hi,↓reduceDIte] at hle;omega
   . simp only[hi,↓reduceDIte]
lemma subsetOfSlice_eq (m : ℕ) {S : Finset ℕ} (hS : S ⊆ range m) :
   ((univ.filter fun i : Fin m=>m < slOf m S i).image fun i=>slOf m S i-m-1)=S:=by
 have hcard : S.card ≤ m:=by
   have:=card_le_card hS;rw[card_range] at this;exact this
 ext a;simp only[mem_image,mem_filter,mem_univ,true_and]
 constructor
 . rintro ⟨i,hgt,rfl⟩
   unfold slOf at hgt ⊢
   by_cases hi : i.1 < S.card
   . simp only[hi,↓reduceDIte]
     rw[show m+1+S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ - m-1 =S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ by omega]
     exact orderEmbOfFin_mem S rfl _
   . simp only[hi,↓reduceDIte] at hgt;omega
 . intro ha
   have ha_r : a ∈ Set.range (S.orderEmbOfFin rfl):=by rw[range_orderEmbOfFin];exact ha
   obtain ⟨j,rfl⟩ := ha_r
   refine ⟨⟨S.card-1-j.1,by omega⟩,?_,?_⟩
   . unfold slOf;simp only[show S.card-1-j.1 < S.card by omega,↓reduceDIte];omega
   . unfold slOf;simp only[show S.card-1-j.1 < S.card by omega,↓reduceDIte]
     have hidx : (⟨S.card-1-(S.card-1-j.1),by omega⟩ : Fin S.card)=j:=by
       apply Fin.ext;dsimp;omega
     rw[hidx];omega
lemma sliceOfSubset_of_mem_starts (m : ℕ) {x : Slice m} (hx : x ∈ starts m) :
   let S:=(univ.filter fun i : Fin m=>m < x i).image fun i=>x i-m-1
   S ⊆ range m ∧ slOf m S=x:=by
 rw[mem_starts_iff] at hx
 obtain ⟨⟨hbound,hanti⟩,hlo⟩ := hx
 set S:=(univ.filter fun i : Fin m=>m < x i).image fun i=>x i-m-1
 have hSsub : S ⊆ range m:=by
   intro a ha;simp only[S,mem_image,mem_filter,mem_univ,true_and] at ha
   obtain ⟨i,hgt,rfl⟩ := ha
   have:=hbound i;exact mem_range.mpr (by omega)
 have hcard_eq : S.card=(univ.filter fun i : Fin m=>m < x i).card:=by
   refine card_image_of_injOn fun i hi j hj hEq=>?_
   simp only[mem_coe,mem_filter,mem_univ,true_and] at hi hj;exact hanti.injective (by omega)
 have hflt_eq : ∀ i : Fin m,m < x i ↔ i.1 < S.card:=by
   set k:=(univ.filter fun i : Fin m=>m < x i).card
   have hlow : ∀ i j : Fin m,i < j → m < x j → m < x i:=fun i j hij h =>
     lt_trans h (hanti hij)
   have hflt : univ.filter (fun i : Fin m=>m < x i)=univ.filter (fun i : Fin m=>i.1 < k):=by
     ext i;simp only[mem_filter,mem_univ,true_and]
     constructor
     . intro hi
       by_contra hge;push_neg at hge
       have hsub : (univ.filter fun j : Fin m=>j ≤ i) ⊆ univ.filter (fun j : Fin m=>m < x j):=by
         intro j hj;simp only[mem_filter,mem_univ,true_and] at hj ⊢
         rcases eq_or_lt_of_le hj with rfl | hlt
         . exact hi
         . exact hlow j i hlt hi
       have hc:=card_le_card hsub
       have hci : (univ.filter fun j : Fin m=>j ≤ i).card=i.1+1:=by
         rw[show (univ.filter fun j : Fin m=>j ≤ i)=Finset.Iic i by ext;simp]
         exact Fin.card_Iic i
       omega
     . intro hik
       by_contra hle;push_neg at hle
       have hsub : univ.filter (fun j : Fin m=>m < x j) ⊆ univ.filter (fun j : Fin m=>j < i):=by
         intro j hj;simp only[mem_filter,mem_univ,true_and] at hj ⊢
         by_contra hji;push_neg at hji
         rcases eq_or_lt_of_le hji with rfl | hlt
         . omega
         . have:=hanti hlt;omega
       have hc:=card_le_card hsub
       have hci : (univ.filter fun j : Fin m=>j < i).card=i.1:=by
         rw[show (univ.filter fun j : Fin m=>j < i)=Finset.Iio i by ext;simp]
         exact Fin.card_Iio i
       omega
   intro i
   rw[hcard_eq]
   have:=Finset.ext_iff.mp hflt i
   simpa[mem_filter] using this
 refine ⟨hSsub,?_⟩
 have hSemb : ∀ j : Fin S.card,S.orderEmbOfFin rfl j=x ⟨S.card-1-j.1,by
       have:=card_le_card hSsub;rw[card_range] at this;omega⟩ - m-1:=by
   have hcard_le : S.card ≤ m:=by have:=card_le_card hSsub;rw[card_range] at this;exact this
   let f : Fin S.card → ℕ := fun j=>x ⟨S.card-1-j.1,by omega⟩ - m-1
   have hstrict : StrictMono f:=by
     intro a b hab
     have h1 : m < x ⟨S.card-1-a.1,by omega⟩ := (hflt_eq _).mpr (by dsimp;omega)
     have h2 : m < x ⟨S.card-1-b.1,by omega⟩ := (hflt_eq _).mpr (by dsimp;omega)
     have hlt : (⟨S.card-1-b.1,by omega⟩ : Fin m) < ⟨S.card-1-a.1,by omega⟩ := by
       change S.card-1-b.1 < S.card-1-a.1;omega
     have:=hanti hlt
     dsimp only[f];omega
   let emb : Fin S.card ↪o ℕ := OrderEmbedding.ofStrictMono f hstrict
   have huniq : emb=S.orderEmbOfFin rfl :=orderEmbOfFin_unique' rfl fun j=>by
       simp only[S,mem_image,mem_filter,mem_univ,true_and];exact ⟨⟨S.card-1-j.1,by omega⟩,(hflt_eq _).mpr (by dsimp;omega),rfl⟩
   intro j;exact (congrArg (fun g=>g j) huniq).symm
 ext i
 unfold slOf
 by_cases hi : i.1 < S.card
 . simp only[hi,↓reduceDIte,hSemb]
   have hidx : (⟨S.card-1-(S.card-1-i.1),by
     have:=card_le_card hSsub;rw[card_range] at this;omega⟩ : Fin m)=i:=by
     apply Fin.ext;dsimp;omega
   rw[hidx]
   have hgt : m < x i:=(hflt_eq i).mpr hi
   omega
 . simp only[hi,↓reduceDIte]
   have hle : x i ≤ m:=by
     by_contra hgt;push_neg at hgt;exact hi ((hflt_eq i).mp hgt)
   exact (hlo i hle).symm
lemma det_kernelNeg1_eq_zero_of_tail_ne (m : ℕ) {S : Finset ℕ} (hS : S ⊆ range m)
   {d : Slice m} (hd : d ∈ channels m (m+m))
   (hne : ¬ ∀ i : Fin m,S.card ≤ i.1 → d i=m-i.1) :
   (Matrix.of fun i j=>kN1 m (slOf m S i) (d j)).det=0:=by
 rw[mem_channels_iff] at hd
 obtain ⟨hd_le,hd_anti⟩ := hd
 by_cases hmiss : ∃ i : Fin m,S.card ≤ i.1 ∧ ∀ j : Fin m,d j ≠ m-i.1
 . obtain ⟨i,hi,hno⟩ := hmiss
   refine Matrix.det_eq_zero_of_row_eq_zero i fun j=>?_
   simp only[Matrix.of_apply,kN1,slOf,show ¬ (i.1 < S.card) by omega,↓reduceDIte,
     show m-i.1 ≤ m by omega,↓reduceIte]
   exact if_neg (Ne.symm (hno j))
 push_neg at hmiss
 by_cases hzero : ∃ j : Fin m,d j=0
 . obtain ⟨j,hj0⟩ := hzero
   refine Matrix.det_eq_zero_of_column_eq_zero j fun i=>?_
   simp only[Matrix.of_apply,kN1,hj0]
   have hpos : 1 ≤ slOf m S i:=by
     unfold slOf;split_ifs <;> omega
   by_cases hle : slOf m S i ≤ m
   . simp[hle,show slOf m S i ≠ 0 by omega]
   . simp[hle]
 push_neg at hzero
 exfalso;apply hne
 have hge : ∀ j : Fin m,m-j.1 ≤ d j:=by
   intro j
   have hstep : ∀ t : ℕ,∀ j : Fin m,m-1-j.1=t → m-j.1 ≤ d j:=by
     intro t;induction t with
     | zero =>
       intro j hj;have:=hzero j;have:=j.2;omega
     | succ t iht =>
       intro j hj
       have hjlt:=j.2
       have hlt : j.1+1 < m:=by omega
       have hsucc:=iht ⟨j.1+1,hlt⟩ (by dsimp;omega)
       have hanti:=hd_anti (show j < ⟨j.1+1,hlt⟩ by exact Fin.mk_lt_mk.mpr (by omega))
       dsimp at hsucc;omega
   exact hstep (m-1-j.1) j rfl
 have hEq : ∀ t : ℕ,∀ i : Fin m,m-1-i.1=t → S.card ≤ i.1 → d i=m-i.1:=by
   intro t;induction t using Nat.strong_induction_on with
   | _ t iht =>
     intro i hi hSi
     have hilt:=i.2
     obtain ⟨j,hj⟩ := hmiss i hSi
     have hjlt:=j.2
     have h1:=hge j
     have hij : i.1 ≤ j.1:=by omega
     by_cases heq : j.1=i.1
     . have : j=i:=Fin.ext heq;subst this;exact hj
     . have hgt : i.1 < j.1:=by omega
       have hprev:=iht (m-1-j.1) (by omega) j rfl (by omega)
       omega
 intro i hSi
 exact hEq (m-1-i.1) i rfl hSi
lemma det_kernelNeg1_eq_minorDet (m : ℕ) {S T : Finset ℕ} (hS : S ⊆ range m) (hT : T ⊆ range m)
   (hcard : S.card=T.card) :
   (Matrix.of fun i j=>kN1 m (slOf m S i) (slOf m T j)).det =mDt Kmat S T:=by
 have hSm : S.card ≤ m:=by have:=card_le_card hS;rw[card_range] at this;exact this
 set k:=S.card
 let e : Fin k ⊕ Fin (m-k) ≃ Fin m :=finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hSm))
 rw[← Matrix.det_reindex_self e.symm]
 let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
   Kmat (S.orderEmbOfFin rfl ⟨k-1-i.1,by omega⟩)
        (T.orderEmbOfFin hcard.symm ⟨k-1-j.1,by omega⟩)
 let C : Matrix (Fin (m-k)) (Fin k) ℤ := Matrix.of fun i j =>
   kN1 m (slOf m S (e (Sum.inr i))) (slOf m T (e (Sum.inl j)))
 have hblk : Matrix.reindex e.symm e.symm (Matrix.of fun i j=>kN1 m (slOf m S i) (slOf m T j)) =Matrix.fromBlocks A 0 C 1:=by
   ext x y
   cases x with
   | inl i =>
     cases y with
     | inl j =>
       simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.of_apply,Matrix.fromBlocks_apply₁₁,e,Equiv.trans_apply,finSumFinEquiv_apply_left,finCongr_apply,Fin.val_cast,Fin.val_castAdd,slOf,
         show i.1 < S.card by omega,show j.1 < T.card by omega,↓reduceDIte,A,kN1]
       have h1 : ¬ (m+1+S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ ≤ m):=by omega
       have h2 : ¬ (m+1+T.orderEmbOfFin rfl ⟨T.card-1-j.1,by omega⟩ ≤ m):=by omega
       simp only[h1,h2,↓reduceIte]
       have hsub1 : m+1+S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ - m-1 =S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ := by omega
       have hsub2 : m+1+T.orderEmbOfFin rfl ⟨T.card-1-j.1,by omega⟩ - m-1 =T.orderEmbOfFin rfl ⟨T.card-1-j.1,by omega⟩ := by omega
       rw[hsub1,hsub2];congr 1;exact oeEq rfl hcard.symm _ _ (by dsimp;omega)
     | inr j =>
       simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.of_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,e,Equiv.trans_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,finCongr_apply,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,slOf,show i.1 < S.card by omega,
         show ¬ (k+j.1 < T.card) by omega,↓reduceDIte,kN1]
       have h1 : ¬ (m+1+S.orderEmbOfFin rfl ⟨S.card-1-i.1,by omega⟩ ≤ m):=by omega
       have h2 : m-(k+j.1) ≤ m:=by omega
       simp[h1,h2]
   | inr i =>
     cases y with
     | inl j =>
       simp[Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.fromBlocks_apply₂₁,C]
     | inr j =>
       simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.of_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,e,Equiv.trans_apply,finSumFinEquiv_apply_right,finCongr_apply,Fin.val_cast,Fin.val_natAdd,slOf,show ¬ (k+i.1 < S.card) by omega,show ¬ (k+j.1 < T.card) by omega,
         ↓reduceDIte,kN1,show m-(k+i.1) ≤ m by omega,↓reduceIte]
       have hiff : m-(k+i.1)=m-(k+j.1) ↔ i=j:=by
         constructor
         . intro h;apply Fin.ext;omega
         . intro h;subst h;rfl
       simp[hiff]
 rw[hblk,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one];rw[← Matrix.det_reindex_self Fin.revPerm];unfold mDt;rw[dif_pos hcard];congr 1;ext i j;simp only[Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply,A,Fin.revPerm_symm,Fin.revPerm_apply,Fin.val_rev]
 have hi : (⟨k-1-(k-(i.1+1)),by omega⟩ : Fin k)=i:=by apply Fin.ext;dsimp;omega
 have hj : (⟨k-1-(k-(j.1+1)),by omega⟩ : Fin k)=j:=by apply Fin.ext;dsimp;omega
 rw[hi,hj]
lemma qpSum_eval_neg_one_eq_double_sum (m : ℕ) :
   (qpSum m).eval (-1) =∑ S ∈ (range m).powerset,∑ T ∈ (range m).powersetCard S.card,mDt Kmat S T:=by
 rw[qpSum_eval_neg_one]
 have hstarts : starts m=(range m).powerset.image (slOf m):=by
   ext x;simp only[mem_image,mem_powerset]
   constructor
   . intro hx
     obtain ⟨hsub,hEq⟩ := sliceOfSubset_of_mem_starts m hx
     exact ⟨_,hsub,hEq⟩
   . rintro ⟨S,hS,rfl⟩;exact sliceOfSubset_mem_starts m hS
 rw[hstarts,sum_image (fun S1 hS1 S2 hS2 hEq=>by
   simp only[mem_coe,mem_powerset] at hS1 hS2
   have h1:=subsetOfSlice_eq m hS1
   have h2:=subsetOfSlice_eq m hS2
   rw[hEq] at h1;exact h1.symm.trans h2)]
 refine sum_congr rfl fun S hS=>?_
 rw[mem_powerset] at hS
 let goodD : Finset (Slice m) :=((range m).powersetCard S.card).image (slOf m)
 have hgood_sub : goodD ⊆ channels m (m+m):=by
   intro d hd;simp only[goodD,mem_image,mem_powersetCard] at hd
   obtain ⟨T,⟨hT,_⟩,rfl⟩ := hd
   exact (mem_filter.mp (sliceOfSubset_mem_starts m hT)).1
 have hzero : ∀ d ∈ channels m (m+m),d ∉ goodD →
     (Matrix.of fun i j=>kN1 m (slOf m S i) (d j)).det=0:=by
   intro d hd hnot
   by_cases htail : ∀ i : Fin m,S.card ≤ i.1 → d i=m-i.1
   . by_cases hmid : ∃ j : Fin m,j.1 < S.card ∧ d j ≤ m
     . obtain ⟨j,hjS,hdj⟩ := hmid
       have hd_anti : StrictAnti d:=(mem_channels_iff.mp hd).2
       refine Matrix.det_eq_zero_of_column_eq_zero j fun i=>?_
       simp only[Matrix.of_apply,kN1]
       by_cases hi : i.1 < S.card
       . have hxi : ¬ (slOf m S i ≤ m):=by unfold slOf;simp only[hi,↓reduceDIte];omega
         simp[hxi,hdj]
       . have hxi : slOf m S i=m-i.1:=by unfold slOf;simp only[hi,↓reduceDIte]
         rw[hxi,if_pos (by omega)]
         have hlt : j < i:=Fin.mk_lt_mk.mpr (by omega)
         have hgt : d i < d j:=hd_anti hlt
         have hdi : d i=m-i.1:=htail i (by omega)
         exact if_neg (by omega)
     . push_neg at hmid
       exfalso;apply hnot
       have hd_starts : d ∈ starts m:=by
         rw[mem_starts_iff];refine ⟨mem_channels_iff.mp hd,fun i hle=>?_⟩
         by_cases hi : S.card ≤ i.1
         . exact htail i hi
         . exfalso;have:=hmid i (by omega);omega
       obtain ⟨hT,hEq⟩ := sliceOfSubset_of_mem_starts m hd_starts
       set T:=(univ.filter fun i : Fin m=>m < d i).image fun i=>d i-m-1
       have hTcard : T.card=S.card:=by
         have hinj : (univ.filter fun i : Fin m=>m < d i).card=T.card :=(card_image_of_injOn fun a ha b hb hEq'=>by
             simp only[mem_coe,mem_filter,mem_univ,true_and] at ha hb
             exact (mem_channels_iff.mp hd).2.injective (by omega)).symm
         rw[← hinj]
         have hflt : univ.filter (fun i : Fin m=>m < d i)=univ.filter (fun i : Fin m=>i.1 < S.card):=by
           ext i;simp only[mem_filter,mem_univ,true_and]
           constructor
           . intro hgt;by_contra hge;push_neg at hge;have:=htail i hge;omega
           . exact hmid i
         rw[hflt]
         have hSm : S.card ≤ m:=by have:=card_le_card hS;rw[card_range] at this;exact this
         let emb : Fin S.card → Fin m:=fun j=>⟨j.1,by omega⟩
         have hemb_inj : Function.Injective emb:=fun a b h =>
           Fin.ext (by exact congrArg (Fin.val : Fin m → ℕ) h)
         have hbij : (univ.filter fun i : Fin m=>i.1 < S.card) =(univ : Finset (Fin S.card)).image emb:=by
           ext i;simp only[mem_filter,mem_univ,true_and,mem_image]
           exact ⟨fun h=>⟨⟨i.1,h⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.2⟩
         rw[hbij,card_image_of_injective univ hemb_inj,Finset.card_fin]
       exact mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨hT,hTcard⟩,hEq⟩
   . exact det_kernelNeg1_eq_zero_of_tail_ne m hS hd htail
 rw[← sum_subset hgood_sub hzero]
 unfold goodD
 rw[sum_image (fun T1 hT1 T2 hT2 hEq=>by
   simp only[mem_coe,mem_powersetCard] at hT1 hT2
   have h1:=subsetOfSlice_eq m hT1.1
   have h2:=subsetOfSlice_eq m hT2.1
   rw[hEq] at h1;exact h1.symm.trans h2)]
 refine sum_congr rfl fun T hT=>?_
 rw[mem_powersetCard] at hT;exact det_kernelNeg1_eq_minorDet m hS hT.1 hT.2.symm
lemma minorDet_Mq_reduce (n : ℕ) :
   ∀ r : ℕ,∀ (s D : Finset ℕ),s.card=D.card →
     (∀ x ∈ s,x < 2*n) → (∀ c ∈ D,c < 4*n) →
     (D.filter (· < 2*n)).card=r →
     (∀ c ∈ D.filter (· < 2*n),range (2*n-c) ⊆ s) →
     mDt (Mq n) s D =mDt Kmat (s \ (D.filter (· < 2*n)).image (fun c=>2*n-1-c))
         ((D.filter (2*n ≤ ·)).image (· - 2*n)):=by
 intro r
 induction r with
 | zero =>
   intro s D hcard hs hD hr0 _
   have hDL : D.filter (· < 2*n) = ∅ := card_eq_zero.mp hr0
   have hDhi : ∀ c ∈ D,2*n ≤ c:=by
     intro c hc;by_contra hlt;push_neg at hlt
     exact notMem_empty c (hDL ▸ mem_filter.mpr ⟨hc,hlt⟩)
   have hDR : D.filter (2*n ≤ ·)=D:=filter_true_of_mem hDhi
   rw[hDL,image_empty,sdiff_empty,hDR]
   have hcard_img : (D.image (· - 2*n)).card=D.card :=card_image_of_injOn fun a ha b hb hEq=>by
       have:=hDhi a ha;have:=hDhi b hb;omega
   unfold mDt;rw[dif_pos hcard,dif_pos (hcard.trans hcard_img.symm)]
   have hemb : ∀ j : Fin s.card,(D.image (· - 2*n)).orderEmbOfFin (hcard.trans hcard_img.symm).symm j =D.orderEmbOfFin hcard.symm j-2*n:=by
     let f : Fin s.card → ℕ := fun j=>D.orderEmbOfFin hcard.symm j-2*n
     have hstrict : StrictMono f:=fun a b hab=>by
       have ha:=hDhi _ (orderEmbOfFin_mem D hcard.symm a)
       have hb:=hDhi _ (orderEmbOfFin_mem D hcard.symm b)
       have hlt:=(D.orderEmbOfFin hcard.symm).strictMono hab
       dsimp only[f];omega
     let emb : Fin s.card ↪o ℕ := OrderEmbedding.ofStrictMono f hstrict
     have huniq : emb=(D.image (· - 2*n)).orderEmbOfFin (hcard.trans hcard_img.symm).symm :=orderEmbOfFin_unique' _ fun j=>mem_image.mpr ⟨_,orderEmbOfFin_mem D hcard.symm j,rfl⟩
     intro j;exact (congrArg (fun g=>g j) huniq).symm
   congr 1;ext i j;simp only[Matrix.of_apply,hemb,Mq]
   have hge:=hDhi _ (orderEmbOfFin_mem D hcard.symm j)
   simp[show ¬ (D.orderEmbOfFin hcard.symm j < 2*n) by omega]
 | succ r ih =>
   intro s D hcard hs hD hr hinv
   set DL:=D.filter (· < 2*n)
   have hDL_ne : DL.Nonempty:=card_pos.mp (by omega)
   set c0:=DL.min' hDL_ne
   have hc0_DL : c0 ∈ DL:=min'_mem _ _
   have hc0_D : c0 ∈ D:=(mem_filter.mp hc0_DL).1
   have hc0_lt : c0 < 2*n:=(mem_filter.mp hc0_DL).2
   have hD_min : D.min' ⟨c0,hc0_D⟩ = c0:=by
     apply le_antisymm (min'_le D c0 hc0_D)
     refine le_min' D _ c0 fun x hx=>?_
     by_cases hxlt : x < 2*n
     . exact min'_le DL x (mem_filter.mpr ⟨hx,hxlt⟩)
     . omega
   have hD_pos : 0 < D.card:=card_pos.mpr ⟨c0,hc0_D⟩
   set k:=D.card-1
   have hDc : D.card=k+1:=by omega
   have hsc : s.card=k+1:=by omega
   set r0:=2*n-1-c0
   have hr0_sub : range (2*n-c0) ⊆ s:=hinv c0 hc0_DL
   have hr0_s : r0 ∈ s:=hr0_sub (mem_range.mpr (by omega))
   have hs_flt : s.filter (· < r0)=range r0:=by
     ext x;simp only[mem_filter,mem_range]
     exact ⟨fun ⟨_,hlt⟩ => hlt,fun hlt=>⟨hr0_sub (mem_range.mpr (by omega)),hlt⟩⟩
   have hr0_mem_range : r0 ∈ Set.range (s.orderEmbOfFin hsc):=by
     rw[range_orderEmbOfFin];exact hr0_s
   obtain ⟨i0,hi0⟩ := hr0_mem_range
   have hi0_val : i0.1=r0:=by
     have hc:=cflOE hsc i0
     rw[hi0,hs_flt,card_range] at hc;exact hc.symm
   have hD0 : D.orderEmbOfFin hDc 0=c0:=by
     apply le_antisymm
     . have : c0 ∈ Set.range (D.orderEmbOfFin hDc):=by rw[range_orderEmbOfFin];exact hc0_D
       obtain ⟨j,hj⟩ := this
       exact (D.orderEmbOfFin hDc).monotone (Fin.zero_le j) |>.trans_eq hj
     . rw[← hD_min];exact min'_le D _ (orderEmbOfFin_mem D hDc 0)
   have hminor_eq : mDt (Mq n) s D =(Matrix.of fun i j : Fin (k+1) => Mq n (s.orderEmbOfFin hsc i) (D.orderEmbOfFin hDc j)).det:=by
     unfold mDt;rw[dif_pos hcard,← Matrix.det_reindex_self (finCongr hsc)];congr 1
   rw[hminor_eq,Matrix.det_succ_column_zero];rw[sum_eq_single i0]
   . have hent : (Matrix.of fun i j : Fin (k+1) => Mq n (s.orderEmbOfFin hsc i) (D.orderEmbOfFin hDc j)) i0 0=(-1 : ℤ)^r0:=by
       simp only[Matrix.of_apply,hD0,hi0,Mq,hc0_lt,↓reduceIte]
       rw[if_pos (show c0=2*n-1-r0 by omega)]
     rw[hent]
     have hp1 : (-1 : ℤ)^i0.1*(-1 : ℤ)^r0=1:=by
       rw[hi0_val,← pow_add];exact (n1m2 (by omega)).trans (pow_zero _)
     rw[hp1,one_mul]
     have hsc' : (s.erase r0).card=k:=by rw[card_erase_of_mem hr0_s,hsc];rfl
     have hDc' : (D.erase c0).card=k:=by rw[card_erase_of_mem hc0_D,hDc];rfl
     have hsub_eq : ((Matrix.of fun i j : Fin (k+1) => Mq n (s.orderEmbOfFin hsc i) (D.orderEmbOfFin hDc j)).submatrix i0.succAbove Fin.succ).det =mDt (Mq n) (s.erase r0) (D.erase c0):=by
       unfold mDt;rw[dif_pos (hsc'.trans hDc'.symm)];rw[← Matrix.det_reindex_self (finCongr hsc')];congr 1;ext i j;simp only[Matrix.submatrix_apply,Matrix.reindex_apply,Matrix.of_apply,finCongr_symm,finCongr_apply]
       have h1 : (s.erase r0).orderEmbOfFin hsc' i=s.orderEmbOfFin hsc (i0.succAbove i) :=oeSAe hsc i0 hi0 hsc' i
       have h2 : (D.erase c0).orderEmbOfFin hDc' j=D.orderEmbOfFin hDc j.succ :=oeMe hDc ⟨c0,hc0_D⟩ hD_min hDc' j
       have h1' : (s.erase r0).orderEmbOfFin rfl (Fin.cast hsc'.symm i)=(s.erase r0).orderEmbOfFin hsc' i :=oeEq rfl hsc' _ _ rfl
       have h2' : (D.erase c0).orderEmbOfFin (hsc'.trans hDc'.symm).symm (Fin.cast hsc'.symm j) =(D.erase c0).orderEmbOfFin hDc' j :=oeEq (hsc'.trans hDc'.symm).symm hDc' _ _ rfl
       rw[h1',h2',h1,h2]
     rw[hsub_eq]
     have hDL' : (D.erase c0).filter (· < 2*n)=DL.erase c0:=by
       ext x;simp only[mem_filter,mem_erase,DL];tauto
     have hDL'_card : ((D.erase c0).filter (· < 2*n)).card=r:=by
       rw[hDL',card_erase_of_mem hc0_DL,hr];rfl
     have hinv' : ∀ c ∈ (D.erase c0).filter (· < 2*n),range (2*n-c) ⊆ s.erase r0:=by
       intro c hc;rw[hDL',mem_erase] at hc
       intro x hx;rw[mem_range] at hx
       have hlt : c0 < c:=lt_of_le_of_ne (min'_le DL c hc.2) (Ne.symm hc.1)
       exact mem_erase.mpr ⟨by omega,hinv c hc.2 (mem_range.mpr hx)⟩
     rw[ih (s.erase r0) (D.erase c0) (hsc'.trans hDc'.symm) (fun x hx=>hs x (mem_of_mem_erase hx)) (fun c hc=>hD c (mem_of_mem_erase hc)) hDL'_card hinv']
     congr 1
     . rw[hDL']
       ext x;simp only[mem_sdiff,mem_erase,mem_image]
       constructor
       . rintro ⟨⟨hxr0,hxs⟩,hnot⟩
         refine ⟨hxs,?_⟩
         rintro ⟨c,hc,rfl⟩
         by_cases hcc0 : c=c0
         . subst hcc0;exact hxr0 rfl
         . exact hnot ⟨c,⟨hcc0,hc⟩,rfl⟩
       . rintro ⟨hxs,hnot⟩
         refine ⟨⟨fun hx=>hnot ⟨c0,hc0_DL,hx.symm⟩,hxs⟩,?_⟩
         rintro ⟨c,⟨_,hc⟩,rfl⟩
         exact hnot ⟨c,hc,rfl⟩
     . congr 1;ext c;simp only[mem_filter,mem_erase]
       exact ⟨fun ⟨⟨_,hcD⟩,hge⟩ => ⟨hcD,hge⟩,fun ⟨hcD,hge⟩ => ⟨⟨by omega,hcD⟩,hge⟩⟩
   . intro i _ hii0
     simp only[Matrix.of_apply,hD0,Mq,hc0_lt,↓reduceIte]
     have hne : s.orderEmbOfFin hsc i ≠ r0:=by
       rw[← hi0];exact (s.orderEmbOfFin hsc).injective.ne hii0
     have hne' : c0 ≠ 2*n-1-s.orderEmbOfFin hsc i:=by
       have:=hs _ (orderEmbOfFin_mem s hsc i);omega
     simp[hne']
   . intro h;exact absurd (mem_univ i0) h
lemma sumMinors_Mq_eq_double_sum (n : ℕ) :
   sumMinors (Mq n) (4*n) (range (2*n)) =∑ S ∈ (range (2*n)).powerset,∑ T ∈ (range (2*n)).powersetCard S.card,mDt Kmat S T:=by
 unfold sumMinors;rw[card_range]
 let toD : Finset ℕ × Finset ℕ → Finset ℕ := fun p =>
   ((range (2*n) \ p.1).image (fun a=>2*n-1-a)) ∪ (p.2.image (2*n + ·))
 let pairs : Finset (Finset ℕ × Finset ℕ) :=(range (2*n)).powerset.sigma (fun S=>(range (2*n)).powersetCard S.card) |>.image fun q=>(q.1,q.2)
 have hD_eval : ∀ D ∈ (range (4*n)).powersetCard (2*n),mDt (Mq n) (range (2*n)) D =mDt Kmat (range (2*n) \ (D.filter (· < 2*n)).image (fun c=>2*n-1-c))
         ((D.filter (2*n ≤ ·)).image (· - 2*n)):=by
   intro D hD;rw[mem_powersetCard] at hD
   refine minorDet_Mq_reduce n (D.filter (· < 2*n)).card (range (2*n)) D
     (by rw[card_range,hD.2]) (fun x hx=>mem_range.mp hx)
     (fun c hc=>mem_range.mp (hD.1 hc)) rfl fun c hc=>?_
   intro x hx;rw[mem_range] at hx;exact mem_range.mpr (by omega)
 rw[sum_congr rfl hD_eval]
 have hrhs : (∑ S ∈ (range (2*n)).powerset,∑ T ∈ (range (2*n)).powersetCard S.card,mDt Kmat S T) =∑ q ∈ (range (2*n)).powerset.sigma (fun S=>(range (2*n)).powersetCard S.card),mDt Kmat q.1 q.2 :=(Finset.sum_sigma (range (2*n)).powerset (fun S=>(range (2*n)).powersetCard S.card) (fun q=>mDt Kmat q.1 q.2)).symm
 rw[hrhs]
 refine sum_nbij'
   (fun D=>⟨range (2*n) \ (D.filter (· < 2*n)).image (fun c=>2*n-1-c),(D.filter (2*n ≤ ·)).image (· - 2*n)⟩)
   (fun q=>((range (2*n) \ q.1).image (fun a=>2*n-1-a)) ∪ (q.2.image (2*n + ·)))
   ?_ ?_ ?_ ?_ ?_
 . intro D hD;rw[mem_powersetCard] at hD
   rw[mem_sigma,mem_powerset,mem_powersetCard]
   have hsplit : (D.filter (· < 2*n)).card+(D.filter (2*n ≤ ·)).card=2*n:=by
     have:=Finset.card_filter_add_card_filter_not (s:=D) (p:=(· < 2*n))
     simp only[not_lt] at this;omega
   have hsub1 : (D.filter (· < 2*n)).image (fun c=>2*n-1-c) ⊆ range (2*n):=by
     intro x hx;simp only[mem_image,mem_filter] at hx
     obtain ⟨c,⟨_,hlt⟩,rfl⟩ := hx;exact mem_range.mpr (by omega)
   have hcard1 : ((D.filter (· < 2*n)).image (fun c=>2*n-1-c)).card=(D.filter (· < 2*n)).card :=card_image_of_injOn fun a ha b hb hEq=>by
       simp only[mem_coe,mem_filter] at ha hb;omega
   have hcard2 : ((D.filter (2*n ≤ ·)).image (· - 2*n)).card=(D.filter (2*n ≤ ·)).card :=card_image_of_injOn fun a ha b hb hEq=>by
       simp only[mem_coe,mem_filter] at ha hb;omega
   refine ⟨sdiff_subset,?_,?_⟩
   . intro x hx;simp only[mem_image,mem_filter] at hx
     obtain ⟨c,⟨hcD,hge⟩,rfl⟩ := hx
     have:=mem_range.mp (hD.1 hcD);exact mem_range.mpr (by omega)
   . rw[card_sdiff_of_subset hsub1,card_range,hcard1,hcard2];omega
 . rintro ⟨S,T⟩ hq;rw[mem_sigma,mem_powerset,mem_powersetCard] at hq
   obtain ⟨hS,hT,hcardT⟩ := hq
   rw[mem_powersetCard]
   have hdisj : Disjoint ((range (2*n) \ S).image (fun a=>2*n-1-a)) (T.image (2*n + ·)):=by
     rw[disjoint_left];intro c h1 h2;simp only[mem_image,mem_sdiff,mem_range] at h1 h2
     obtain ⟨a,⟨ha,_⟩,rfl⟩ := h1;obtain ⟨b,_,hEq⟩ := h2;omega
   refine ⟨?_,?_⟩
   . intro c hc;simp only[mem_union,mem_image,mem_sdiff,mem_range] at hc
     rcases hc with ⟨a,⟨ha,_⟩,rfl⟩ | ⟨b,hb,rfl⟩
     . exact mem_range.mpr (by omega)
     . have:=mem_range.mp (hT hb);exact mem_range.mpr (by omega)
   . rw[card_union_of_disjoint hdisj,card_image_of_injOn (fun a ha b hb hEq=>by
         simp only[mem_coe,mem_sdiff,mem_range] at ha hb;omega),
       card_image_of_injective _ (fun a b h=>by omega),
       card_sdiff_of_subset hS,card_range,hcardT]
     have:=card_le_card hS;rw[card_range] at this;omega
 . intro D hD;rw[mem_powersetCard] at hD
   ext c;simp only[mem_union,mem_image,mem_sdiff,mem_range,mem_filter]
   constructor
   . rintro (⟨a,⟨ha,hnot⟩,rfl⟩ | ⟨b,⟨d,⟨hdD,hdge⟩,rfl⟩,rfl⟩)
     . by_contra hnotD
       apply hnot;refine ⟨ha,?_⟩
       rintro ⟨d,⟨hdD,hdlt⟩,hEq⟩
       have : d=2*n-1-a:=by omega
       subst this;exact hnotD hdD
     . rw[show 2*n+(d-2*n)=d by omega];exact hdD
   . intro hcD
     have hclt:=mem_range.mp (hD.1 hcD)
     by_cases h : c < 2*n
     . refine Or.inl ⟨2*n-1-c,⟨by omega,?_⟩,by omega⟩
       intro hnot;exact hnot.2 ⟨c,⟨hcD,h⟩,rfl⟩
     . exact Or.inr ⟨c-2*n,⟨c,⟨hcD,by omega⟩,rfl⟩,by omega⟩
 . rintro ⟨S,T⟩ hq;rw[mem_sigma,mem_powerset,mem_powersetCard] at hq
   obtain ⟨hS,hT,_⟩ := hq
   refine Sigma.ext ?_ (heq_of_eq ?_)
   . dsimp only;ext x;simp only[mem_sdiff,mem_range,mem_image,mem_filter,mem_union]
     constructor
     . rintro ⟨hxlt,hnot⟩;by_contra hxS
       exact hnot ⟨2*n-1-x,⟨Or.inl ⟨x,⟨hxlt,hxS⟩,rfl⟩,by omega⟩,by omega⟩
     . intro hx;by_contra hnot
       have hxlt : x < 2*n:=mem_range.mp (hS hx)
       apply hnot;refine ⟨hxlt,?_⟩
       rintro ⟨c,⟨⟨a,⟨ha,haS⟩,rfl⟩ | ⟨b,_,rfl⟩,hclt⟩,hEq⟩
       . have : a=x:=by omega
         subst this;exact haS hx
       . omega
   . dsimp only;ext y;simp only[mem_image,mem_filter,mem_union,mem_sdiff,mem_range]
     constructor
     . rintro ⟨c,⟨⟨a,⟨ha,_⟩,rfl⟩ | ⟨b,hb,rfl⟩,hge⟩,rfl⟩
       . omega
       . rw[show 2*n+b-2*n=b by omega];exact hb
     . intro hy;exact ⟨2*n+y,⟨Or.inr ⟨y,hy,rfl⟩,by omega⟩,by omega⟩
 . intro D _;rfl
theorem qpSum_eval_neg_one_eq_det_LLT_sub_ST (n : ℕ) :
   (qpSum (2*n)).eval (-1) =(Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℤ)-if i.1=j.1+1 then 1 else 0).det:=by
 rw[qpSum_eval_neg_one_eq_double_sum (2*n),← sumMinors_Mq_eq_double_sum n]
 have hst:=stembridge_minor_summation (Mq n) (4*n) (range (2*n)) (2*n)
   (fun x hx=>mem_range.mp hx)
 rw[card_range,if_pos (by omega)] at hst;rw[hst,pfOn_skewA_Mq_eq_det_LLT_sub_ST n]
end Part1
section Part2
structure Qt where
 re : ℚ
 im : ℚ
 deriving DecidableEq
namespace Qt
lemma ext {x y : Qt} (hre : x.re=y.re) (him : x.im=y.im) : x=y:=by
 cases x;cases y;congr
def zero : Qt:=⟨0,0⟩
def one : Qt:=⟨1,0⟩
def add (x y : Qt) : Qt:=⟨x.re+y.re,x.im+y.im⟩
def neg (x : Qt) : Qt:=⟨-x.re,-x.im⟩
def mul (x y : Qt) : Qt:=⟨x.re*y.re-x.im*y.im / 3,x.re*y.im+x.im*y.re⟩
def inv (x : Qt) : Qt :=
 let d:=x.re*x.re+x.im*x.im / 3
 ⟨x.re / d,-x.im / d⟩
instance : Zero Qt:=⟨zero⟩
instance : One Qt:=⟨one⟩
instance : Add Qt:=⟨add⟩
instance : Neg Qt:=⟨neg⟩
instance : Mul Qt:=⟨mul⟩
instance : Inv Qt:=⟨inv⟩
lemma zero_re : (0 : Qt).re=0:=rfl
lemma zero_im : (0 : Qt).im=0:=rfl
lemma one_re : (1 : Qt).re=1:=rfl
lemma one_im : (1 : Qt).im=0:=rfl
lemma add_re (x y : Qt) : (x+y).re=x.re+y.re:=rfl
lemma add_im (x y : Qt) : (x+y).im=x.im+y.im:=rfl
lemma neg_re (x : Qt) : (-x).re = -x.re:=rfl
lemma neg_im (x : Qt) : (-x).im = -x.im:=rfl
lemma mul_re (x y : Qt) : (x*y).re=x.re*y.re-x.im*y.im / 3:=rfl
lemma mul_im (x y : Qt) : (x*y).im=x.re*y.im+x.im*y.re:=rfl
instance : CommRing Qt where
 add:=(· + ·)
 add_assoc a b c:=by apply Qt.ext <;> simp[add_re,add_im] <;> ring
 zero:=0
 zero_add a:=by apply Qt.ext <;> simp[add_re,add_im,zero_re,zero_im]
 add_zero a:=by apply Qt.ext <;> simp[add_re,add_im,zero_re,zero_im]
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg:=(- ·)
 neg_add_cancel a:=by apply Qt.ext <;> simp[add_re,add_im,neg_re,neg_im,zero_re,zero_im]
 add_comm a b:=by apply Qt.ext <;> simp[add_re,add_im] <;> ring
 mul:=(· * ·)
 left_distrib a b c:=by apply Qt.ext <;> simp[add_re,add_im,mul_re,mul_im] <;> ring
 right_distrib a b c:=by apply Qt.ext <;> simp[add_re,add_im,mul_re,mul_im] <;> ring
 zero_mul a:=by apply Qt.ext <;> simp[mul_re,mul_im,zero_re,zero_im]
 mul_zero a:=by apply Qt.ext <;> simp[mul_re,mul_im,zero_re,zero_im]
 mul_assoc a b c:=by apply Qt.ext <;> simp[mul_re,mul_im] <;> ring
 natCast n:=⟨n,0⟩
 natCast_zero:=rfl
 natCast_succ n:=by apply Qt.ext <;> simp[add_re,add_im,one_re,one_im]
 intCast n:=⟨n,0⟩
 intCast_ofNat n:=rfl
 intCast_negSucc n:=by
   apply Qt.ext
   . change (Int.negSucc n : ℚ) = -((n+1 : ℕ) : ℚ);push_cast;ring
   . change (0 : ℚ) = -0;ring
 one:=1
 one_mul a:=by apply Qt.ext <;> simp[mul_re,mul_im,one_re,one_im]
 mul_one a:=by apply Qt.ext <;> simp[mul_re,mul_im,one_re,one_im]
 mul_comm a b:=by apply Qt.ext <;> simp[mul_re,mul_im] <;> ring
@[simp] lemma natCast_re (n : ℕ) : (n : Qt).re=n:=rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Qt).im=0:=rfl
@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Qt).re=n:=rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Qt).im=0:=rfl
@[simp] lemma three_re : (3 : Qt).re=3:=rfl
@[simp] lemma three_im : (3 : Qt).im=0:=rfl
lemma three_ne_zero : (3 : Qt) ≠ 0:=by
 intro h;have:=congrArg Qt.re h;rw[three_re,zero_re] at this;norm_num at this
def qHom : ℚ →+* Qt where
 toFun q:=⟨q,0⟩
 map_one':=rfl
 map_mul' a b:=by apply Qt.ext <;> simp[mul_re,mul_im]
 map_zero':=rfl
 map_add' a b:=by apply Qt.ext <;> simp[add_re,add_im]
@[simp] lemma qHom_re (q : ℚ) : (qHom q).re=q:=rfl
@[simp] lemma qHom_im (q : ℚ) : (qHom q).im=0:=rfl
lemma qHom_injective : Function.Injective qHom:=by
 intro a b h;exact congrArg Qt.re h
lemma norm_ne_zero {x : Qt} (hx : x ≠ 0) : x.re*x.re+x.im*x.im / 3 ≠ 0:=by
 intro h
 have h1 : 0 ≤ x.re*x.re:=mul_self_nonneg x.re
 have h2 : 0 ≤ x.im*x.im / 3:=div_nonneg (mul_self_nonneg x.im) (by norm_num)
 have hre : x.re=0:=mul_self_eq_zero.mp (by linarith)
 have him : x.im=0:=mul_self_eq_zero.mp (by linarith)
 exact hx (Qt.ext hre him)
instance : Field Qt where
 exists_pair_ne:=⟨0,1,by intro h;have:=congrArg Qt.re h;norm_num [zero_re,one_re] at this⟩
 mul_inv_cancel x hx:=by
   have hd : x.re*x.re+x.im*x.im / 3 ≠ 0:=norm_ne_zero hx
   have hd3 : x.re^2*3+x.im^2 ≠ 0:=by intro h;apply hd;linarith
   apply Qt.ext
   . change x.re*(x.re / (x.re*x.re+x.im*x.im / 3)) -
       x.im*(-x.im / (x.re*x.re+x.im*x.im / 3)) / 3=1
     field_simp[hd,hd3];ring
   . change x.re*(-x.im / (x.re*x.re+x.im*x.im / 3)) +x.im*(x.re / (x.re*x.re+x.im*x.im / 3))=0
     field_simp[hd,hd3];ring
 inv_zero:=by apply Qt.ext <;> simp[Inv.inv,inv,zero_re,zero_im]
 nnqsmul:=_
 qsmul:=_
def al : Qt:=⟨1 / 2,1 / 2⟩
def be : Qt:=⟨1 / 2,-(1 / 2)⟩
def av : Qt:=⟨0,-1⟩
lemma alpha_add_beta : al+be=1:=by apply Qt.ext <;> norm_num [al,be,add_re,add_im,one_re,one_im]
lemma alpha_mul_beta : al*be=qHom (1 / 3):=by
 apply Qt.ext
 . change (1 / 2 : ℚ)*(1 / 2)-(1 / 2)*(-(1 / 2)) / 3=1 / 3;norm_num
 . change (1 / 2 : ℚ)*(-(1 / 2))+(1 / 2)*(1 / 2)=0;norm_num
lemma aVal_sq : av*av=qHom (-(1 / 3)):=by
 apply Qt.ext
 . change (0 : ℚ)*0-(-1)*(-1) / 3 = -(1 / 3);norm_num
 . change (0 : ℚ)*(-1)+(-1)*0=0;norm_num
lemma beta_sub_aVal : be-av=al:=by
 apply Qt.ext <;> norm_num [al,be,av,sub_eq_add_neg,add_re,add_im,neg_re,neg_im]
lemma alpha_add_aVal : al+av=be:=by
 apply Qt.ext <;> norm_num [al,be,av,add_re,add_im]
lemma prod_coeff_1 : be*al-av*al-av*av=al:=by
 apply Qt.ext <;> norm_num [al,be,av,sub_eq_add_neg,add_re,add_im,neg_re,neg_im,mul_re,mul_im]
lemma prod_coeff_2 : be*al+be*av-av*av=be:=by
 apply Qt.ext <;> norm_num [al,be,av,sub_eq_add_neg,add_re,add_im,neg_re,neg_im,mul_re,mul_im]
end Qt
section Bivar
variable {K : Type*} [Field K]
def conv2 (F G : ℕ → ℕ → K) (i j : ℕ) : K :=∑ a ∈ range (i+1),∑ b ∈ range (j+1),F a b*G (i-a) (j-b)
def delta2 (i j : ℕ) : K :=
 if i=0 ∧ j=0 then 1 else 0
lemma conv2_delta2_right (F : ℕ → ℕ → K) (i j : ℕ) :
   conv2 F delta2 i j=F i j:=by
 unfold conv2 delta2;rw[sum_eq_single i]
 . rw[sum_eq_single j]
   . simp
   . intro b hb hbj;rw[mem_range] at hb
     have : j-b ≠ 0:=by omega
     simp[this]
   . intro h;exact absurd (mem_range.mpr (by omega)) h
 . intro a ha hai;rw[mem_range] at ha
   refine sum_eq_zero fun b _=>?_
   have : i-a ≠ 0:=by omega
   simp[this]
 . intro h;exact absurd (mem_range.mpr (by omega)) h
lemma conv2_comm (F G : ℕ → ℕ → K) (i j : ℕ) :
   conv2 F G i j=conv2 G F i j:=by
 unfold conv2
 rw[← Finset.sum_range_reflect (fun a=>∑ b ∈ range (j+1),F a b*G (i-a) (j-b)) (i+1)]
 refine sum_congr rfl fun a ha=>?_
 rw[mem_range] at ha
 rw[← Finset.sum_range_reflect (fun b=>F (i+1-1-a) b*G (i-(i+1-1-a)) (j-b)) (j+1)]
 refine sum_congr rfl fun b hb=>?_
 rw[mem_range] at hb
 have h1 : i+1-1-a=i-a:=by omega
 have h2 : i-(i-a)=a:=by omega
 have h3 : j+1-1-b=j-b:=by omega
 have h4 : j-(j-b)=b:=by omega
 rw[h1,h2,h3,h4,mul_comm]
lemma conv2_assoc (F G H : ℕ → ℕ → K) (i j : ℕ) :
   conv2 (conv2 F G) H i j=conv2 F (conv2 G H) i j:=by
 unfold conv2
 trans ∑ a ∈ range (i+1),∑ c ∈ range (i-a+1),∑ b ∈ range (j+1),∑ d ∈ range (j-b+1),F a b*G c d*H (i-a-c) (j-b-d)
 ·
   have h1 : ∀ f : ℕ → ℕ → K,∑ r ∈ range (i+1),∑ a ∈ range (r+1),f a (r-a) =∑ a ∈ range (i+1),∑ c ∈ range (i-a+1),f a c:=by
     intro f
     induction i with
     | zero=>simp
     | succ m ihm =>
       conv_lhs=>rw[sum_range_succ,ihm]
       conv_rhs=>rw[sum_range_succ]
       have hstep : ∑ a ∈ range (m+1),∑ c ∈ range (m+1-a+1),f a c =(∑ a ∈ range (m+1),∑ c ∈ range (m-a+1),f a c) +∑ a ∈ range (m+1),f a (m+1-a):=by
         rw[← sum_add_distrib]
         refine sum_congr rfl fun a ha=>?_
         rw[mem_range] at ha
         rw[show m+1-a+1=(m-a+1)+1 by omega,sum_range_succ,
           show m-a+1=m+1-a by omega]
       rw[hstep,show m+1-(m+1)+1=1 by omega,sum_range_one]
       conv_lhs=>arg 2;rw[sum_range_succ,Nat.sub_self]
       ring
   have h2 : ∀ (r a : ℕ) (g : ℕ → ℕ → K),∑ s ∈ range (j+1),∑ b ∈ range (s+1),g b (s-b) =∑ b ∈ range (j+1),∑ d ∈ range (j-b+1),g b d:=by
     intro _ _ g
     induction j with
     | zero=>simp
     | succ m ihm =>
       conv_lhs=>rw[sum_range_succ,ihm]
       conv_rhs=>rw[sum_range_succ]
       have hstep : ∑ b ∈ range (m+1),∑ d ∈ range (m+1-b+1),g b d =(∑ b ∈ range (m+1),∑ d ∈ range (m-b+1),g b d) +∑ b ∈ range (m+1),g b (m+1-b):=by
         rw[← sum_add_distrib]
         refine sum_congr rfl fun b hb=>?_
         rw[mem_range] at hb
         rw[show m+1-b+1=(m-b+1)+1 by omega,sum_range_succ,
           show m-b+1=m+1-b by omega]
       rw[hstep,show m+1-(m+1)+1=1 by omega,sum_range_one]
       conv_lhs=>arg 2;rw[sum_range_succ,Nat.sub_self]
       ring
   have hpush : ∀ r ∈ range (i+1),∑ s ∈ range (j+1),(∑ a ∈ range (r+1),∑ b ∈ range (s+1),F a b*G (r-a) (s-b)) *H (i-r) (j-s) =∑ a ∈ range (r+1),∑ b ∈ range (j+1),∑ d ∈ range (j-b+1),F a b*G (r-a) d*H (i-r) (j-b-d):=by
     intro r _
     trans ∑ s ∈ range (j+1),∑ a ∈ range (r+1),∑ b ∈ range (s+1),F a b*G (r-a) (s-b)*H (i-r) (j-s)
     . refine sum_congr rfl fun s _=>?_
       rw[sum_mul];refine sum_congr rfl fun a _=>by rw[sum_mul]
     rw[Finset.sum_comm]
     refine sum_congr rfl fun a _=>?_
     have:=h2 r a (fun b d=>F a b*G (r-a) d*H (i-r) (j-b-d))
     rw[← this]
     refine sum_congr rfl fun s hs=>sum_congr rfl fun b hb=>?_
     rw[mem_range] at hs hb
     rw[show j-b-(s-b)=j-s by omega]
   rw[sum_congr rfl hpush]
   have:=h1 (fun a c=>∑ b ∈ range (j+1),∑ d ∈ range (j-b+1),F a b*G c d*H (i-a-c) (j-b-d))
   rw[← this]
   refine sum_congr rfl fun r hr=>sum_congr rfl fun a ha=>?_
   rw[mem_range] at hr ha
   refine sum_congr rfl fun b _=>sum_congr rfl fun d _=>?_
   rw[show i-a-(r-a)=i-r by omega]
 ·
   refine sum_congr rfl fun a _=>?_
   rw[Finset.sum_comm]
   refine sum_congr rfl fun b _=>?_
   rw[mul_sum]
   refine sum_congr rfl fun c _=>?_
   rw[mul_sum]
   refine sum_congr rfl fun d _=>by ring
lemma conv2_add_right (F G1 G2 : ℕ → ℕ → K) (i j : ℕ) :
   conv2 F (fun a b=>G1 a b+G2 a b) i j=conv2 F G1 i j+conv2 F G2 i j:=by
 unfold conv2;simp_rw[mul_add,sum_add_distrib]
lemma conv2_sub_right (F G1 G2 : ℕ → ℕ → K) (i j : ℕ) :
   conv2 F (fun a b=>G1 a b-G2 a b) i j=conv2 F G1 i j-conv2 F G2 i j:=by
 unfold conv2;simp_rw[mul_sub,sum_sub_distrib]
lemma conv2_smul_right (c : K) (F G : ℕ → ℕ → K) (i j : ℕ) :
   conv2 F (fun a b=>c*G a b) i j=c*conv2 F G i j:=by
 unfold conv2;rw[mul_sum]
 refine sum_congr rfl fun a _=>by rw[mul_sum];refine sum_congr rfl fun b _=>by ring
lemma conv2_eq_of_unit (F G1 G2 : ℕ → ℕ → K) (hF : F 0 0 ≠ 0)
   (heq : ∀ i j,conv2 F G1 i j=conv2 F G2 i j) :
   ∀ i j,G1 i j=G2 i j:=by
 suffices h : ∀ d i j,i+j=d → G1 i j=G2 i j from fun i j=>h (i+j) i j rfl
 intro d
 induction d using Nat.strong_induction_on with
 | _ d ih =>
   intro i j hij
   have h0:=heq i j
   unfold conv2 at h0
   have hsplit : ∀ G : ℕ → ℕ → K,∑ a ∈ range (i+1),∑ b ∈ range (j+1),F a b*G (i-a) (j-b) =F 0 0*G i j +∑ a ∈ range (i+1),∑ b ∈ range (j+1),
         if a=0 ∧ b=0 then 0 else F a b*G (i-a) (j-b):=by
     intro G
     rw[show range (i+1)=insert 0 (Ico 1 (i+1)) by ext x;simp;omega,
       sum_insert (by simp),sum_insert (by simp),
       show range (j+1)=insert 0 (Ico 1 (j+1)) by ext x;simp;omega,
       sum_insert (by simp),sum_insert (by simp)]
     simp_rw[Nat.sub_zero]
     have h1 : ∑ b ∈ Ico 1 (j+1),(if True ∧ b=0 then (0 : K) else F 0 b*G i (j-b)) =∑ b ∈ Ico 1 (j+1),F 0 b*G i (j-b) :=sum_congr rfl fun b hb=>by rw[mem_Ico] at hb;simp[show b ≠ 0 by omega]
     have h2 : ∑ a ∈ Ico 1 (i+1),∑ b ∈ insert 0 (Ico 1 (j+1)),(if a=0 ∧ b=0 then (0 : K) else F a b*G (i-a) (j-b)) =∑ a ∈ Ico 1 (i+1),∑ b ∈ insert 0 (Ico 1 (j+1)),F a b*G (i-a) (j-b) :=sum_congr rfl fun a ha=>sum_congr rfl fun b _=>by rw[mem_Ico] at ha;simp[show a ≠ 0 by omega]
     rw[h1,h2];simp only[and_self,↓reduceIte,zero_add];ring
   rw[hsplit G1,hsplit G2] at h0
   have hrest : ∑ a ∈ range (i+1),∑ b ∈ range (j+1),(if a=0 ∧ b=0 then 0 else F a b*G1 (i-a) (j-b)) =∑ a ∈ range (i+1),∑ b ∈ range (j+1),(if a=0 ∧ b=0 then 0 else F a b*G2 (i-a) (j-b)):=by
     refine sum_congr rfl fun a ha=>sum_congr rfl fun b hb=>?_
     rw[mem_range] at ha hb
     by_cases hab : a=0 ∧ b=0
     . simp[hab]
     . simp only[hab,↓reduceIte];rw[ih ((i-a)+(j-b)) (by omega) (i-a) (j-b) rfl]
   rw[hrest] at h0;exact mul_left_cancel₀ hF (add_right_cancel h0)
noncomputable def inv2 (F : ℕ → ℕ → K) (i j : ℕ) : K :=
 if i=0 ∧ j=0 then (F 0 0)⁻¹
 else -(F 0 0)⁻¹ * ∑ a ∈ (range (i+1)).attach,∑ b ∈ (range (j+1)).attach,
   if h : a.1=0 ∧ b.1=0 then 0
   else F a.1 b.1*inv2 F (i-a.1) (j-b.1)
termination_by i+j
decreasing_by
 have ha:=mem_range.mp a.2
 have hb:=mem_range.mp b.2
 omega
lemma conv2_inv2 (F : ℕ → ℕ → K) (hF : F 0 0 ≠ 0) (i j : ℕ) :
   conv2 F (inv2 F) i j=delta2 i j:=by
 unfold conv2 delta2
 have hsplit : ∑ a ∈ range (i+1),∑ b ∈ range (j+1),F a b*inv2 F (i-a) (j-b) =F 0 0*inv2 F i j +∑ a ∈ range (i+1),∑ b ∈ range (j+1),
       if a=0 ∧ b=0 then 0 else F a b*inv2 F (i-a) (j-b):=by
   rw[show range (i+1)=insert 0 (Ico 1 (i+1)) by ext x;simp;omega,
     sum_insert (by simp),sum_insert (by simp),
     show range (j+1)=insert 0 (Ico 1 (j+1)) by ext x;simp;omega,
     sum_insert (by simp),sum_insert (by simp)]
   simp_rw[Nat.sub_zero]
   have h1 : ∑ b ∈ Ico 1 (j+1),(if True ∧ b=0 then (0 : K) else F 0 b*inv2 F i (j-b)) =∑ b ∈ Ico 1 (j+1),F 0 b*inv2 F i (j-b) :=sum_congr rfl fun b hb=>by rw[mem_Ico] at hb;simp[show b ≠ 0 by omega]
   have h2 : ∑ a ∈ Ico 1 (i+1),∑ b ∈ insert 0 (Ico 1 (j+1)),(if a=0 ∧ b=0 then (0 : K) else F a b*inv2 F (i-a) (j-b)) =∑ a ∈ Ico 1 (i+1),∑ b ∈ insert 0 (Ico 1 (j+1)),F a b*inv2 F (i-a) (j-b) :=sum_congr rfl fun a ha=>sum_congr rfl fun b _=>by rw[mem_Ico] at ha;simp[show a ≠ 0 by omega]
   rw[h1,h2];simp only[and_self,↓reduceIte,zero_add];ring
 rw[hsplit]
 by_cases hij : i=0 ∧ j=0
 . obtain ⟨rfl,rfl⟩ := hij
   simp only[and_self,↓reduceIte,range_one,sum_singleton];rw[inv2];simp[hF]
 . simp only[hij,↓reduceIte]
   conv_lhs=>arg 1;arg 2;rw[inv2]
   simp only[hij,↓reduceDIte,↓reduceIte,dite_eq_ite]
   have hattach : (∑ a ∈ (range (i+1)).attach,∑ b ∈ (range (j+1)).attach,
       if a.1=0 ∧ b.1=0 then (0 : K) else F a.1 b.1*inv2 F (i-a.1) (j-b.1)) =
       ∑ a ∈ range (i+1),∑ b ∈ range (j+1),
         if a=0 ∧ b=0 then 0 else F a b*inv2 F (i-a) (j-b):=by
     trans ∑ a ∈ (range (i+1)).attach,∑ b ∈ range (j+1),
         if a.1=0 ∧ b=0 then 0 else F a.1 b*inv2 F (i-a.1) (j-b)
     . refine sum_congr rfl fun a _ =>
         sum_attach (range (j+1)) (fun b=>if a.1=0 ∧ b=0 then 0 else F a.1 b*inv2 F (i-a.1) (j-b))
     . exact sum_attach (range (i+1)) (fun a=>∑ b ∈ range (j+1),
         if a=0 ∧ b=0 then 0 else F a b*inv2 F (i-a) (j-b))
   rw[hattach]
   have hmul : F 0 0 * -(F 0 0)⁻¹ = -1:=by field_simp[hF]
   rw[← mul_assoc,hmul];ring
end Bivar
def Pmy (K : Type*) [CommRing K] (a b : ℕ) : K :=
 if a=0 ∧ b=0 then 1
 else if a=0 ∧ b=1 then -1
 else if a=1 ∧ b=1 then 1
 else 0
def Pmx (K : Type*) [CommRing K] (a b : ℕ) : K :=
 if a=0 ∧ b=0 then 1
 else if a=1 ∧ b=0 then -1
 else if a=1 ∧ b=1 then 1
 else 0
def P_H (K : Type*) [Field K] (a b : ℕ) : K :=
 conv2 (Pmx K) (Pmy K) a b
lemma P_H_zero_zero (K : Type*) [Field K] : P_H K 0 0=1:=by
 simp[P_H,conv2,Pmx,Pmy]
noncomputable def Hg (K : Type*) [Field K] (i j : ℕ) : K :=inv2 (P_H K) i j
def LTg (K : Type*) [CommRing K] (i j : ℕ) : K :=(-1 : K)^i*(Nat.choose j i : K)
def LSg (K : Type*) [CommRing K] (i j : ℕ) : K :=
 if j=0 then 0 else (-1 : K)^(j-1)*(Nat.choose i (j-1) : K)
def MCg (K : Type*) [CommRing K] (i j : ℕ) : K :=LTg K i j-LSg K i j
lemma conv2_1myxy_LT {K : Type*} [Field K] (i j : ℕ) :
   conv2 (Pmy K) (LTg K) i j=delta2 i j:=by
 unfold conv2 Pmy LTg delta2
 have hsum : ∀ f : ℕ → ℕ → K,∑ a ∈ range (i+1),∑ b ∈ range (j+1),(if a=0 ∧ b=0 then (1 : K) else if a=0 ∧ b=1 then -1 else if a=1 ∧ b=1 then 1 else 0)*f a b =f 0 0-(if 1 ≤ j then f 0 1 else 0)+(if 1 ≤ i ∧ 1 ≤ j then f 1 1 else 0):=by
   intro f
   have h0 : ∑ b ∈ range (j+1),(if (0 : ℕ)=0 ∧ b=0 then (1 : K) else if 0=0 ∧ b=1 then -1 else if 0=1 ∧ b=1 then 1 else 0)*f 0 b =f 0 0-if 1 ≤ j then f 0 1 else 0:=by
     cases j with
     | zero=>simp
     | succ m =>
       rw[show range (m+1+1)=insert 0 (insert 1 (Ico 2 (m+2))) by ext x;simp;omega,
         sum_insert (by simp),sum_insert (by simp)]
       have hrest : ∑ b ∈ Ico 2 (m+2),(if (0 : ℕ)=0 ∧ b=0 then (1 : K) else if 0=0 ∧ b=1 then -1 else if 0=1 ∧ b=1 then 1 else 0)*f 0 b=0 :=sum_eq_zero fun b hb=>by rw[mem_Ico] at hb;simp[show b ≠ 0 by omega,show b ≠ 1 by omega]
       rw[hrest];simp;ring
   cases i with
   | zero =>
     simp only[range_one,sum_singleton,show ¬ (1 ≤ (0 : ℕ) ∧ 1 ≤ j) by omega,↓reduceIte,add_zero]
     simpa using h0
   | succ r =>
     rw[show range (r+1+1)=insert 0 (insert 1 (Ico 2 (r+2))) by ext x;simp;omega,
       sum_insert (by simp),sum_insert (by simp),h0]
     have hrest : ∑ a ∈ Ico 2 (r+2),∑ b ∈ range (j+1),(if a=0 ∧ b=0 then (1 : K) else if a=0 ∧ b=1 then -1 else if a=1 ∧ b=1 then 1 else 0)*f a b=0 :=sum_eq_zero fun a ha=>sum_eq_zero fun b _=>by
         rw[mem_Ico] at ha;simp[show a ≠ 0 by omega,show a ≠ 1 by omega]
     have h1 : ∑ b ∈ range (j+1),(if (1 : ℕ)=0 ∧ b=0 then (1 : K) else if 1=0 ∧ b=1 then -1 else if 1=1 ∧ b=1 then 1 else 0)*f 1 b =
         if 1 ≤ j then f 1 1 else 0:=by
       cases j with
       | zero=>simp
       | succ m =>
         rw[show range (m+1+1)=insert 1 ((range (m+2)).erase 1) by
             rw[insert_erase (mem_range.mpr (by omega))],
           sum_insert (notMem_erase _ _)]
         have h2 : ∑ b ∈ (range (m+2)).erase 1,(if (1 : ℕ)=0 ∧ b=0 then (1 : K) else if 1=0 ∧ b=1 then -1 else if 1=1 ∧ b=1 then 1 else 0)*f 1 b=0 :=sum_eq_zero fun b hb=>by simp[(mem_erase.mp hb).1]
         rw[h2];simp
     rw[hrest,h1,add_zero];simp
 rw[hsum]
 cases j with
 | zero =>
   cases i with
   | zero=>simp
   | succ r=>simp[Nat.choose_eq_zero_of_lt (Nat.succ_pos r)]
 | succ m =>
   cases i with
   | zero=>simp
   | succ r =>
     simp only[show 1 ≤ m+1 by omega,show 1 ≤ r+1 by omega,and_self,↓reduceIte,
       Nat.sub_zero,Nat.add_sub_cancel,Nat.succ_ne_zero,false_and]
     rw[Nat.choose_succ_succ m r];push_cast;rw[pow_succ];ring
lemma conv2_1mxxy_LS {K : Type*} [Field K] (i j : ℕ) :
   conv2 (Pmx K) (LSg K) i j=if i=0 ∧ j=1 then 1 else 0:=by
 have hswap : ∀ a b,Pmx K a b=Pmy K b a:=fun a b=>by
   unfold Pmx Pmy;split_ifs <;> first | rfl | omega
 cases j with
 | zero =>
   unfold conv2 LSg;simp
 | succ m =>
   have hLS : ∀ a b,b ≤ m+1 → LSg K a b=if b=0 then 0 else LTg K (b-1) a:=by
     intro a b _;unfold LSg LTg;rfl
   have hconv : conv2 (Pmx K) (LSg K) i (m+1)=conv2 (Pmy K) (LTg K) m i:=by
     unfold conv2;rw[Finset.sum_comm]
     have h0 : ∑ a ∈ range (i+1),Pmx K a (m+1)*LSg K (i-a) (m+1-(m+1))=0 :=sum_eq_zero fun a _=>by simp[LSg]
     rw[sum_range_succ,h0,add_zero]
     refine sum_congr rfl fun b hb=>sum_congr rfl fun a ha=>?_
     rw[mem_range] at hb ha
     rw[hswap a b,LSg,if_neg (by omega),show m+1-b-1=m-b by omega];rfl
   rw[hconv,conv2_1myxy_LT];unfold delta2
   by_cases h1 : i=0 ∧ m=0
   . obtain ⟨rfl,rfl⟩ := h1;simp
   . simp only[show ¬ (m=0 ∧ i=0) by omega,show ¬ (i=0 ∧ m+1=1) by omega,↓reduceIte]
def pmx (K : Type*) [CommRing K] (a : ℕ) : K :=
 if a=0 then 1 else if a=1 then -1 else 0
def pmy (K : Type*) [CommRing K] (b : ℕ) : K :=
 if b=0 then 1 else if b=1 then -1 else if b=2 then 1 else 0
lemma conv2_PH_MC {K : Type*} [Field K] (i j : ℕ) :
   conv2 (P_H K) (MCg K) i j=pmx K i*pmy K j:=by
 unfold MCg P_H
 have h1 : conv2 (Pmy K) (LTg K)=delta2:=by ext x y;exact conv2_1myxy_LT x y
 rw[conv2_sub_right,conv2_assoc,h1,conv2_delta2_right]
 have hcomm : conv2 (conv2 (Pmx K) (Pmy K)) (LSg K) i j =
     conv2 (Pmy K) (conv2 (Pmx K) (LSg K)) i j:=by
   have heq : conv2 (Pmx K) (Pmy K)=conv2 (Pmy K) (Pmx K):=by
     ext a b;exact conv2_comm _ _ a b
   rw[heq,conv2_assoc]
 rw[hcomm]
 have hLS : conv2 (Pmy K) (conv2 (Pmx K) (LSg K)) i j =
     if 1 ≤ j then Pmy K i (j-1) else 0:=by
   have hinner : conv2 (Pmx K) (LSg K)=fun a b=>if a=0 ∧ b=1 then 1 else 0:=by
     funext a b;exact conv2_1mxxy_LS a b
   rw[hinner];unfold conv2
   by_cases hj : 1 ≤ j
   . rw[if_pos hj];rw[sum_eq_single i]
     . rw[sum_eq_single (j-1)]
       . simp[show j-(j-1)=1 by omega]
       . intro b hb hne;rw[mem_range] at hb
         simp[show j-b ≠ 1 by omega]
       . intro h;exact absurd (mem_range.mpr (by omega)) h
     . intro a ha hai;rw[mem_range] at ha
       exact sum_eq_zero fun b _=>by simp[show i-a ≠ 0 by omega]
     . intro h;exact absurd (mem_range.mpr (by omega)) h
   . rw[if_neg hj]
     have hj0 : j=0:=by omega
     subst hj0;simp
 rw[hLS]
 rcases i with _ | _ | i <;> rcases j with _ | _ | _ | j <;>
   simp[Pmx,Pmy,pmx,pmy] <;> ring
lemma MC_eq_prod_H {K : Type*} [Field K] (i j : ℕ) :
   MCg K i j=∑ p ∈ range (i+1),∑ q ∈ range (j+1),pmx K (i-p)*Hg K p q*pmy K (j-q):=by
 let RHS : ℕ → ℕ → K:=fun i j =>
   conv2 (fun a b=>pmx K a*pmy K b) (Hg K) i j
 have hRHS_eq : RHS i j=∑ p ∈ range (i+1),∑ q ∈ range (j+1),pmx K (i-p)*Hg K p q*pmy K (j-q):=by
   dsimp only[RHS];rw[conv2_comm];unfold conv2
   refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by ring
 rw[← hRHS_eq]
 refine conv2_eq_of_unit (P_H K) (MCg K) RHS (by rw[P_H_zero_zero];exact one_ne_zero) (fun a b=>?_) i j
 rw[conv2_PH_MC];dsimp only[RHS]
 have hcomm : conv2 (P_H K) (conv2 (fun u v=>pmx K u*pmy K v) (Hg K)) a b =
     conv2 (fun u v=>pmx K u*pmy K v) (conv2 (P_H K) (Hg K)) a b:=by
   rw[← conv2_assoc,show conv2 (P_H K) (fun u v=>pmx K u*pmy K v) =
     conv2 (fun u v=>pmx K u*pmy K v) (P_H K) by ext x y;exact conv2_comm _ _ x y,
     conv2_assoc]
 rw[hcomm]
 have hinv : conv2 (P_H K) (Hg K)=delta2:=by
   ext x y;exact conv2_inv2 (P_H K) (by rw[P_H_zero_zero];exact one_ne_zero) x y
 rw[hinv,conv2_delta2_right]
lemma det_LLT_sub_ST_eq_det_H {K : Type*} [Field K] (n : ℕ) :
   (Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : K)-if i.1=j.1+1 then 1 else 0).det =(-1 : K)^(n*(n-1) / 2) *(Matrix.of fun i j : Fin n=>Hg K i.1 j.1).det:=by
 let Lmat : Matrix (Fin n) (Fin n) K:=Matrix.of fun i j=>(-1 : K)^j.1*(Nat.choose i.1 j.1 : K)
 let MCmat : Matrix (Fin n) (Fin n) K:=Matrix.of fun i j=>MCg K i.1 j.1
 have hprod : Lmat*MCmat =(Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : K)-if i.1=j.1+1 then 1 else 0).transpose:=by
   ext i j
   simp only[Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Lmat,MCmat,MCg,LTg,LSg];simp_rw[mul_sub,sum_sub_distrib];congr 1
   ·
     rw[Fin.sum_univ_eq_sum_range (fun k=>(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^k*(Nat.choose j.1 k : K)))]
     have h1 : ∀ k ∈ range n,(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^k*(Nat.choose j.1 k : K)) =((Nat.choose i.1 k*Nat.choose j.1 k : ℕ) : K):=by
       intro k _
       have hp : (-1 : K)^k*(-1 : K)^k=1:=by
         rw[← pow_add,show k+k=2*k by omega,pow_mul];norm_num
       push_cast
       calc (-1 : K)^k*↑(i.1.choose k)*((-1 : K)^k*↑(j.1.choose k))
           = ((-1 : K)^k*(-1 : K)^k)*(↑(i.1.choose k)*↑(j.1.choose k)):=by ring
         _=↑(i.1.choose k)*↑(j.1.choose k):=by rw[hp,one_mul]
     rw[sum_congr rfl h1,← Nat.cast_sum]
     have hnat : ∑ k ∈ range n,i.1.choose k*j.1.choose k=(j.1+i.1).choose i.1:=by
       have hsub : ∑ k ∈ range n,i.1.choose k*j.1.choose k =∑ k ∈ range (i.1+1),i.1.choose k*j.1.choose k:=by
         symm;refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
         rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : i.1 < k)];simp
       rw[hsub]
       have hv:=Nat.add_choose_eq j.1 i.1 i.1
       rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>j.1.choose a*i.1.choose b) i.1] at hv
       rw[hv]
       refine sum_congr rfl fun k hk=>?_
       rw[mem_range] at hk;rw[Nat.choose_symm (by omega : k ≤ i.1),mul_comm]
     rw[hnat]
   ·
     cases hj : j.1 with
     | zero=>simp
     | succ m =>
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       have hinv : ∑ k ∈ range n,(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^m*(Nat.choose k m : K)) =
           if i.1=m then 1 else 0:=by
         have hsub : ∑ k ∈ range n,(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^m*(Nat.choose k m : K)) =∑ k ∈ range (i.1+1),(-1 : K)^(k+m)*(Nat.choose k m : K)*(Nat.choose i.1 k : K):=by
           trans ∑ k ∈ range (i.1+1),(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^m*(Nat.choose k m : K))
           . symm;refine sum_subset (range_mono (by omega)) fun k _ hk=>?_
             rw[mem_range] at hk;rw[Nat.choose_eq_zero_of_lt (by omega : i.1 < k)];simp
           . refine sum_congr rfl fun k _=>by rw[pow_add];ring
         rw[hsub]
         by_cases him : i.1 < m
         . rw[if_neg (by omega)]
           exact sum_eq_zero fun k hk=>by rw[Nat.choose_eq_zero_of_lt (by rw[mem_range] at hk;omega)];simp
         push Not at him
         have hfact : ∑ k ∈ range (i.1+1),(-1 : K)^(k+m)*(Nat.choose k m : K)*(Nat.choose i.1 k : K) =(Nat.choose i.1 m : K)*∑ r ∈ range (i.1-m+1),(-1 : K)^r*(Nat.choose (i.1-m) r : K):=by
           rw[mul_sum]
           have hsp : range (i.1+1)=range m ∪ Ico m (i.1+1):=by ext x;simp;omega
           rw[hsp,sum_union (by rw[disjoint_left];intro x h1 h2;simp at h1 h2;omega)]
           have hz : ∑ k ∈ range m,(-1 : K)^(k+m)*(Nat.choose k m : K)*(Nat.choose i.1 k : K)=0 :=sum_eq_zero fun k hk=>by rw[Nat.choose_eq_zero_of_lt (mem_range.mp hk)];simp
           rw[hz,zero_add]
           have hbij : Ico m (i.1+1)=(range (i.1-m+1)).image (· + m):=by
             ext x;simp only[mem_Ico,mem_image,mem_range]
             exact ⟨fun ⟨h1,h2⟩ => ⟨x-m,by omega,by omega⟩,fun ⟨r,hr,hEq⟩ => by omega⟩
           rw[hbij,sum_image (fun a _ b _ h=>by omega)]
           refine sum_congr rfl fun r hr=>?_
           have hch:=Nat.choose_mul (n:=i.1) (k:=r+m) (s:=m) (by omega)
           rw[show r+m-m=r by omega] at hch
           have hchK : (Nat.choose (r+m) m : K)*(Nat.choose i.1 (r+m) : K) =(Nat.choose i.1 m : K)*(Nat.choose (i.1-m) r : K):=by
             have:=congrArg (Nat.cast : ℕ → K) hch;push_cast at this;linear_combination this
           have hp : (-1 : K)^(r+m+m)=(-1 : K)^r:=by
             rw[show r+m+m=r+2*m by omega,pow_add,pow_mul];norm_num
           rw[hp,mul_assoc,hchK];ring
         rw[hfact]
         have halt : ∑ r ∈ range (i.1-m+1),(-1 : K)^r*(Nat.choose (i.1-m) r : K) =
             if i.1-m=0 then 1 else 0:=by
           have h:=add_pow (-1 : K) 1 (i.1-m)
           simp only[neg_add_cancel,one_pow,mul_one] at h
           rw[← h];cases (i.1-m) <;> simp
         rw[halt]
         by_cases heq : i.1=m
         . rw[heq];simp
         . simp[heq,show i.1-m ≠ 0 by omega]
       rw[Fin.sum_univ_eq_sum_range (fun k=>(-1 : K)^k*(Nat.choose i.1 k : K)*((-1 : K)^m*(Nat.choose k m : K))),hinv]
       have hiff : (i.1=m) ↔ (m+1=i.1+1):=by omega
       simp[hiff]
 let Tlo : Matrix (Fin n) (Fin n) K:=Matrix.of fun i p=>if p.1 ≤ i.1 then pmx K (i.1-p.1) else 0
 let Tup : Matrix (Fin n) (Fin n) K:=Matrix.of fun q j=>if q.1 ≤ j.1 then pmy K (j.1-q.1) else 0
 let Hmat : Matrix (Fin n) (Fin n) K:=Matrix.of fun i j=>Hg K i.1 j.1
 have hMC_fac : MCmat=Tlo*Hmat*Tup:=by
   ext i j
   simp only[MCmat,Matrix.mul_apply,Matrix.of_apply,Tlo,Hmat,Tup,MC_eq_prod_H]
   have h1 : ∀ q : Fin n,∑ p : Fin n,(if p.1 ≤ i.1 then pmx K (i.1-p.1) else 0)*Hg K p.1 q.1 =∑ p ∈ range (i.1+1),pmx K (i.1-p)*Hg K p q.1:=by
     intro q
     rw[Fin.sum_univ_eq_sum_range (fun p=>(if p ≤ i.1 then pmx K (i.1-p) else 0)*Hg K p q.1)]
     simp_rw[ite_mul,zero_mul];rw[← sum_filter]
     have hf : (range n).filter (· ≤ i.1)=range (i.1+1):=by ext x;simp;omega
     rw[hf]
   simp_rw[h1]
   rw[Fin.sum_univ_eq_sum_range (fun q=>(∑ p ∈ range (i.1+1),pmx K (i.1-p)*Hg K p q) *(if q ≤ j.1 then pmy K (j.1-q) else 0))]
   have h2 : ∑ q ∈ range n,(∑ p ∈ range (i.1+1),pmx K (i.1-p)*Hg K p q) *(if q ≤ j.1 then pmy K (j.1-q) else 0) =∑ q ∈ range (j.1+1),(∑ p ∈ range (i.1+1),pmx K (i.1-p)*Hg K p q)*pmy K (j.1-q):=by
     simp_rw[mul_ite,mul_zero];rw[← sum_filter]
     have hf : (range n).filter (· ≤ j.1)=range (j.1+1):=by ext x;simp;omega
     rw[hf]
   rw[h2,Finset.sum_comm]
   refine sum_congr rfl fun p _=>?_
   rw[sum_mul]
 have hdetL : Lmat.det=(-1 : K)^(n*(n-1) / 2):=by
   have htri : Lmat.BlockTriangular OrderDual.toDual:=by
     intro i j hij
     have hlt : i.1 < j.1:=hij
     simp[Lmat,Nat.choose_eq_zero_of_lt hlt]
   rw[Matrix.det_of_lowerTriangular Lmat htri];simp only[Lmat,Matrix.of_apply,Nat.choose_self,Nat.cast_one,mul_one]
   rw[Fin.prod_univ_eq_prod_range (fun i=>(-1 : K)^i),Finset.prod_pow_eq_pow_sum,sum_range_id]
 have hdetTlo : Tlo.det=1:=by
   have htri : Tlo.BlockTriangular OrderDual.toDual:=by
     intro i j hij
     have hlt : i.1 < j.1:=hij
     dsimp only[Tlo,Matrix.of_apply];exact if_neg (by omega)
   rw[Matrix.det_of_lowerTriangular Tlo htri]
   exact prod_eq_one fun i _=>by simp[Tlo,pmx]
 have hdetTup : Tup.det=1:=by
   have htri : Tup.BlockTriangular id:=by
     intro i j hij
     have hlt : j.1 < i.1:=hij
     dsimp only[Tup,Matrix.of_apply];exact if_neg (by omega)
   rw[Matrix.det_of_upperTriangular htri]
   exact prod_eq_one fun i _=>by simp[Tup,pmy]
 rw[← Matrix.det_transpose,← hprod,Matrix.det_mul,hMC_fac,Matrix.det_mul,Matrix.det_mul,hdetL,hdetTlo,hdetTup,one_mul,mul_one]
def P_Q (K : Type*) [CommRing K] (a b : ℕ) : K :=
 if a < 3 ∧ b < 3 then
   (if a=0 ∧ b=0 then 1 else 0) +
   (Nat.choose 1 a : K)*(Nat.choose 1 b : K) +
   (Nat.choose 2 a : K)*(Nat.choose 2 b : K)
 else 0
lemma P_Q_zero_zero (K : Type*) [CommRing K] : P_Q K 0 0=3:=by
 simp[P_Q];norm_num
noncomputable def Qgr (K : Type*) [Field K] (i j : ℕ) : K :=inv2 (P_Q K) i j
def P_fac (γ : Qt) (a b : ℕ) : Qt :=
 if a=0 ∧ b=0 then 1
 else if a=1 ∧ b=0 then γ
 else if a=0 ∧ b=1 then γ
 else if a=1 ∧ b=1 then γ
 else 0
lemma P_Q_eq_3_mul_conv_fac (a b : ℕ) :
   P_Q Qt a b=3*conv2 (P_fac Qt.al) (P_fac Qt.be) a b:=by
 have hconv_zero : ∀ a b,(3 ≤ a ∨ 3 ≤ b) → conv2 (P_fac Qt.al) (P_fac Qt.be) a b=0:=by
   intro a b hab
   unfold conv2 P_fac
   refine sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>?_
   rw[mem_range] at hx hy
   split_ifs <;> first | omega | ring
 by_cases hab : a < 3 ∧ b < 3
 . rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b
   . apply Qt.ext <;> norm_num [P_Q,P_fac,conv2,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im]
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . omega
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . omega
   . apply Qt.ext <;> norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im]
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . apply Qt.ext <;> (norm_num [P_Q,P_fac,conv2,sum_range_succ,Qt.al,Qt.be,Qt.add_re,Qt.add_im,Qt.mul_re,Qt.mul_im,Qt.zero_re,Qt.zero_im,Qt.one_re,Qt.one_im];try rfl)
   . omega
   . omega
   . omega
   . omega
   . omega
 . rw[P_Q,if_neg hab,hconv_zero a b (by omega),mul_zero]
def U0 (c d : Qt) (u p : ℕ) : Qt :=
 if p ≤ u then c^p*(-d)^(u-p)*(Nat.choose (u+1) (p+1) : Qt) else 0
def U1 (c d : Qt) (u p : ℕ) : Qt :=
 if p ≤ u then c^p*(-d)^(u-p)*(Nat.choose u p : Qt) else 0
def U2 (c d : Qt) (u p : ℕ) : Qt :=
 if p=0 then (if u=0 then 1 else 0)
 else if p ≤ u then c^p*(-d)^(u-p)*(Nat.choose (u-1) (p-1) : Qt)
 else 0
lemma Sub0_step (c d : Qt) (u p : ℕ) :
   U0 c d u p+(if 1 ≤ u then d*U0 c d (u-1) p else 0)=U1 c d u p:=by
 unfold U0 U1
 cases u with
 | zero=>cases p <;> simp
 | succ m =>
   simp only[show 1 ≤ m+1 by omega,↓reduceIte,Nat.add_sub_cancel]
   by_cases hpm : p ≤ m
   . have hpm1 : p ≤ m+1:=by omega
     simp only[hpm,hpm1,↓reduceIte]
     have hpas : Nat.choose (m+2) (p+1)=Nat.choose (m+1) p+Nat.choose (m+1) (p+1) :=Nat.choose_succ_succ (m+1) p
     have hpow : (-d)^(m+1-p)=(-d)*(-d)^(m-p):=by
       rw[show m+1-p=(m-p)+1 by omega,pow_succ']
     rw[hpas,hpow];push_cast;ring
   . by_cases heq : p=m+1
     . subst heq;simp[show ¬ (m+1 ≤ m) by omega]
     . simp[hpm,show ¬ (p ≤ m+1) by omega]
lemma Sub1_step (c d : Qt) (u p : ℕ) :
   U1 c d u p+(if 1 ≤ u then d*U1 c d (u-1) p else 0)=U2 c d u p:=by
 unfold U1 U2
 cases p with
 | zero =>
   cases u with
   | zero=>simp
   | succ m =>
     simp only[show 1 ≤ m+1 by omega,↓reduceIte,Nat.add_sub_cancel,Nat.zero_le,
       Nat.sub_zero,pow_zero,one_mul,Nat.choose_zero_right,Nat.cast_one,mul_one,
       Nat.succ_ne_zero]
     rw[pow_succ'];ring
 | succ r =>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
   cases u with
   | zero=>simp
   | succ m =>
     simp only[show 1 ≤ m+1 by omega,↓reduceIte,Nat.add_sub_cancel]
     by_cases hrm : r+1 ≤ m
     . have hrm1 : r+1 ≤ m+1:=by omega
       simp only[hrm,hrm1,↓reduceIte]
       have hpas : Nat.choose (m+1) (r+1)=Nat.choose m r+Nat.choose m (r+1) :=Nat.choose_succ_succ m r
       have hpow : (-d)^(m+1-(r+1))=(-d)*(-d)^(m-(r+1)):=by
         rw[show m+1-(r+1)=(m-(r+1))+1 by omega,pow_succ']
       rw[hpas,hpow];push_cast;ring
     . by_cases heq : r+1=m+1
       . have : r=m:=by omega
         subst this;simp[show ¬ (r+1 ≤ r) by omega]
       . simp[hrm,show ¬ (r+1 ≤ m+1) by omega]
lemma Sub0_shift (c d : Qt) (u p : ℕ) :
   (if 1 ≤ u then c*U0 c d (u-1) p else 0)=U1 c d u (p+1):=by
 unfold U0 U1
 cases u with
 | zero=>simp
 | succ m =>
   simp only[show 1 ≤ m+1 by omega,↓reduceIte,Nat.add_sub_cancel]
   by_cases hpm : p ≤ m
   . have hpm1 : p+1 ≤ m+1:=by omega
     simp only[hpm,hpm1,↓reduceIte,show m+1-(p+1)=m-p by omega,pow_succ']
     ring
   . simp[hpm,show ¬ (p+1 ≤ m+1) by omega]
lemma Sub1_shift (c d : Qt) (u p : ℕ) :
   (if 1 ≤ u then c*U1 c d (u-1) p else 0)=U2 c d u (p+1):=by
 unfold U1 U2
 cases u with
 | zero=>simp
 | succ m =>
   simp only[show 1 ≤ m+1 by omega,↓reduceIte,Nat.add_sub_cancel,Nat.succ_ne_zero]
   by_cases hpm : p ≤ m
   . have hpm1 : p+1 ≤ m+1:=by omega
     simp only[hpm,hpm1,↓reduceIte,show m+1-(p+1)=m-p by omega,pow_succ']
     ring
   . simp[hpm,show ¬ (p+1 ≤ m+1) by omega]
lemma conv2_Pfac_alpha_Sub0 (p q i j : ℕ) :
   conv2 (P_fac Qt.al) (fun u v=>U0 Qt.av Qt.be u p*U0 (-Qt.av) Qt.al v q) i j =U1 Qt.av Qt.be i p*U1 (-Qt.av) Qt.al j q -
     U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j q +
     U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j (q+1):=by
 have h4 : ∀ F : ℕ → ℕ → Qt,
     conv2 (P_fac Qt.al) F i j =F i j+(if 1 ≤ i then Qt.al*F (i-1) j else 0) +(if 1 ≤ j then Qt.al*F i (j-1) else 0) +(if 1 ≤ i ∧ 1 ≤ j then Qt.al*F (i-1) (j-1) else 0):=by
   intro F;unfold conv2 P_fac
   have hsplit_sum : ∀ (m : ℕ) (g : ℕ → Qt),(∀ k ≥ 2,g k=0) →
       ∑ k ∈ range (m+1),g k=g 0+if 1 ≤ m then g 1 else 0:=by
     intro m g hg
     cases m with
     | zero=>simp
     | succ r =>
       rw[show range (r+1+1)=insert 0 (insert 1 (Ico 2 (r+2))) by ext x;simp;omega,
         sum_insert (by simp),sum_insert (by simp)]
       have hz : ∑ k ∈ Ico 2 (r+2),g k=0:=sum_eq_zero fun k hk=>hg k (mem_Ico.mp hk).1
       rw[hz];simp
   rw[hsplit_sum i _ (fun k hk=>sum_eq_zero fun b _=>by simp[show k ≠ 0 by omega,show k ≠ 1 by omega])]
   rw[hsplit_sum j _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
   by_cases hi : 1 ≤ i
   . rw[if_pos hi,hsplit_sum j _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
     by_cases hj : 1 ≤ j <;> simp[hi,hj] <;> ring
   . by_cases hj : 1 ≤ j <;> simp[hi,hj]
 rw[h4];rw[← Sub0_step Qt.av Qt.be i p,← Sub0_step (-Qt.av) Qt.al j q,← Sub0_shift Qt.av Qt.be i p,← Sub0_shift (-Qt.av) Qt.al j q]
 by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j
 . simp only[hi,hj,and_self,↓reduceIte]
   have h1:=Qt.beta_sub_aVal
   have h2:=Qt.prod_coeff_1
   linear_combination
     -(U0 Qt.av Qt.be (i-1) p*U0 (-Qt.av) Qt.al j q)*h1 -
     (U0 Qt.av Qt.be (i-1) p*U0 (-Qt.av) Qt.al (j-1) q)*h2
 . simp only[hi,hj,and_false,↓reduceIte,add_zero,mul_zero]
   have h1:=Qt.beta_sub_aVal
   linear_combination -(U0 Qt.av Qt.be (i-1) p*U0 (-Qt.av) Qt.al j q)*h1
 . simp only[hi,hj,false_and,↓reduceIte,zero_mul,add_zero,sub_zero];ring
 . simp only[hi,hj,and_self,↓reduceIte,zero_mul,mul_zero,add_zero,sub_zero]
lemma conv2_Pfac_beta_Sub1 (p q i j : ℕ) :
   conv2 (P_fac Qt.be) (fun u v=>U1 Qt.av Qt.be u p*U1 (-Qt.av) Qt.al v q) i j =U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j q -
     U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j (q+1) +
     U2 Qt.av Qt.be i (p+1)*U2 (-Qt.av) Qt.al j (q+1):=by
 have h4 : ∀ F : ℕ → ℕ → Qt,
     conv2 (P_fac Qt.be) F i j =F i j+(if 1 ≤ i then Qt.be*F (i-1) j else 0) +(if 1 ≤ j then Qt.be*F i (j-1) else 0) +(if 1 ≤ i ∧ 1 ≤ j then Qt.be*F (i-1) (j-1) else 0):=by
   intro F;unfold conv2 P_fac
   have hsplit_sum : ∀ (m : ℕ) (g : ℕ → Qt),(∀ k ≥ 2,g k=0) →
       ∑ k ∈ range (m+1),g k=g 0+if 1 ≤ m then g 1 else 0:=by
     intro m g hg
     cases m with
     | zero=>simp
     | succ r =>
       rw[show range (r+1+1)=insert 0 (insert 1 (Ico 2 (r+2))) by ext x;simp;omega,
         sum_insert (by simp),sum_insert (by simp)]
       have hz : ∑ k ∈ Ico 2 (r+2),g k=0:=sum_eq_zero fun k hk=>hg k (mem_Ico.mp hk).1
       rw[hz];simp
   rw[hsplit_sum i _ (fun k hk=>sum_eq_zero fun b _=>by simp[show k ≠ 0 by omega,show k ≠ 1 by omega])]
   rw[hsplit_sum j _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
   by_cases hi : 1 ≤ i
   . rw[if_pos hi,hsplit_sum j _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
     by_cases hj : 1 ≤ j <;> simp[hi,hj] <;> ring
   . by_cases hj : 1 ≤ j <;> simp[hi,hj]
 rw[h4];rw[← Sub1_step Qt.av Qt.be i p,← Sub1_step (-Qt.av) Qt.al j q,← Sub1_shift Qt.av Qt.be i p,← Sub1_shift (-Qt.av) Qt.al j q]
 by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j
 . simp only[hi,hj,and_self,↓reduceIte]
   have h1:=Qt.alpha_add_aVal
   have h2:=Qt.prod_coeff_2
   linear_combination
     -(U1 Qt.av Qt.be i p*U1 (-Qt.av) Qt.al (j-1) q)*h1 -
     (U1 Qt.av Qt.be (i-1) p*U1 (-Qt.av) Qt.al (j-1) q)*h2
 . simp only[hi,hj,and_false,↓reduceIte,zero_mul,add_zero,mul_zero,sub_zero];ring
 . simp only[hi,hj,false_and,↓reduceIte,zero_mul,add_zero]
   have h1:=Qt.alpha_add_aVal
   linear_combination -(U1 Qt.av Qt.be i p*U1 (-Qt.av) Qt.al (j-1) q)*h1
 . simp only[hi,hj,and_self,↓reduceIte,zero_mul,mul_zero,add_zero,sub_zero]
lemma conv2_Pfac_alpha_transform (G : ℕ → ℕ → Qt) (i j : ℕ) :
   conv2 (P_fac Qt.al)
     (fun u v=>∑ p ∈ range (u+1),∑ q ∈ range (v+1),U0 Qt.av Qt.be u p*G p q*U0 (-Qt.av) Qt.al v q) i j =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),U1 Qt.av Qt.be i p*(conv2 (Pmx Qt) G p q)*U1 (-Qt.av) Qt.al j q:=by
 have hext : ∀ u v,u ≤ i → v ≤ j →
     (∑ p ∈ range (u+1),∑ q ∈ range (v+1),U0 Qt.av Qt.be u p*G p q*U0 (-Qt.av) Qt.al v q) =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U0 Qt.av Qt.be u p*U0 (-Qt.av) Qt.al v q):=by
   intro u v hu hv
   trans ∑ p ∈ range (i+1),∑ q ∈ range (v+1),U0 Qt.av Qt.be u p*G p q*U0 (-Qt.av) Qt.al v q
   . refine sum_subset (range_mono (by omega)) fun p _ hp=>sum_eq_zero fun q _=>?_
     rw[mem_range] at hp;simp[U0,show ¬ (p ≤ u) by omega]
   . refine sum_congr rfl fun p _=>?_
     trans ∑ q ∈ range (j+1),U0 Qt.av Qt.be u p*G p q*U0 (-Qt.av) Qt.al v q
     . refine sum_subset (range_mono (by omega)) fun q _ hq=>?_
       rw[mem_range] at hq;simp[U0,show ¬ (q ≤ v) by omega]
     . refine sum_congr rfl fun q _=>by ring
 have hswap : conv2 (P_fac Qt.al)
     (fun u v=>∑ p ∈ range (u+1),∑ q ∈ range (v+1),U0 Qt.av Qt.be u p*G p q*U0 (-Qt.av) Qt.al v q) i j =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*conv2 (P_fac Qt.al) (fun u v=>U0 Qt.av Qt.be u p*U0 (-Qt.av) Qt.al v q) i j:=by
   unfold conv2
   trans ∑ a ∈ range (i+1),∑ b ∈ range (j+1),∑ p ∈ range (i+1),∑ q ∈ range (j+1),P_fac Qt.al a b*(G p q*(U0 Qt.av Qt.be (i-a) p*U0 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a ha=>sum_congr rfl fun b hb=>?_
     dsimp only;rw[hext (i-a) (j-b) (by omega) (by omega),mul_sum]
     refine sum_congr rfl fun p _=>by rw[mul_sum]
   trans ∑ a ∈ range (i+1),∑ p ∈ range (i+1),∑ b ∈ range (j+1),∑ q ∈ range (j+1),P_fac Qt.al a b*(G p q*(U0 Qt.av Qt.be (i-a) p*U0 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a _=>Finset.sum_comm
   rw[Finset.sum_comm]
   refine sum_congr rfl fun p _=>?_
   trans ∑ a ∈ range (i+1),∑ q ∈ range (j+1),∑ b ∈ range (j+1),P_fac Qt.al a b*(G p q*(U0 Qt.av Qt.be (i-a) p*U0 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a _=>Finset.sum_comm
   rw[Finset.sum_comm]
   refine sum_congr rfl fun q _=>?_
   rw[mul_sum];refine sum_congr rfl fun a _=>by rw[mul_sum];refine sum_congr rfl fun b _=>by ring
 rw[hswap];simp_rw[conv2_Pfac_alpha_Sub0];simp_rw[mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
 have hsh1 : ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j q) =∑ p ∈ range (i+1),∑ q ∈ range (j+1),(if 1 ≤ p then G (p-1) q else 0)*U1 Qt.av Qt.be i p*U1 (-Qt.av) Qt.al j q:=by
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz1 : ∑ q ∈ range (j+1),G i q*(U1 Qt.av Qt.be i (i+1)*U1 (-Qt.av) Qt.al j q)=0 :=sum_eq_zero fun q _=>by simp[U1]
   have hz2 : ∑ q ∈ range (j+1),(if 1 ≤ (0 : ℕ) then G (0-1) q else 0)*U1 Qt.av Qt.be i 0 *U1 (-Qt.av) Qt.al j q=0:=sum_eq_zero fun q _=>by simp
   rw[hz1,hz2,add_zero,add_zero]
   refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>by
     simp only[show 1 ≤ p+1 by omega,↓reduceIte,Nat.add_sub_cancel];ring
 have hsh2 : ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j (q+1)) =∑ p ∈ range (i+1),∑ q ∈ range (j+1),(if 1 ≤ p ∧ 1 ≤ q then G (p-1) (q-1) else 0)*U1 Qt.av Qt.be i p*U1 (-Qt.av) Qt.al j q:=by
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz1 : ∑ q ∈ range (j+1),G i q*(U1 Qt.av Qt.be i (i+1)*U1 (-Qt.av) Qt.al j (q+1))=0 :=sum_eq_zero fun q _=>by simp[U1]
   have hz2 : ∑ q ∈ range (j+1),(if 1 ≤ (0 : ℕ) ∧ 1 ≤ q then G (0-1) (q-1) else 0) *U1 Qt.av Qt.be i 0*U1 (-Qt.av) Qt.al j q=0:=sum_eq_zero fun q _=>by simp
   rw[hz1,hz2,add_zero,add_zero]
   refine sum_congr rfl fun p _=>?_
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz3 : G p j*(U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j (j+1))=0:=by
     simp[U1]
   have hz4 : (if 1 ≤ p+1 ∧ 1 ≤ (0 : ℕ) then G (p+1-1) (0-1) else 0) *U1 Qt.av Qt.be i (p+1)*U1 (-Qt.av) Qt.al j 0=0:=by simp
   rw[hz3,hz4,add_zero,add_zero]
   refine sum_congr rfl fun q _=>by
     simp only[show 1 ≤ p+1 by omega,show 1 ≤ q+1 by omega,and_self,↓reduceIte,
       Nat.add_sub_cancel];ring
 rw[hsh1,hsh2,← sum_sub_distrib,← sum_add_distrib]
 refine sum_congr rfl fun p _=>?_
 rw[← sum_sub_distrib,← sum_add_distrib]
 refine sum_congr rfl fun q _=>?_
 have h1mxxy : conv2 (Pmx Qt) G p q =G p q-(if 1 ≤ p then G (p-1) q else 0)+(if 1 ≤ p ∧ 1 ≤ q then G (p-1) (q-1) else 0):=by
   unfold conv2 Pmx
   have hsp : ∀ (m : ℕ) (g : ℕ → Qt),(∀ k ≥ 2,g k=0) →
       ∑ k ∈ range (m+1),g k=g 0+if 1 ≤ m then g 1 else 0:=by
     intro m g hg
     cases m with
     | zero=>simp
     | succ r =>
       rw[show range (r+1+1)=insert 0 (insert 1 (Ico 2 (r+2))) by ext x;simp;omega,
         sum_insert (by simp),sum_insert (by simp)]
       rw[sum_eq_zero fun k hk=>hg k (mem_Ico.mp hk).1];simp
   rw[hsp p _ (fun k hk=>sum_eq_zero fun b _=>by simp[show k ≠ 0 by omega,show k ≠ 1 by omega])]
   rw[hsp q _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
   by_cases hp : 1 ≤ p
   . rw[if_pos hp,hsp q _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
     by_cases hq : 1 ≤ q <;> simp[hp,hq] <;> ring
   . by_cases hq : 1 ≤ q <;> simp[hp,hq]
 rw[h1mxxy];ring
lemma conv2_Pfac_beta_transform (G : ℕ → ℕ → Qt) (i j : ℕ) :
   conv2 (P_fac Qt.be)
     (fun u v=>∑ p ∈ range (u+1),∑ q ∈ range (v+1),U1 Qt.av Qt.be u p*G p q*U1 (-Qt.av) Qt.al v q) i j =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),U2 Qt.av Qt.be i p*(conv2 (Pmy Qt) G p q)*U2 (-Qt.av) Qt.al j q:=by
 have hext : ∀ u v,u ≤ i → v ≤ j →
     (∑ p ∈ range (u+1),∑ q ∈ range (v+1),U1 Qt.av Qt.be u p*G p q*U1 (-Qt.av) Qt.al v q) =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U1 Qt.av Qt.be u p*U1 (-Qt.av) Qt.al v q):=by
   intro u v hu hv
   trans ∑ p ∈ range (i+1),∑ q ∈ range (v+1),U1 Qt.av Qt.be u p*G p q*U1 (-Qt.av) Qt.al v q
   . refine sum_subset (range_mono (by omega)) fun p _ hp=>sum_eq_zero fun q _=>?_
     rw[mem_range] at hp;simp[U1,show ¬ (p ≤ u) by omega]
   . refine sum_congr rfl fun p _=>?_
     trans ∑ q ∈ range (j+1),U1 Qt.av Qt.be u p*G p q*U1 (-Qt.av) Qt.al v q
     . refine sum_subset (range_mono (by omega)) fun q _ hq=>?_
       rw[mem_range] at hq;simp[U1,show ¬ (q ≤ v) by omega]
     . refine sum_congr rfl fun q _=>by ring
 have hswap : conv2 (P_fac Qt.be)
     (fun u v=>∑ p ∈ range (u+1),∑ q ∈ range (v+1),U1 Qt.av Qt.be u p*G p q*U1 (-Qt.av) Qt.al v q) i j =
     ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*conv2 (P_fac Qt.be) (fun u v=>U1 Qt.av Qt.be u p*U1 (-Qt.av) Qt.al v q) i j:=by
   unfold conv2
   trans ∑ a ∈ range (i+1),∑ b ∈ range (j+1),∑ p ∈ range (i+1),∑ q ∈ range (j+1),P_fac Qt.be a b*(G p q*(U1 Qt.av Qt.be (i-a) p*U1 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a ha=>sum_congr rfl fun b hb=>?_
     dsimp only;rw[hext (i-a) (j-b) (by omega) (by omega),mul_sum]
     refine sum_congr rfl fun p _=>by rw[mul_sum]
   trans ∑ a ∈ range (i+1),∑ p ∈ range (i+1),∑ b ∈ range (j+1),∑ q ∈ range (j+1),P_fac Qt.be a b*(G p q*(U1 Qt.av Qt.be (i-a) p*U1 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a _=>Finset.sum_comm
   rw[Finset.sum_comm]
   refine sum_congr rfl fun p _=>?_
   trans ∑ a ∈ range (i+1),∑ q ∈ range (j+1),∑ b ∈ range (j+1),P_fac Qt.be a b*(G p q*(U1 Qt.av Qt.be (i-a) p*U1 (-Qt.av) Qt.al (j-b) q))
   . refine sum_congr rfl fun a _=>Finset.sum_comm
   rw[Finset.sum_comm]
   refine sum_congr rfl fun q _=>?_
   rw[mul_sum];refine sum_congr rfl fun a _=>by rw[mul_sum];refine sum_congr rfl fun b _=>by ring
 rw[hswap];simp_rw[conv2_Pfac_beta_Sub1,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
 have hsh1 : ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j (q+1)) =∑ p ∈ range (i+1),∑ q ∈ range (j+1),(if 1 ≤ q then G p (q-1) else 0)*U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j q:=by
   refine sum_congr rfl fun p _=>?_
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz1 : G p j*(U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j (j+1))=0:=by
     simp[U2]
   have hz2 : (if 1 ≤ (0 : ℕ) then G p (0-1) else 0)*U2 Qt.av Qt.be i p *U2 (-Qt.av) Qt.al j 0=0:=by simp
   rw[hz1,hz2,add_zero,add_zero]
   refine sum_congr rfl fun q _=>by
     simp only[show 1 ≤ q+1 by omega,↓reduceIte,Nat.add_sub_cancel];ring
 have hsh2 : ∑ p ∈ range (i+1),∑ q ∈ range (j+1),G p q*(U2 Qt.av Qt.be i (p+1)*U2 (-Qt.av) Qt.al j (q+1)) =∑ p ∈ range (i+1),∑ q ∈ range (j+1),(if 1 ≤ p ∧ 1 ≤ q then G (p-1) (q-1) else 0)*U2 Qt.av Qt.be i p*U2 (-Qt.av) Qt.al j q:=by
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz1 : ∑ q ∈ range (j+1),G i q*(U2 Qt.av Qt.be i (i+1)*U2 (-Qt.av) Qt.al j (q+1))=0 :=sum_eq_zero fun q _=>by simp[U2]
   have hz2 : ∑ q ∈ range (j+1),(if 1 ≤ (0 : ℕ) ∧ 1 ≤ q then G (0-1) (q-1) else 0) *U2 Qt.av Qt.be i 0*U2 (-Qt.av) Qt.al j q=0:=sum_eq_zero fun q _=>by simp
   rw[hz1,hz2,add_zero,add_zero]
   refine sum_congr rfl fun p _=>?_
   conv_lhs=>rw[sum_range_succ]
   conv_rhs=>rw[sum_range_succ']
   have hz3 : G p j*(U2 Qt.av Qt.be i (p+1)*U2 (-Qt.av) Qt.al j (j+1))=0:=by
     simp[U2]
   have hz4 : (if 1 ≤ p+1 ∧ 1 ≤ (0 : ℕ) then G (p+1-1) (0-1) else 0) *U2 Qt.av Qt.be i (p+1)*U2 (-Qt.av) Qt.al j 0=0:=by simp
   rw[hz3,hz4,add_zero,add_zero]
   refine sum_congr rfl fun q _=>by
     simp only[show 1 ≤ p+1 by omega,show 1 ≤ q+1 by omega,and_self,↓reduceIte,
       Nat.add_sub_cancel];ring
 rw[hsh1,hsh2,← sum_sub_distrib,← sum_add_distrib]
 refine sum_congr rfl fun p _=>?_
 rw[← sum_sub_distrib,← sum_add_distrib]
 refine sum_congr rfl fun q _=>?_
 have h1myxy : conv2 (Pmy Qt) G p q =G p q-(if 1 ≤ q then G p (q-1) else 0)+(if 1 ≤ p ∧ 1 ≤ q then G (p-1) (q-1) else 0):=by
   unfold conv2 Pmy
   have hsp : ∀ (m : ℕ) (g : ℕ → Qt),(∀ k ≥ 2,g k=0) →
       ∑ k ∈ range (m+1),g k=g 0+if 1 ≤ m then g 1 else 0:=by
     intro m g hg
     cases m with
     | zero=>simp
     | succ r =>
       rw[show range (r+1+1)=insert 0 (insert 1 (Ico 2 (r+2))) by ext x;simp;omega,
         sum_insert (by simp),sum_insert (by simp)]
       rw[sum_eq_zero fun k hk=>hg k (mem_Ico.mp hk).1];simp
   rw[hsp p _ (fun k hk=>sum_eq_zero fun b _=>by simp[show k ≠ 0 by omega,show k ≠ 1 by omega])]
   rw[hsp q _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
   by_cases hp : 1 ≤ p
   . rw[if_pos hp,hsp q _ (fun b hb=>by simp[show b ≠ 0 by omega,show b ≠ 1 by omega])]
     by_cases hq : 1 ≤ q <;> simp[hp,hq] <;> ring
   . by_cases hq : 1 ≤ q <;> simp[hp,hq] <;> ring
 rw[h1myxy];ring
theorem three_mul_Q_eq_Sub0_H (i j : ℕ) :
   3*Qgr Qt i j =∑ p ∈ range (i+1),∑ q ∈ range (j+1),U0 Qt.av Qt.be i p*Hg Qt p q*U0 (-Qt.av) Qt.al j q:=by
 let T : ℕ → ℕ → Qt:=fun u v =>
   ∑ p ∈ range (u+1),∑ q ∈ range (v+1),U0 Qt.av Qt.be u p*Hg Qt p q*U0 (-Qt.av) Qt.al v q
 have hPQ0 : P_Q Qt 0 0 ≠ 0:=by rw[P_Q_zero_zero];exact Qt.three_ne_zero
 refine conv2_eq_of_unit (P_Q Qt) (fun u v=>3*Qgr Qt u v) T hPQ0 (fun a b=>?_) i j
 rw[conv2_smul_right];unfold Qgr;rw[conv2_inv2 (P_Q Qt) hPQ0]
 have hPQ_eq : P_Q Qt=fun x y=>3*conv2 (P_fac Qt.be) (P_fac Qt.al) x y:=by
   funext x y;rw[P_Q_eq_3_mul_conv_fac,conv2_comm]
 rw[hPQ_eq]
 have h3pull : conv2 (fun x y=>3*conv2 (P_fac Qt.be) (P_fac Qt.al) x y) T a b =3*conv2 (P_fac Qt.be) (conv2 (P_fac Qt.al) T) a b:=by
   rw[conv2_comm,conv2_smul_right,conv2_comm,conv2_assoc]
 rw[h3pull];congr 1
 have h1 : conv2 (P_fac Qt.al) T=fun u v =>
     ∑ p ∈ range (u+1),∑ q ∈ range (v+1),U1 Qt.av Qt.be u p*(conv2 (Pmx Qt) (Hg Qt) p q)*U1 (-Qt.av) Qt.al v q:=by
   funext u v;exact conv2_Pfac_alpha_transform (Hg Qt) u v
 rw[h1,conv2_Pfac_beta_transform]
 have hPH_H : ∀ p q,conv2 (Pmy Qt) (conv2 (Pmx Qt) (Hg Qt)) p q=delta2 p q:=by
   intro p q
   rw[← conv2_assoc,show conv2 (Pmy Qt) (Pmx Qt)=P_H Qt by
     funext x y;unfold P_H;exact conv2_comm _ _ x y]
   exact conv2_inv2 (P_H Qt) (by rw[P_H_zero_zero];exact one_ne_zero) p q
 simp_rw[hPH_H];rw[sum_eq_single 0]
 . rw[sum_eq_single 0]
   . by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp[delta2,U2,ha,hb]
   . intro q _ hq0;simp[delta2,hq0]
   . intro h;exact absurd (mem_range.mpr (by omega)) h
 . intro p _ hp0;exact sum_eq_zero fun q _=>by simp[delta2,hp0]
 . intro h;exact absurd (mem_range.mpr (by omega)) h
theorem det_H_eq_pow3_mul_det_Q (n : ℕ) :
   (Matrix.of fun i j : Fin n=>Hg Qt i.1 j.1).det =(3 : Qt)^(n*(n+1) / 2) *(Matrix.of fun i j : Fin n=>Qgr Qt i.1 j.1).det:=by
 let S1 : Matrix (Fin n) (Fin n) Qt:=Matrix.of fun i p=>U0 Qt.av Qt.be i.1 p.1
 let S2 : Matrix (Fin n) (Fin n) Qt:=Matrix.of fun q j=>U0 (-Qt.av) Qt.al j.1 q.1
 let Hmat : Matrix (Fin n) (Fin n) Qt:=Matrix.of fun i j=>Hg Qt i.1 j.1
 let Qmat : Matrix (Fin n) (Fin n) Qt:=Matrix.of fun i j=>Qgr Qt i.1 j.1
 have hmat : (3 : Qt) • Qmat=S1*Hmat*S2:=by
   ext i j
   simp only[Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.of_apply,Qmat,S1,Hmat,S2,three_mul_Q_eq_Sub0_H]
   have h1 : ∀ q : Fin n,∑ p : Fin n,U0 Qt.av Qt.be i.1 p.1*Hg Qt p.1 q.1 =∑ p ∈ range (i.1+1),U0 Qt.av Qt.be i.1 p*Hg Qt p q.1:=by
     intro q
     rw[Fin.sum_univ_eq_sum_range (fun p=>U0 Qt.av Qt.be i.1 p*Hg Qt p q.1)]
     symm;refine sum_subset (range_mono (by omega)) fun p _ hp=>?_
     rw[mem_range] at hp;simp[U0,show ¬ (p ≤ i.1) by omega]
   simp_rw[h1]
   rw[Fin.sum_univ_eq_sum_range (fun q=>(∑ p ∈ range (i.1+1),U0 Qt.av Qt.be i.1 p*Hg Qt p q) *U0 (-Qt.av) Qt.al j.1 q)]
   have h2 : ∑ q ∈ range n,(∑ p ∈ range (i.1+1),U0 Qt.av Qt.be i.1 p*Hg Qt p q) *U0 (-Qt.av) Qt.al j.1 q =∑ q ∈ range (j.1+1),(∑ p ∈ range (i.1+1),U0 Qt.av Qt.be i.1 p*Hg Qt p q) *U0 (-Qt.av) Qt.al j.1 q:=by
     symm;refine sum_subset (range_mono (by omega)) fun q _ hq=>?_
     rw[mem_range] at hq;simp[U0,show ¬ (q ≤ j.1) by omega]
   rw[h2,Finset.sum_comm]
   refine sum_congr rfl fun p _=>by rw[sum_mul]
 have hdet1 : S1.det=∏ i ∈ range n,Qt.av^i:=by
   have htri : S1.BlockTriangular OrderDual.toDual:=fun i j hij=>by
     have hlt : i.1 < j.1:=hij
     dsimp only[S1,Matrix.of_apply,U0];exact if_neg (by omega)
   rw[Matrix.det_of_lowerTriangular S1 htri]
   have hdiag : (∏ i : Fin n,S1 i i)=∏ i : Fin n,Qt.av^i.1 :=prod_congr rfl fun i _=>by simp[S1,U0]
   rw[hdiag,Fin.prod_univ_eq_prod_range (fun i=>Qt.av^i)]
 have hdet2 : S2.det=∏ i ∈ range n,(-Qt.av)^i:=by
   have htri : S2.BlockTriangular id:=fun i j hij=>by
     have hlt : j.1 < i.1:=hij
     dsimp only[S2,Matrix.of_apply,U0];exact if_neg (by omega)
   rw[Matrix.det_of_upperTriangular htri]
   have hdiag : (∏ i : Fin n,S2 i i)=∏ i : Fin n,(-Qt.av)^i.1 :=prod_congr rfl fun i _=>by simp[S2,U0]
   rw[hdiag,Fin.prod_univ_eq_prod_range (fun i=>(-Qt.av)^i)]
 have hprod_S : S1.det*S2.det=((3 : Qt)^(n*(n-1) / 2))⁻¹ := by
   rw[hdet1,hdet2,← prod_mul_distrib]
   have hterm : ∀ i ∈ range n,Qt.av^i*(-Qt.av)^i=((3 : Qt)⁻¹)^i:=by
     intro i _
     rw[← mul_pow];congr 1
     have hsq:=Qt.aVal_sq
     have h3 : (3 : Qt)*(Qt.av * -Qt.av)=1:=by
       have : Qt.av * -Qt.av = -(Qt.av*Qt.av):=by ring
       rw[this,hsq];apply Qt.ext
       . change (3 : ℚ)*(-(-(1 / 3)))-0*(-0) / 3=1;norm_num
       . change (3 : ℚ)*(-0)+0*(-(-(1 / 3)))=0;norm_num
     exact eq_inv_of_mul_eq_one_right h3
   rw[prod_congr rfl hterm,Finset.prod_pow_eq_pow_sum,sum_range_id,inv_pow]
 have hdet_eq:=congrArg Matrix.det hmat
 rw[Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,Matrix.det_mul] at hdet_eq
 have hpow_ne : (3 : Qt)^(n*(n-1) / 2) ≠ 0:=pow_ne_zero _ Qt.three_ne_zero
 have hmul : (3 : Qt)^(n*(n-1) / 2)*((3 : Qt)^n*Qmat.det)=Hmat.det:=by
   rw[hdet_eq]
   calc (3 : Qt)^(n*(n-1) / 2)*(S1.det*Hmat.det*S2.det)
       = (3 : Qt)^(n*(n-1) / 2)*(S1.det*S2.det)*Hmat.det:=by ring
     _=(3 : Qt)^(n*(n-1) / 2)*((3 : Qt)^(n*(n-1) / 2))⁻¹ * Hmat.det:=by rw[hprod_S]
     _=Hmat.det:=by rw[mul_inv_cancel₀ hpow_ne,one_mul]
 rw[← hmul,← mul_assoc,← pow_add];congr 1;congr 1
 cases n with
 | zero=>simp
 | succ m =>
   have h1 : 2 ∣ m*(m+1):=(Nat.even_mul_succ_self m).two_dvd
   obtain ⟨t,ht⟩ := h1
   have h2 : (m+1)*(m+1-1)=2*t:=by rw[show m+1-1=m by omega];linarith
   have h3 : (m+1)*(m+1+1)=2*(t+m+1):=by linarith
   rw[h2,h3,Nat.mul_div_right _ (by omega : 0 < 2),Nat.mul_div_right _ (by omega : 0 < 2)];omega
lemma Q_grid_Qt_eq_qHom (i j : ℕ) : Qgr Qt i j=Qt.qHom (Qgr ℚ i j):=by
 have hPQ0 : P_Q Qt 0 0 ≠ 0:=by rw[P_Q_zero_zero];exact Qt.three_ne_zero
 have hPQ0Q : P_Q ℚ 0 0 ≠ 0:=by rw[P_Q_zero_zero];norm_num
 refine conv2_eq_of_unit (P_Q Qt) (Qgr Qt) (fun u v=>Qt.qHom (Qgr ℚ u v)) hPQ0 (fun a b=>?_) i j
 have hQ : conv2 (P_Q Qt) (Qgr Qt) a b=delta2 a b:=conv2_inv2 (P_Q Qt) hPQ0 a b
 rw[hQ]
 have hPQ_map : ∀ x y,P_Q Qt x y=Qt.qHom (P_Q ℚ x y):=by
   intro x y;unfold P_Q
   by_cases h : x < 3 ∧ y < 3
   . by_cases h0 : x=0 ∧ y=0 <;> simp[h,h0,map_add,map_mul,map_one,map_zero,map_natCast]
   . simp[h]
 unfold conv2;simp_rw[hPQ_map,← map_mul,← map_sum]
 change delta2 a b=Qt.qHom (conv2 (P_Q ℚ) (Qgr ℚ) a b)
 rw[show conv2 (P_Q ℚ) (Qgr ℚ) a b=delta2 a b from conv2_inv2 (P_Q ℚ) hPQ0Q a b]
 unfold delta2;split_ifs <;> simp
theorem det_LLT_sub_ST_eq_pow3_mul_det_Q_rat (n : ℕ) :
   (Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℚ)-if i.1=j.1+1 then 1 else 0).det =(-1 : ℚ)^(n*(n-1) / 2)*(3 : ℚ)^(n*(n+1) / 2) *(Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det:=by
 apply Qt.qHom_injective
 have hL : Qt.qHom (Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℚ)-if i.1=j.1+1 then 1 else 0).det =(Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : Qt)-if i.1=j.1+1 then 1 else 0).det:=by
   refine (RingHom.map_det Qt.qHom _).trans ?_
   congr 1;ext i j;simp only[RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,map_sub,map_natCast]
   split_ifs <;> simp
 have hR : Qt.qHom (Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det =(Matrix.of fun i j : Fin n=>Qgr Qt i.1 j.1).det:=by
   refine (RingHom.map_det Qt.qHom _).trans ?_
   congr 1;ext i j;simp only[RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply];exact (Q_grid_Qt_eq_qHom i.1 j.1).symm
 rw[hL,map_mul,map_mul,map_pow,map_pow,map_neg,map_one,map_ofNat,hR,det_LLT_sub_ST_eq_det_H (K:=Qt) n,det_H_eq_pow3_mul_det_Q n];ring
end Part2
namespace R2H4Part2
open Finset Matrix Polynomial
theorem det_cauchy {K : Type*} [Field K] :
   ∀ (n : ℕ) (a b : Fin n → K),(∀ i j,a i-b j ≠ 0) →
     (Matrix.of fun i j : Fin n=>(a i-b j)⁻¹).det =
     ((∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(a j-a i)*(b i-b j))) /
     (∏ i : Fin n,∏ j : Fin n,(a i-b j)):=by
 intro n
 induction n with
 | zero =>
   intro a b _
   simp
 | succ m ih =>
   intro a b hne
   let M : Matrix (Fin (m+1)) (Fin (m+1)) K:=Matrix.of fun i j=>(a i-b j)⁻¹
   let Ucol : Matrix (Fin (m+1)) (Fin (m+1)) K:=Matrix.of fun i j =>
     if i=j then 1 else if i=0 then -1 else 0
   have hUcol_tri : Ucol.BlockTriangular id:=by
     intro i j hij
     have hne_ij : i ≠ j:=ne_of_gt hij
     have hi0 : i ≠ 0:=fun h=>by subst h;exact not_lt_zero' hij
     simp[Ucol,hne_ij,hi0]
   have hUcol_det : Ucol.det=1:=by
     rw[Matrix.det_of_upperTriangular hUcol_tri];simp[Ucol]
   have hM1 : ∀ i j : Fin (m+1),(M*Ucol) i j =
       if j=0 then (a i-b 0)⁻¹
       else (b j-b 0) / ((a i-b j)*(a i-b 0)):=by
     intro i j
     by_cases hj0 : j=0
     . subst hj0;simp only[Matrix.mul_apply,ite_true];rw[sum_eq_single (0 : Fin (m+1))]
       . simp[M,Ucol]
       . intro k _ hk;simp[Ucol,hk]
       . intro h;exact absurd (mem_univ _) h
     . simp only[hj0,ite_false,Matrix.mul_apply]
       have hsum : (∑ k : Fin (m+1),M i k*Ucol k j) =M i 0*Ucol 0 j+M i j*Ucol j j:=by
         rw[← add_sum_erase _ _ (mem_univ (0 : Fin (m+1)))];congr 1;rw[sum_eq_single j]
         . intro k hk hkj
           have hk0 : k ≠ 0:=Finset.ne_of_mem_erase hk
           simp[Ucol,hk0,hkj]
         . intro hj_mem;exact absurd (mem_erase.2 ⟨hj0,mem_univ j⟩) hj_mem
       rw[hsum];simp only[M,Ucol,Matrix.of_apply,ite_true,Ne.symm hj0,ite_false,mul_one,mul_neg]
       have h1:=hne i j
       have h2:=hne i 0
       field_simp[h1,h2];ring
   let L2 : Matrix (Fin (m+1)) (Fin (m+1)) K:=Matrix.of fun i j =>
     if i=j then 1 else if j=0 then -(a 0-b 0) / (a i-b 0) else 0
   have hL2_tri : L2.BlockTriangular OrderDual.toDual:=by
     intro i j hij
     have hne_ij : i ≠ j:=ne_of_lt hij
     have hj0 : j ≠ 0:=fun h=>by subst h;exact Fin.not_lt_zero i hij
     simp[L2,hne_ij,hj0]
   have hL2_det : L2.det=1:=by
     rw[Matrix.det_of_lowerTriangular L2 hL2_tri];simp[L2]
   have hM2 : ∀ i j : Fin (m+1),(L2*(M*Ucol)) i j =
       if i=0 then (M*Ucol) 0 j
       else if j=0 then 0
       else ((a 0-a i)*(b j-b 0)) / ((a i-b 0)*(a 0-b j))*(a i-b j)⁻¹ := by
     intro i j
     by_cases hi0 : i=0
     . subst hi0;simp only[Matrix.mul_apply,ite_true];rw[sum_eq_single (0 : Fin (m+1))]
       . simp[L2]
       . intro k _ hk;simp[L2,hk,hk.symm]
       . intro h;exact absurd (mem_univ _) h
     . simp only[hi0,ite_false,Matrix.mul_apply]
       have hsum : (∑ k : Fin (m+1),L2 i k*(M*Ucol) k j) =L2 i 0*(M*Ucol) 0 j+L2 i i*(M*Ucol) i j:=by
         rw[← add_sum_erase _ _ (mem_univ (0 : Fin (m+1)))];congr 1;rw[sum_eq_single i]
         . intro k hk hki
           have hk0 : k ≠ 0:=Finset.ne_of_mem_erase hk
           simp[L2,hk0,hki.symm]
         . intro hi_mem;exact absurd (mem_erase.2 ⟨hi0,mem_univ i⟩) hi_mem
       change (∑ k : Fin (m+1),L2 i k*(M*Ucol) k j)=_
       rw[hsum];simp only[L2,Matrix.of_apply,ite_true,hi0,ite_false,one_mul]
       by_cases hj0 : j=0
       . subst hj0;simp only[ite_true,hM1]
         have h1:=hne 0 0
         have h2:=hne i 0
         field_simp[h1,h2];ring
       . simp only[hj0,ite_false,hM1]
         have h1:=hne 0 0
         have h2:=hne i 0
         have h3:=hne 0 j
         have h4:=hne i j
         field_simp[h1,h2,h3,h4];ring
   have hdet_eq : M.det=(L2*(M*Ucol)).det:=by
     rw[Matrix.det_mul,Matrix.det_mul,hL2_det,hUcol_det,one_mul,mul_one]
   rw[hdet_eq,Matrix.det_succ_column_zero];rw[sum_eq_single (0 : Fin (m+1))]
   . simp only[Fin.val_zero,pow_zero,one_mul,hM2,ite_true,hM1]
     let dRow : Fin m → K:=fun i=>(a i.succ-a 0) / (a i.succ-b 0)
     let dCol : Fin m → K:=fun j=>(b 0-b j.succ) / (a 0-b j.succ)
     let Cm : Matrix (Fin m) (Fin m) K:=Matrix.of fun i j=>(a i.succ-b j.succ)⁻¹
     have hsub : (L2*(M*Ucol)).submatrix Fin.succ Fin.succ =Matrix.diagonal dRow*Cm*Matrix.diagonal dCol:=by
       ext i j
       simp only[Matrix.submatrix_apply,hM2,Fin.succ_ne_zero,ite_false,Matrix.diagonal_mul,Matrix.mul_diagonal,dRow,dCol,Cm,Matrix.of_apply]
       have h1:=hne i.succ j.succ
       have h2:=hne i.succ 0
       have h3:=hne 0 j.succ
       field_simp[h1,h2,h3];ring
     rw[show Fin.succAbove (0 : Fin (m+1))=Fin.succ from Fin.succAbove_zero,hsub,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
     rw[ih (fun i=>a i.succ) (fun j=>b j.succ) (fun i j=>hne i.succ j.succ)]
     have hnum :
         (∏ i : Fin (m+1),∏ j ∈ univ.filter (fun j : Fin (m+1)=>i < j),(a j-a i)*(b i-b j)) =
         (∏ i : Fin m,(a i.succ-a 0)*(b 0-b i.succ)) *
         (∏ i : Fin m,∏ j ∈ univ.filter (fun j : Fin m=>i < j),(a j.succ-a i.succ)*(b i.succ-b j.succ)):=by
       rw[Fin.prod_univ_succ];congr 1
       . have hf : univ.filter (fun j : Fin (m+1)=>(0 : Fin (m+1)) < j) =univ.map ⟨Fin.succ,Fin.succ_injective _⟩ := by
           ext j
           simp only[mem_filter,mem_univ,true_and,mem_map,Function.Embedding.coeFn_mk]
           constructor
           . intro hj
             obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hj)
             exact ⟨k,rfl⟩
           . rintro ⟨k,rfl⟩;exact Fin.succ_pos k
         rw[hf,prod_map];rfl
       . refine prod_congr rfl fun i _=>?_
         have hf : univ.filter (fun j : Fin (m+1)=>i.succ < j) =(univ.filter (fun j : Fin m=>i < j)).map ⟨Fin.succ,Fin.succ_injective _⟩ := by
           ext j
           simp only[mem_filter,mem_univ,true_and,mem_map,Function.Embedding.coeFn_mk]
           constructor
           . intro hj
             have hne0 : j ≠ 0:=by
               intro h;subst h;exact not_lt_zero' hj
             obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.2 hne0
             exact ⟨k,Fin.succ_lt_succ_iff.1 hj,rfl⟩
           . rintro ⟨k,hk,rfl⟩;exact Fin.succ_lt_succ_iff.2 hk
         rw[hf,prod_map];rfl
     have hden :
         (∏ i : Fin (m+1),∏ j : Fin (m+1),(a i-b j)) =
         (a 0-b 0)*(∏ j : Fin m,(a 0-b j.succ)) *
         (∏ i : Fin m,(a i.succ-b 0)) *
         (∏ i : Fin m,∏ j : Fin m,(a i.succ-b j.succ)):=by
       rw[Fin.prod_univ_succ,Fin.prod_univ_succ]
       have hsplit : (∏ i : Fin m,∏ j : Fin (m+1),(a i.succ-b j)) =(∏ i : Fin m,(a i.succ-b 0))*(∏ i : Fin m,∏ j : Fin m,(a i.succ-b j.succ)):=by
         simp_rw[Fin.prod_univ_succ,prod_mul_distrib]
       rw[hsplit];ring
     rw[hnum,hden];simp only[dRow,dCol,prod_div_distrib,prod_mul_distrib]
     have hne0 : a 0-b 0 ≠ 0:=hne 0 0
     have hne1 : (∏ j : Fin m,(a 0-b j.succ)) ≠ 0 :=prod_ne_zero_iff.2 fun j _=>hne 0 j.succ
     have hne2 : (∏ i : Fin m,(a i.succ-b 0)) ≠ 0 :=prod_ne_zero_iff.2 fun i _=>hne i.succ 0
     have hne3 : (∏ i : Fin m,∏ j : Fin m,(a i.succ-b j.succ)) ≠ 0 :=prod_ne_zero_iff.2 fun i _=>prod_ne_zero_iff.2 fun j _=>hne i.succ j.succ
     field_simp[hne0,hne1,hne2,hne3]
   . intro i _ hi
     simp[hM2,hi]
   . intro h;exact absurd (mem_univ _) h
noncomputable def kpS {K : Type*} [Field K] (n : ℕ) (t : K) : Matrix (Fin n) (Fin n) K[X] :=Matrix.of fun i j=>C ((t^(i.1+j.1+1)-1)⁻¹)*(X^(i.1+j.1+1)-1)
set_option maxHeartbeats 800000 in
lemma det_kuperbergS_natDegree_and_coeff {K : Type*} [Field K] (n : ℕ) (t : K) :
   (kpS n t).det.natDegree ≤ n^2 ∧
   (kpS n t).det.coeff (n^2) =(Matrix.of fun i j : Fin n=>(t^(i.1+j.1+1)-1)⁻¹).det:=by
 have hsum_idx : ∀ σ : Equiv.Perm (Fin n),∑ i : Fin n,(i.1+(σ i).1+1)=n^2:=by
   intro σ
   have h1 : ∑ i : Fin n,(i.1+(σ i).1+1) =(∑ i : Fin n,i.1)+(∑ i : Fin n,(σ i).1)+(∑ _i : Fin n,(1 : ℕ)):=by
     simp[sum_add_distrib]
   have h2 : ∑ i : Fin n,(σ i).1=∑ i : Fin n,i.1 :=Fintype.sum_equiv σ (fun i=>(σ i).1) (fun i=>i.1) (fun _=>rfl)
   have h3 : 2*∑ i : Fin n,i.1=n*(n-1):=by
     rw[Fin.sum_univ_eq_sum_range (fun k=>k)]
     have:=sum_range_id_mul_two n
     linarith
   have h4 : ∑ _i : Fin n,(1 : ℕ)=n:=by simp
   rw[h1,h2,h4]
   cases n with
   | zero=>simp
   | succ m =>
     have : 2*∑ i : Fin (m+1),i.1=(m+1)*m:=by simpa using h3
     nlinarith
 have hterm : ∀ σ : Equiv.Perm (Fin n),(∏ i : Fin n,kpS n t i (σ i)).natDegree ≤ n^2 ∧(∏ i : Fin n,kpS n t i (σ i)).coeff (n^2) =∏ i : Fin n,(t^(i.1+(σ i).1+1)-1)⁻¹ := by
   intro σ
   let d : Fin n → ℕ := fun i=>i.1+(σ i).1+1
   let c : Fin n → K:=fun i=>(t^(d i)-1)⁻¹
   have hprod_eq : (∏ i : Fin n,kpS n t i (σ i)) =C (∏ i : Fin n,c i)*(∏ i : Fin n,(X^(d i)-1 : K[X])):=by
     simp only[kpS,Matrix.of_apply,prod_mul_distrib,map_prod,c,d]
   have hmonic : (∏ i : Fin n,(X^(d i)-1 : K[X])).Monic :=monic_prod_of_monic _ _ fun i _ =>
       monic_X_pow_sub_C 1 (Nat.succ_ne_zero _)
   have hdeg : (∏ i : Fin n,(X^(d i)-1 : K[X])).natDegree=n^2:=by
     rw[natDegree_prod_of_monic _ _ fun i _ => monic_X_pow_sub_C 1 (Nat.succ_ne_zero _)]
     have hdi : ∀ i : Fin n,(X^(d i)-1 : K[X]).natDegree=d i:=fun i =>
       natDegree_X_pow_sub_C
     simp_rw[hdi];exact hsum_idx σ
   rw[hprod_eq]
   constructor
   . exact (natDegree_C_mul_le _ _).trans hdeg.le
   . rw[coeff_C_mul,← hdeg,hmonic.coeff_natDegree,mul_one]
 rw[Matrix.det_apply',Matrix.det_apply']
 constructor
 . refine (natDegree_sum_le _ _).trans ?_
   refine Finset.sup_le fun σ _=>?_
   dsimp only[Function.comp_apply];rw[← C_eq_intCast]
   have hprod_symm : (∏ i : Fin n,kpS n t (σ i) i)=∏ i : Fin n,kpS n t i (σ.symm i) :=Fintype.prod_equiv σ _ _ (fun i=>by simp)
   rw[hprod_symm];exact (natDegree_C_mul_le _ _).trans (hterm σ.symm).1
 . rw[finsetSum_coeff]
   refine sum_congr rfl fun σ _=>?_
   rw[← C_eq_intCast,coeff_C_mul]
   have hprod_symm : (∏ i : Fin n,kpS n t (σ i) i)=∏ i : Fin n,kpS n t i (σ.symm i) :=Fintype.prod_equiv σ _ _ (fun i=>by simp)
   have hprod_mat : (∏ i : Fin n,Matrix.of (fun i j=>(t^(i.1+j.1+1)-1)⁻¹) (σ i) i) =∏ i : Fin n,(t^(i.1+(σ.symm i).1+1)-1)⁻¹ :=Fintype.prod_equiv σ _ _ (fun i=>by simp)
   rw[hprod_symm,(hterm σ.symm).2,hprod_mat]
lemma pow_X_sub_C_dvd_det_of_geom_rank {K : Type*} [Field K] {n k : ℕ} (hkn : k ≤ n)
   (M : Matrix (Fin n) (Fin n) K[X]) (r : K) (z : Fin k → K) (a : Fin k → Fin n → K)
   (hspec : ∀ i j : Fin n,(M i j).eval r=∑ ℓ : Fin k,a ℓ i*(z ℓ)^j.1) :
   (X-C r)^(n-k) ∣ M.det:=by
 let Q : K[X]:=∏ ℓ : Fin k,(X-C (z ℓ))
 have hQ_monic : Q.Monic :=monic_prod_of_monic _ _ fun ℓ _=>monic_X_sub_C (z ℓ)
 have hQ_deg : Q.natDegree=k:=by
   rw[natDegree_prod_of_monic _ _ fun ℓ _=>monic_X_sub_C (z ℓ)]
   simp[natDegree_X_sub_C]
 have hQ_eval : ∀ ℓ : Fin k,Q.eval (z ℓ)=0:=by
   intro ℓ
   simp only[Q,eval_prod];exact prod_eq_zero (mem_univ ℓ) (by simp)
 let U : Matrix (Fin n) (Fin n) K[X]:=Matrix.of fun i j =>
   if j.1 < k then (if i=j then 1 else 0)
   else if j.1-k ≤ i.1 ∧ i.1 ≤ j.1 then C (Q.coeff (i.1-(j.1-k))) else 0
 have hU_tri : U.BlockTriangular id:=by
   intro i j hij
   have hne : i ≠ j:=ne_of_gt hij
   have hgt : ¬ i.1 ≤ j.1:=by exact not_le.2 hij
   by_cases hjk : j.1 < k
   . simp[U,hjk,hne]
   . simp only[U,Matrix.of_apply,hjk,hgt,and_false,↓reduceIte]
 have hU_det : U.det=1:=by
   rw[Matrix.det_of_upperTriangular hU_tri]
   refine prod_eq_one fun i _=>?_
   by_cases hik : i.1 < k
   . simp[U,hik]
   . have h1 : i.1-k ≤ i.1:=Nat.sub_le _ _
     have h2 : i.1-(i.1-k)=k:=by omega
     have h_eq : U i i=C (Q.coeff k):=by
       have hle : i.1-k ≤ i.1 ∧ i.1 ≤ i.1:=⟨h1,le_refl _⟩
       dsimp only[U,Matrix.of_apply];rw[if_neg hik,if_pos hle,h2]
     rw[h_eq,← hQ_deg,hQ_monic.coeff_natDegree,map_one]
 have hcol_zero : ∀ (i j : Fin n),k ≤ j.1 → ((M*U) i j).eval r=0:=by
   intro i j hkj
   have hnot : ¬ j.1 < k:=by omega
   simp only[Matrix.mul_apply,eval_finset_sum,eval_mul]
   have hUeval : ∀ m : Fin n,(U m j).eval r =
       if j.1-k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1-(j.1-k)) else 0:=by
     intro m
     simp only[U,Matrix.of_apply,hnot,ite_false]
     split_ifs <;> simp
   simp_rw[hspec,hUeval,sum_mul];rw[sum_comm]
   refine sum_eq_zero fun ℓ _=>?_
   have hreidx : (∑ m : Fin n,a ℓ i*(z ℓ)^m.1 *(if j.1-k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1-(j.1-k)) else 0)) =a ℓ i*(z ℓ)^(j.1-k)*(∑ s ∈ range (k+1),Q.coeff s*(z ℓ)^s):=by
     rw[Finset.mul_sum]
     have hfilt : (∑ m : Fin n,a ℓ i*(z ℓ)^m.1 *(if j.1-k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1-(j.1-k)) else 0)) =∑ m ∈ univ.filter (fun m : Fin n=>j.1-k ≤ m.1 ∧ m.1 ≤ j.1),a ℓ i*(z ℓ)^m.1*Q.coeff (m.1-(j.1-k)):=by
       rw[sum_filter]
       refine sum_congr rfl fun m _=>by split_ifs <;> ring
     rw[hfilt]
     refine sum_bij (fun m _=>m.1-(j.1-k)) ?_ ?_ ?_ ?_
     . intro m hm
       have h:=(mem_filter.1 hm).2
       exact mem_range.2 (by omega)
     . intro m1 hm1 m2 hm2 heq
       have h1:=(mem_filter.1 hm1).2
       have h2:=(mem_filter.1 hm2).2
       exact Fin.ext (by omega)
     . intro s hs
       have hs' : s < k+1:=mem_range.1 hs
       have hjlt : j.1 < n:=j.2
       have hlt_s : j.1-k+s < n:=by omega
       refine ⟨⟨j.1-k+s,hlt_s⟩,mem_filter.2 ⟨mem_univ _,by dsimp;omega,by dsimp;omega⟩,by dsimp;omega⟩
     . intro m hm
       have h:=(mem_filter.1 hm).2
       have hm_eq : m.1=(j.1-k)+(m.1-(j.1-k)):=by omega
       conv_lhs=>rw[hm_eq,pow_add]
       simp only[Nat.add_sub_cancel_left];ring
   rw[hreidx]
   have hsum_eval : ∑ s ∈ range (k+1),Q.coeff s*(z ℓ)^s=Q.eval (z ℓ):=by
     rw[eval_eq_sum_range' (lt_of_eq_of_lt hQ_deg (Nat.lt_succ_self k))]
   rw[hsum_eval,hQ_eval ℓ,mul_zero]
 have hdvd_entry : ∀ (i j : Fin n),k ≤ j.1 → (X-C r) ∣ (M*U) i j:=fun i j hkj =>
   dvd_iff_isRoot.2 (hcol_zero i j hkj)
 let N : Matrix (Fin n) (Fin n) K[X]:=Matrix.of fun i j =>
   if h : k ≤ j.1 then Classical.choose (hdvd_entry i j h) else (M*U) i j
 let D : Fin n → K[X]:=fun j=>if k ≤ j.1 then X-C r else 1
 have hMU_eq : M*U=N*Matrix.diagonal D:=by
   refine Matrix.ext fun i j=>?_
   simp only[Matrix.mul_diagonal,N,D,Matrix.of_apply]
   by_cases h : k ≤ j.1
   . rw[dif_pos h,if_pos h]
     have hspec_ij:=Classical.choose_spec (hdvd_entry i j h)
     exact hspec_ij.trans (mul_comm _ _)
   . simp[h]
 have hprod_D : ∏ j : Fin n,D j=(X-C r)^(n-k):=by
   have hcard : (univ.filter (fun j : Fin n=>k ≤ j.1)).card=n-k:=by
     have heq : (univ.filter (fun j : Fin n=>k ≤ j.1)).card =(Ico k n).card:=by
       refine card_bij (fun j _=>j.1) ?_ ?_ ?_
       . intro j hj;exact mem_Ico.2 ⟨(mem_filter.1 hj).2,j.2⟩
       . intro j1 _ j2 _ h;exact Fin.ext h
       . intro b hb
         obtain ⟨h1,h2⟩ := mem_Ico.1 hb
         exact ⟨⟨b,h2⟩,mem_filter.2 ⟨mem_univ _,h1⟩,rfl⟩
     rw[heq,Nat.card_Ico]
   simp only[D];rw[prod_ite,prod_const,prod_const_one,mul_one,hcard]
 refine ⟨N.det,?_⟩
 calc M.det=(M*U).det:=by rw[Matrix.det_mul,hU_det,mul_one]
   _=(N*Matrix.diagonal D).det:=by rw[hMU_eq]
   _=N.det*(Matrix.diagonal D).det:=Matrix.det_mul _ _
   _=N.det*(X-C r)^(n-k):=by rw[Matrix.det_diagonal,hprod_D]
   _=(X-C r)^(n-k)*N.det:=mul_comm _ _
theorem det_kuperbergS_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) {t : ℚ} (ht : 2 ≤ t) :
   let tK : K:=(t : K)
   (kpS n tK).det =C ((Matrix.of fun i j : Fin n=>(tK^(i.1+j.1+1)-1)⁻¹).det) *((∏ k ∈ range n,(X-C (tK^k))^(n-k)) *(∏ k ∈ Ico 1 n,(X-C ((tK^k)⁻¹))^(n-k))):=by
 intro tK
 have ht_pos : (0 : ℚ) < t:=by linarith
 have ht_ne : tK ≠ 0:=by dsimp only[tK];exact_mod_cast ht_pos.ne'
 have ht_pow_ne1 : ∀ m : ℕ,1 ≤ m → tK^m-1 ≠ 0:=by
   intro m hm
   have hq : (1 : ℚ) < t^m:=one_lt_pow₀ (by linarith) (by omega)
   have hne : t^m-1 ≠ 0:=sub_ne_zero.2 hq.ne'
   dsimp only[tK];exact_mod_cast hne
 have hdvd_pos : ∀ k ∈ range n,(X-C (tK^k))^(n-k) ∣ (kpS n tK).det:=by
   intro k hk
   have hkn : k ≤ n:=(mem_range.1 hk).le
   refine pow_X_sub_C_dvd_det_of_geom_rank hkn (kpS n tK) (tK^k)
     (fun ℓ : Fin k=>tK ^ ℓ.1) (fun ℓ i=>tK^(ℓ.1*(i.1+1))) ?_
   intro i j
   simp only[kpS,Matrix.of_apply,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one]
   have hmul : ((tK^k)^(i.1+j.1+1)-1) =(tK^(i.1+j.1+1)-1)*∑ ℓ : Fin k,(tK^(i.1+j.1+1)) ^ ℓ.1:=by
     rw[← pow_mul,mul_comm k,pow_mul,mul_comm,Fin.sum_univ_eq_sum_range];exact (geom_sum_mul (tK^(i.1+j.1+1)) k).symm
   rw[hmul,← mul_assoc,inv_mul_cancel₀ (ht_pow_ne1 _ (by omega)),one_mul]
   refine sum_congr rfl fun ℓ _=>?_
   rw[← pow_mul,← pow_mul,← pow_add];congr 1;ring
 have hdvd_neg : ∀ k ∈ Ico 1 n,(X-C ((tK^k)⁻¹))^(n-k) ∣ (kpS n tK).det:=by
   intro k hk
   have hkn : k ≤ n:=(mem_Ico.1 hk).2.le
   refine pow_X_sub_C_dvd_det_of_geom_rank hkn (kpS n tK) ((tK^k)⁻¹)
     (fun ℓ : Fin k=>(tK^(ℓ.1+1))⁻¹) (fun ℓ i=>-((tK^(ℓ.1+1))⁻¹)^(i.1+1)) ?_
   intro i j
   simp only[kpS,Matrix.of_apply,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one]
   set u : K:=tK^(i.1+j.1+1)
   have hu_ne : u ≠ 0:=pow_ne_zero _ ht_ne
   have hgeom : (u⁻¹)^k-1=(u-1)*∑ ℓ : Fin k,-((u⁻¹)^(ℓ.1+1)):=by
     have h1 : (∑ ℓ : Fin k,(u⁻¹) ^ ℓ.1)*(u⁻¹ - 1)=(u⁻¹)^k-1:=by
       rw[Fin.sum_univ_eq_sum_range];exact geom_sum_mul u⁻¹ k
     rw[← h1];rw[Finset.mul_sum,sum_mul]
     refine sum_congr rfl fun ℓ _=>?_
     rw[pow_succ];field_simp[hu_ne];ring
   have hpow_eq : ((tK^k)⁻¹)^(i.1+j.1+1)=(u⁻¹)^k:=by
     simp only[u,inv_pow,← pow_mul,mul_comm]
   rw[hpow_eq,hgeom,← mul_assoc,inv_mul_cancel₀ (ht_pow_ne1 _ (by omega)),one_mul]
   refine sum_congr rfl fun ℓ _=>?_
   simp only[u,neg_mul];congr 1;rw[← pow_add,inv_pow,inv_pow,← pow_mul,← pow_mul];congr 2;ring
 let Ppos : K[X]:=∏ k ∈ range n,(X-C (tK^k))^(n-k)
 let Pneg : K[X]:=∏ k ∈ Ico 1 n,(X-C ((tK^k)⁻¹))^(n-k)
 have hcop_lin : ∀ {a b : K},a ≠ b → ∀ p q : ℕ,IsCoprime ((X-C a)^p) ((X-C b)^q) :=fun hab p q=>(isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hab))).pow
 have hpos_dvd : Ppos ∣ (kpS n tK).det:=by
   refine prod_dvd_of_coprime ?_ hdvd_pos
   intro a ha b hb hab
   refine hcop_lin ?_ _ _
   have hne : t^a ≠ t^b:=fun h=>hab ((StrictMono.injective (pow_right_strictMono₀ (by linarith : (1 : ℚ) < t))) h)
   dsimp only[tK];exact_mod_cast hne
 have hneg_dvd : Pneg ∣ (kpS n tK).det:=by
   refine prod_dvd_of_coprime ?_ hdvd_neg
   intro a ha b hb hab
   refine hcop_lin ?_ _ _
   have hne : (t^a)⁻¹ ≠ (t^b)⁻¹ := fun h =>
     hab ((StrictMono.injective (pow_right_strictMono₀ (by linarith : (1 : ℚ) < t))) (inv_injective h))
   dsimp only[tK];exact_mod_cast hne
 have hcop_pn : IsCoprime Ppos Pneg:=by
   refine IsCoprime.prod_left fun a ha=>IsCoprime.prod_right fun b hb=>hcop_lin ?_ _ _
   have hb1 : 1 ≤ b:=(mem_Ico.1 hb).1
   have hlt : (t^b)⁻¹ < t^a:=by
     have h1 : (1 : ℚ) < t^b:=one_lt_pow₀ (by linarith) (by omega)
     have h2 : (t^b)⁻¹ < 1:=inv_lt_one_of_one_lt₀ h1
     have h3 : (1 : ℚ) ≤ t^a:=one_le_pow₀ (by linarith)
     linarith
   dsimp only[tK];exact_mod_cast hlt.ne'
 have hprod_dvd : Ppos*Pneg ∣ (kpS n tK).det:=hcop_pn.mul_dvd hpos_dvd hneg_dvd
 have hPpos_monic : Ppos.Monic :=monic_prod_of_monic _ _ fun k _=>(monic_X_sub_C _).pow _
 have hPneg_monic : Pneg.Monic :=monic_prod_of_monic _ _ fun k _=>(monic_X_sub_C _).pow _
 have hP_monic : (Ppos*Pneg).Monic:=hPpos_monic.mul hPneg_monic
 have hP_deg : (Ppos*Pneg).natDegree=n^2:=by
   rw[natDegree_mul hPpos_monic.ne_zero hPneg_monic.ne_zero,natDegree_prod_of_monic _ _ (fun k _=>(monic_X_sub_C _).pow _),natDegree_prod_of_monic _ _ (fun k _=>(monic_X_sub_C _).pow _)]
   simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
   have h1 : (∑ k ∈ range n,(n-k))+(∑ k ∈ Ico 1 n,(n-k))=n^2:=by
     cases n with
     | zero=>simp
     | succ m =>
       have ha : ∑ k ∈ range (m+1),(m+1-k)=(m+1)+∑ k ∈ Ico 1 (m+1),(m+1-k):=by
         rw[sum_range_eq_add_Ico _ (Nat.succ_pos m)];simp
       have hb : 2*∑ k ∈ Ico 1 (m+1),(m+1-k)=m*(m+1):=by
         have hbij : ∑ k ∈ Ico 1 (m+1),(m+1-k)=∑ j ∈ range m,(j+1):=by
           refine sum_bij (fun k _=>m-k) ?_ ?_ ?_ ?_
           . intro k hk;exact mem_range.2 (by have:=mem_Ico.1 hk;omega)
           . intro k1 hk1 k2 hk2 h;have:=mem_Ico.1 hk1;have:=mem_Ico.1 hk2;omega
           . intro j hj;refine ⟨m-j,mem_Ico.2 ⟨by have:=mem_range.1 hj;omega,by omega⟩,by have:=mem_range.1 hj;omega⟩
           . intro k hk;have:=mem_Ico.1 hk;omega
         rw[hbij]
         have hsum:=sum_range_id_mul_two (m+1)
         have hshift : ∑ j ∈ range m,(j+1)=∑ i ∈ range (m+1),i:=by
           rw[sum_range_succ'];simp only[add_zero]
         rw[hshift]
         have hsum' : 2*∑ i ∈ range (m+1),i=m*(m+1):=by
           have:=hsum;simp only[Nat.add_sub_cancel] at this;linarith
         exact hsum'
       nlinarith
   exact h1
 obtain ⟨Q,hQ⟩ := hprod_dvd
 obtain ⟨hdeg_le,hcoeff⟩ := det_kuperbergS_natDegree_and_coeff n tK
 by_cases hQ0 : Q=0
 . subst hQ0;rw[mul_zero] at hQ;rw[hQ,coeff_zero] at hcoeff;rw[hQ,← hcoeff,map_zero,zero_mul]
 . have hQdeg : Q.natDegree=0:=by
     have hmul_deg : (Ppos*Pneg*Q).natDegree=(Ppos*Pneg).natDegree+Q.natDegree :=natDegree_mul hP_monic.ne_zero hQ0
     rw[← hQ,hP_deg] at hmul_deg;omega
   have hQc : Q=C (Q.coeff 0):=eq_C_of_natDegree_eq_zero hQdeg
   rw[hQc,mul_comm] at hQ;rw[hQ,coeff_C_mul,← hP_deg,hP_monic.coeff_natDegree,mul_one] at hcoeff;rw[hQ,hcoeff]
end R2H4Part2
section KuperbergHelpers
open R2H4Part2 Matrix
private lemma prod_zpow_eq_zpow_sum {α K : Type*} [Field K] (s : Finset α) (f : α → ℤ) {x : K}
   (hx : x ≠ 0) : (∏ i ∈ s,x^f i)=x^(∑ i ∈ s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add₀ hx]
lemma qint_num_identity {R : Type*} [CommRing R] (f : ℕ → R) (hf1 : f 1=1) :
   ∀ n : ℕ,(∏ k ∈ Ico 1 n,(f (3*k-1)*f (3*k+1))^(n-k)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),f (3*(j.1-i.1))) =∏ i ∈ range n,∏ r ∈ Icc 1 (3*i+1),f r:=by
 intro n
 have hdiag : ∀ m : ℕ,(∏ i : Fin m,∏ j ∈ univ.filter (fun j : Fin m=>i < j),f (3*(j.1-i.1))) =∏ k ∈ Ico 1 m,(f (3*k))^(m-k):=by
   intro m
   induction m with
   | zero=>simp
   | succ m ih =>
     rw[Fin.prod_univ_castSucc]
     have hlast : univ.filter (fun j : Fin (m+1)=>Fin.last m < j) = ∅ := by
       ext j;simp[not_lt.2 (Fin.le_last j)]
     rw[hlast,prod_empty,mul_one]
     have hsplit : ∀ i : Fin m,(∏ j ∈ univ.filter (fun j : Fin (m+1)=>i.castSucc < j),f (3*(j.1-i.1))) =(∏ j ∈ univ.filter (fun j : Fin m=>i < j),f (3*(j.1-i.1)))*f (3*(m-i.1)):=by
       intro i
       have hmem : Fin.last m ∈ univ.filter (fun j : Fin (m+1)=>i.castSucc < j) :=mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_last i⟩
       rw[← mul_prod_erase _ _ hmem,mul_comm];congr 1;symm
       refine prod_bij (fun (j : Fin m) _=>j.castSucc) ?_ ?_ ?_ ?_
       . intro j hj
         have hij:=(mem_filter.1 hj).2
         exact mem_erase.2 ⟨Fin.castSucc_ne_last j,mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.2 hij⟩⟩
       . intro j1 _ j2 _ h;exact Fin.castSucc_inj.1 h
       . intro j hj
         have hne : j ≠ Fin.last m:=(mem_erase.1 hj).1
         have hij : i.castSucc < j:=(mem_filter.1 (mem_erase.1 hj).2).2
         obtain ⟨j',rfl⟩ := Fin.exists_castSucc_eq.2 hne
         exact ⟨j',mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.1 hij⟩,rfl⟩
       . intro j _;rfl
     simp only[Fin.val_castSucc];simp_rw[hsplit,prod_mul_distrib];rw[ih]
     have htail : (∏ i : Fin m,f (3*(m-i.1)))=∏ k ∈ Ico 1 (m+1),f (3*k):=by
       refine prod_bij (fun i _=>m-i.1) ?_ ?_ ?_ ?_
       . intro i _;exact mem_Ico.2 ⟨by omega,by omega⟩
       . intro i1 _ i2 _ h;exact Fin.ext (by omega)
       . intro k hk
         have hk':=mem_Ico.1 hk
         exact ⟨⟨m-k,by omega⟩,mem_univ _,by dsimp;omega⟩
       . intro i _;rfl
     rw[htail]
     cases m with
     | zero=>simp
     | succ r =>
       rw[prod_Ico_succ_top (by omega : 1 ≤ r+1),prod_Ico_succ_top (by omega : 1 ≤ r+1)]
       have hstep : (∏ k ∈ Ico 1 (r+1),f (3*k)^(r+1-k)) *(∏ k ∈ Ico 1 (r+1),f (3*k)) =∏ k ∈ Ico 1 (r+1),f (3*k)^(r+2-k):=by
         rw[← prod_mul_distrib]
         refine prod_congr rfl fun k hk=>?_
         have hk':=mem_Ico.1 hk
         rw[← pow_succ];congr 1;omega
       have hlast1 : f (3*(r+1))^(r+2-(r+1))=f (3*(r+1)):=by
         have : r+2-(r+1)=1:=by omega
         rw[this,pow_one]
       rw[show r+1+1=r+2 by omega,hlast1,← mul_assoc,hstep]
 rw[hdiag n,← prod_mul_distrib]
 induction n with
 | zero=>simp
 | succ m ih =>
   rw[prod_range_succ,← ih]
   have hblock : ∀ p : ℕ,∏ r ∈ Icc 1 (3*p+1),f r =∏ k ∈ Ico 1 (p+1),(f (3*k-1)*f (3*k+1)*f (3*k)):=by
     intro p
     induction p with
     | zero=>simp[hf1]
     | succ q ihq =>
       rw[prod_Ico_succ_top (by omega : 1 ≤ q+1),← ihq]
       have h3 : Icc 1 (3*(q+1)+1) =insert (3*q+4) (insert (3*q+3) (insert (3*q+2) (Icc 1 (3*q+1)))):=by
         ext r;simp only[mem_Icc,mem_insert];omega
       rw[h3,prod_insert (by simp),prod_insert (by simp),prod_insert (by simp)]
       have a1 : 3*(q+1)-1=3*q+2:=by omega
       have a2 : 3*(q+1)=3*q+3:=by omega
       have a3 : 3*(q+1)+1=3*q+4:=by omega
       rw[a1,a2,show 3*q+3+1=3*q+4 by omega];ring
   rw[hblock m]
   cases m with
   | zero=>simp
   | succ r =>
     rw[prod_Ico_succ_top (by omega : 1 ≤ r+1),prod_Ico_succ_top (by omega : 1 ≤ r+1)]
     have hpow1 : (f (3*(r+1)-1)*f (3*(r+1)+1))^(r+2-(r+1)) *f (3*(r+1))^(r+2-(r+1)) =f (3*(r+1)-1)*f (3*(r+1)+1)*f (3*(r+1)):=by
       have : r+2-(r+1)=1:=by omega
       rw[this,pow_one,pow_one]
     have hlhs_peel : (∏ k ∈ Ico 1 (r+1),(f (3*k-1)*f (3*k+1))^(r+1+1-k)*f (3*k)^(r+1+1-k)) =(∏ k ∈ Ico 1 (r+1),(f (3*k-1)*f (3*k+1))^(r+1-k)*f (3*k)^(r+1-k)) *(∏ k ∈ Ico 1 (r+1),f (3*k-1)*f (3*k+1)*f (3*k)):=by
       rw[← prod_mul_distrib]
       refine prod_congr rfl fun k hk=>?_
       have hk':=mem_Ico.1 hk
       have hsub : r+1+1-k=(r+1-k)+1:=by omega
       rw[hsub,pow_succ,pow_succ];ring
     rw[show r+1+1-(r+1)=1 by omega,pow_one,pow_one,hlhs_peel]
     ring
lemma qint_den_identity {R : Type*} [CommRing R] (f : ℕ → R) :
   ∀ n : ℕ,(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),f (j.1-i.1)) *(∏ i : Fin n,∏ j : Fin n,f (i.1+j.1+1)) =∏ i ∈ range n,∏ r ∈ Icc 1 (n+i),f r:=by
 intro n
 induction n with
 | zero=>simp
 | succ m ih =>
   have hlt_step :
       (∏ i : Fin (m+1),∏ j ∈ univ.filter (fun j : Fin (m+1)=>i < j),f (j.1-i.1)) =
       (∏ i : Fin m,∏ j ∈ univ.filter (fun j : Fin m=>i < j),f (j.1-i.1)) *
       (∏ r ∈ Icc 1 m,f r):=by
     rw[Fin.prod_univ_castSucc]
     have hlast : univ.filter (fun j : Fin (m+1)=>Fin.last m < j) = ∅ := by
       ext j;simp[not_lt.2 (Fin.le_last j)]
     rw[hlast,prod_empty,mul_one]
     have hsplit : ∀ i : Fin m,(∏ j ∈ univ.filter (fun j : Fin (m+1)=>i.castSucc < j),f (j.1-i.1)) =(∏ j ∈ univ.filter (fun j : Fin m=>i < j),f (j.1-i.1))*f (m-i.1):=by
       intro i
       have hmem : Fin.last m ∈ univ.filter (fun j : Fin (m+1)=>i.castSucc < j) :=mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_last i⟩
       rw[← mul_prod_erase _ _ hmem,mul_comm];congr 1;symm
       refine prod_bij (fun (j : Fin m) _=>j.castSucc) ?_ ?_ ?_ ?_
       . intro j hj
         exact mem_erase.2 ⟨Fin.castSucc_ne_last j,mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.2 (mem_filter.1 hj).2⟩⟩
       . intro j1 _ j2 _ h;exact Fin.castSucc_inj.1 h
       . intro j hj
         obtain ⟨j',rfl⟩ := Fin.exists_castSucc_eq.2 (mem_erase.1 hj).1
         exact ⟨j',mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.1 (mem_filter.1 (mem_erase.1 hj).2).2⟩,rfl⟩
       . intro j _;rfl
     simp only[Fin.val_castSucc];simp_rw[hsplit];rw[prod_mul_distrib];congr 1
     refine prod_bij (fun i _=>m-i.1) ?_ ?_ ?_ ?_
     . intro i _;exact mem_Icc.2 ⟨by omega,by omega⟩
     . intro i1 _ i2 _ h;exact Fin.ext (by omega)
     . intro r hr;have hr':=mem_Icc.1 hr;exact ⟨⟨m-r,by omega⟩,mem_univ _,by dsimp;omega⟩
     . intro i _;rfl
   have hsq_step :
       (∏ i : Fin (m+1),∏ j : Fin (m+1),f (i.1+j.1+1)) =
       (∏ i : Fin m,∏ j : Fin m,f (i.1+j.1+1)) *
       (∏ i ∈ range m,f (m+1+i)) *
       (∏ r ∈ Icc (m+1) (2*m+1),f r):=by
     rw[Fin.prod_univ_castSucc];simp_rw[Fin.prod_univ_castSucc,prod_mul_distrib]
     have h1 : (∏ i : Fin m,f (i.1+m+1))=∏ i ∈ range m,f (m+1+i):=by
       rw[Fin.prod_univ_eq_prod_range (fun i=>f (i+m+1))]
       refine prod_congr rfl fun i _=>by congr 1;omega
     have h2 : (∏ j : Fin m,f (m+j.1+1))*f (m+m+1) =∏ r ∈ Icc (m+1) (2*m+1),f r:=by
       have hIcc : Icc (m+1) (2*m+1)=insert (2*m+1) (Icc (m+1) (2*m)):=by
         ext r;simp only[mem_Icc,mem_insert];omega
       rw[hIcc,prod_insert (by simp),mul_comm]
       have heq1 : m+m+1=2*m+1:=by omega
       rw[heq1];congr 1
       refine prod_bij (fun j _=>m+j.1+1) ?_ ?_ ?_ ?_
       . intro j _;exact mem_Icc.2 ⟨by omega,by omega⟩
       . intro j1 _ j2 _ h;exact Fin.ext (by omega)
       . intro r hr
         have hr':=mem_Icc.1 hr
         exact ⟨⟨r-(m+1),by omega⟩,mem_univ _,by dsimp;omega⟩
       . intro j _;rfl
     simp only[Fin.val_last,Fin.val_castSucc];rw[h1,h2]
   have hrhs_step :
       (∏ i ∈ range (m+1),∏ r ∈ Icc 1 (m+1+i),f r) =
       (∏ i ∈ range m,∏ r ∈ Icc 1 (m+i),f r) *
       (∏ i ∈ range m,f (m+1+i)) *
       (∏ r ∈ Icc 1 (2*m+1),f r):=by
     rw[prod_range_succ]
     have hlast : m+1+m=2*m+1:=by omega
     rw[hlast];congr 1;rw[← prod_mul_distrib]
     refine prod_congr rfl fun i _=>?_
     have hIcc : Icc 1 (m+1+i)=insert (m+1+i) (Icc 1 (m+i)):=by
       ext r;simp only[mem_Icc,mem_insert];omega
     rw[hIcc,prod_insert (by simp),mul_comm]
   have hmerge : (∏ r ∈ Icc 1 m,f r)*(∏ r ∈ Icc (m+1) (2*m+1),f r) =∏ r ∈ Icc 1 (2*m+1),f r:=by
     have hunion : Icc 1 m ∪ Icc (m+1) (2*m+1)=Icc 1 (2*m+1):=by
       ext r;simp only[mem_union,mem_Icc];omega
     have hdisj : Disjoint (Icc 1 m) (Icc (m+1) (2*m+1)):=by
       rw[disjoint_left];intro r hr1 hr2
       have h1:=mem_Icc.1 hr1;have h2:=mem_Icc.1 hr2;omega
     rw[← prod_union hdisj,hunion]
   rw[hlt_step,hsq_step,hrhs_step,← ih,← hmerge];ring
lemma det_cauchy_geom {K : Type*} [Field K] {n : ℕ} {t : K}
   (ht : t ≠ 0) (ht_ne1 : ∀ m : ℕ,1 ≤ m → t^m-1 ≠ 0) :
   (Matrix.of fun i j : Fin n=>(t^(i.1+j.1+1)-1)⁻¹).det =
   t^((n : ℤ)*(∑ j : Fin n,(j.1 : ℤ))-(∑ j : Fin n,(j.1 : ℤ)) +(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)))) *
   (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(t^(j.1-i.1)-1)^2) /
   (∏ i : Fin n,∏ j : Fin n,(t^(i.1+j.1+1)-1)):=by
 let a : Fin n → K:=fun i=>t^(i.1+1)
 let b : Fin n → K:=fun j=>(t^j.1)⁻¹
 have hne : ∀ i j : Fin n,a i-b j ≠ 0:=by
   intro i j
   have heq : a i-b j=(t^j.1)⁻¹ * (t^(i.1+j.1+1)-1):=by
     simp only[a,b]
     have hpow : t^(i.1+j.1+1)=t^j.1*t^(i.1+1):=by
       rw[← pow_add];congr 1;omega
     rw[hpow];field_simp[pow_ne_zero j.1 ht]
   rw[heq];exact mul_ne_zero (inv_ne_zero (pow_ne_zero j.1 ht)) (ht_ne1 _ (by omega))
 have hmat : (Matrix.of fun i j : Fin n=>(t^(i.1+j.1+1)-1)⁻¹) =(Matrix.of fun i j : Fin n=>(a i-b j)⁻¹)*Matrix.diagonal (fun j : Fin n=>(t^j.1)⁻¹):=by
   ext i j
   simp only[Matrix.mul_diagonal,Matrix.of_apply,a,b]
   have hpow : t^(i.1+j.1+1)=t^j.1*t^(i.1+1):=by
     rw[← pow_add];congr 1;omega
   have h1:=ht_ne1 (i.1+j.1+1) (by omega)
   have h2 : t^j.1 ≠ 0:=pow_ne_zero j.1 ht
   have h3 : t^(i.1+1)-(t^j.1)⁻¹ ≠ 0:=hne i j
   rw[hpow] at h1 ⊢;field_simp[h1,h2,h3]
 rw[hmat,Matrix.det_mul,Matrix.det_diagonal,det_cauchy n a b hne]
 have hnum : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(a j-a i)*(b i-b j)) =(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),t^((i.1 : ℤ)+1-(j.1 : ℤ))) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(t^(j.1-i.1)-1)^2):=by
   simp_rw[← prod_mul_distrib]
   refine prod_congr rfl fun i _=>prod_congr rfl fun j hj=>?_
   have hij : i.1 < j.1:=(mem_filter.1 hj).2
   simp only[a,b]
   have h1 : t^(j.1+1)-t^(i.1+1)=t^(i.1+1)*(t^(j.1-i.1)-1):=by
     have : j.1+1=(i.1+1)+(j.1-i.1):=by omega
     rw[this,pow_add];ring
   have h2 : (t^i.1)⁻¹ - (t^j.1)⁻¹ = (t^j.1)⁻¹ * (t^(j.1-i.1)-1):=by
     have : j.1=i.1+(j.1-i.1):=by omega
     conv_lhs=>rw[this,pow_add]
     field_simp[pow_ne_zero i.1 ht,pow_ne_zero (j.1-i.1) ht];rw[← pow_add,← this];ring
   have h3 : t^(i.1+1)*(t^j.1)⁻¹ = t^((i.1 : ℤ)+1-(j.1 : ℤ)):=by
     rw[zpow_sub₀ ht,zpow_add₀ ht,zpow_natCast,zpow_one,zpow_natCast,div_eq_mul_inv,pow_succ]
   rw[h1,h2]
   calc t^(i.1+1)*(t^(j.1-i.1)-1)*((t^j.1)⁻¹ * (t^(j.1-i.1)-1))
       = (t^(i.1+1)*(t^j.1)⁻¹)*(t^(j.1-i.1)-1)^2:=by ring
     _=t^((i.1 : ℤ)+1-(j.1 : ℤ))*(t^(j.1-i.1)-1)^2:=by rw[h3]
 have hden : (∏ i : Fin n,∏ j : Fin n,(a i-b j)) =(∏ _i : Fin n,∏ j : Fin n,(t^j.1)⁻¹) *(∏ i : Fin n,∏ j : Fin n,(t^(i.1+j.1+1)-1)):=by
   simp_rw[← prod_mul_distrib]
   refine prod_congr rfl fun i _=>prod_congr rfl fun j _=>?_
   simp only[a,b]
   have hpow : t^(i.1+j.1+1)=t^j.1*t^(i.1+1):=by
     rw[← pow_add];congr 1;omega
   rw[hpow];field_simp[pow_ne_zero j.1 ht]
 rw[hnum,hden]
 have hz1 : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),t^((i.1 : ℤ)+1-(j.1 : ℤ))) =t^(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ))):=by
   simp_rw[← prod_zpow_eq_zpow_sum _ _ ht]
 have hz2 : (∏ j : Fin n,(t^j.1)⁻¹)=t^(-(∑ j : Fin n,(j.1 : ℤ))):=by
   have h : ∀ j : Fin n,(t^j.1)⁻¹ = t^(-(j.1 : ℤ)):=fun j=>by rw[_root_.zpow_neg,zpow_natCast]
   simp_rw[h,prod_zpow_eq_zpow_sum _ _ ht,sum_neg_distrib]
 have hz3 : (∏ _i : Fin n,∏ j : Fin n,(t^j.1)⁻¹)=t^(-((n : ℤ)*∑ j : Fin n,(j.1 : ℤ))):=by
   rw[prod_const,card_univ,Fintype.card_fin,hz2,← zpow_natCast,← _root_.zpow_mul];congr 1;ring
 rw[hz1,hz3,hz2]
 have hne_d : (∏ i : Fin n,∏ j : Fin n,(t^(i.1+j.1+1)-1)) ≠ 0 :=prod_ne_zero_iff.2 fun i _=>prod_ne_zero_iff.2 fun j _=>ht_ne1 _ (by omega)
 have hne_z:=zpow_ne_zero (-((n : ℤ)*∑ j : Fin n,(j.1 : ℤ))) ht
 have hz_comb : t^(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ))) *t^(-(∑ j : Fin n,(j.1 : ℤ))) / t^(-((n : ℤ)*∑ j : Fin n,(j.1 : ℤ))) =t^((n : ℤ)*(∑ j : Fin n,(j.1 : ℤ))-(∑ j : Fin n,(j.1 : ℤ)) +(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)))):=by
   rw[← zpow_add₀ ht,← zpow_sub₀ ht];congr 1;ring
 calc t^(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ))) *
       (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(t^(j.1-i.1)-1)^2) /
       (t^(-((n : ℤ)*∑ j : Fin n,(j.1 : ℤ)))*∏ i : Fin n,∏ j : Fin n,(t^(i.1+j.1+1)-1)) *
       t^(-(∑ j : Fin n,(j.1 : ℤ)))
     = (t^(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ))) *t^(-(∑ j : Fin n,(j.1 : ℤ))) / t^(-((n : ℤ)*∑ j : Fin n,(j.1 : ℤ)))) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(t^(j.1-i.1)-1)^2) /
       (∏ i : Fin n,∏ j : Fin n,(t^(i.1+j.1+1)-1)):=by field_simp[hne_d,hne_z]
   _=_:=by rw[hz_comb]
private lemma card_lt_pairs_eq (k : ℕ) :
   ∑ i : Fin k,(univ.filter (fun j : Fin k=>i < j)).card=k*(k-1) / 2:=by
 induction k with
 | zero=>simp
 | succ m ih =>
   rw[Fin.sum_univ_castSucc]
   have hlast : univ.filter (fun j : Fin (m+1)=>Fin.last m < j) = ∅ := by
     ext j;simp[not_lt.2 (Fin.le_last j)]
   rw[hlast,card_empty,add_zero]
   have hstep : ∀ i : Fin m,(univ.filter (fun j : Fin (m+1)=>i.castSucc < j)).card =(univ.filter (fun j : Fin m=>i < j)).card+1:=by
     intro i
     have hmem : Fin.last m ∈ univ.filter (fun j : Fin (m+1)=>i.castSucc < j) :=mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_last i⟩
     rw[← card_erase_add_one hmem];congr 1;symm
     refine card_bij (fun (j : Fin m) _=>j.castSucc) ?_ ?_ ?_
     . intro j hj
       exact mem_erase.2 ⟨Fin.castSucc_ne_last j,mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.2 (mem_filter.1 hj).2⟩⟩
     . intro j1 _ j2 _ h;exact Fin.castSucc_inj.1 h
     . intro j hj
       obtain ⟨j',rfl⟩ := Fin.exists_castSucc_eq.2 (mem_erase.1 hj).1
       exact ⟨j',mem_filter.2 ⟨mem_univ _,Fin.castSucc_lt_castSucc_iff.1 (mem_filter.1 (mem_erase.1 hj).2).2⟩,rfl⟩
   simp_rw[hstep];rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,ih]
   cases m with
   | zero=>simp
   | succ r =>
     have h1 : 2*((r+1)*r / 2)=(r+1)*r :=Nat.mul_div_cancel' (Nat.even_iff.1 (Nat.even_mul_pred_self (r+1)) |> Nat.dvd_of_mod_eq_zero)
     have h2 : 2*((r+2)*(r+1) / 2)=(r+2)*(r+1) :=Nat.mul_div_cancel' (Nat.even_iff.1 (Nat.even_mul_pred_self (r+2)) |> Nat.dvd_of_mod_eq_zero)
     simp only[Nat.add_sub_cancel] at h1 h2 ⊢
     rw[show r+1+1=r+2 by omega]
     nlinarith
noncomputable def qI (k : ℕ) : ℚ[X]:=∑ r ∈ range k,(1+X)^r
lemma qIntU_eval_zero (k : ℕ) : (qI k).eval 0=(k : ℚ):=by
 simp[qI,eval_finset_sum]
lemma qIntU_mul_X (k : ℕ) : X*qI k=(1+X)^k-1:=by
 unfold qI
 have h:=geom_sum_mul (1+(X : ℚ[X])) k
 have h1 : (1+(X : ℚ[X]))-1=X:=by ring
 rw[h1,mul_comm] at h;exact h
lemma qIntU_eval_mul (k : ℕ) (u : ℚ) : u*(qI k).eval u=(1+u)^k-1:=by
 have h:=congrArg (Polynomial.eval u) (qIntU_mul_X k)
 simpa using h
noncomputable def xp (i : ℕ) : ℚ[X]:=(1+X)^(i+1)-1
noncomputable def yp (j : ℕ) : ℚ[X]:=(1+X)^j-1
noncomputable def Dp (i j : ℕ) : ℚ[X] :=1+(1+X)^(i+j+1)+(1+X)^(2*(i+j+1))
lemma X_dvd_xPoly (i : ℕ) : (X : ℚ[X]) ∣ xp i:=⟨qI (i+1),(qIntU_mul_X (i+1)).symm⟩
lemma X_dvd_yPoly (j : ℕ) : (X : ℚ[X]) ∣ yp j:=⟨qI j,(qIntU_mul_X j).symm⟩
lemma Dpoly_eval_zero (i j : ℕ) : (Dp i j).eval 0=3:=by
 simp[Dp];norm_num
lemma Dpoly_eq_sum_PQ (i j : ℕ) :
   Dp i j=∑ a ∈ range 3,∑ b ∈ range 3,C (P_Q ℚ a b)*(xp i)^a*(yp j)^b:=by
 simp only[sum_range_succ,range_zero,sum_empty,zero_add,P_Q];norm_num;simp only[map_ofNat];unfold Dp xp yp
 have h1 : (1+(X : ℚ[X]))^(i+j+1)=(1+X)^(i+1)*(1+X)^j:=by
   rw[← pow_add];congr 1;omega
 have h2 : (1+(X : ℚ[X]))^(2*(i+j+1))=((1+X)^(i+j+1))^2:=by
   rw[mul_comm,pow_mul]
 rw[h2,h1];ring
noncomputable def Mp (N i j : ℕ) : ℚ[X] :=∑ a ∈ range N,∑ b ∈ range N,C (Qgr ℚ a b)*(xp i)^a*(yp j)^b
lemma X_pow_dvd_one_sub_Dpoly_mul_Mpoly (N : ℕ) (hN : 1 ≤ N) (i j : ℕ) :
   (X : ℚ[X])^N ∣ (1-Dp i j*Mp N i j):=by
 have hexp : Dp i j*Mp N i j =∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,C (P_Q ℚ a b*Qgr ℚ c d)*(xp i)^(a+c)*(yp j)^(b+d):=by
   rw[Dpoly_eq_sum_PQ,Mp,sum_mul]
   refine sum_congr rfl fun a _=>?_
   rw[sum_mul];refine sum_congr rfl fun b _=>?_
   rw[mul_sum];refine sum_congr rfl fun c _=>?_
   rw[mul_sum];refine sum_congr rfl fun d _=>?_
   rw[map_mul,pow_add,pow_add];ring
 let term : ℕ → ℕ → ℕ → ℕ → ℚ[X]:=fun a b c d =>
   C (P_Q ℚ a b*Qgr ℚ c d)*(xp i)^(a+c)*(yp j)^(b+d)
 have hsplit : Dp i j*Mp N i j =(∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
       if a+c < N ∧ b+d < N then term a b c d else 0) +
     (∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
       if a+c < N ∧ b+d < N then 0 else term a b c d):=by
   rw[hexp];simp_rw[← sum_add_distrib]
   refine sum_congr rfl fun a _=>sum_congr rfl fun b _ =>
     sum_congr rfl fun c _=>sum_congr rfl fun d _=>by split_ifs <;> simp[term]
 have hhead : (∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
       if a+c < N ∧ b+d < N then term a b c d else 0)=1:=by
   have h1 : (∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
         if a+c < N ∧ b+d < N then term a b c d else 0) =
       ∑ u ∈ range N,∑ v ∈ range N,C (conv2 (P_Q ℚ) (Qgr ℚ) u v)*(xp i)^u*(yp j)^v:=by
     have hind : ∀ a b c d,(if a+c < N ∧ b+d < N then term a b c d else 0) =∑ u ∈ range N,∑ v ∈ range N,
           if a+c=u ∧ b+d=v then term a b c d else 0:=by
       intro a b c d
       by_cases h : a+c < N ∧ b+d < N
       . rw[if_pos h,sum_eq_single (a+c)]
         . rw[sum_eq_single (b+d)]
           . simp
           . intro v _ hv;simp[Ne.symm hv]
           . intro hm;exact absurd (mem_range.mpr h.2) hm
         . intro u _ hu;exact sum_eq_zero fun v _=>by simp[Ne.symm hu]
         . intro hm;exact absurd (mem_range.mpr h.1) hm
       . rw[if_neg h];symm
         refine sum_eq_zero fun u hu=>sum_eq_zero fun v hv=>?_
         rw[mem_range] at hu hv;rw[if_neg];omega
     simp_rw[hind]
     trans ∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ u ∈ range N,∑ d ∈ range N,∑ v ∈ range N,
         if a+c=u ∧ b+d=v then term a b c d else 0
     . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>Finset.sum_comm
     trans ∑ a ∈ range 3,∑ b ∈ range 3,∑ u ∈ range N,∑ c ∈ range N,∑ v ∈ range N,∑ d ∈ range N,
         if a+c=u ∧ b+d=v then term a b c d else 0
     . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>by
         rw[Finset.sum_comm];refine sum_congr rfl fun u _=>sum_congr rfl fun c _=>Finset.sum_comm
     trans ∑ a ∈ range 3,∑ u ∈ range N,∑ b ∈ range 3,∑ v ∈ range N,∑ c ∈ range N,∑ d ∈ range N,
         if a+c=u ∧ b+d=v then term a b c d else 0
     . refine sum_congr rfl fun a _=>by
         rw[Finset.sum_comm];refine sum_congr rfl fun u _=>sum_congr rfl fun b _=>Finset.sum_comm
     rw[Finset.sum_comm]
     refine sum_congr rfl fun u hu=>?_
     trans ∑ a ∈ range 3,∑ v ∈ range N,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
         if a+c=u ∧ b+d=v then term a b c d else 0
     . refine sum_congr rfl fun a _=>Finset.sum_comm
     rw[Finset.sum_comm]
     refine sum_congr rfl fun v hv=>?_
     rw[mem_range] at hu hv
     have hinner : (∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
           if a+c=u ∧ b+d=v then term a b c d else 0) =
         (∑ a ∈ range (u+1),∑ b ∈ range (v+1),C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v):=by
       have hcd : ∀ a b,(∑ c ∈ range N,∑ d ∈ range N,if a+c=u ∧ b+d=v then term a b c d else 0) =
           if a ≤ u ∧ b ≤ v then C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v else 0:=by
         intro a b
         by_cases hab : a ≤ u ∧ b ≤ v
         . rw[if_pos hab,sum_eq_single (u-a)]
           . rw[sum_eq_single (v-b)]
             . simp only[show a+(u-a)=u by omega,show b+(v-b)=v by omega,and_self,↓reduceIte,term]
             . intro d _ hd;rw[if_neg];omega
             . intro hm;exact absurd (mem_range.mpr (by omega)) hm
           . intro c _ hc;exact sum_eq_zero fun d _=>by rw[if_neg];omega
           . intro hm;exact absurd (mem_range.mpr (by omega)) hm
         . rw[if_neg hab];exact sum_eq_zero fun c _=>sum_eq_zero fun d _=>by rw[if_neg];omega
       simp_rw[hcd]
       have hPQ0 : ∀ a b,¬ (a < 3 ∧ b < 3) → P_Q ℚ a b=0:=fun a b h=>if_neg h
       trans ∑ a ∈ range (max 3 (u+1)),∑ b ∈ range (max 3 (v+1)),
           if a ≤ u ∧ b ≤ v then C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v else 0
       . trans ∑ a ∈ range (max 3 (u+1)),∑ b ∈ range 3,
             if a ≤ u ∧ b ≤ v then C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v else 0
         . refine sum_subset (range_mono (le_max_left 3 (u+1))) fun a _ ha=>sum_eq_zero fun b _=>?_
           rw[mem_range] at ha;split_ifs <;> simp[hPQ0 a b (by omega)]
         . refine sum_congr rfl fun a _=>sum_subset (range_mono (le_max_left 3 (v+1))) fun b _ hb=>?_
           rw[mem_range] at hb;split_ifs <;> simp[hPQ0 a b (by omega)]
       . symm
         trans ∑ a ∈ range (max 3 (u+1)),∑ b ∈ range (v+1),
             if a ≤ u ∧ b ≤ v then C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v else 0
         . trans ∑ a ∈ range (u+1),∑ b ∈ range (v+1),
               if a ≤ u ∧ b ≤ v then C (P_Q ℚ a b*Qgr ℚ (u-a) (v-b))*(xp i)^u*(yp j)^v else 0
           . refine sum_congr rfl fun a ha=>sum_congr rfl fun b hb=>?_
             rw[mem_range] at ha hb;rw[if_pos (by omega)]
           . refine sum_subset (range_mono (le_max_right 3 (u+1))) fun a _ ha=>sum_eq_zero fun b _=>?_
             rw[mem_range] at ha;rw[if_neg (by omega)]
         . refine sum_congr rfl fun a _=>sum_subset (range_mono (le_max_right 3 (v+1))) fun b _ hb=>?_
           rw[mem_range] at hb;rw[if_neg (by omega)]
     rw[hinner];unfold conv2;simp_rw[map_sum,sum_mul]
   rw[h1]
   have hPQ0Q : P_Q ℚ 0 0 ≠ 0:=by rw[P_Q_zero_zero];norm_num
   have hconvQ : ∀ a b,conv2 (P_Q ℚ) (Qgr ℚ) a b=delta2 a b:=conv2_inv2 (P_Q ℚ) hPQ0Q
   simp_rw[hconvQ];rw[sum_eq_single 0]
   . rw[sum_eq_single 0]
     . simp[delta2]
     . intro v _ hv;simp[delta2,hv]
     . intro hm;exact absurd (mem_range.mpr (by omega)) hm
   . intro u _ hu;exact sum_eq_zero fun v _=>by simp[delta2,hu]
   . intro hm;exact absurd (mem_range.mpr (by omega)) hm
 have htail : (X : ℚ[X])^N ∣
     ∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
       if a+c < N ∧ b+d < N then 0 else term a b c d:=by
   refine Finset.dvd_sum fun a _=>Finset.dvd_sum fun b _ =>
     Finset.dvd_sum fun c _=>Finset.dvd_sum fun d _=>?_
   by_cases h : a+c < N ∧ b+d < N
   . rw[if_pos h];exact dvd_zero _
   . rw[if_neg h];dsimp only[term]
     by_cases hac : N ≤ a+c
     . have h1 : (X : ℚ[X])^N ∣ (X : ℚ[X])^(a+c):=pow_dvd_pow X hac
       have h2 : (X : ℚ[X])^(a+c) ∣ (xp i)^(a+c):=pow_dvd_pow_of_dvd (X_dvd_xPoly i) _
       exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h1.trans h2) _) _
     . have hbd : N ≤ b+d:=by omega
       have h1 : (X : ℚ[X])^N ∣ (X : ℚ[X])^(b+d):=pow_dvd_pow X hbd
       have h2 : (X : ℚ[X])^(b+d) ∣ (yp j)^(b+d):=pow_dvd_pow_of_dvd (X_dvd_yPoly j) _
       exact dvd_mul_of_dvd_right (h1.trans h2) _
 rw[hsplit,hhead]
 have hsub1 : (1 : ℚ[X])-(1+∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
     if a+c < N ∧ b+d < N then 0 else term a b c d) =
     -(∑ a ∈ range 3,∑ b ∈ range 3,∑ c ∈ range N,∑ d ∈ range N,
       if a+c < N ∧ b+d < N then 0 else term a b c d):=by ring
 rw[hsub1];exact dvd_neg.mpr htail
lemma prod_X_sub_C_coeff_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (hf : ∀ i ∈ s,(X : ℚ[X]) ∣ f i) :
   ∀ a : ℕ,(X : ℚ[X])^(s.card-a) ∣ (∏ i ∈ s,(Polynomial.X-Polynomial.C (f i))).coeff a:=by
 induction s using Finset.induction_on with
 | empty =>
   intro a;simp
 | @insert i s hi ih =>
   intro a
   rw[prod_insert hi,card_insert_of_notMem hi]
   have hsub : (Polynomial.X-Polynomial.C (f i))*(∏ j ∈ s,(Polynomial.X-Polynomial.C (f j))) =Polynomial.X*(∏ j ∈ s,(Polynomial.X-Polynomial.C (f j))) -
       Polynomial.C (f i)*(∏ j ∈ s,(Polynomial.X-Polynomial.C (f j))):=by ring
   rw[hsub,coeff_sub,coeff_C_mul]
   have h2 : (X : ℚ[X])^(s.card+1-a) ∣ f i*(∏ j ∈ s,(Polynomial.X-Polynomial.C (f j))).coeff a:=by
     by_cases ha : a ≤ s.card
     . have hexp : s.card+1-a=1+(s.card-a):=by omega
       rw[hexp,pow_add,pow_one];exact mul_dvd_mul (hf i (mem_insert_self i s))
         (ih (fun j hj=>hf j (mem_insert_of_mem hj)) a)
     . have h0 : s.card+1-a=0:=by omega
       rw[h0,pow_zero];exact one_dvd _
   cases a with
   | zero =>
     rw[coeff_X_mul_zero,zero_sub];exact dvd_neg.mpr h2
   | succ a' =>
     rw[coeff_X_mul,show s.card+1-(a'+1)=s.card-a' by omega]
     exact dvd_sub (ih (fun j hj=>hf j (mem_insert_of_mem hj)) a')
       (by rw[show s.card-a'=s.card+1-(a'+1) by omega];exact h2)
lemma pow_linear_comb (n : ℕ) (f : Fin n → ℚ[X]) (hf : ∀ i,(X : ℚ[X]) ∣ f i) :
   ∀ r : ℕ,∃ c : Fin n → ℚ[X],(∀ i : Fin n,(f i)^r=∑ a : Fin n,c a*(f i)^a.1) ∧(∀ a : Fin n,(X : ℚ[X])^(r-a.1) ∣ c a) ∧(r < n → ∀ a : Fin n,c a=if a.1=r then 1 else 0):=by
 intro r
 induction r with
 | zero =>
   refine ⟨fun a=>if a.1=0 then 1 else 0,?_,?_,?_⟩
   . intro i
     by_cases hn : n=0
     . exact Fin.elim0 (hn ▸ i)
     . rw[pow_zero,sum_eq_single (⟨0,by omega⟩ : Fin n)]
       . simp
       . intro a _ ha;simp[show a.1 ≠ 0 from fun h=>ha (Fin.ext h)]
       . intro hm;exact absurd (mem_univ _) hm
   . intro a;simp
   . intro _ a;rfl
 | succ r ih =>
   by_cases hrn : r+1 < n
   . refine ⟨fun a=>if a.1=r+1 then 1 else 0,?_,?_,?_⟩
     . intro i
       rw[sum_eq_single (⟨r+1,hrn⟩ : Fin n)]
       . simp
       . intro a _ ha;simp[show a.1 ≠ r+1 from fun h=>ha (Fin.ext h)]
       . intro hm;exact absurd (mem_univ _) hm
     . intro a
       dsimp only
       by_cases ha : a.1=r+1
       . rw[if_pos ha,ha,Nat.sub_self,pow_zero]
       . rw[if_neg ha];exact dvd_zero _
     . intro _ a;rfl
   ·
     by_cases hn : n=0
     . refine ⟨fun a=>Fin.elim0 (hn ▸ a),fun i=>Fin.elim0 (hn ▸ i),fun a=>Fin.elim0 (hn ▸ a),fun h=>by omega⟩
     obtain ⟨c,hsum,hdvd,_⟩ := ih
     let P : (ℚ[X])[X]:=∏ j : Fin n,(Polynomial.X-Polynomial.C (f j))
     have hP_monic : P.Monic:=monic_prod_of_monic _ _ fun j _=>monic_X_sub_C (f j)
     have hP_deg : P.natDegree=n:=by
       rw[natDegree_prod_of_monic _ _ fun j _=>monic_X_sub_C (f j)]
       simp[natDegree_X_sub_C]
     have hP_eval : ∀ i : Fin n,P.eval (f i)=0:=fun i=>by
       simp only[P,eval_prod];exact prod_eq_zero (mem_univ i) (by simp)
     have hfn : ∀ i : Fin n,(f i)^n = - ∑ a : Fin n,P.coeff a.1*(f i)^a.1:=by
       intro i
       have hev:=hP_eval i
       rw[eval_eq_sum_range,hP_deg,sum_range_succ,← hP_deg,hP_monic.coeff_natDegree,one_mul,hP_deg,← Fin.sum_univ_eq_sum_range (fun a=>P.coeff a*(f i)^a)] at hev
       linear_combination hev
     have hPdvd : ∀ a : Fin n,(X : ℚ[X])^(n-a.1) ∣ P.coeff a.1:=fun a=>by
       have:=prod_X_sub_C_coeff_dvd univ f (fun j _=>hf j) a.1
       simpa[P] using this
     let c' : Fin n → ℚ[X]:=fun a =>
       (if h : 0 < a.1 then c ⟨a.1-1,by omega⟩ else 0)-c ⟨n-1,by omega⟩ * P.coeff a.1
     refine ⟨c',?_,?_,fun h=>by omega⟩
     . intro i
       rw[pow_succ',hsum i,mul_sum]
       have h1 : (∑ a : Fin n,f i*(c a*(f i)^a.1)) =(∑ a ∈ univ.erase ⟨n-1,by omega⟩,c a*(f i)^(a.1+1)) +c ⟨n-1,by omega⟩ * (f i)^n:=by
         rw[← add_sum_erase _ _ (mem_univ (⟨n-1,by omega⟩ : Fin n)),add_comm];congr 1
         . refine sum_congr rfl fun a _=>by rw[pow_succ'];ring
         . have hn1 : (f i)^n=f i*(f i)^(n-1):=by
             conv_lhs=>rw[show n=(n-1)+1 by omega,pow_succ']
           rw[show (⟨n-1,by omega⟩ : Fin n).1=n-1 from rfl,hn1];ring
       rw[h1,hfn i]
       have hshift : (∑ a ∈ univ.erase ⟨n-1,by omega⟩,c a*(f i)^(a.1+1)) =∑ a : Fin n,(if h : 0 < a.1 then c ⟨a.1-1,by omega⟩ else 0)*(f i)^a.1:=by
         symm;rw[← add_sum_erase _ _ (mem_univ (⟨0,by omega⟩ : Fin n))];simp only[lt_self_iff_false,↓reduceDIte,zero_mul,zero_add]
         refine sum_bij (fun a ha=>⟨a.1-1,by omega⟩) ?_ ?_ ?_ ?_
         . intro a ha
           have ha0 : a.1 ≠ 0:=fun h=>(mem_erase.mp ha).1 (Fin.ext h)
           exact mem_erase.mpr ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,mem_univ _⟩
         . intro a1 ha1 a2 ha2 hEq
           have h1 : a1.1 ≠ 0:=fun h=>(mem_erase.mp ha1).1 (Fin.ext h)
           have h2 : a2.1 ≠ 0:=fun h=>(mem_erase.mp ha2).1 (Fin.ext h)
           have hv:=congrArg Fin.val hEq;dsimp at hv;exact Fin.ext (by omega)
         . intro b hb
           have hbn : b.1 ≠ n-1:=fun h=>(mem_erase.mp hb).1 (Fin.ext h)
           refine ⟨⟨b.1+1,by omega⟩,mem_erase.mpr ⟨fun h=>by
             have:=congrArg Fin.val h;dsimp at this;omega,mem_univ _⟩,Fin.ext (by dsimp)⟩
         . intro a ha
           have ha0 : 0 < a.1:=Nat.pos_of_ne_zero fun h=>(mem_erase.mp ha).1 (Fin.ext h)
           simp only[ha0,↓reduceDIte,show a.1-1+1=a.1 by omega]
       rw[hshift,mul_neg,mul_sum,← sub_eq_add_neg,← sum_sub_distrib]
       refine sum_congr rfl fun a _=>by dsimp only[c'];ring
     . intro a
       dsimp only[c']
       refine dvd_sub ?_ ?_
       . by_cases ha : 0 < a.1
         . rw[dif_pos ha]
           have h:=hdvd ⟨a.1-1,by omega⟩
           have heq : r-(a.1-1)=r+1-a.1:=by omega
           simpa[heq] using h
         . rw[dif_neg ha];exact dvd_zero _
       . have h1:=hdvd ⟨n-1,by omega⟩
         have h2:=hPdvd a
         have heq : (r-(n-1))+(n-a.1)=r+1-a.1:=by omega
         rw[← heq,pow_add];exact mul_dvd_mul h1 h2
lemma det_sub_dvd_of_entry_dvd {R : Type*} [CommRing R] {n : ℕ} {p : R}
   {A B : Matrix (Fin n) (Fin n) R} (h : ∀ i j,p ∣ A i j-B i j) :
   p ∣ A.det-B.det:=by
 rw[Matrix.det_apply',Matrix.det_apply',← sum_sub_distrib]
 refine Finset.dvd_sum fun σ _=>?_
 rw[← mul_sub]
 refine dvd_mul_of_dvd_right ?_ _
 have hprod : ∀ (s : Finset (Fin n)),p ∣ (∏ i ∈ s,A (σ i) i)-(∏ i ∈ s,B (σ i) i):=by
   intro s
   induction s using Finset.induction_on with
   | empty=>simp
   | @insert a s ha ih =>
     rw[prod_insert ha,prod_insert ha]
     have hid : A (σ a) a*∏ i ∈ s,A (σ i) i-B (σ a) a*∏ i ∈ s,B (σ i) i =(A (σ a) a-B (σ a) a)*(∏ i ∈ s,A (σ i) i) +B (σ a) a*((∏ i ∈ s,A (σ i) i)-∏ i ∈ s,B (σ i) i):=by ring
     rw[hid];exact dvd_add (dvd_mul_of_dvd_left (h (σ a) a) _) (dvd_mul_of_dvd_right ih _)
 exact hprod univ
lemma poly_eq_of_nat_ge_one {p q : ℚ[X]} (h : ∀ u : ℕ,1 ≤ u → p.eval (u : ℚ)=q.eval (u : ℚ)) :
   p=q:=by
 by_contra hne
 have hsub : p-q ≠ 0:=sub_ne_zero.mpr hne
 let S : Finset ℚ := (Icc 1 ((p-q).natDegree+1)).image (Nat.cast : ℕ → ℚ)
 have hcard : S.card=(p-q).natDegree+1:=by
   rw[card_image_of_injective _ Nat.cast_injective,Nat.card_Icc];omega
 have hsub_roots : S ⊆ (p-q).roots.toFinset:=by
   intro x hx;simp only[S,mem_image,mem_Icc] at hx
   obtain ⟨u,⟨hu1,_⟩,rfl⟩ := hx
   rw[Multiset.mem_toFinset,mem_roots hsub,IsRoot,eval_sub,h u hu1,sub_self]
 have hle:=card_le_card hsub_roots
 have hle2 : (p-q).roots.toFinset.card ≤ (p-q).natDegree :=(Multiset.toFinset_card_le _).trans (card_roots' _)
 omega
theorem det_Q_grid_eq (n : ℕ) :
   (Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det *(3 : ℚ)^(n*(n+1) / 2) *(∏ k ∈ range n,((n+k).factorial : ℚ)) =
   (-1 : ℚ)^(n*(n-1) / 2) *(∏ k ∈ range n,((3*k+1).factorial : ℚ)):=by
 set m:=n*(n-1)
 set N:=m+n+1
 have hcx : ∀ r : ℕ,∃ c : Fin n → ℚ[X],(∀ i : Fin n,(xp i.1)^r=∑ a : Fin n,c a*(xp i.1)^a.1) ∧(∀ a : Fin n,(X : ℚ[X])^(r-a.1) ∣ c a) ∧(r < n → ∀ a : Fin n,c a=if a.1=r then 1 else 0) :=pow_linear_comb n (fun i=>xp i.1) (fun i=>X_dvd_xPoly i.1)
 have hcy : ∀ s : ℕ,∃ d : Fin n → ℚ[X],(∀ j : Fin n,(yp j.1)^s=∑ b : Fin n,d b*(yp j.1)^b.1) ∧(∀ b : Fin n,(X : ℚ[X])^(s-b.1) ∣ d b) ∧(s < n → ∀ b : Fin n,d b=if b.1=s then 1 else 0) :=pow_linear_comb n (fun j=>yp j.1) (fun j=>X_dvd_yPoly j.1)
 let cx : ℕ → Fin n → ℚ[X]:=fun r=>Classical.choose (hcx r)
 let cy : ℕ → Fin n → ℚ[X]:=fun s=>Classical.choose (hcy s)
 have hcx_spec : ∀ r,(∀ i : Fin n,(xp i.1)^r=∑ a : Fin n,cx r a*(xp i.1)^a.1) ∧(∀ a : Fin n,(X : ℚ[X])^(r-a.1) ∣ cx r a) ∧(r < n → ∀ a : Fin n,cx r a=if a.1=r then 1 else 0):=fun r=>Classical.choose_spec (hcx r)
 have hcy_spec : ∀ s,(∀ j : Fin n,(yp j.1)^s=∑ b : Fin n,cy s b*(yp j.1)^b.1) ∧(∀ b : Fin n,(X : ℚ[X])^(s-b.1) ∣ cy s b) ∧(s < n → ∀ b : Fin n,cy s b=if b.1=s then 1 else 0):=fun s=>Classical.choose_spec (hcy s)
 let Vx : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun i a=>(xp i.1)^a.1
 let Vy : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun j b=>(yp j.1)^b.1
 let Qtl : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun a b =>
   ∑ r ∈ range N,∑ s ∈ range N,C (Qgr ℚ r s)*cx r a*cy s b
 let Mmat : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun i j=>Mp N i.1 j.1
 have hM_fac : Mmat=Vx*Qtl*Vy.transpose:=by
   refine Matrix.ext fun i j=>?_
   simp only[Mmat,Mp,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Vx,Qtl,Vy]
   have h1 : ∀ r ∈ range N,∀ s ∈ range N,C (Qgr ℚ r s)*(xp i.1)^r*(yp j.1)^s =∑ a : Fin n,∑ b : Fin n,(xp i.1)^a.1*(C (Qgr ℚ r s)*cx r a*cy s b)*(yp j.1)^b.1:=by
     intro r _ s _
     have ha:=(hcx_spec r).1 i
     have hb:=(hcy_spec s).1 j
     conv_lhs=>arg 1;rw[ha,mul_sum]
     rw[hb,sum_mul]
     refine sum_congr rfl fun a _=>?_
     rw[mul_sum]
     refine sum_congr rfl fun b _=>by ring
   trans ∑ r ∈ range N,∑ s ∈ range N,∑ a : Fin n,∑ b : Fin n,(xp i.1)^a.1*(C (Qgr ℚ r s)*cx r a*cy s b)*(yp j.1)^b.1
   . exact sum_congr rfl fun r hr=>sum_congr rfl fun s hs=>h1 r hr s hs
   trans ∑ r ∈ range N,∑ a : Fin n,∑ s ∈ range N,∑ b : Fin n,(xp i.1)^a.1*(C (Qgr ℚ r s)*cx r a*cy s b)*(yp j.1)^b.1
   . refine sum_congr rfl fun r _=>Finset.sum_comm
   rw[Finset.sum_comm]
   trans ∑ a : Fin n,∑ b : Fin n,∑ r ∈ range N,∑ s ∈ range N,(xp i.1)^a.1*(C (Qgr ℚ r s)*cx r a*cy s b)*(yp j.1)^b.1
   . refine sum_congr rfl fun a _=>?_
     trans ∑ r ∈ range N,∑ b : Fin n,∑ s ∈ range N,(xp i.1)^a.1*(C (Qgr ℚ r s)*cx r a*cy s b)*(yp j.1)^b.1
     . refine sum_congr rfl fun r _=>Finset.sum_comm
     . exact Finset.sum_comm
   rw[Finset.sum_comm]
   refine sum_congr rfl fun b _=>?_
   rw[sum_mul]
   refine sum_congr rfl fun a _=>?_
   rw[mul_sum,sum_mul]
   refine sum_congr rfl fun r _=>?_
   rw[mul_sum,sum_mul]
 have hQtl0 : Qtl.det.eval 0=(Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det:=by
   change (evalRingHom 0) Qtl.det=_
   refine (RingHom.map_det (evalRingHom 0) Qtl).trans ?_
   congr 1;ext a b;simp only[RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Qtl,coe_evalRingHom,eval_finset_sum,eval_mul,eval_C];rw[sum_eq_single a.1]
   . rw[sum_eq_single b.1]
     . rw[(hcx_spec a.1).2.2 a.2 a,(hcy_spec b.1).2.2 b.2 b];simp
     . intro s hs hsb
       by_cases hsn : s < n
       . rw[(hcy_spec s).2.2 hsn b,if_neg (Ne.symm hsb)];simp
       . obtain ⟨q,hq⟩ := (hcy_spec s).2.1 b
         have hpos : 1 ≤ s-b.1:=by omega
         have h0 : (cy s b).eval 0=0:=by
           rw[hq,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
         rw[h0,mul_zero]
     . intro hm;exact absurd (mem_range.mpr (by omega)) hm
   . intro r hr hra
     exact sum_eq_zero fun s _=>by
       by_cases hrn : r < n
       . rw[(hcx_spec r).2.2 hrn a,if_neg (Ne.symm hra)];simp
       . obtain ⟨q,hq⟩ := (hcx_spec r).2.1 a
         have hpos : 1 ≤ r-a.1:=by omega
         have h0 : (cx r a).eval 0=0:=by
           rw[hq,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
         rw[h0,mul_zero,zero_mul]
   . intro hm;exact absurd (mem_range.mpr (by omega)) hm
 let Wx : ℚ[X]:=∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(1+X)^(i.1+1)*qI (j.1-i.1)
 let Wy : ℚ[X]:=∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(1+X)^i.1*qI (j.1-i.1)
 have hVx_det : Vx.det=X^(n*(n-1) / 2)*Wx:=by
   have hv : Vx=Matrix.vandermonde (fun i : Fin n=>xp i.1):=by
     refine Matrix.ext fun i a=>?_;simp[Vx,Matrix.vandermonde]
   rw[hv,Matrix.det_vandermonde]
   have hfac : ∀ i : Fin n,∀ j ∈ univ.filter (fun j : Fin n=>i < j),xp j.1-xp i.1=X*((1+X)^(i.1+1)*qI (j.1-i.1)):=by
     intro i j hj
     have hij : i.1 < j.1:=(mem_filter.mp hj).2
     unfold xp
     have hsub : (1+(X : ℚ[X]))^(j.1+1)-(1+X)^(i.1+1) =(1+X)^(i.1+1)*((1+X)^(j.1-i.1)-1):=by
       rw[show j.1+1=(i.1+1)+(j.1-i.1) by omega,pow_add];ring
     have hsub0 : ((1+(X : ℚ[X]))^(j.1+1)-1)-((1+X)^(i.1+1)-1) =(1+X)^(j.1+1)-(1+X)^(i.1+1):=by ring
     rw[hsub0,hsub,← qIntU_mul_X];ring
   have hflt : ∀ i : Fin n,Ioi i=univ.filter (fun j : Fin n=>i < j):=fun i=>by ext j;simp
   simp_rw[hflt]
   trans ∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(X*((1+X)^(i.1+1)*qI (j.1-i.1)))
   . exact prod_congr rfl fun i _=>prod_congr rfl fun j hj=>hfac i j hj
   trans (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(X : ℚ[X]))*Wx
   . dsimp only[Wx];simp_rw[← prod_mul_distrib]
   congr 1;simp_rw[prod_const,Finset.prod_pow_eq_pow_sum,card_lt_pairs_eq]
 have hVy_det : Vy.det=X^(n*(n-1) / 2)*Wy:=by
   have hv : Vy=Matrix.vandermonde (fun j : Fin n=>yp j.1):=by
     refine Matrix.ext fun j b=>?_;simp[Vy,Matrix.vandermonde]
   rw[hv,Matrix.det_vandermonde]
   have hfac : ∀ i : Fin n,∀ j ∈ univ.filter (fun j : Fin n=>i < j),yp j.1-yp i.1=X*((1+X)^i.1*qI (j.1-i.1)):=by
     intro i j hj
     have hij : i.1 < j.1:=(mem_filter.mp hj).2
     unfold yp
     have hsub : (1+(X : ℚ[X]))^j.1-(1+X)^i.1 =(1+X)^i.1*((1+X)^(j.1-i.1)-1):=by
       conv_lhs=>arg 1;rw[show j.1=i.1+(j.1-i.1) by omega,pow_add]
       ring
     have hsub0 : ((1+(X : ℚ[X]))^j.1-1)-((1+X)^i.1-1) =(1+X)^j.1-(1+X)^i.1:=by ring
     rw[hsub0,hsub,← qIntU_mul_X];ring
   have hflt : ∀ i : Fin n,Ioi i=univ.filter (fun j : Fin n=>i < j):=fun i=>by ext j;simp
   simp_rw[hflt]
   trans ∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(X*((1+X)^i.1*qI (j.1-i.1)))
   . exact prod_congr rfl fun i _=>prod_congr rfl fun j hj=>hfac i j hj
   trans (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(X : ℚ[X]))*Wy
   . dsimp only[Wy];simp_rw[← prod_mul_distrib]
   congr 1;simp_rw[prod_const,Finset.prod_pow_eq_pow_sum,card_lt_pairs_eq]
 have hWx0 : Wx.eval 0=∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ):=by
   simp[Wx,eval_prod,qIntU_eval_zero]
 have hWy0 : Wy.eval 0=∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ):=by
   simp[Wy,eval_prod,qIntU_eval_zero]
 let Amat : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun i j=>∏ k ∈ univ.erase j,Dp i.1 k.1
 let Bmat : Matrix (Fin n) (Fin n) ℚ[X]:=Matrix.of fun i j=>(∏ k : Fin n,Dp i.1 k.1)*Mp N i.1 j.1
 have hAB_dvd : (X : ℚ[X])^N ∣ Amat.det-Bmat.det:=by
   refine det_sub_dvd_of_entry_dvd fun i j=>?_
   simp only[Amat,Bmat,Matrix.of_apply]
   rw[← mul_prod_erase univ (fun k=>Dp i.1 k.1) (mem_univ j)]
   have hfac : (∏ k ∈ univ.erase j,Dp i.1 k.1) -
       Dp i.1 j.1*(∏ k ∈ univ.erase j,Dp i.1 k.1)*Mp N i.1 j.1 =
       (∏ k ∈ univ.erase j,Dp i.1 k.1)*(1-Dp i.1 j.1*Mp N i.1 j.1):=by ring
   rw[hfac];exact dvd_mul_of_dvd_right (X_pow_dvd_one_sub_Dpoly_mul_Mpoly N (by omega) i.1 j.1) _
 have hBmat_det : Bmat.det =X^m*((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det):=by
   have hBfac : Bmat=Matrix.diagonal (fun i : Fin n=>∏ k : Fin n,Dp i.1 k.1)*Mmat:=by
     ext i j;simp[Bmat,Mmat,Matrix.diagonal_mul]
   have hm_half : n*(n-1) / 2+n*(n-1) / 2=m:=by
     have hev : Even (n*(n-1)):=Nat.even_mul_pred_self n
     obtain ⟨r,hr⟩ := hev;omega
   rw[hBfac,Matrix.det_mul,Matrix.det_diagonal,hM_fac,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hVx_det,hVy_det]
   calc (∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1) *
         (X^(n*(n-1) / 2)*Wx*Qtl.det*(X^(n*(n-1) / 2)*Wy))
       = (X^(n*(n-1) / 2)*X^(n*(n-1) / 2)) *((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det):=by ring
     _=X^m*((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det):=by
         rw[← pow_add,hm_half]
 let z1 : ℤ := (n : ℤ)*(∑ j : Fin n,(j.1 : ℤ))-(∑ j : Fin n,(j.1 : ℤ)) +(∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)))
 let z2 : ℤ := ∑ k ∈ Ico 1 n,(((n-k : ℕ) : ℤ)-3*(k : ℤ)*((n-k : ℕ) : ℤ))
 let Mbig : ℕ := 10*n^3
 have hE_nonneg : 0 ≤ 3*z1+z2+(Mbig : ℤ):=by
   have h1 : -(n : ℤ)^3 ≤ z1:=by
     have ha : (0 : ℤ) ≤ (n : ℤ)*(∑ j : Fin n,(j.1 : ℤ))-(∑ j : Fin n,(j.1 : ℤ)):=by
       cases n with
       | zero=>simp
       | succ r =>
         have hnn : (0 : ℤ) ≤ ∑ j : Fin (r+1),(j.1 : ℤ):=sum_nonneg fun j _=>by positivity
         have : ((r+1 : ℕ) : ℤ)-1=(r : ℤ):=by push_cast;ring
         nlinarith
     have hb : -(n : ℤ)^3 ≤ ∑ i : Fin n,∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)):=by
       have hle : ∀ i : Fin n,-(n : ℤ)^2 ≤
           ∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)):=by
         intro i
         have h1 : ∑ j ∈ univ.filter (fun j : Fin n=>i < j),(-(n : ℤ)) ≤
             ∑ j ∈ univ.filter (fun j : Fin n=>i < j),((i.1 : ℤ)+1-(j.1 : ℤ)) :=
           sum_le_sum fun j _=>by have:=j.2;omega
         rw[sum_const,nsmul_eq_mul] at h1
         have hc : ((univ.filter (fun j : Fin n=>i < j)).card : ℤ) ≤ (n : ℤ):=by
           have:=card_le_univ (univ.filter (fun j : Fin n=>i < j))
           rw[Fintype.card_fin] at this;exact_mod_cast this
         nlinarith
       have hsum:=sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n)))=>hle i
       rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum;nlinarith
     dsimp only[z1];linarith
   have h2 : -3*(n : ℤ)^3 ≤ z2:=by
     have hterm : ∀ k ∈ Ico 1 n,-3*(n : ℤ)^2 ≤ ((n-k : ℕ) : ℤ)-3*(k : ℤ)*((n-k : ℕ) : ℤ):=by
       intro k hk;rw[mem_Ico] at hk
       have h1 : (k : ℤ) ≤ n:=by omega
       have h2 : ((n-k : ℕ) : ℤ) ≤ n:=by omega
       have h3 : (0 : ℤ) ≤ k:=by omega
       have h4 : (0 : ℤ) ≤ ((n-k : ℕ) : ℤ):=by omega
       nlinarith
     have hsum:=sum_le_sum hterm
     rw[sum_const,nsmul_eq_mul] at hsum
     have hc : ((Ico 1 n).card : ℤ) ≤ (n : ℤ):=by
       rw[Nat.card_Ico];omega
     nlinarith
   have hn3 : (0 : ℤ) ≤ (n : ℤ)^3:=by positivity
   dsimp only[Mbig];push_cast;linarith
 set E : ℕ := (3*z1+z2+(Mbig : ℤ)).toNat
 have hE_cast : (E : ℤ)=3*z1+z2+(Mbig : ℤ):=Int.toNat_of_nonneg hE_nonneg
 let LHS_P : ℚ[X]:=(1+X)^Mbig*Amat.det*(∏ i : Fin n,∏ j : Fin n,qI (i.1+j.1+1))
 let RHS_P : ℚ[X]:=(1+X)^E*C ((-1 : ℚ)^(n*(n-1) / 2))*X^m *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),qI (3*(j.1-i.1))^2) *(∏ k ∈ Ico 1 n,(qI (3*k-1)*qI (3*k+1))^(n-k))
 have hPolyEq : LHS_P=RHS_P:=by
   refine poly_eq_of_nat_ge_one fun u hu1=>?_
   set s : ℚ := 1+(u : ℚ)
   have huq : (1 : ℚ) ≤ (u : ℚ):=Nat.one_le_cast.mpr hu1
   have hs_ge2 : (2 : ℚ) ≤ s:=by dsimp only[s];linarith
   have hs_ne0 : s ≠ 0:=by linarith
   have hu_ne0 : (u : ℚ) ≠ 0:=by positivity
   have hs_pow_ne1 : ∀ k : ℕ,1 ≤ k → s^k-1 ≠ 0:=fun k hk =>
     sub_ne_zero.mpr (one_lt_pow₀ (by linarith) (by omega)).ne'
   have hD_eval : ∀ i j : Fin n,(Dp i.1 j.1).eval (u : ℚ) =(s^(3*(i.1+j.1+1))-1) / (s^(i.1+j.1+1)-1):=by
     intro i j
     have h1 : (Dp i.1 j.1).eval (u : ℚ)=1+s^(i.1+j.1+1)+s^(2*(i.1+j.1+1)):=by
       simp[Dp,s]
     rw[h1]
     have hne:=hs_pow_ne1 (i.1+j.1+1) (by omega)
     field_simp[hne]
     rw[show 3*(i.1+j.1+1)=(i.1+j.1+1)*3 by omega,
       show 2*(i.1+j.1+1)=(i.1+j.1+1)*2 by omega,pow_mul,pow_mul]
     ring
   have hD_ne0 : ∀ i j : Fin n,(Dp i.1 j.1).eval (u : ℚ) ≠ 0:=fun i j=>by
     rw[hD_eval];exact div_ne_zero (hs_pow_ne1 _ (by omega)) (hs_pow_ne1 _ (by omega))
   have hA_eval : Amat.det.eval (u : ℚ) =(∏ i : Fin n,∏ j : Fin n,(Dp i.1 j.1).eval (u : ℚ)) *((kpS n (s^3)).det.eval s):=by
     have hmat : Amat.map (evalRingHom (u : ℚ)) =Matrix.diagonal (fun i : Fin n=>∏ k : Fin n,(Dp i.1 k.1).eval (u : ℚ)) *(kpS n (s^3)).map (evalRingHom s):=by
       ext i j
       simp only[Matrix.map_apply,Amat,kpS,Matrix.of_apply,Matrix.diagonal_mul,coe_evalRingHom,eval_prod,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one,← pow_mul]
       rw[← mul_prod_erase univ (fun k=>(Dp i.1 k.1).eval (u : ℚ)) (mem_univ j),hD_eval i j]
       have h1:=hs_pow_ne1 (3*(i.1+j.1+1)) (by omega)
       have h2:=hs_pow_ne1 (i.1+j.1+1) (by omega)
       field_simp[h1,h2]
     have h1 : Amat.det.eval (u : ℚ)=(Amat.map (evalRingHom (u : ℚ))).det :=RingHom.map_det (evalRingHom (u : ℚ)) Amat
     have h2 : (kpS n (s^3)).det.eval s=((kpS n (s^3)).map (evalRingHom s)).det :=RingHom.map_det (evalRingHom s) (kpS n (s^3))
     rw[h1,h2,hmat,Matrix.det_mul,Matrix.det_diagonal]
   have ht_ge2 : (2 : ℚ) ≤ s^3:=by
     calc (2 : ℚ) ≤ 2^3:=by norm_num
       _ ≤ s^3:=by gcongr
   have hkup:=congrArg (Polynomial.eval s) (det_kuperbergS_eq (K:=ℚ) n ht_ge2)
   simp only[eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X,Rat.cast_id] at hkup
   have hcauchy:=det_cauchy_geom (K:=ℚ) (n:=n) (t:=s^3) (pow_ne_zero 3 hs_ne0)
     (fun k hk=>by rw[← pow_mul];exact hs_pow_ne1 (3*k) (by omega))
   have hroots :
       (∏ k ∈ range n,(s-(s^3)^k)^(n-k)) *
       (∏ k ∈ Ico 1 n,(s-((s^3)^k)⁻¹)^(n-k)) =
       (-1 : ℚ)^(n*(n-1) / 2)*(u : ℚ)^n*s^z2 *
       ∏ k ∈ Ico 1 n,((s^(3*k-1)-1)*(s^(3*k+1)-1))^(n-k):=by
     cases n with
     | zero=>simp[z2]
     | succ r =>
       rw[prod_range_eq_mul_Ico _ (Nat.succ_pos r)]
       simp only[pow_zero,Nat.sub_zero,show s-1=(u : ℚ) by dsimp only[s];ring]
       have hpos : ∀ k ∈ Ico 1 (r+1),(s-(s^3)^k)^(r+1-k) =(-1 : ℚ)^(r+1-k)*s^((r+1-k : ℕ) : ℤ)*(s^(3*k-1)-1)^(r+1-k):=by
         intro k hk;have hk1:=(mem_Ico.mp hk).1
         have h1 : s-(s^3)^k=(-1 : ℚ)*s*(s^(3*k-1)-1):=by
           conv_lhs=>rw[← pow_mul,show 3*k=1+(3*k-1) by omega,pow_add,pow_one]
           ring
         rw[h1,mul_pow,mul_pow,← zpow_natCast s]
       have hneg : ∀ k ∈ Ico 1 (r+1),(s-((s^3)^k)⁻¹)^(r+1-k) =s^(-(3*(k : ℤ)*((r+1-k : ℕ) : ℤ)))*(s^(3*k+1)-1)^(r+1-k):=by
         intro k hk
         have h1 : s-((s^3)^k)⁻¹ = s^(-(3*(k : ℤ)))*(s^(3*k+1)-1):=by
           rw[← pow_mul,_root_.zpow_neg,show (3*(k : ℤ))=((3*k : ℕ) : ℤ) by push_cast;rfl,
             zpow_natCast,pow_succ]
           field_simp[pow_ne_zero (3*k) hs_ne0]
         rw[h1,mul_pow,← zpow_natCast (s^_),← _root_.zpow_mul];congr 2;ring
       rw[prod_congr rfl hpos,prod_congr rfl hneg];simp only[prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
       have hsum_k : ∑ k ∈ Ico 1 (r+1),(r+1-k)=(r+1)*r / 2:=by
         have hbij : ∑ k ∈ Ico 1 (r+1),(r+1-k)=∑ j ∈ range (r+1),j:=by
           rw[sum_range_eq_add_Ico _ (Nat.succ_pos r),zero_add]
           refine sum_bij (fun k _=>r+1-k) ?_ ?_ ?_ ?_
           . intro k hk;have:=mem_Ico.mp hk;exact mem_Ico.mpr ⟨by omega,by omega⟩
           . intro k1 h1 k2 h2 h;have:=mem_Ico.mp h1;have:=mem_Ico.mp h2;omega
           . intro j hj;have:=mem_Ico.mp hj;exact ⟨r+1-j,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
           . intro _ _;rfl
         rw[hbij];have:=sum_range_id (r+1);simp only[Nat.add_sub_cancel] at this;exact this
       have hzp : ∀ (t : Finset ℕ) (g : ℕ → ℤ),(∏ x ∈ t,s^g x)=s^∑ x ∈ t,g x:=by
         intro t g
         induction t using Finset.induction_on with
         | empty=>simp
         | @insert a t ha ih=>rw[prod_insert ha,sum_insert ha,ih,zpow_add₀ hs_ne0]
       rw[hsum_k,hzp (Ico 1 (r+1)) (fun x=>((r+1-x : ℕ) : ℤ)),hzp (Ico 1 (r+1)) (fun x=>-(3*(x : ℤ)*((r+1-x : ℕ) : ℤ)))]
       have hzc : s^(∑ k ∈ Ico 1 (r+1),((r+1-k : ℕ) : ℤ)) *s^(∑ k ∈ Ico 1 (r+1),-(3*(k : ℤ)*((r+1-k : ℕ) : ℤ)))=s^z2:=by
         rw[← zpow_add₀ hs_ne0,← sum_add_distrib];simp only[z2,sub_eq_add_neg]
       have hpm : (∏ k ∈ Ico 1 (r+1),(s^(3*k-1)-1)^(r+1-k)) *(∏ k ∈ Ico 1 (r+1),(s^(3*k+1)-1)^(r+1-k)) =∏ k ∈ Ico 1 (r+1),((s^(3*k-1)-1)*(s^(3*k+1)-1))^(r+1-k):=by
         rw[← prod_mul_distrib];exact prod_congr rfl fun k _=>(mul_pow _ _ _).symm
       simp only[Nat.add_sub_cancel]
       calc (u : ℚ)^(r+1) *
             ((-1 : ℚ)^((r+1)*r / 2)*s^(∑ k ∈ Ico 1 (r+1),((r+1-k : ℕ) : ℤ)) *∏ k ∈ Ico 1 (r+1),(s^(3*k-1)-1)^(r+1-k)) *
             (s^(∑ k ∈ Ico 1 (r+1),-(3*(k : ℤ)*((r+1-k : ℕ) : ℤ))) *∏ k ∈ Ico 1 (r+1),(s^(3*k+1)-1)^(r+1-k))
           = (-1 : ℚ)^((r+1)*r / 2)*(u : ℚ)^(r+1) *(s^(∑ k ∈ Ico 1 (r+1),((r+1-k : ℕ) : ℤ)) *s^(∑ k ∈ Ico 1 (r+1),-(3*(k : ℤ)*((r+1-k : ℕ) : ℤ)))) *((∏ k ∈ Ico 1 (r+1),(s^(3*k-1)-1)^(r+1-k)) *∏ k ∈ Ico 1 (r+1),(s^(3*k+1)-1)^(r+1-k)):=by ring
         _=_:=by rw[hzc,hpm]
   simp only[LHS_P,RHS_P,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,eval_prod]
   change s^Mbig*Amat.det.eval (u : ℚ)*(∏ i : Fin n,∏ j : Fin n,(qI (i.1+j.1+1)).eval (u : ℚ))=_
   rw[hA_eval,hkup,hcauchy,hroots];simp_rw[hD_eval,prod_div_distrib,← pow_mul]
   have hq_id : ∀ k : ℕ,s^k-1=(u : ℚ)*(qI k).eval (u : ℚ):=fun k=>(qIntU_eval_mul k u).symm
   have hpow_z1 : (s^3)^z1=s^(3*z1):=by rw[← zpow_natCast s 3,← _root_.zpow_mul];push_cast;rfl
   rw[hpow_z1]
   have hne_d3 : (∏ i : Fin n,∏ j : Fin n,(s^(3*(i.1+j.1+1))-1)) ≠ 0 :=prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>hs_pow_ne1 _ (by omega)
   have hne_d1 : (∏ i : Fin n,∏ j : Fin n,(s^(i.1+j.1+1)-1)) ≠ 0 :=prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>hs_pow_ne1 _ (by omega)
   have hd1_q : (∏ i : Fin n,∏ j : Fin n,(s^(i.1+j.1+1)-1)) =(u : ℚ)^(n^2)*(∏ i : Fin n,∏ j : Fin n,(qI (i.1+j.1+1)).eval (u : ℚ)):=by
     simp_rw[hq_id,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,← sq]
   have hsq_q : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(s^(3*(j.1-i.1))-1)^2) =(u : ℚ)^m*(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(qI (3*(j.1-i.1))).eval (u : ℚ)^2):=by
     simp_rw[hq_id,mul_pow,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,card_lt_pairs_eq,← pow_mul]
     have hev : 2*(n*(n-1) / 2)=m:=by
       obtain ⟨r,hr⟩ := Nat.even_mul_pred_self n;omega
     rw[hev]
   have hrt_q : (∏ k ∈ Ico 1 n,((s^(3*k-1)-1)*(s^(3*k+1)-1))^(n-k)) =(u : ℚ)^m*(∏ k ∈ Ico 1 n,((qI (3*k-1)).eval (u : ℚ)*(qI (3*k+1)).eval (u : ℚ))^(n-k)):=by
     have h1 : ∀ k ∈ Ico 1 n,((s^(3*k-1)-1)*(s^(3*k+1)-1))^(n-k) =((u : ℚ)^2)^(n-k)*((qI (3*k-1)).eval (u : ℚ)*(qI (3*k+1)).eval (u : ℚ))^(n-k):=by
       intro k _;rw[hq_id,hq_id,← mul_pow];congr 1;ring
     rw[prod_congr rfl h1,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← pow_mul]
     have hsum_k : ∑ k ∈ Ico 1 n,(n-k)=n*(n-1) / 2:=by
       cases n with
       | zero=>simp
       | succ r =>
         have hbij : ∑ k ∈ Ico 1 (r+1),(r+1-k)=∑ j ∈ range (r+1),j:=by
           rw[sum_range_eq_add_Ico _ (Nat.succ_pos r),zero_add]
           refine sum_bij (fun k _=>r+1-k) ?_ ?_ ?_ ?_
           . intro k hk;have:=mem_Ico.mp hk;exact mem_Ico.mpr ⟨by omega,by omega⟩
           . intro k1 h1 k2 h2 h;have:=mem_Ico.mp h1;have:=mem_Ico.mp h2;omega
           . intro j hj;have:=mem_Ico.mp hj;exact ⟨r+1-j,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
           . intro _ _;rfl
         rw[hbij];have:=sum_range_id (r+1);simp only[Nat.add_sub_cancel] at this ⊢;exact this
     have hev : 2*(n*(n-1) / 2)=m:=by
       obtain ⟨r,hr⟩ := Nat.even_mul_pred_self n;omega
     rw[hsum_k,hev]
   have hE_s : s^Mbig*(s^(3*z1)*s^z2)=s^E:=by
     rw[← zpow_natCast s Mbig,← zpow_add₀ hs_ne0,← zpow_add₀ hs_ne0,← zpow_natCast s E,hE_cast];congr 1;ring
   have hu_exp : (u : ℚ)^n*(u : ℚ)^m*(u : ℚ)^m=(u : ℚ)^(n^2)*(u : ℚ)^m:=by
     rw[← pow_add,← pow_add,← pow_add];congr 1
     cases n with
     | zero=>simp[m]
     | succ r=>dsimp only[m];simp only[Nat.add_sub_cancel];ring
   have hne_q1 : (∏ i : Fin n,∏ j : Fin n,(qI (i.1+j.1+1)).eval (u : ℚ)) ≠ 0:=by
     rw[hd1_q] at hne_d1;exact right_ne_zero_of_mul hne_d1
   have hne_un2 : (u : ℚ)^(n^2) ≠ 0:=pow_ne_zero _ hu_ne0
   rw[hsq_q,hrt_q]
   calc s^Mbig*((∏ i : Fin n,∏ j : Fin n,(s^(3*(i.1+j.1+1))-1)) /
         (∏ i : Fin n,∏ j : Fin n,(s^(i.1+j.1+1)-1)) *
         (s^(3*z1)*((u : ℚ)^m*∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(qI (3*(j.1-i.1))).eval (u : ℚ)^2) / (∏ i : Fin n,∏ j : Fin n,(s^(3*(i.1+j.1+1))-1)) *
         ((-1 : ℚ)^(n*(n-1) / 2)*(u : ℚ)^n*s^z2 *((u : ℚ)^m*∏ k ∈ Ico 1 n,((qI (3*k-1)).eval (u : ℚ)*(qI (3*k+1)).eval (u : ℚ))^(n-k))))) *
         (∏ i : Fin n,∏ j : Fin n,(qI (i.1+j.1+1)).eval (u : ℚ))
       = (s^Mbig*(s^(3*z1)*s^z2))*(-1 : ℚ)^(n*(n-1) / 2) *((u : ℚ)^n*(u : ℚ)^m*(u : ℚ)^m / (u : ℚ)^(n^2)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),(qI (3*(j.1-i.1))).eval (u : ℚ)^2) *(∏ k ∈ Ico 1 n,((qI (3*k-1)).eval (u : ℚ)*(qI (3*k+1)).eval (u : ℚ))^(n-k)):=by
           rw[hd1_q];field_simp[hne_d3,hne_q1,hne_un2]
     _=_:=by rw[hE_s,hu_exp,mul_div_cancel_left₀ _ hne_un2]
 obtain ⟨Rrem,hRrem⟩ := hAB_dvd
 have hA_eq : Amat.det=X^m*((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det +X^(n+1)*Rrem):=by
   have h1 : Amat.det=Bmat.det+X^N*Rrem:=by linear_combination hRrem
   rw[h1,hBmat_det,show N=m+(n+1) by dsimp only[N];omega,pow_add];ring
 have hcancel : (1+X)^Mbig *((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det+X^(n+1)*Rrem) *(∏ i : Fin n,∏ j : Fin n,qI (i.1+j.1+1)) =(1+X)^E*C ((-1 : ℚ)^(n*(n-1) / 2)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),qI (3*(j.1-i.1))^2) *(∏ k ∈ Ico 1 n,(qI (3*k-1)*qI (3*k+1))^(n-k)):=by
   have hXm_ne : (X : ℚ[X])^m ≠ 0:=pow_ne_zero _ X_ne_zero
   refine mul_left_cancel₀ hXm_ne ?_
   calc X^m*((1+X)^Mbig *
           ((∏ i : Fin n,∏ k : Fin n,Dp i.1 k.1)*Wx*Wy*Qtl.det+X^(n+1)*Rrem) *
           (∏ i : Fin n,∏ j : Fin n,qI (i.1+j.1+1)))
       = LHS_P:=by dsimp only[LHS_P];rw[hA_eq];ring
     _=RHS_P:=hPolyEq
     _=X^m*((1+X)^E*C ((-1 : ℚ)^(n*(n-1) / 2)) *
           (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),qI (3*(j.1-i.1))^2) *
           (∏ k ∈ Ico 1 n,(qI (3*k-1)*qI (3*k+1))^(n-k))):=by dsimp only[RHS_P];ring
 have hev0:=congrArg (Polynomial.eval (0 : ℚ)) hcancel
 simp only[eval_mul,eval_add,eval_pow,eval_one,eval_X,eval_C,eval_prod,add_zero,one_pow,one_mul,zero_pow (Nat.succ_ne_zero n),zero_mul,Dpoly_eval_zero,qIntU_eval_zero,hWx0,hWy0,hQtl0] at hev0
 have hfac_Icc : ∀ r : ℕ,(∏ t ∈ Icc 1 r,(t : ℚ))=(r.factorial : ℚ):=by
   intro r
   induction r with
   | zero=>simp
   | succ r ihr =>
     rw[show Icc 1 (r+1)=insert (r+1) (Icc 1 r) by ext x;simp;omega,
       prod_insert (by simp),ihr,Nat.factorial_succ];push_cast;ring
 have hden:=qint_den_identity (fun k : ℕ => (k : ℚ)) n
 have hnum:=qint_num_identity (fun k : ℕ => (k : ℚ)) (by norm_num) n
 simp_rw[hfac_Icc] at hden hnum
 have h3_grid : (∏ _i : Fin n,∏ _k : Fin n,(3 : ℚ))=(3 : ℚ)^(n^2):=by
   simp[← pow_mul,sq]
 have h3_lt : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)) =(3 : ℚ)^(n*(n-1) / 2) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)):=by
   have h1 : ∀ i : Fin n,∀ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)=3*((j.1-i.1 : ℕ) : ℚ):=fun _ _ _=>by push_cast;rfl
   simp_rw[prod_congr rfl fun i _=>prod_congr rfl fun j hj=>h1 i j hj,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,card_lt_pairs_eq]
 have hsq_split : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)^2) =(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)):=by
   simp_rw[sq,prod_mul_distrib]
 rw[h3_grid,hsq_split] at hev0
 have hpow3_split : (3 : ℚ)^(n^2)=(3 : ℚ)^(n*(n-1) / 2)*(3 : ℚ)^(n*(n+1) / 2):=by
   rw[← pow_add];congr 1
   cases n with
   | zero=>simp
   | succ r =>
     obtain ⟨t,ht⟩ := (Nat.even_mul_succ_self r).two_dvd
     have h1 : (r+1)*(r+1-1)=2*t:=by rw[Nat.add_sub_cancel];linarith
     have h2 : (r+1)*(r+1+1)=2*(t+r+1):=by linarith
     rw[h1,h2,Nat.mul_div_right _ (by omega : 0 < 2),Nat.mul_div_right _ (by omega : 0 < 2)];nlinarith
 have hlt_ne : (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)) ≠ 0 :=prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j hj=>by
     have:=(mem_filter.mp hj).2;exact_mod_cast (show j.1-i.1 ≠ 0 by omega)
 have h3_ne : (3 : ℚ)^(n*(n-1) / 2) ≠ 0:=pow_ne_zero _ (by norm_num)
 refine mul_left_cancel₀ (mul_ne_zero h3_ne hlt_ne) ?_
 calc (3 : ℚ)^(n*(n-1) / 2) *
       (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)) *
       ((Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det*(3 : ℚ)^(n*(n+1) / 2) *(∏ k ∈ range n,((n+k).factorial : ℚ)))
     = (3 : ℚ)^(n^2) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)) *(Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det *(∏ i : Fin n,∏ j : Fin n,((i.1+j.1+1 : ℕ) : ℚ)):=by
         rw[← hden,hpow3_split];ring
   _=(-1 : ℚ)^(n*(n-1) / 2) *
       ((∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ)) *(∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((3*(j.1-i.1) : ℕ) : ℚ))) *
       (∏ k ∈ Ico 1 n,(((3*k-1 : ℕ) : ℚ)*((3*k+1 : ℕ) : ℚ))^(n-k)):=hev0
   _=(3 : ℚ)^(n*(n-1) / 2) *
       (∏ i : Fin n,∏ j ∈ univ.filter (fun j : Fin n=>i < j),((j.1-i.1 : ℕ) : ℚ)) *
       ((-1 : ℚ)^(n*(n-1) / 2)*(∏ k ∈ range n,((3*k+1).factorial : ℚ))):=by
         rw[← hnum,h3_lt];ring
end KuperbergHelpers
theorem det_LLT_sub_ST_mul_prod_fact (n : ℕ) :
   (Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℤ)-if i.1=j.1+1 then 1 else 0).det *(∏ k ∈ range n,((n+k).factorial : ℤ)) =
   ∏ k ∈ range n,((3*k+1).factorial : ℤ):=by
 have hcast :
     (((Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℤ)-if i.1=j.1+1 then 1 else 0).det *(∏ k ∈ range n,((n+k).factorial : ℤ)) : ℤ) : ℚ) =
     ((∏ k ∈ range n,((3*k+1).factorial : ℤ) : ℤ) : ℚ):=by
   have hdet : (((Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℤ)-if i.1=j.1+1 then 1 else 0).det : ℤ) : ℚ) =(Matrix.of fun i j : Fin n => (Nat.choose (i.1+j.1) j.1 : ℚ)-if i.1=j.1+1 then 1 else 0).det:=by
     change (Int.castRingHom ℚ) _=_
     refine (RingHom.map_det (Int.castRingHom ℚ) _).trans ?_
     congr 1;refine Matrix.ext fun i j=>?_
     simp only[RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,map_sub,map_natCast]
     split_ifs <;> simp
   rw[Int.cast_mul,Int.cast_prod,Int.cast_prod,hdet,det_LLT_sub_ST_eq_pow3_mul_det_Q_rat n];simp only[Int.cast_natCast]
   have hq:=det_Q_grid_eq n
   have hsign : (-1 : ℚ)^(n*(n-1) / 2)*(-1 : ℚ)^(n*(n-1) / 2)=1:=by
     rw[← mul_pow];norm_num
   calc (-1 : ℚ)^(n*(n-1) / 2)*(3 : ℚ)^(n*(n+1) / 2) *
         (Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det *
         (∏ k ∈ range n,((n+k).factorial : ℚ))
       = (-1 : ℚ)^(n*(n-1) / 2) *((Matrix.of fun i j : Fin n=>Qgr ℚ i.1 j.1).det *(3 : ℚ)^(n*(n+1) / 2) *(∏ k ∈ range n,((n+k).factorial : ℚ))):=by ring
     _=(-1 : ℚ)^(n*(n-1) / 2) *
         ((-1 : ℚ)^(n*(n-1) / 2) *(∏ k ∈ range n,((3*k+1).factorial : ℚ))):=by rw[hq]
     _=((-1 : ℚ)^(n*(n-1) / 2)*(-1 : ℚ)^(n*(n-1) / 2)) *
         (∏ k ∈ range n,((3*k+1).factorial : ℚ)):=by ring
     _=∏ k ∈ range n,((3*k+1).factorial : ℚ):=by rw[hsign,one_mul]
 exact_mod_cast hcast
theorem H2_proof : OMA.R_mo_256498_R3.H2:=by
 intro n _
 have h1 : (orbitEnumerator (2*n)).eval (-1)=(qpSum (2*n)).eval (-1) :=
   congrArg (Polynomial.eval (-1)) (quantum (2*n))
 rw[h1,qpSum_eval_neg_one_eq_det_LLT_sub_ST n]
 have hprod_ne : (∏ k ∈ range n,((n+k).factorial : ℤ)) ≠ 0 :=prod_ne_zero_iff.mpr fun k _=>by exact_mod_cast Nat.factorial_ne_zero (n+k)
 refine mul_right_cancel₀ hprod_ne ?_
 rw[det_LLT_sub_ST_mul_prod_fact n]
 have hf:=CountTSSCPP.formula n
 exact_mod_cast hf.symm
end OMA.Proof_mo_256498_R3_H2
theorem OMA.solution : OMA.R_mo_256498_R3.H2:=OMA.Proof_mo_256498_R3_H2.H2_proof
