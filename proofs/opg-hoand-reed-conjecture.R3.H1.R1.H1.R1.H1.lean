import OMAReductions.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1

-- Credit: @Falcury

/-!
Two sets of positive internal outdegree sharing at most one vertex.
Based on C. Thomassen's two-cycle argument as presented in Bang-Jensen
and Gutin, Digraphs, Theorem 8.4.6. See also the cycle-based formalization
by drobison00 on the R1 branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/opg-hoand-reed-conjecture.R1.H1.lean (via LTS Wiki)

Here the relation may have loops. Instead of splicing paths we choose a
successor map with a preferred destination. On a minimal closed set it
is bijective, so at most one vertex can use that destination.
-/
namespace TwoPositive
open Finset
variable {V : Type} {E : V → V → Prop} {U S T : Finset V}

def Good (E : V → V → Prop) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∃ b ∈ S, E a b

def Two (E : V → V → Prop) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, b ≠ c ∧ E a b ∧ E a c

def Hit (E : V → V → Prop) (U : Finset V) : Prop :=
  ∀ S ⊆ U, Good E S → ∀ T ⊆ U, Good E T → ∀ x, ∃ a ∈ S, a ∈ T ∧ a ≠ x

lemma focus (h : Good E U) (t : V) :
    ∃ C ⊆ U, Good E C ∧ Good (fun a b => E b a) C ∧
      (t ∈ U → ∀ a ∈ C, ∀ b ∈ C, E a t → E b t → a = b) := by
  classical
  have choice : ∀ a : V, ∃ b, a ∈ U → b ∈ U ∧ E a b ∧ (t ∈ U → E a t → b = t) := by
    intro a
    by_cases ha : a ∈ U
    · by_cases ht : t ∈ U ∧ E a t
      · exact ⟨t, fun _ => ⟨ht.1, ht.2, fun _ _ => rfl⟩⟩
      obtain ⟨b,hb,e⟩ := h.2 a ha
      exact ⟨b, fun _ => ⟨hb,e,fun u v => (ht ⟨u,v⟩).elim⟩⟩
    exact ⟨a, fun ha' => (ha ha').elim⟩
  choose f hf using choice
  let family := U.powerset.filter fun A => A.Nonempty ∧ ∀ a ∈ A, f a ∈ A
  have mem (A) : A ∈ family ↔ A ⊆ U ∧ A.Nonempty ∧ ∀ a ∈ A, f a ∈ A := by
    simp only [family, mem_filter, mem_powerset]
  obtain ⟨C,hC,small⟩ := exists_min_image family card
    ⟨U, (mem U).2 ⟨Subset.rfl,h.1,fun a ha => (hf a ha).1⟩⟩
  obtain ⟨sub,ne,cl⟩ := (mem C).1 hC
  have inc : C.image f ⊆ C := image_subset_iff.mpr cl
  have eq : C.image f = C := eq_of_subset_of_card_le inc
    (small _ ((mem _).2 ⟨inc.trans sub, ne.image f, fun a ha => mem_image_of_mem f (inc ha)⟩))
  have inj : Set.InjOn f C := card_image_iff.mp (congrArg card eq)
  refine ⟨C,sub,⟨ne,fun a ha => ⟨f a,cl a ha,(hf a (sub ha)).2.1⟩⟩,⟨ne,?_⟩,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (show a ∈ C.image f by rwa [eq])
    exact ⟨b,hb,(hf b (sub hb)).2.1⟩
  · intro ht a ha b hb ea eb
    exact inj ha hb (((hf a (sub ha)).2.2 ht ea).trans ((hf b (sub hb)).2.2 ht eb).symm)

lemma arc (ne : U.Nonempty) (two : Two E U) (hit : Hit E U) :
    ∃ x ∈ U, ∃ y ∈ U, E y x ∧ y ≠ x ∧ ∀ a ∈ U, E a y → ¬ E a x := by
  classical
  obtain ⟨u,hu⟩ := ne
  obtain ⟨x,hx,_,_,_,ux,_⟩ := two u hu
  have good : Good E U := by
    refine ⟨⟨u,hu⟩, fun a ha => ?_⟩
    obtain ⟨b,hb,_,_,_,ab,_⟩ := two a ha
    exact ⟨b,hb,ab⟩
  have loop : ¬ E x x := by
    intro e
    obtain ⟨a,ha,_,hn⟩ := hit {x} (singleton_subset_iff.mpr hx)
      ⟨singleton_nonempty _, by simpa using e⟩ U Subset.rfl good x
    exact hn (mem_singleton.mp ha)
  let W := U.filter fun a => E a x
  refine ⟨x,hx,?_⟩
  by_contra fail
  have rev : Good (fun a b => E b a) W := by
    refine ⟨⟨u,mem_filter.mpr ⟨hu,ux⟩⟩,?_⟩
    intro y hy
    obtain ⟨yu,yx⟩ := mem_filter.mp hy
    by_contra none
    exact fail ⟨y,yu,yx,fun h => loop (h ▸ yx),fun a ha ay ax =>
      none ⟨a,mem_filter.mpr ⟨ha,ax⟩,ay⟩⟩
  obtain ⟨A,aw,_,ga,_⟩ := focus rev x
  obtain ⟨C,cu,gc,_,uniq⟩ := focus good x
  have meet := hit A (aw.trans (filter_subset _ _)) ga C cu gc
  obtain ⟨a,ha,ac,_⟩ := meet x
  obtain ⟨b,hb,bc,ba⟩ := meet a
  exact ba (uniq hx b bc a ac (mem_filter.mp (aw hb)).2 (mem_filter.mp (aw ha)).2)

variable {x y : V} [DecidableEq V]

def merge (E : V → V → Prop) (y x a b : V) : Prop :=
  E a b ∨ E a y ∧ b = x

lemma contraction (two : Two E U) (hx : x ∈ U) (ne : y ≠ x)
    (free : ∀ a ∈ U, E a y → ¬ E a x) : Two (merge E y x) (U.erase y) := by
  intro a ha
  obtain ⟨b,hb,c,hc,bc,ab,ac⟩ := two a (mem_of_mem_erase ha)
  have xm := mem_erase.mpr ⟨Ne.symm ne,hx⟩
  have f := free a (mem_of_mem_erase ha)
  by_cases by' : b = y
  · subst b
    exact ⟨x,xm,c,mem_erase.mpr ⟨bc.symm,hc⟩,fun e => f ab (e.symm ▸ ac),
      .inr ⟨ab,rfl⟩,.inl ac⟩
  by_cases cy : c = y
  · subst c
    exact ⟨b,mem_erase.mpr ⟨by',hb⟩,x,xm,fun e => f ac (e ▸ ab),.inl ab,.inr ⟨ac,rfl⟩⟩
  exact ⟨b,mem_erase.mpr ⟨by',hb⟩,c,mem_erase.mpr ⟨cy,hc⟩,bc,.inl ab,.inl ac⟩

lemma expand (g : Good (merge E y x) S) (yx : E y x) (hx : x ∈ S) :
    Good E (insert y S) := by
  refine ⟨insert_nonempty _ _,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|hs
  · exact ⟨x,mem_insert_of_mem hx,yx⟩
  obtain ⟨b,hb,ab|ay⟩ := g.2 a hs
  · exact ⟨b,mem_insert_of_mem hb,ab⟩
  · exact ⟨y,mem_insert_self _ _,ay.1⟩

/-- Either the old edges suffice, or the only possible predecessor of x
needs the contracted edge. In the latter case the rest can avoid x. -/
lemma prepare (g : Good (merge E y x) S) (yx : E y x) (ys : y ∉ S) :
    ∃ A ⊆ S, ∃ L ⊆ insert y A, Good E L ∧
      (y ∈ L → x ∈ A ∧ ∀ a ∈ A, ∃ b, (b ∈ A.erase x ∨ b = y) ∧ E a b) := by
  obtain ⟨A,sub,ga,_,uniq⟩ := focus g x
  refine ⟨A,sub,?_⟩
  by_cases good : Good E A
  · exact ⟨A,subset_insert _ _,good,fun hy => (ys (sub hy)).elim⟩
  have bad : ∃ a ∈ A, ¬ ∃ b ∈ A, E a b := by
    by_contra! h
    exact good ⟨ga.1,h⟩
  obtain ⟨a,ha,fail⟩ := bad
  obtain ⟨b,hb,e|⟨ay,rfl⟩⟩ := ga.2 a ha
  · exact (fail ⟨b,hb,e⟩).elim
  refine ⟨insert y A,Subset.rfl,expand ga yx hb,fun _ => ⟨hb,?_⟩⟩
  intro u hu
  obtain ⟨v,hv,uv|uy⟩ := ga.2 u hu
  · have vn : v ≠ b := by
      rintro rfl
      have ua := uniq (sub hb) u hu a ha (.inl uv) (.inr ⟨ay,rfl⟩)
      exact fail ⟨v,hv,ua ▸ uv⟩
    exact ⟨v,.inl (mem_erase.mpr ⟨vn,hv⟩),uv⟩
  · exact ⟨y,.inr rfl,uy.1⟩

/-- If all positive sets within W meet A and B, the two disjoint
regions cannot both have y as their only exit. -/
lemma exits {W A B : Finset V} (hy : y ∈ W) (g : Good E W)
    (sep : ∀ a ∈ A, a ∈ B → False)
    (meets : ∀ C ⊆ W, Good E C → (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty)
    (pa : ∀ a ∈ A, ∃ b ∈ W, E a b ∧ (b ∈ A ∨ b = y))
    (pb : ∀ a ∈ B, ∃ b ∈ W, E a b ∧ (b ∈ B ∨ b = y)) : False := by
  let D := fun a b => E a b ∧ (a ∈ A → b ∈ A ∨ b = y) ∧ (a ∈ B → b ∈ B ∨ b = y)
  have gd : Good D W := by
    refine ⟨g.1,?_⟩
    intro a ha
    by_cases h : a ∈ A
    · obtain ⟨b,hb,e,o⟩ := pa a h
      exact ⟨b,hb,e,fun _ => o,fun k => (sep a h k).elim⟩
    by_cases k : a ∈ B
    · obtain ⟨b,hb,e,o⟩ := pb a k
      exact ⟨b,hb,e,fun i => (h i).elim,fun _ => o⟩
    obtain ⟨b,hb,e⟩ := g.2 a ha
    exact ⟨b,hb,e,fun i => (h i).elim,fun i => (k i).elim⟩
  obtain ⟨C,cw,gc,_,uniq⟩ := focus gd y
  have ec : Good E C := by
    refine ⟨gc.1,?_⟩
    intro a ha
    obtain ⟨b,hb,ab⟩ := gc.2 a ha
    exact ⟨b,hb,ab.1⟩
  have both := meets C cw ec
  have leave (P : Finset V) (ne : (C ∩ P).Nonempty)
      (keep : ∀ a b, D a b → a ∈ P → b ∈ P ∨ b = y)
      (bad : Good E (C ∩ P) → False) : ∃ a ∈ C, a ∈ P ∧ D a y := by
    by_contra none
    refine bad ⟨ne,?_⟩
    intro a ha
    obtain ⟨ac,ap⟩ := mem_inter.mp ha
    obtain ⟨b,hb,ab⟩ := gc.2 a ac
    rcases keep a b ab ap with bp|rfl
    · exact ⟨b,mem_inter.mpr ⟨hb,bp⟩,ab.1⟩
    · exact (none ⟨a,ac,ap,ab⟩).elim
  obtain ⟨a,ac,aa,ay⟩ := leave A both.1 (fun _ _ h => h.2.1) (by
    intro h
    obtain ⟨z,hz⟩ := (meets _ ((inter_subset_left).trans cw) h).2
    exact sep z (mem_inter.mp (mem_inter.mp hz).1).2 (mem_inter.mp hz).2)
  obtain ⟨b,bc,bb,by'⟩ := leave B both.2 (fun _ _ h => h.2.2) (by
    intro h
    obtain ⟨z,hz⟩ := (meets _ ((inter_subset_left).trans cw) h).1
    exact sep z (mem_inter.mp hz).2 (mem_inter.mp (mem_inter.mp hz).1).2)
  exact sep b ((uniq hy a ac b bc ay by') ▸ aa) bb

lemma hit_merge (two : Two E U) (hit : Hit E U)
    (hy : y ∈ U) (ne : y ≠ x) (yx : E y x) : Hit (merge E y x) (U.erase y) := by
  intro S su gs T tu gt t
  by_contra none
  obtain ⟨A,as',L,la,gl,ha⟩ := prepare gs yx (fun h => notMem_erase _ _ (su h))
  obtain ⟨B,bt,R,rb,gr,hb⟩ := prepare gt yx (fun h => notMem_erase _ _ (tu h))
  have au := (as'.trans su).trans (erase_subset _ _)
  have bu := (bt.trans tu).trans (erase_subset _ _)
  have lu := la.trans (insert_subset hy au)
  have ru := rb.trans (insert_subset hy bu)
  obtain ⟨z,zl,zr,zt⟩ := hit L lu gl R ru gr t
  have zy : z = y := by
    by_contra n
    exact none ⟨z,as' ((mem_insert.mp (la zl)).resolve_left n),
      bt ((mem_insert.mp (rb zr)).resolve_left n),zt⟩
  subst z
  obtain ⟨xa,pa⟩ := ha zl
  obtain ⟨xb,pb⟩ := hb zr
  have xt : x = t := by
    by_contra h
    exact none ⟨x,as' xa,bt xb,h⟩
  subst t
  have yw := mem_erase.mpr ⟨ne,hy⟩
  have gw : Good E (U.erase x) := by
    refine ⟨⟨y,yw⟩,?_⟩
    intro a ha'
    obtain ⟨b,hb',c,hc,bc,ab,ac⟩ := two a (mem_of_mem_erase ha')
    by_cases bx : b = x
    · subst b
      exact ⟨c,mem_erase.mpr ⟨bc.symm,hc⟩,ac⟩
    exact ⟨b,mem_erase.mpr ⟨bx,hb'⟩,ab⟩
  have meet (C : Finset V) (cw : C ⊆ U.erase x) (gc : Good E C)
      (P Q : Finset V) (pq : P ⊆ insert y Q) (pu : P ⊆ U) (gp : Good E P) :
      (C ∩ Q.erase x).Nonempty := by
    obtain ⟨a,ac,ap,ay⟩ := hit C (cw.trans (erase_subset _ _)) gc P pu gp y
    exact ⟨a,mem_inter.mpr ⟨ac,mem_erase.mpr ⟨(mem_erase.mp (cw ac)).1,
      (mem_insert.mp (pq ap)).resolve_left ay⟩⟩⟩
  have stay (P : Finset V) (pu : P ⊆ U)
      (h : ∀ a ∈ P, ∃ b, (b ∈ P.erase x ∨ b = y) ∧ E a b) :
      ∀ a ∈ P.erase x, ∃ b ∈ U.erase x, E a b ∧ (b ∈ P.erase x ∨ b = y) := by
    intro a ap
    obtain ⟨b,o,e⟩ := h a (mem_of_mem_erase ap)
    refine ⟨b,?_,e,o⟩
    rcases o with bp|rfl
    · exact erase_subset_erase x pu bp
    · exact yw
  refine exits yw gw ?_ (fun C cw gc => ⟨meet C cw gc L A la lu gl,
    meet C cw gc R B rb ru gr⟩) (stay A au pa) (stay B bu pb)
  intro a aa ab
  exact none ⟨a,as' (mem_of_mem_erase aa),bt (mem_of_mem_erase ab),(mem_erase.mp aa).1⟩

theorem impossible (ne : U.Nonempty) (two : Two E U) (hit : Hit E U) : False := by
  classical
  induction U using Finset.strongInductionOn generalizing E with
  | _ U ih =>
    obtain ⟨x,hx,y,hy,yx,n,free⟩ := arc ne two hit
    exact ih _ (erase_ssubset hy) ⟨x,mem_erase.mpr ⟨n.symm,hx⟩⟩
      (contraction two hx n free) (hit_merge two hit hy n yx)

/-- The order-independent positive-set form of the two-cycle theorem. -/
theorem pair (ne : U.Nonempty) (two : Two E U) :
    ∃ S ⊆ U, ∃ T ⊆ U, Good E S ∧ Good E T ∧ ((S : Set V) ∩ ↑T).ncard ≤ 1 := by
  classical
  by_contra fail
  apply impossible ne two
  intro S su gs T tu gt x
  have large : 1 < ((S : Set V) ∩ ↑T).ncard :=
    lt_of_not_ge (fun h => fail ⟨S,su,T,tu,gs,gt,h⟩)
  obtain ⟨a,b,ha,hb,n⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp large
  by_cases ax : a = x
  · subst a
    exact ⟨b,hb.1,hb.2,n.symm⟩
  exact ⟨a,ha.1,ha.2,ax⟩

end TwoPositive

open OMA.S_opg_hoand_reed_conjecture TwoPositive Finset
theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1.H1 := by
  intro V _ _ G _ _ _ degree _ crosses _ _
  classical
  have two : Two G.Adj univ := by
    intro a _
    obtain ⟨b,hb,c,hc,n⟩ := one_lt_card.mp (show 1 <
      (univ.filter fun w => G.Adj a w).card from degree a)
    exact ⟨b,mem_univ _,c,mem_univ _,n,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩
  obtain ⟨S,_,T,_,gs,gt,small⟩ := pair univ_nonempty two
  have pos (P : Finset V) (gp : Good G.Adj P) (a : V) (ap : a ∈ P) :
      1 ≤ (P.filter fun b => G.Adj a b).card := by
    obtain ⟨b,hb,e⟩ := gp.2 a ap
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩⟩
  have large := crosses S T 1 1 gs.1 gt.1 Nat.zero_lt_one Nat.zero_lt_one rfl (pos S gs) (pos T gt)
  exact False.elim (Nat.not_succ_le_self 1 (large.trans small))
