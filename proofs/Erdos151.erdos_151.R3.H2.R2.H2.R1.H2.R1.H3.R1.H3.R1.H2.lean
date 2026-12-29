import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1
-- Credit: @ThatServerGuy
/-! Two obstructions within every triangle cover. -/
/- Repair triangles by peeling a transversal whose successive internal
neighbourhoods are stars or independent sets. -/
namespace Repair151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C B : Finset (Fin n)} {x z : Fin n}

/-- Inside B, removing z from the neighbours of x leaves an independent set.
If z is a neighbour, it must be adjacent to all the others. -/
def Leaf (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (x z : Fin n) : Prop :=
  (∀ a ∈ B, ∀ b ∈ B, G.Adj x a → G.Adj x b → G.Adj a b → a = z ∨ b = z) ∧
    (∀ a ∈ B, G.Adj x a → a ≠ z → G.Adj x z → G.Adj z a)

/-- At x keep the internal edges except xz. Also restore lone edges,
and edges xy paying for maximal triangles xyz. -/
private def takeEdge (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (x z y : Fin n) : Prop :=
  (y ∈ B ∧ y ≠ z) ∨
    (∀ b, G.Adj x b → ¬ G.Adj y b) ∨
    (G.Adj x z ∧ G.Adj y z ∧ ∀ b, G.Adj x b → G.Adj y b → ¬ G.Adj z b)

private lemma separate (leaf : Leaf G B x z) (a b)
    (xa : G.Adj x a) (xb : G.Adj x b) (ta : takeEdge G B x z a)
    (tb : takeEdge G B x z b) (ab : G.Adj a b) : False := by
  rcases ta with ⟨ha,az⟩|alone|⟨xz,az,na⟩
  · rcases tb with ⟨hb,bz⟩|alone|⟨xz,_,nb⟩
    · exact (leaf.1 a ha b hb xa xb ab).elim az bz
    · exact alone a xa ab.symm
    exact nb a xa ab.symm (leaf.2 a ha xa az xz)
  · exact alone b xb ab
  rcases tb with ⟨hb,bz⟩|alone|⟨_,bz,_⟩
  · exact na b xb ab (leaf.2 b hb xb bz xz)
  · exact alone a xa ab.symm
  exact na b xb ab bz.symm

private lemma misses {t : Finset (Fin n)} (cl : G.IsBigMaximalClique t) (b) :
    ∃ a ∈ t, ¬ G.Adj b a := by
  by_contra! all
  have bigger : G.IsClique ((insert b t : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    exact cl.1.1.insert fun y hy _ => all y hy
  exact G.irrefl (all b (cl.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))

/-- If at most one member of the demand lies outside B, at least one
of the restored spokes hits it. -/
private lemma starHit (B : Finset (Fin n)) (z) {t : Finset (Fin n)}
    (cl : G.IsBigMaximalClique t) (xt : x ∈ t)
    (few : ∀ a ∈ t, a ∉ B → ∀ b ∈ t, b ∉ B → a = b) :
    ∃ a ∈ t, G.Adj x a ∧ takeEdge G B x z a := by
  by_contra! none
  have inside (a) (ha : a ∈ t) (ax : a ≠ x) (ab : a ∈ B) : a = z := by
    by_contra ne
    exact none a ha (cl.1.1 xt ha ax.symm) (.inl ⟨ab,ne⟩)
  have any (a) (ha : a ∈ t) (ax : a ≠ x) : ∃ b ∈ t, b ≠ x ∧ b ≠ a := by
    by_contra empty
    apply none a ha (cl.1.1 xt ha ax.symm)
    refine .inr (.inl ?_)
    intro w xw aw
    obtain ⟨b,hb,wb⟩ := misses cl w
    exact empty ⟨b,hb,fun e => wb (e.symm ▸ xw.symm),fun e => wb (e.symm ▸ aw.symm)⟩
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp cl.2
  have init : ∃ a ∈ t, a ≠ x := by
    by_cases px : p = x
    · exact ⟨q,hq,fun h => pq (px.trans h.symm)⟩
    exact ⟨p,hp,px⟩
  obtain ⟨a,ha,ax⟩ := init
  obtain ⟨b,hb,bx,ba⟩ := any a ha ax
  have outside : ∃ c ∈ t, c ≠ x ∧ c ∉ B := by
    by_cases h : a ∈ B
    · exact ⟨b,hb,bx,fun m => ba ((inside b hb bx m).trans (inside a ha ax h).symm)⟩
    exact ⟨a,ha,ax,h⟩
  obtain ⟨c,hc,cx,cb⟩ := outside
  obtain ⟨d,hd,dx,dc⟩ := any c hc cx
  have db : d ∈ B := by_contra fun h => dc (few d hd h c hc cb)
  have dz := inside d hd dx db
  subst d
  apply none c hc (cl.1.1 xt hc cx.symm)
  refine .inr (.inr ⟨cl.1.1 xt hd dx.symm,cl.1.1 hc hd dc.symm,?_⟩)
  intro w xw cw zw
  obtain ⟨y,hy,wy⟩ := misses cl w
  have yx : y ≠ x := fun e => wy (e.symm ▸ xw.symm)
  by_cases yb : y ∈ B
  · exact wy ((inside y hy yx yb).symm ▸ zw.symm)
  exact wy ((few y hy yb c hc cb).symm ▸ cw.symm)

/-- A solution on B and the exterior. Exterior edges always stay positive. -/
def Partial (G : SimpleGraph (Fin n)) (C B : Finset (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    (∀ a ∉ C, ∀ b ∉ C, G.Adj a b → F.Adj a b) ∧
    ∀ t, G.IsBigMaximalClique t → (∀ a ∈ t, a ∈ C → a ∈ B) →
      ∃ a ∈ t, ∃ b ∈ t, F.Adj a b

def Outside (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ a ∉ C, ∀ b ∉ C, ∀ c ∉ C, G.Adj a b → G.Adj a c → G.Adj b c → False

lemma start (out : Outside G C) : Partial G C ∅ := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∧ a ∉ C ∧ b ∉ C
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩
  }
  refine ⟨F,fun _ _ h => h.1,?_,fun _ ha _ hb ab => ⟨ab,ha,hb⟩,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact out a ab.2.1 b ab.2.2 c ac.2.2 ab.1 ac.1 bc.1
  intro t cl within
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp cl.2
  exact ⟨a,ha,b,hb,cl.1.1 ha hb ne,fun m => notMem_empty a (within a ha m),
    fun m => notMem_empty b (within b hb m)⟩

-- The star insertion uses the pattern of @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
lemma restore (sub : B ⊆ C) (hx : x ∈ B) (leaf : Leaf G B x z)
    (old : Partial G C (B.erase x)) : Partial G C B := by
  obtain ⟨R,le,tf,ext,hit⟩ := old
  let W := fun a => G.Adj x a ∧ takeEdge G B x z a
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => (a ≠ x ∧ b ≠ x ∧ R.Adj a b) ∨ (a = x ∧ W b) ∨ (b = x ∧ W a)
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl ⟨e.2.1,e.1,e.2.2.symm⟩)
      fun e => Or.inr e.symm⟩
    loopless := ⟨by
      intro a h
      rcases h with e|⟨rfl,w⟩|⟨rfl,w⟩
      · exact R.irrefl e.2.2
      · exact G.irrefl w.1
      exact G.irrefl w.1⟩
  }
  have incl : F ≤ G := by
    intro a b h
    rcases h with e|⟨rfl,w⟩|⟨rfl,w⟩
    · exact le e.2.2
    · exact w.1
    exact w.1.symm
  have spoke (a) (h : F.Adj x a) : W a := by
    rcases h with e|e|⟨rfl,e⟩
    · exact (e.1 rfl).elim
    · exact e.2
    exact e
  have avoid {a b} (xa : F.Adj x a) (xb : F.Adj x b) (ab : F.Adj a b) : False :=
    separate leaf a b (incl xa) (incl xb) (spoke a xa).2 (spoke b xb).2 (incl ab)
  have before {a b} (ax : a ≠ x) (bx : b ≠ x) (ab : F.Adj a b) : R.Adj a b :=
    (ab.resolve_right (fun h => h.elim (fun e => ax e.1) (fun e => bx e.1))).2.2
  have outside (a) (ha : a ∉ C) (b) (hb : b ∉ C) (ab : G.Adj a b) : F.Adj a b :=
    Or.inl ⟨fun h => ha (h.symm ▸ sub hx),fun h => hb (h.symm ▸ sub hx),ext a ha b hb ab⟩
  refine ⟨F,incl,?_,outside,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ax : a = x
    · subst a; exact avoid ab ac bc
    by_cases bx : b = x
    · subst b; exact avoid ab.symm bc ac
    by_cases cx : c = x
    · subst c; exact avoid ac.symm bc.symm ab
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨before ax bx ab,before ax cx ac,before bx cx bc⟩)
  intro t cl within
  by_cases xt : x ∈ t
  · by_contra miss
    have few (a) (ha : a ∈ t) (ab : a ∉ B) (b) (hb : b ∈ t) (bb : b ∉ B) : a = b := by
      by_contra ne
      exact miss ⟨a,ha,b,hb,outside a (fun h => ab (within a ha h))
        b (fun h => bb (within b hb h)) (cl.1.1 ha hb ne)⟩
    obtain ⟨a,ha,xa,ta⟩ := starHit B z cl xt few
    exact miss ⟨x,xt,a,ha,Or.inr (Or.inl ⟨rfl,xa,ta⟩)⟩
  have ne (a) (ha : a ∈ t) : a ≠ x := fun h => xt (h ▸ ha)
  obtain ⟨a,ha,b,hb,ab⟩ := hit t cl (fun y hy cy =>
    mem_erase.mpr ⟨ne y hy,within y hy cy⟩)
  exact ⟨a,ha,b,hb,Or.inl ⟨ne a ha,ne b hb,ab⟩⟩

lemma sparseLeaf (few : (B.filter (G.Adj x)).card ≤ 2) : ∃ z, Leaf G B x z := by
  let N := B.filter (G.Adj x)
  by_cases has : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := has
    have eq : N = {a,b} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
        (by rw [card_pair ab.ne]; exact few)
    have one (y) (hy : y ∈ B) (xy : G.Adj x y) : y = a ∨ y = b := by
      have h : y ∈ N := mem_filter.mpr ⟨hy,xy⟩
      simpa [eq] using h
    refine ⟨a,?_,?_⟩
    · intro u hu v hv xu xv uv
      by_cases ua : u = a
      · exact .inl ua
      exact .inr ((one v hv xv).resolve_right fun vb =>
        uv.ne (((one u hu xu).resolve_left ua).trans vb.symm))
    intro u hu xu ua _
    exact ((one u hu xu).resolve_left ua).symm ▸ ab
  refine ⟨x,?_,fun _ _ _ _ h => (G.irrefl h).elim⟩
  exact fun a ha b hb xa xb ab =>
    (has ⟨a,mem_filter.mpr ⟨ha,xa⟩,b,mem_filter.mpr ⟨hb,xb⟩,ab⟩).elim


/-- A directed star forest of deleted internal edges, represented by the
idempotent map sending every leaf to its centre. -/
structure Plan (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  closed : ∀ x ∈ B, f x ∈ B
  idem : ∀ x ∈ B, f (f x) = f x
  mixed : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj a b → G.Adj a c → G.Adj b c →
    f a = b ∨ f b = a ∨ f a = c ∨ f c = a ∨ f b = c ∨ f c = b
  pair : ∀ a ∈ B, ∀ b ∈ B, G.Adj a b → G.Adj a (f a) → G.Adj b (f b) →
    G.Adj a (f b) ∨ G.Adj b (f a)

private def lone (G : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  ∀ c, G.Adj a c → ¬G.Adj b c
private def pay (G : SimpleGraph (Fin n)) (f : Fin n → Fin n) (a b : Fin n) : Prop :=
  G.Adj a (f a) ∧ G.Adj b (f a) ∧ ∀ c, G.Adj a c → G.Adj b c → ¬ G.Adj (f a) c

lemma payPlan (out : Outside G C) (sub : B ⊆ C) (f : Fin n → Fin n)
    (h : Plan G B f) : Partial G C B := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∧ (lone G a b ∨ (a ∉ C ∧ b ∉ C) ∨
      (a ∈ B ∧ b ∈ B ∧ f a ≠ b ∧ f b ≠ a) ∨
      (a ∈ B ∧ b ∉ C ∧ pay G f a b) ∨ (b ∈ B ∧ a ∉ C ∧ pay G f b a))
    symm := ⟨by
      rintro a b ⟨ab,e|e|⟨i,j,k,l⟩|e⟩
      · exact ⟨ab.symm,.inl (fun c bc ac => e c ac bc)⟩
      · exact ⟨ab.symm,.inr (.inl e.symm)⟩
      · exact ⟨ab.symm,.inr (.inr (.inl ⟨j,i,l,k⟩))⟩
      exact ⟨ab.symm,.inr (.inr (.inr e.symm))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩
  }
  have strip {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
      (ha : a ∈ B) (hb : b ∈ B) : f a ≠ b ∧ f b ≠ a := by
    rcases ab.2 with e|e|e|e|e
    · exact (e c ac.1 bc.1).elim
    · exact (e.1 (sub ha)).elim
    · exact e.2.2
    · exact (e.2.1 (sub hb)).elim
    exact (e.2.1 (sub ha)).elim
  have outsideEdge {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
      (ha : a ∈ B) (hb : b ∉ B) : pay G f a b := by
    rcases ab.2 with e|e|e|e|e
    · exact (e c ac.1 bc.1).elim
    · exact (e.1 (sub ha)).elim
    · exact (hb e.2.1).elim
    · exact e.2.2
    exact (hb e.1).elim
  have cross {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
      (ha : a ∈ B) (hb : b ∉ B) : False := by
    have p := outsideEdge ab ac bc ha hb
    by_cases hc : c ∈ B
    · have q := outsideEdge bc.symm ac.symm ab.symm hc hb
      rcases h.pair a ha c hc ac.1 p.1 q.1 with e|e
      · exact q.2.2 a ac.1.symm ab.1.symm e.symm
      exact p.2.2 c ac.1 bc.1 e.symm
    have q := outsideEdge ac ab bc.symm ha hc
    exact p.2.2 c ac.1 bc.1 q.2.1.symm
  have inside {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
      (ha : a ∈ B) : False := by
    by_cases hb : b ∈ B
    · by_cases hc : c ∈ B
      · obtain ⟨p,q⟩ := strip ab ac bc ha hb
        obtain ⟨r,s⟩ := strip ac ab bc.symm ha hc
        obtain ⟨u,v⟩ := strip bc ab.symm ac.symm hb hc
        exact (h.mixed a ha b hb c hc ab.1 ac.1 bc.1).elim p fun e =>
          e.elim q fun e => e.elim r fun e => e.elim s fun e => e.elim u v
      exact cross ac ab bc.symm ha hc
    exact cross ab ac bc ha hb
  have ext {a b c} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
      (ha : a ∉ B) (hb : b ∉ B) : a ∉ C ∧ b ∉ C := by
    rcases ab.2 with e|e|e|e|e
    · exact (e c ac.1 bc.1).elim
    · exact e
    · exact (ha e.1).elim
    · exact (ha e.1).elim
    exact (hb e.1).elim
  refine ⟨F,fun _ _ h => h.1,?_,fun _ ha _ hb ab => ⟨ab,.inr (.inl ⟨ha,hb⟩)⟩,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    obtain ⟨ha,hb⟩ := ext ab ac bc (inside ab ac bc) (inside ab.symm bc ac)
    have hc := (ext ac ab bc.symm (inside ab ac bc) (inside ac.symm bc.symm ab)).2
    exact out a ha b hb c hc ab.1 ac.1 bc.1
  intro t cl within
  by_contra! none
  have few (a) (ha : a ∈ t) (na : a ∉ B) (b) (hb : b ∈ t) (nb : b ∉ B) : a = b :=
    by_contra fun e => none a ha b hb
      ⟨cl.1.1 ha hb e,.inr (.inl ⟨fun i => na (within _ ha i),fun i => nb (within _ hb i)⟩)⟩
  have found : ∃ x ∈ t, x ∈ B := by
    by_contra! no
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp cl.2
    exact ne (few a ha (no a ha) b hb (no b hb))
  have best : ∃ x ∈ t, x ∈ B ∧ ∀ a ∈ t, a ∈ B → a ≠ x → f a ≠ x := by
    by_cases e : ∃ x ∈ t, x ∈ B ∧ f x ≠ x
    · obtain ⟨x,xt,hx,nx⟩ := e
      refine ⟨x,xt,hx,fun a _ ha _ ax => nx ?_⟩
      rw [← ax,h.idem _ ha]
    obtain ⟨x,xt,hx⟩ := found
    exact ⟨x,xt,hx,fun a at' ha ne ax => e ⟨a,at',ha,fun k => ne (k.symm.trans ax)⟩⟩
  obtain ⟨x,xt,hx,nx⟩ := best
  obtain ⟨a,ha,xa,e⟩ := starHit B (f x) cl xt few
  apply none x xt a ha
  refine ⟨xa,?_⟩
  rcases e with ⟨i,n⟩|e|e
  · exact .inr (.inr (.inl ⟨hx,i,n.symm,nx a ha i xa.ne.symm⟩))
  · exact .inl e
  by_cases i : a ∈ C
  · exact .inr (.inr (.inl ⟨hx,within _ ha i,e.2.1.ne.symm,nx a ha (within _ ha i) xa.ne.symm⟩))
  exact .inr (.inr (.inr (.inl ⟨hx,i,e⟩)))

/-- Any counterexample yields a nonempty internal core with no removable vertex.
Only the existence of a graph hitting the demands is used. -/
theorem residual (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (out : Outside G C)
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ B ⊆ C, B.Nonempty ∧ (∀ f, ¬Plan G B f) ∧
      ∀ x ∈ B, 3 ≤ (B.filter (G.Adj x)).card ∧ ∀ z, ¬ Leaf G B x z := by
  let U := C.powerset.filter fun B => ¬ Partial G C B
  have h : C ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    rintro ⟨F,le,tf,_,hit⟩
    exact bad ⟨F,le,tf,fun t ht => hit t ht (fun _ _ h => h)⟩
  obtain ⟨B,hB,minimal⟩ := exists_min_image U Finset.card ⟨C,h⟩
  obtain ⟨bc,fail⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp bc
  have ne : B.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at fail
    exact fail (start out)
  refine ⟨B,sub,ne,fun f h => fail (payPlan out sub f h),?_⟩
  intro x hx
  have old : Partial G C (B.erase x) := by
    by_contra no
    have le := minimal (B.erase x)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),no⟩)
    exact (card_erase_lt_of_mem hx).not_ge le
  have no (z) (leaf : Leaf G B x z) := fail (restore sub hx leaf old)
  refine ⟨?_,no⟩
  by_contra! few
  obtain ⟨z,leaf⟩ := sparseLeaf (show (B.filter (G.Adj x)).card ≤ 2 by omega)
  exact no z leaf

theorem hitting (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (out : Outside G C)
    (peel : ∀ B ⊆ C, B.Nonempty → ∃ x ∈ B, ∃ z, Leaf G B x z) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
  by_contra bad
  obtain ⟨B,sub,ne,_,core⟩ := residual G C out bad
  obtain ⟨x,hx,z,good⟩ := peel B sub ne
  exact (core x hx).2 z good

theorem twoDegenerate (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (out : ∀ a ∉ C, ∀ b ∉ C, ∀ c ∉ C, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (few : ∀ B ⊆ C, B.Nonempty → ∃ x ∈ B, (B.filter (G.Adj x)).card ≤ 2) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have peel (B) (bc : B ⊆ C) (ne : B.Nonempty) : ∃ x ∈ B, ∃ z, Leaf G B x z := by
    obtain ⟨x,hx,lo⟩ := few B bc ne
    exact ⟨x,hx,sparseLeaf lo⟩
  obtain ⟨F,_,tf,hit⟩ := hitting G C out peel
  exact OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G F tf hit

end Repair151

/- Subcubic cores of triangle transversals. -/
namespace Repair151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)} {x y z : Fin n}

noncomputable def groupAt (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  insert x ((B.filter (G.Adj x)).filter fun y => ∃ z ∈ B, G.Adj x z ∧ G.Adj y z)

lemma in_group : y ∈ groupAt G B x ↔
    y = x ∨ (y ∈ B ∧ G.Adj x y) ∧ ∃ z ∈ B, G.Adj x z ∧ G.Adj y z := by
  simp only [groupAt,mem_insert,mem_filter]

lemma gself : x ∈ groupAt G B x := in_group.mpr (.inl rfl)

lemma gsub (hx : x ∈ B) : groupAt G B x ⊆ B := by
  intro y h
  rcases in_group.mp h with rfl|h
  · exact hx
  exact h.1.1

lemma gsymm (hx : x ∈ B) (h : y ∈ groupAt G B x) : x ∈ groupAt G B y := by
  rcases in_group.mp h with rfl|⟨⟨_,xy⟩,z,hz,xz,yz⟩
  · exact gself
  exact in_group.mpr (.inr ⟨⟨hx,xy.symm⟩,z,hz,yz,xz⟩)

structure NoPeel (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop where
  low : ∀ x ∈ B, (B.filter (G.Adj x)).card ≤ 3
  bad : ∀ x ∈ B, ∀ z, ¬Leaf G B x z

lemma NoPeel.three (p : NoPeel G B) (hx : x ∈ B) : 3 ≤ (groupAt G B x).card := by
  have any : ∃ y ∈ B, ∃ z ∈ B, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
    by_contra h
    exact p.bad x hx x ⟨fun a ha b hb xa xb ab => (h ⟨a,ha,b,hb,xa,xb,ab⟩).elim,
      fun _ _ _ _ xx => (G.irrefl xx).elim⟩
  obtain ⟨a,ha,b,hb,xa,xb,ab⟩ := any
  have i : a ∈ groupAt G B x := in_group.mpr (.inr ⟨⟨ha,xa⟩,b,hb,xb,ab⟩)
  have j : b ∈ groupAt G B x := in_group.mpr (.inr ⟨⟨hb,xb⟩,a,ha,xa,ab.symm⟩)
  have s : ({x,a,b} : Finset _) ⊆ groupAt G B x :=
    insert_subset gself (insert_subset i (singleton_subset_iff.mpr j))
  simpa only [card_insert_of_notMem (show x ∉ ({a,b} : Finset _) by simp [xa.ne,xb.ne]),
    card_pair ab.ne] using card_le_card s

lemma NoPeel.clique (p : NoPeel G B) (hx : x ∈ B) :
    G.IsClique (groupAt G B x : Set (Fin n)) := by
  intro a ha c hc ac
  change a ∈ groupAt G B x at ha
  change c ∈ groupAt G B x at hc
  rcases in_group.mp ha with rfl|⟨⟨ia,xa⟩,b,ib,xb,ab⟩
  · exact ((in_group.mp hc).resolve_left ac.symm).1.2
  rcases in_group.mp hc with rfl|⟨⟨ic,xc⟩,d,id,xd,cd⟩
  · exact xa.symm
  by_contra no
  have cb : c ≠ b := fun h => no (h.symm ▸ ab)
  have N : B.filter (G.Adj x) = {a,c,b} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le
      (insert_subset (mem_filter.mpr ⟨ia,xa⟩) (insert_subset (mem_filter.mpr ⟨ic,xc⟩)
       (singleton_subset_iff.mpr (mem_filter.mpr ⟨ib,xb⟩)))) ?_
    rw [card_insert_of_notMem (show a ∉ ({c,b} : Finset _) by simp [ac,ab.ne]),
      card_pair cb]
    exact p.low x hx
  have part (u) (hu : u ∈ B) (xu : G.Adj x u) : u = a ∨ u = c ∨ u = b := by
    have m : u ∈ B.filter (G.Adj x) := mem_filter.mpr ⟨hu,xu⟩
    simpa [N] using m
  have db := ((part d id xd).resolve_left fun h => no (h ▸ cd.symm)).resolve_left cd.ne.symm
  subst d
  apply p.bad x hx b
  constructor
  · intro u hu v hv xu xv uv
    by_contra! e
    have ua := (part u hu xu).resolve_right (fun h => e.1 (h.resolve_left (by
      intro uc
      rcases part v hv xv with va|vc|vb
      · exact no (by rw [← va,← uc]; exact uv.symm)
      · exact uv.ne (uc.trans vc.symm)
      exact e.2 vb)))
    subst a
    rcases part v hv xv with vu|vc|vb
    · exact uv.ne vu.symm
    · exact no (vc ▸ uv)
    exact e.2 vb
  intro u hu xu ub _
  rcases part u hu xu with rfl|rfl|h
  · exact ab.symm
  · exact cd.symm
  exact (ub h).elim

lemma NoPeel.geq (p : NoPeel G B) (hx : x ∈ B) (hy : y ∈ groupAt G B x) :
    groupAt G B y = groupAt G B x := by
  have inc (a b) (ha : a ∈ B) (hb : b ∈ groupAt G B a) :
      groupAt G B a ⊆ groupAt G B b := by
    intro c hc
    by_cases ba : b = a
    · exact ba.symm ▸ hc
    by_cases ca : c = a
    · exact ca.symm ▸ gsymm ha hb
    by_cases cb : c = b
    · exact in_group.mpr (.inl cb)
    exact in_group.mpr (.inr ⟨⟨gsub ha hc,p.clique ha hb hc (Ne.symm cb)⟩,a,ha,
      p.clique ha hb gself ba,p.clique ha hc gself ca⟩)
  exact Subset.antisymm (inc y x (gsub hx hy) (gsymm hx hy)) (inc x y hx hy)

noncomputable def key (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (x : Fin n) :=
  insert x ((B.filter (G.Adj x)) \ groupAt G B x)

lemma NoPeel.bounds (p : NoPeel G B) (hx : x ∈ B) :
    (groupAt G B x).card + (key G B x).card ≤ 5 := by
  let S := insert x (B.filter (G.Adj x))
  have inc : groupAt G B x ⊆ S := by
    intro a h
    rcases in_group.mp h with rfl|⟨e,_⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_filter.mpr e)
  have inc2 : key G B x ⊆ insert x (S \ groupAt G B x) := by
    intro a h
    rcases mem_insert.mp h with rfl|e
    · exact mem_insert_self _ _
    obtain ⟨i,j⟩ := mem_sdiff.mp e
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_of_mem i,j⟩)
  have le := (card_le_card inc2).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset inc] at le
  have le2 : S.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (p.low _ hx))
  have := card_le_card inc
  omega

lemma NoPeel.cross (p : NoPeel G B) (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y)
    (diff : groupAt G B x ≠ groupAt G B y) :
    key G B x = key G B y ∧ (groupAt G B x).card = 3 := by
  have one (a b) (ha : a ∈ B) (hb : b ∈ B) (ab : G.Adj a b)
      (ne : groupAt G B a ≠ groupAt G B b) :
      key G B a = {a,b} ∧ (groupAt G B a).card = 3 := by
    have i : b ∈ key G B a := mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hb,ab⟩,fun h => ne (p.geq ha h).symm⟩)
    have sub : ({a,b} : Finset _) ⊆ key G B a :=
      insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr i)
    have s := p.three ha
    have t := p.bounds ha
    have le := card_le_card sub
    rw [card_pair ab.ne] at le
    exact ⟨(eq_of_subset_of_card_le sub (by rw [card_pair ab.ne]; omega)).symm,by omega⟩
  obtain ⟨e,u⟩ := one x y hx hy xy diff
  have f := (one y x hy hx xy.symm (Ne.symm diff)).1
  exact ⟨by rw [e,f,pair_comm],u⟩

lemma NoPeel.reps (p : NoPeel G B) :
    ∃ r : Fin n → Fin n, (∀ x ∈ B, r x ∈ groupAt G B x) ∧
      (∀ x ∈ B, ∀ y ∈ B, groupAt G B x = groupAt G B y → r x = r y) ∧
      (∀ x ∈ B, ∀ y ∈ B, r x = x → r y = y → G.Adj x y →
        groupAt G B x = groupAt G B y) := by
  let D := B.image (groupAt G B)
  let K := fun P : D => (P.val.image (key G B))
  have base (i : D) : ∃ x ∈ B, groupAt G B x = i.val := mem_image.mp i.property
  have cover (i : D) : i.val ⊆ B := by
    obtain ⟨x,hx,h⟩ := base i
    rw [← h]
    exact gsub hx
  have identify (i : D) (a) (ha : a ∈ i.val) : groupAt G B a = i.val := by
    obtain ⟨x,hx,h⟩ := base i
    exact (p.geq hx (h.symm ▸ ha)).trans h
  have hall (s : Finset D) : s.card ≤ (s.biUnion K).card := by
    let A := fun i : D => i.val
    let U := s.biUnion K
    have dis : (s : Set D).PairwiseDisjoint A := by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact ne (Subtype.ext ((identify i a ha).symm.trans (identify j a hb)))
    have lower : s.card * 3 ≤ (s.biUnion A).card := by
      rw [card_biUnion dis]
      have eq : s.card * 3 = ∑ _ ∈ s, 3 := by simp
      rw [eq]
      apply sum_le_sum
      intro i _
      obtain ⟨x,hx,h⟩ := base i
      change 3 ≤ i.val.card
      rw [← h]
      exact p.three hx
    have inc : s.biUnion A ⊆ U.biUnion id := by
      intro a h
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨key G B a,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ ha⟩,
        mem_insert_self _ _⟩
    have upper : (U.biUnion id).card ≤ U.card * 2 := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ U, 2 := by
          apply sum_le_sum
          intro k hk
          obtain ⟨i,_,h⟩ := mem_biUnion.mp hk
          obtain ⟨a,ha,rfl⟩ := mem_image.mp h
          have u := p.bounds (cover i ha)
          have v := p.three (cover i ha)
          change (key G B a).card ≤ 2
          omega
        _ = _ := by simp
    have := lower.trans ((card_le_card inc).trans upper)
    change s.card ≤ U.card
    omega
  obtain ⟨w,inj,hw⟩ := (all_card_le_biUnion_card_iff_exists_injective K).mp hall
  have pick (i : D) : ∃ a ∈ i.val, key G B a = w i := mem_image.mp (hw i)
  choose v hv eq using pick
  let ref := fun x (hx : x ∈ B) => (⟨groupAt G B x,mem_image_of_mem _ hx⟩ : D)
  let r := fun x => if hx : x ∈ B then v (ref x hx) else x
  have ev (x) (hx : x ∈ B) : r x = v (ref x hx) := dif_pos hx
  refine ⟨r,fun x hx => by rw [ev x hx]; exact hv _,?_,?_⟩
  · intro x hx y hy e
    rw [ev x hx,ev y hy]
    exact congrArg v (Subtype.ext e)
  intro x hx y hy rx ry xy
  by_contra diff
  have same := (p.cross hx hy xy diff).1
  have eqv (a) (ha : a ∈ B) (ra : r a = a) : w (ref a ha) = key G B a :=
    (eq _).symm.trans (congrArg _ ((ev a ha).symm.trans ra))
  exact diff (congrArg Subtype.val (inj ((eqv _ hx rx).trans
    (same.trans (eqv _ hy ry).symm))))

private def Pairs (A : Finset (Fin n)) (r : Fin n) (f : Fin n → Fin n) : Prop :=
  (∀ a ∈ A, f a ∈ A) ∧ (∀ a ∈ A, f (f a) = f a) ∧
  (A.card = 3 → ∀ a ∈ A, f a ≠ a → a = r) ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    f a = b ∨ f b = a ∨ f a = c ∨ f c = a ∨ f b = c ∨ f c = b

private lemma pair_exists (A : Finset (Fin n)) (r : Fin n) (hr : r ∈ A)
    (lo : 3 ≤ A.card) (hi : A.card ≤ 4) : ∃ f, Pairs A r f := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.erase r).card by
    rw [card_erase_of_mem hr]; omega)
  let L := (A.erase r).erase z
  have size : L.card + 2 = A.card := by
    dsimp [L]
    rw [card_erase_of_mem hz,card_erase_of_mem hr]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < L.card by omega)
  let f := fun a => if a ∈ L then w else z
  have nz : z ∉ L := notMem_erase _ _
  have wz : w ∈ A := mem_of_mem_erase (mem_of_mem_erase hw)
  have az : z ∈ A := mem_of_mem_erase hz
  have split (a) (ha : a ∈ A) (n : a ∉ L) : a = r ∨ a = z := by
    by_contra! no
    exact n (mem_erase.mpr ⟨no.2,mem_erase.mpr ⟨no.1,ha⟩⟩)
  have close (a) (_ : a ∈ A) : f a ∈ A := by
    unfold f
    split
    · exact wz
    exact az
  have idem (a) (_ : a ∈ A) : f (f a) = f a := by
    by_cases h : a ∈ L <;> simp [f,h,hw,nz]
  have pick (a) (ha : a ∈ A) (b) (hb : b ∈ A) (ne : a ≠ b)
      (eq : a ∈ L ↔ b ∈ L) : f a = b ∨ f b = a := by
    by_cases i : a ∈ L
    · have j := eq.mp i
      have one : (L.erase w).card ≤ 1 := by rw [card_erase_of_mem hw]; omega
      by_cases e : a = w
      · exact .inr (by simp [f,j,e])
      have bw : b = w := by_contra fun k => ne
        (card_le_one.mp one _ (mem_erase.mpr ⟨e,i⟩) _ (mem_erase.mpr ⟨k,j⟩))
      exact .inl (by simp [f,i,bw])
    have j := mt eq.mpr i
    rcases split a ha i with e|e
    · have bz := (split b hb j).resolve_left fun h => ne (e.trans h.symm)
      exact .inl (by simp [f,i,bz])
    exact .inr (by simp [f,j,e])
  refine ⟨f,close,idem,?_,?_⟩
  · intro h a ha na
    by_cases i : a ∈ L
    · have aw := card_le_one.mp (show L.card ≤ 1 by omega) _ i _ hw
      exact (na (by simp [f,aw,hw])).elim
    exact (split a ha i).resolve_right fun e => na (by simp [f,e,nz])
  intro a ha b hb c hc ab ac bc
  by_cases u : a ∈ L ↔ b ∈ L
  · exact (pick a ha b hb ab u).imp_right (fun e => .inl e)
  by_cases v : a ∈ L ↔ c ∈ L
  · exact .inr (.inr ((pick a ha c hc ac v).imp_right (fun e => .inl e)))
  exact .inr (.inr (.inr (.inr (pick b hb c hc bc (by tauto)))))

lemma NoPeel.plan (p : NoPeel G B) : ∃ f, Plan G B f := by
  obtain ⟨r,hr,const,ind⟩ := p.reps
  have exe (A : Finset (Fin n)) (x : Fin n) :
      ∃ f, Pairs A x f ∨ ¬(x ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4) := by
    by_cases cond : x ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4
    · obtain ⟨f,h⟩ := pair_exists A x cond.1 cond.2.1 cond.2.2
      exact ⟨f,.inl h⟩
    exact ⟨id,.inr cond⟩
  choose pair hp using exe
  let j := fun a => pair (groupAt G B a) (r a)
  let f := fun a => j a a
  have ok (a) (ha : a ∈ B) : Pairs (groupAt G B a) (r a) (j a) := by
    have sk := p.bounds ha
    have pk : 0 < (key G B a).card := card_pos.mpr ⟨a,mem_insert_self _ _⟩
    exact (hp _ _).resolve_right (fun h => h ⟨hr _ ha,p.three ha,by omega⟩)
  have loc (a) (ha : a ∈ B) (b) (hb : b ∈ groupAt G B a) : f b = j a b := by
    have eq := p.geq ha hb
    have rr := const _ (gsub ha hb) _ ha eq
    simp only [f,j,eq,rr]
  have lands (a) (ha : a ∈ B) : f a ∈ groupAt G B a :=
    (ok a ha).1 _ gself
  have fix (a) (ha : a ∈ B) : f (f a) = f a := by
    rw [loc a ha _ (lands _ ha)]
    exact (ok a ha).2.1 _ gself
  refine ⟨f,fun a ha => gsub ha (lands a ha),fix,?_,?_⟩
  · intro a ha b hb c hc ab ac bc
    have i : b ∈ groupAt G B a := in_group.mpr (.inr ⟨⟨hb,ab⟩,c,hc,ac,bc⟩)
    have k : c ∈ groupAt G B a := in_group.mpr (.inr ⟨⟨hc,ac⟩,b,hb,ab,bc.symm⟩)
    rw [loc a ha b i,loc a ha c k]
    exact (ok a ha).2.2.2 _ gself _ i _ k ab.ne ac.ne bc.ne
  intro a ha b hb ab aa bb
  have eq : groupAt G B a = groupAt G B b := by
    by_contra diff
    have ar := (ok a ha).2.2.1 (p.cross ha hb ab diff).2 _ gself aa.ne.symm
    have br := (ok b hb).2.2.1 (p.cross hb ha ab.symm (Ne.symm diff)).2 _ gself bb.ne.symm
    exact diff (ind _ ha _ hb ar.symm br.symm ab)
  have ne : a ≠ f b := fun e => aa.ne (e.trans ((fix b hb).symm.trans (congrArg f e.symm)))
  exact .inl (p.clique ha gself (eq.symm ▸ lands b hb) ne)

theorem subcubic (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (out : ∀ a ∉ C, ∀ b ∉ C, ∀ c ∉ C, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (low : ∀ x ∈ C, (C.filter (G.Adj x)).card ≤ 3) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra fail
  have bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,tf,hit⟩
    exact fail (OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G F tf hit)
  obtain ⟨B,sub,_,no,stuck⟩ := residual G C out bad
  have p : NoPeel G B :=
    ⟨fun x hx => (card_le_card (filter_subset_filter _ sub)).trans (low x (sub hx)),
      fun x hx => (stuck x hx).2⟩
  obtain ⟨f,hf⟩ := p.plan
  exact no f hf
end Repair151

/- Triangle transversals with small K4-free cores. -/
namespace Repair151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {B Y : Finset (Fin n)} {x z : Fin n}

/-- Two centres. The first sees all ordinary vertices, the second sees any subset.
Each triangle at the first must be hit by a red vertex, and each triangle at the
second by a blue vertex. -/
lemma twoCentres (hx : x ∈ B) (hz : z ∈ B) (xz : ¬G.Adj x z)
    (cover : ∀ a ∈ B, a ≠ x → a ≠ z → G.Adj x a)
    (tri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj x a → G.Adj x b → G.Adj x c →
      G.Adj a b → G.Adj a c → G.Adj b c → False)
    (red : Fin n → Prop)
    (seen : ∀ a ∈ B, ∀ b ∈ B, G.Adj x a → G.Adj x b → G.Adj a b →
      (red a ∨ red b) ∧ (G.Adj z a → G.Adj z b → ¬red a ∨ ¬red b)) :
    ∃ f, Plan G B f := by
  let f := fun a => if a = x then x else if a = z then z else if red a then x else z
  have fx : f x = x := by simp [f]
  have fz : f z = z := by simp [f]; exact Eq.symm
  have range (a) : f a = x ∨ f a = z := by unfold f; split_ifs <;> simp
  have see (a) (ha : a ∈ B) (aa : G.Adj a (f a)) : G.Adj x a :=
    cover a ha (by rintro rfl; exact aa.ne fx.symm) (by rintro rfl; exact aa.ne fz.symm)
  have mark (a) (xa : G.Adj x a) : f a = if red a then x else z := by
    have az : a ≠ z := fun e => xz (e ▸ xa)
    simp [f,xa.ne.symm,az]
  have paid (r) (a) (ha : a ∈ B) (b) (hb : b ∈ B) (ra : G.Adj r a)
      (rb : G.Adj r b) (ab : G.Adj a b) (centre : r = x ∨ r = z) :
      f a = r ∨ f b = r := by
    rcases centre with rfl|rfl
    · rw [mark a ra,mark b rb]
      rcases (seen a ha b hb ra rb ab).1 with h|h
      · exact .inl (if_pos h)
      exact .inr (if_pos h)
    have xa := cover a ha (fun e => xz (e ▸ ra.symm)) ra.ne.symm
    have xb := cover b hb (fun e => xz (e ▸ rb.symm)) rb.ne.symm
    rw [mark a xa,mark b xb]
    rcases (seen a ha b hb xa xb ab).2 ra rb with h|h
    · exact .inl (if_neg h)
    exact .inr (if_neg h)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a _
    rcases range a with h|h
    · exact h.symm ▸ hx
    exact h.symm ▸ hz
  · intro a _
    rcases range a with h|h
    · rw [h,fx]
    rw [h,fz]
  · intro a ha b hb c hc ab ac bc
    by_cases ca : a = x ∨ a = z
    · rcases paid a b hb c hc ab ac bc ca with e|e
      · exact .inr (.inl e)
      exact .inr (.inr (.inr (.inl e)))
    by_cases cb : b = x ∨ b = z
    · rcases paid b a ha c hc ab.symm bc ac cb with e|e
      · exact .inl e
      exact .inr (.inr (.inr (.inr (.inr e))))
    by_cases cc : c = x ∨ c = z
    · rcases paid c a ha b hb ac.symm bc.symm ab cc with e|e
      · exact .inr (.inr (.inl e))
      exact .inr (.inr (.inr (.inr (.inl e))))
    exact (tri a ha b hb c hc (cover a ha (not_or.mp ca).1 (not_or.mp ca).2)
      (cover b hb (not_or.mp cb).1 (not_or.mp cb).2)
      (cover c hc (not_or.mp cc).1 (not_or.mp cc).2) ab ac bc).elim
  intro a ha b hb _ aa bb
  rcases range a with e|e
  · exact .inr (e.symm ▸ (see b hb bb).symm)
  rcases range b with d|d
  · exact .inl (d.symm ▸ (see a ha aa).symm)
  exact .inl (by rw [d,← e]; exact aa)

lemma tinyColour (small : Y.card ≤ 4)
    (tri : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, G.Adj a b → G.Adj a c → G.Adj b c → False) :
    ∃ red : Fin n → Prop, ∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b →
      (red a ∨ red b) ∧ (¬red a ∨ ¬red b) := by
  by_cases big : ∃ u ∈ Y, 2 ≤ (Y.filter (G.Adj u)).card
  · obtain ⟨u,hu,h⟩ := big
    let A := Y.filter (G.Adj u)
    have inA : A ⊆ Y := filter_subset _ _
    have size : ((Y \ A).erase u).card ≤ 1 := by
      have i : u ∈ Y \ A := mem_sdiff.mpr ⟨hu,fun e => G.irrefl (mem_filter.mp e).2⟩
      rw [card_erase_of_mem i,card_sdiff_of_subset inA]
      change 2 ≤ A.card at h
      omega
    refine ⟨G.Adj u,?_⟩
    intro a ha b hb ab
    constructor
    · by_contra! no
      have au : a ≠ u := fun e => no.2 (e ▸ ab)
      have bu : b ≠ u := fun e => no.1 (e ▸ ab.symm)
      exact ab.ne (card_le_one.mp size a
        (mem_erase.mpr ⟨au,mem_sdiff.mpr ⟨ha,fun h => no.1 (mem_filter.mp h).2⟩⟩)
        b (mem_erase.mpr ⟨bu,mem_sdiff.mpr ⟨hb,fun h => no.2 (mem_filter.mp h).2⟩⟩))
    by_cases ua : G.Adj u a
    · exact .inr (fun ub => tri u hu a ha b hb ua ub ab)
    exact .inl ua
  have one (a) (ha : a ∈ Y) : (Y.filter (G.Adj a)).card ≤ 1 := by
    by_contra! h
    exact big ⟨a,ha,h⟩
  let red := fun a => ∃ b ∈ Y, G.Adj a b ∧ a < b
  have no (a) (ha : a ∈ Y) (b) (hb : b ∈ Y) (ab : G.Adj a b) (lt : b < a) :
      ¬red a := by
    rintro ⟨c,hc,ac,gt⟩
    have e := card_le_one.mp (one a ha) b (mem_filter.mpr ⟨hb,ab⟩)
      c (mem_filter.mpr ⟨hc,ac⟩)
    exact (not_lt_of_ge lt.le) (e.symm ▸ gt)
  refine ⟨red,fun a ha b hb ab => ?_⟩
  rcases lt_or_gt_of_ne ab.ne with h|h
  · exact ⟨.inl ⟨b,hb,ab,h⟩,.inr (no b hb a ha ab.symm h)⟩
  exact ⟨.inr ⟨a,ha,ab.symm,h⟩,.inl (no a ha b hb ab h)⟩

lemma largeVertex (hx : x ∈ B) (big : 4 ≤ (B.filter (G.Adj x)).card) (small : B.card ≤ 6)
    (tri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj x a → G.Adj x b → G.Adj x c →
      G.Adj a b → G.Adj a c → G.Adj b c → False) :
    ∃ f, Plan G B f := by
  let Y := B.filter (G.Adj x)
  have sub : Y ⊆ B := filter_subset _ _
  have outside : x ∈ B \ Y := mem_sdiff.mpr ⟨hx,fun e => G.irrefl (mem_filter.mp e).2⟩
  by_cases any : ∃ z ∈ B, z ≠ x ∧ ¬G.Adj x z
  · obtain ⟨z,hz,zx,xz⟩ := any
    have j : z ∈ (B \ Y).erase x := mem_erase.mpr ⟨zx,
      mem_sdiff.mpr ⟨hz,fun e => xz (mem_filter.mp e).2⟩⟩
    have pos : 0 < ((B \ Y).erase x).card := card_pos.mpr ⟨z,j⟩
    have size : ((B \ Y).erase x).card = B.card - Y.card - 1 := by
      rw [card_erase_of_mem outside,card_sdiff_of_subset sub]
    change 4 ≤ Y.card at big
    have cover (a) (ha : a ∈ B) (ax : a ≠ x) (az : a ≠ z) : G.Adj x a := by
      by_contra no
      exact az (card_le_one.mp (show ((B \ Y).erase x).card ≤ 1 by omega)
        _ (mem_erase.mpr ⟨ax,mem_sdiff.mpr ⟨ha,fun e => no (mem_filter.mp e).2⟩⟩) _ j)
    obtain ⟨red,h⟩ := tinyColour (G := G) (show Y.card ≤ 4 by omega) (fun a ha b hb c hc =>
      tri a (sub ha) b (sub hb) c (sub hc)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2)
    apply twoCentres hx hz xz cover tri red
    intro a ha b hb xa xb ab
    obtain ⟨p,q⟩ := h _ (mem_filter.mpr ⟨ha,xa⟩) _ (mem_filter.mpr ⟨hb,xb⟩) ab
    exact ⟨p,fun _ _ => q⟩
  have cover (a) (ha : a ∈ B) (ax : a ≠ x) (_ : a ≠ x) : G.Adj x a :=
    by_contra fun e => any ⟨a,ha,ax,e⟩
  -- The universal apex may serve both roles. Only one red endpoint is needed.
  let f := fun _ : Fin n => x
  refine ⟨f,fun _ _ => hx,fun _ _ => rfl,?_,fun a ha b hb ab aa bb => .inl aa⟩
  intro a ha b hb c hc ab ac bc
  by_cases ax : a = x
  · exact .inr (.inl ax.symm)
  by_cases bx : b = x
  · exact .inl bx.symm
  by_cases cx : c = x
  · exact .inr (.inr (.inl cx.symm))
  exact (tri a ha b hb c hc (cover a ha ax ax) (cover b hb bx bx) (cover c hc cx cx)
    ab ac bc).elim

/-- Every transversal contains a core of at least seven vertices or a K4.
The core has minimum degree three and contains a vertex of degree at least four. -/
theorem restriction (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (out : Outside G C)
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ B ⊆ C, (∀ a ∈ B, 3 ≤ (B.filter (G.Adj a)).card) ∧
      ∃ x ∈ B, 4 ≤ (B.filter (G.Adj x)).card ∧
        (7 ≤ B.card ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B,
          G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  obtain ⟨B,sub,_,no,stuck⟩ := residual G C out bad
  have high : ∃ x ∈ B, 4 ≤ (B.filter (G.Adj x)).card := by
    by_contra! low
    have p : NoPeel G B :=
      ⟨fun x hx => Nat.le_of_lt_succ (low x hx),fun x hx => (stuck x hx).2⟩
    obtain ⟨f,hf⟩ := p.plan
    exact no f hf
  obtain ⟨x,hx,big⟩ := high
  refine ⟨B,sub,fun a ha => (stuck a ha).1,x,hx,big,?_⟩
  by_cases size : 7 ≤ B.card
  · exact .inl size
  right
  by_contra noFour
  obtain ⟨f,hf⟩ := largeVertex hx big (by omega) (fun a ha b hb c hc xa xb xc ab ac bc =>
    noFour ⟨a,ha,b,hb,c,hc,xa,xb,xc,ab,ac,bc⟩)
  exact no f hf


end Repair151

/- One extra vertex beyond two triangle-free parts. -/
namespace Repair151
open Finset SimpleGraph
open scoped Classical

/-- The bound holds if deleting one vertex leaves two triangle-free parts. -/
theorem afterOne {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ C)
    (out : ∀ a ∉ C, ∀ b ∉ C, ∀ c ∉ C, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (inside : ∀ a ∈ C.erase x, ∀ b ∈ C.erase x, ∀ c ∈ C.erase x,
       G.Adj a b → G.Adj a c → G.Adj b c → False) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ u ∈ t, ∃ v ∈ t, F.Adj u v := by
  have plan : Plan G C (fun _ => x) := by
    refine ⟨fun _ _ => hx,fun _ _ => rfl,?_,fun _ _ _ _ _ aa _ => .inl aa⟩
    intro a ha b hb c hc ab ac bc
    by_cases ax : a = x
    · exact .inr (.inl ax.symm)
    by_cases bx : b = x
    · exact .inl bx.symm
    by_cases cx : c = x
    · exact .inr (.inr (.inl cx.symm))
    exact (inside _ (mem_erase.mpr ⟨ax,ha⟩) _ (mem_erase.mpr ⟨bx,hb⟩)
      _ (mem_erase.mpr ⟨cx,hc⟩) ab ac bc).elim
  obtain ⟨F,lt,tf,_,hit⟩ := payPlan out (Subset.refl _) _ plan
  exact ⟨F,lt,tf,fun t cl => hit t cl (fun _ _ h => h)⟩

end Repair151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n G V no C out
  refine ⟨?_,Repair151.restriction G C out no⟩
  intro x hx
  by_contra bad
  apply no
  apply Repair151.afterOne G C x hx out
  intro a ha b hb c hc ab ac bc
  exact bad ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
