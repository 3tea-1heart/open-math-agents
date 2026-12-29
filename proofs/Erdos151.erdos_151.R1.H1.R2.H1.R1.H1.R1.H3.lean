import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1
-- Credit: @ThatServerGuy

/-!
An unavoidable missed maximal clique admits a threshold-sized witness.
An independent group of guards can be inserted after removing all its
neighbours. Hall's theorem then gives a matching even after erasing
one position. For pure neighbours this avoids the whole missed clique.
-/
namespace QuadHall151
open Finset SimpleGraph
open scoped Classical

def H3 : Prop := ∀ (n : ℕ) (G F : SimpleGraph (Fin n)),
  n - Erdos151.H n < G.cliqueTransversalNumber → F.CliqueFree 3 →
  let P := fun x => univ.filter fun w => G.Adj w x ∧
    (∀ u v, G.Adj w u → G.Adj w v → ¬ G.Adj u v) ∧ (∀ v, G.Adj w v ↔ F.Adj w v)
  ∃ t Y : Finset (Fin n), G.IsBigMaximalClique t ∧ F.IsIndepSet ↑t ∧
    Disjoint t Y ∧ Y.card + t.card = Erdos151.H n ∧ F.IsIndepSet ↑Y ∧
    (∀ y ∈ Y, ¬ ∃ x ∈ t, F.Adj y x) ∧ ∀ x ∈ t,
      (∃ f : ↥(P x) → Fin n, Function.Injective f ∧ ∀ w, f w ∈ Y ∧ G.Adj w.val (f w)) ∧
      (P x).card + t.card ≤ Erdos151.H n

/-- The union of the F-neighbourhoods of the vertices of t. -/
def Near (F : SimpleGraph (Fin n)) (t : Finset (Fin n)) (w : Fin n) : Prop :=
  ∃ y ∈ t, F.Adj w y

def Missed (G F : SimpleGraph (Fin n)) (t : Finset (Fin n)) : Prop :=
  G.IsBigMaximalClique t ∧ F.IsIndepSet (t : Set (Fin n))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L100-L151
-- The threshold and complement arguments follow LocalFacts151.bound_of_hitting.

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {x w : Fin n}
  {M : Finset (Finset (Fin n))} {s t D : Finset (Fin n)}

def Traps (F : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), s.card = Erdos151.H n → F.IsIndepSet (s : Set (Fin n)) →
    ∃ t ∈ M, t ⊆ s

theorem trapped (bad : n - Erdos151.H n < G.cliqueTransversalNumber)
    (tf : F.CliqueFree 3) :
    ∃ M : Finset (Finset (Fin n)), M.Nonempty ∧ Traps F M ∧
    ∀ t ∈ M, Missed G F t ∧
      ∃ s : Finset (Fin n), s.card = Erdos151.H n ∧ F.IsIndepSet (s : Set (Fin n)) ∧
        t ⊆ s ∧ (∀ q ∈ M, q ⊆ s → q = t) := by
  let U := univ.filter (Missed G F)
  have all : Traps F U := by
    intro s eq ind
    by_contra! none
    apply bad.not_ge
    have hit : G.IsCliqueTransversal sᶜ := by
      intro t ht
      by_contra! no
      have sub : t ⊆ s := by
        intro v hv
        simpa only [mem_compl,not_not] using no v hv
      have miss : Missed G F t := ⟨ht,fun _ hx _ hy => ind (sub hx) (sub hy)⟩
      exact none t (mem_filter.mpr ⟨mem_univ _,miss⟩) sub
    apply csInf_le'
    exact ⟨sᶜ,hit,by rw [card_compl,Fintype.card_fin,eq]⟩
  let C := U.powerset.filter (Traps F)
  obtain ⟨M,hM,lo⟩ := C.exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,all⟩⟩
  obtain ⟨sub,trap⟩ := mem_filter.mp hM
  have sub' := mem_powerset.mp sub
  have ne : M.Nonempty := by
    let K : Set ℕ :=
      {k | ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 → ∃ s, R.IsNIndepSet k s}
    have non : K.Nonempty := ⟨0,fun _ _ => ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
    have fin : K.Finite := by
      apply (Set.finite_Iic n).subset
      intro k hk
      obtain ⟨s,hs⟩ := hk F tf
      simpa [hs.card_eq] using card_le_univ s
    obtain ⟨s,hs⟩ := (non.csSup_mem fin) F tf
    obtain ⟨t,ht,_⟩ := trap s hs.card_eq hs.isIndepSet
    exact ⟨t,ht⟩
  refine ⟨M,ne,trap,?_⟩
  intro t ht
  have fail : ¬ Traps F (M.erase t) := by
    intro h
    have p : M.erase t ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub'),h⟩
    exact (card_erase_lt_of_mem ht).not_ge (lo _ p)
  unfold Traps at fail
  push Not at fail
  obtain ⟨s,eq,ind,none⟩ := fail
  have unique (q) (hq : q ∈ M) (inc : q ⊆ s) : q = t := by
    by_contra h
    exact none q (mem_erase.mpr ⟨h,hq⟩) inc
  obtain ⟨z,hz,zs⟩ := trap s eq ind
  have ts : t ⊆ s := unique z hz zs ▸ zs
  exact ⟨(mem_filter.mp (sub' ht)).2,s,eq,ind,ts,unique⟩

/-- The positions lost when the entire group D is inserted. -/
noncomputable def contacts (F : SimpleGraph (Fin n)) (s D : Finset (Fin n)) :=
  s.filter (Near F D)

/-- No guard is used by a member of the specified family of missed cliques. -/
def Guards (F : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n)))
    (t D : Finset (Fin n)) : Prop :=
  F.IsIndepSet (D : Set (Fin n)) ∧
  ∀ w ∈ D, Near F t w ∧ ∀ q ∈ M, w ∉ q

lemma Guards.mono (h : Guards F M t D) {E : Finset (Fin n)} (sub : E ⊆ D) :
    Guards F M t E :=
  ⟨fun _ a _ b ne => h.1 (sub a) (sub b) ne,fun w hw => h.2 w (sub hw)⟩

/-- This exchange may discard vertices of s outside the missed clique.
Members of M meeting D are allowed if the exchange also deletes a position
from each such member. -/
theorem simultaneous (trap : Traps F M) (eq : s.card = Erdos151.H n)
    (ind : F.IsIndepSet (s : Set (Fin n)))
    (unique : ∀ q ∈ M, q ⊆ s → q = t)
    (di : F.IsIndepSet (D : Set (Fin n))) (apart : Disjoint D s)
    (hit : ∃ x ∈ t, Near F D x)
    (safe : ∀ q ∈ M, (∃ w ∈ D, w ∈ q) → ∃ x ∈ q, Near F D x) :
    D.card < (contacts F s D).card := by
  let A := s \ contacts F s D
  have asub : A ⊆ s := sdiff_subset
  have clear (x) (hx : x ∈ A) : ¬ Near F D x := fun h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨asub hx,h⟩)
  have no (x) (hx : x ∈ D) : ¬ Near F D x := by
    rintro ⟨y,hy,xy⟩
    exact di hx hy xy.ne xy
  have clean (x) (hx : x ∈ D ∪ A) : ¬ Near F D x :=
    (mem_union.mp hx).elim (no x) (clear x)
  have valid : F.IsIndepSet (↑(D ∪ A) : Set (Fin n)) := by
    intro x hx y hy ne xy
    rcases mem_union.mp hx with d|a
    · exact clean y hy ⟨x,d,xy.symm⟩
    rcases mem_union.mp hy with d|b
    · exact clear x a ⟨y,d,xy⟩
    exact ind (asub a) (asub b) ne xy
  by_contra! small
  have size : Erdos151.H n ≤ (D ∪ A).card := by
    rw [card_union_of_disjoint (Disjoint.mono_right asub apart)]
    have : A.card + (contacts F s D).card = s.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  obtain ⟨r,sub,sz⟩ := exists_subset_card_eq size
  have ok : F.IsIndepSet (r : Set (Fin n)) :=
    fun _ hx _ hy ne => valid (sub hx) (sub hy) ne
  obtain ⟨q,hq,qr⟩ := trap r sz ok
  have dis : ¬ ∃ x ∈ q, Near F D x := by
    rintro ⟨x,hx,h⟩
    exact clean x (sub (qr hx)) h
  have qs : q ⊆ s := by
    intro x hx
    rcases mem_union.mp (sub (qr hx)) with d|a
    · exact (dis (safe q hq ⟨x,d,hx⟩)).elim
    exact asub a
  exact dis ((unique q hq qs).symm ▸ hit)

/-- Every nonempty guard group has strictly more contacts than guards. -/
theorem strict_contacts (trap : Traps F M) (eq : s.card = Erdos151.H n)
    (ind : F.IsIndepSet (s : Set (Fin n))) (ts : t ⊆ s)
    (unique : ∀ q ∈ M, q ⊆ s → q = t) (guard : Guards F M t D)
    (ne : D.Nonempty) :
    D.card < (contacts F s D).card := by
  refine simultaneous trap eq ind unique guard.1 ?_ ?_ ?_
  · refine disjoint_left.mpr fun w hw ws => ?_
    obtain ⟨x,hx,wx⟩ := (guard.2 w hw).1
    exact ind ws (ts hx) wx.ne wx
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨x,hx,wx⟩ := (guard.2 w hw).1
    exact ⟨x,hx,w,hw,wx.symm⟩
  · rintro q hq ⟨w,hw,wq⟩
    exact ((guard.2 w hw).2 q hq wq).elim

/-- Distinct representatives in the remaining positions. -/
def MatchInto (F : SimpleGraph (Fin n)) (D Y : Finset (Fin n)) : Prop :=
  ∃ f : ↥D → Fin n, Function.Injective f ∧ ∀ w, f w ∈ Y ∧ F.Adj w.val (f w)

theorem match_erase
    (strict : ∀ E ⊆ D, E.Nonempty → E.card < (contacts F s E).card)
    (x : Fin n) : MatchInto F D (s.erase x) := by
  let ends : ↥D → Finset (Fin n) := fun w => (s.erase x).filter (F.Adj w.val)
  have hall (U : Finset ↥D) : U.card ≤ (U.biUnion ends).card := by
    by_cases ne : U.Nonempty
    · let E := U.image Subtype.val
      have e : E ⊆ D := by
        intro w hw
        obtain ⟨v,_,rfl⟩ := mem_image.mp hw
        exact v.property
      have size : E.card = U.card := card_image_of_injective _ Subtype.val_injective
      have pos : E.Nonempty := ne.image _
      have gain := strict E e pos
      have incl : contacts F s E ⊆ insert x (U.biUnion ends) := by
        intro y hy
        obtain ⟨ys,w,hw,yw⟩ := mem_filter.mp hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        by_cases same : y = x
        · exact mem_insert.mpr (.inl same)
        exact mem_insert.mpr (.inr (mem_biUnion.mpr
          ⟨v,hv,mem_filter.mpr ⟨mem_erase.mpr ⟨same,ys⟩,yw.symm⟩⟩))
      have le := (card_le_card incl).trans (card_insert_le _ _)
      omega
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' ends).mp hall
  exact ⟨f,inj,fun w => mem_filter.mp (ok w)⟩

/-- The same set s works for every eligible group D and every erased position. -/
theorem hall_trapped (bad : n - Erdos151.H n < G.cliqueTransversalNumber)
    (tf : F.CliqueFree 3) :
    ∃ M : Finset (Finset (Fin n)), M.Nonempty ∧ Traps F M ∧
    ∀ t ∈ M, Missed G F t ∧
      ∃ s : Finset (Fin n), s.card = Erdos151.H n ∧ F.IsIndepSet (s : Set (Fin n)) ∧
        t ⊆ s ∧ (∀ q ∈ M, q ⊆ s → q = t) ∧
        ∀ D, Guards F M t D →
          (D.Nonempty → D.card < (contacts F s D).card) ∧
          ∀ x, MatchInto F D (s.erase x) := by
  obtain ⟨M,ne,trap,each⟩ := trapped bad tf
  refine ⟨M,ne,trap,?_⟩
  intro t ht
  obtain ⟨miss,s,eq,ind,ts,unique⟩ := each t ht
  refine ⟨miss,s,eq,ind,ts,unique,?_⟩
  intro D guard
  refine ⟨strict_contacts trap eq ind ts unique guard,?_⟩
  exact match_erase fun E sub => strict_contacts trap eq ind ts unique (guard.mono sub)

/-- A pure vertex lies in no triangle. -/
def PureAt (G : SimpleGraph (Fin n)) (w : Fin n) : Prop :=
  ∀ u v, G.Adj w u → G.Adj w v → ¬ G.Adj u v

/-- All incidences at w are preserved, in both directions. -/
def FixedAt (G F : SimpleGraph (Fin n)) (w : Fin n) : Prop :=
  ∀ v, G.Adj w v ↔ F.Adj w v

/-- The pure neighbours of x whose incidences have not changed. -/
noncomputable def pureGuards (G F : SimpleGraph (Fin n)) (x : Fin n) :=
  univ.filter fun w => G.Adj w x ∧ PureAt G w ∧ FixedAt G F w

lemma FixedAt.avoids (fixed : FixedAt G F w) (miss : Missed G F t) : w ∉ t := by
  intro wt
  obtain ⟨z,zt,zw⟩ := exists_mem_ne miss.1.2 w
  exact miss.2 wt zt zw.symm ((fixed z).mp (miss.1.1.1 wt zt zw.symm))

/-- All preserved pure neighbours can act together. -/
theorem pure_guards (every : ∀ q ∈ M, Missed G F q) (xt : x ∈ t) :
    Guards F M t (pureGuards G F x) := by
  constructor
  · intro a ha b hb _ ab
    obtain ⟨ax,clean,fixed⟩ := (mem_filter.mp ha).2
    have bx := (mem_filter.mp hb).2.1
    exact clean b x ((fixed b).mpr ab) ax bx
  intro w hw
  obtain ⟨wx,_,fixed⟩ := (mem_filter.mp hw).2
  exact ⟨⟨x,xt,(fixed x).mp wx⟩,fun q hq => fixed.avoids (every q hq)⟩

/-- A matching avoiding x automatically avoids the entire clique t. -/
theorem pure_exterior (big : G.IsBigMaximalClique t) (xt : x ∈ t)
    (matchx : MatchInto F (pureGuards G F x) (s.erase x)) :
    MatchInto G (pureGuards G F x) (s \ t) := by
  obtain ⟨f,inj,ok⟩ := matchx
  refine ⟨f,inj,fun w => ?_⟩
  obtain ⟨wx,clean,fixed⟩ := (mem_filter.mp w.property).2
  obtain ⟨m,e⟩ := ok w
  obtain ⟨ne,fs⟩ := mem_erase.mp m
  have wf := (fixed _).mpr e
  refine ⟨mem_sdiff.mpr ⟨fs,?_⟩,wf⟩
  intro ft
  exact clean (f w) x wf wx (big.1.1 ft xt ne)

lemma MatchInto.size {D Y : Finset (Fin n)} (h : MatchInto G D Y) : D.card ≤ Y.card := by
  obtain ⟨f,inj,ok⟩ := h
  have inc : univ.image f ⊆ Y := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact (ok w).1
  have c := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at c
  exact c

/-- Necessary conditions in terms of a single exterior set Y, common to
every vertex of the missed clique. In particular the representatives for
each vertex must be pairwise nonadjacent in F. -/
def Exterior (G F : SimpleGraph (Fin n)) (t Y : Finset (Fin n)) : Prop :=
  Disjoint t Y ∧ Y.card + t.card = Erdos151.H n ∧
  F.IsIndepSet (Y : Set (Fin n)) ∧ (∀ y ∈ Y, ¬ Near F t y) ∧
  ∀ x ∈ t, MatchInto G (pureGuards G F x) Y ∧
    (pureGuards G F x).card + t.card ≤ Erdos151.H n

theorem pure_trapped (bad : n - Erdos151.H n < G.cliqueTransversalNumber)
    (tf : F.CliqueFree 3) :
    ∃ M : Finset (Finset (Fin n)), M.Nonempty ∧ Traps F M ∧
    ∀ t ∈ M, Missed G F t ∧ ∃ Y, Exterior G F t Y := by
  obtain ⟨M,ne,trap,each⟩ := hall_trapped bad tf
  refine ⟨M,ne,trap,?_⟩
  intro t ht
  obtain ⟨miss,s,sz,ind,ts,_,hall⟩ := each t ht
  have card : (s \ t).card + t.card = Erdos151.H n :=
    (card_sdiff_add_card_eq_card ts).trans sz
  refine ⟨miss,s \ t,disjoint_left.mpr (fun y yt ys => (mem_sdiff.mp ys).2 yt),card,?_,?_,?_⟩
  · exact fun _ a _ b h => ind (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 h
  · rintro y ys ⟨x,xt,yx⟩
    exact ind (mem_sdiff.mp ys).1 (ts xt) yx.ne yx
  intro x xt
  have ok := pure_guards (M := M) (G := G) (F := F) (fun q hq => (each q hq).1) xt
  have m := pure_exterior miss.1 xt ((hall _ ok).2 x)
  exact ⟨m,(Nat.add_le_add_right m.size _).trans_eq card⟩

theorem third : H3 := by
  intro n G F bad tf P
  obtain ⟨M,⟨t,ht⟩,_,each⟩ := pure_trapped bad tf
  obtain ⟨miss,Y,dis,sz,ind,clear,all⟩ := each t ht
  refine ⟨t,Y,miss.1,miss.2,dis,sz,ind,clear,?_⟩
  intro x hx
  have e : P x = pureGuards G F x := by
    ext w
    constructor <;> intro m <;> exact mem_filter.mpr (mem_filter.mp m)
  rw [e]
  exact all x hx

end QuadHall151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1.H3 := by
  exact QuadHall151.third
