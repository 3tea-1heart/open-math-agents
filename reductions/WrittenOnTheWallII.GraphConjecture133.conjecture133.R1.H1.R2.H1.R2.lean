import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

-- Reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1.R2 of step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1
-- Uses .R2 to avoid colliding with open batch PR #332180 on .R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8168a8d03e18ecdf770a0ff541d02b534fd9f1d3/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.lean#L9-L715
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8168a8d03e18ecdf770a0ff541d02b534fd9f1d3/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean#L30-L559 (Credit: @chris01-dev)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8168a8d03e18ecdf770a0ff541d02b534fd9f1d3/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean#L24-L794
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8168a8d03e18ecdf770a0ff541d02b534fd9f1d3/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.lean#L15-L565

/-!
# Radius-two reduction for Conjecture 133 (`R1.H1.R2.H1.R2`)

Adapts four merged components from the `R1.H1.R1` branch onto step `R1.H1.R2.H1`
(radius 2, `6 ≤ path G`, `C4`-free, gap ≥ 4, dense average degree).
Inside `main` this file proves and eliminates:
1. every graph with a center of degree `< path G - 2` (`OMA.W133Gap.l_le_of_small_center`),
2. every `C5`-free graph (`OMA.W133NoFive.noFive_bound`), and
3. every triangle-free graph with a center of degree `= path G - 2` (`OursH1.core`).

It splits the surviving graphs into:
- `H1`: `path G = 6` with a 5-cycle and every center of degree ≥ 4 (closed by the
  general `path ≤ 6` theorem `l G ≤ 3` ported from `R1.H1.R1.H2.R1.H1`),
- `H2`: `7 ≤ path G`, 5-cycle, triangle-free, with every center satisfying
  `path G - 1 ≤ d`, `t * (d + 1) + 2 < t * |O|`, and `t`-degeneracy of `G[O]` (`t = path G - 4`),
- `H3`: `7 ≤ path G`, 5-cycle, has a triangle, and every center has degree `≥ path G - 2`.
-/

namespace OMA.W133Gap
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

variable {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

private def SquareFree : Prop :=
  ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

-- Common-neighbor uniqueness follows the merged gap-two proof.
omit [Fintype α] in
private lemma common_eq (hC : SquareFree G)
    {x p s t : α} (hs : G.Adj x s) (hsp : G.Adj s p) (ht : G.Adj x t)
    (htp : G.Adj t p) (hxp : x ≠ p) : s = t := by
  by_contra hst
  exact hC ⟨x, s, p, t, hs.ne, hxp, ht.ne, hsp.ne, hst,
    htp.ne.symm, hs, hsp, htp.symm, ht.symm⟩

private lemma path6 (a b c d e f : α)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nae : ¬ G.Adj a e) (naf : ¬ G.Adj a f)
    (nbd : ¬ G.Adj b d) (nbe : ¬ G.Adj b e) (nbf : ¬ G.Adj b f)
    (nce : ¬ G.Adj c e) (ncf : ¬ G.Adj c f) (ndf : ¬ G.Adj d f)
    (h : [a,b,c,d,e,f].Nodup) : 6 ≤ SimpleGraph.path G := by
  let l := [a,b,c,d,e,f]
  have hi : G.isInducedPath l := by
    refine ⟨h, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i < 6 := hi
    have hj' : j < 6 := hj
    have nac' : ¬ G.Adj c a := fun ha => nac ha.symm
    have nad' : ¬ G.Adj d a := fun ha => nad ha.symm
    have nae' : ¬ G.Adj e a := fun ha => nae ha.symm
    have naf' : ¬ G.Adj f a := fun ha => naf ha.symm
    have nbd' : ¬ G.Adj d b := fun ha => nbd ha.symm
    have nbe' : ¬ G.Adj e b := fun ha => nbe ha.symm
    have nbf' : ¬ G.Adj f b := fun ha => nbf ha.symm
    have nce' : ¬ G.Adj e c := fun ha => nce ha.symm
    have ncf' : ¬ G.Adj f c := fun ha => ncf ha.symm
    have ndf' : ¬ G.Adj f d := fun ha => ndf ha.symm
    interval_cases i <;> interval_cases j <;>
      simp [l, hab, hbc, hcd, hde, hef, hab.symm, hbc.symm, hcd.symm, hde.symm,
        hef.symm, nac, nad, nae, naf, nbd, nbe, nbf, nce, ncf, ndf, nac', nad',
        nae', naf', nbd', nbe', nbf', nce', ncf', ndf']
  exact length_le_path_of_isInducedPath G l hi

private def Outer (c x : α) : Prop := x ≠ c ∧ ¬ G.Adj c x

private structure Branches where
  root : α
  parent : α → α
  root_adj : ∀ x, Outer G root x → G.Adj root (parent x)
  parent_adj : ∀ x, Outer G root x → G.Adj (parent x) x

variable {G}

omit [Fintype α] in
private lemma Branches.parent_eq (B : Branches G) (hc : SquareFree G)
    {x a : α} (hx : Outer G B.root x) (ha : G.Adj B.root a) (hax : G.Adj a x) :
    a = B.parent x :=
  common_eq G hc ha hax (B.root_adj x hx) (B.parent_adj x hx) hx.1.symm

omit [Fintype α] in
private lemma Branches.same_branch (B : Branches G) (hc : SquareFree G)
    {x y z : α} (hy : Outer G B.root y) (hz : Outer G B.root z)
    (hyz : B.parent y = B.parent z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxp : x ≠ B.parent y) : y = z := by
  apply common_eq G hc hxy (B.parent_adj y hy).symm hxz _ hxp
  rw [hyz]
  exact (B.parent_adj z hz).symm

private def Cross (B : Branches G) (x y : α) : Prop :=
  Outer G B.root y ∧ B.parent x ≠ B.parent y ∧ G.Adj x y

private def Active (B : Branches G) (x : α) : Prop :=
  ∃ y z, Cross B x y ∧ Cross B x z ∧ y ≠ z ∧ ¬G.Adj y z

private def EndBranch (B : Branches G) (a : α) : Prop :=
  ∃ x y z, Outer G B.root x ∧ Cross B x y ∧ Cross B x z ∧ y ≠ z ∧ ¬G.Adj y z ∧
    B.parent y = a

private lemma active_colors (B : Branches G) (hc : SquareFree G)
    {x y z : α} (hx : Outer G B.root x) (hy : Cross B x y) (hz : Cross B x z)
    (hyz : y ≠ z) : B.parent y ≠ B.parent z := by
  intro h
  exact hyz (B.same_branch hc hy.1 hz.1 h hy.2.2 hz.2.2
    (fun heq => hx.2 (heq ▸ B.root_adj y hy.1)))

private lemma extend_at_root (B : Branches G) (hc : SquareFree G) {x y z w : α}
    (hx : Outer G B.root x) (hy : Cross B x y) (hz : Cross B x z)
    (hyz : y ≠ z) (hn : ¬ G.Adj y z) (hw : G.Adj B.root w)
    (hwp : w ≠ B.parent x) (hwy : w ≠ B.parent y) (hwz : w ≠ B.parent z)
    (hwzn : ¬ G.Adj (B.parent z) w) : 6 ≤ SimpleGraph.path G := by
  have hna {a u : α} (hu : Outer G B.root u) (ha : G.Adj B.root a)
      (h : a ≠ B.parent u) : ¬ G.Adj a u :=
    fun hadj => h (B.parent_eq hc hu ha hadj)
  have hyz' := active_colors B hc hx hy hz hyz
  have hzr := B.root_adj z hz.1
  refine path6 G y x z (B.parent z) B.root w hy.2.2.symm hz.2.2
    (B.parent_adj z hz.1).symm hzr.symm hw hn
    (fun he => hna hy.1 hzr hyz'.symm he.symm) (fun hah => hy.1.2 hah.symm)
    (fun he => hna hy.1 hw hwy he.symm)
    (fun he => hna hx hzr hz.2.1.symm he.symm) (fun hah => hx.2 hah.symm)
    (fun he => hna hx hw hwp he.symm) (fun hah => hz.1.2 hah.symm)
    (fun he => hna hz.1 hw hwz he.symm) hwzn ?_
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_false_eq_true, not_or, List.nodup_nil,
    and_true]
  have rx := hx.1
  have ry := hy.1.1
  have rz := hz.1.1
  have hxy := hy.2.2.ne
  have hxz := hz.2.2.ne
  have hzw := (B.parent_adj z hz.1).ne
  have heq {u a : α} (hu : Outer G B.root u) (ha : G.Adj B.root a) : u ≠ a :=
    fun h => hu.2 (h ▸ ha)
  exact ⟨⟨hxy.symm, hyz, heq hy.1 hzr, ry, heq hy.1 hw⟩,
    ⟨hxz, heq hx hzr, rx, heq hx hw⟩,
    ⟨hzw.symm, rz, heq hz.1 hw⟩, ⟨hzr.ne.symm, hwz.symm⟩, hw.ne⟩

private lemma extend_at_branch (B : Branches G) (hc : SquareFree G) {x y z u : α}
    (hx : Outer G B.root x) (hy : Cross B x y) (hz : Cross B x z)
    (hyz : y ≠ z) (hn : ¬ G.Adj y z) (hu : Outer G B.root u)
    (huy : B.parent u = B.parent y) (hne : u ≠ y)
    (huy' : ¬ G.Adj u y) (huz : ¬ G.Adj u z) : 6 ≤ SimpleGraph.path G := by
  have hyr := B.root_adj y hy.1
  have hzr := B.root_adj z hz.1
  have hyz' := active_colors B hc hx hy hz hyz
  have hyu : G.Adj (B.parent y) u := huy ▸ B.parent_adj u hu
  have hna {a v : α} (hv : Outer G B.root v) (ha : G.Adj B.root a)
      (h : a ≠ B.parent v) : ¬ G.Adj a v :=
    fun hadj => h (B.parent_eq hc hv ha hadj)
  have nux : ¬ G.Adj u x := by
    intro ha
    exact hne (B.same_branch hc hu hy.1 huy ha.symm hy.2.2
      (fun heq => hx.2 (heq ▸ B.root_adj u hu)))
  have hxr := B.root_adj x hx
  have heq {v a : α} (hv : Outer G B.root v) (ha : G.Adj B.root a) : v ≠ a :=
    fun h => hv.2 (h ▸ ha)
  by_cases np : G.Adj (B.parent y) (B.parent z)
  · have nyp : ¬ G.Adj (B.parent y) (B.parent x) := by
      intro ha
      exact hz.2.1 (common_eq G hc hxr ha.symm hzr np.symm hyr.ne)
    have nup : ¬ G.Adj (B.parent x) u :=
      hna hu hxr (fun he => hy.2.1 (he.trans huy))
    refine path6 G u (B.parent y) B.root (B.parent x) x z hyu.symm hyr.symm
      hxr (B.parent_adj x hx) hz.2.2 (fun hah => hu.2 hah.symm) (fun he => nup he.symm) nux huz nyp
      (hna hx hyr hy.2.1.symm) (hna hz.1 hyr hyz') hx.2 hz.1.2
      (hna hz.1 hxr hz.2.1) ?_
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_false_eq_true, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨heq hu hyr, hu.1, heq hu hxr, fun he => hy.2.1 (he ▸ huy), fun he =>
        hyz' (he ▸ huy).symm⟩,
      ⟨hyr.ne.symm, hy.2.1.symm, (heq hx hyr).symm, (heq hz.1 hyr).symm⟩,
      ⟨hxr.ne, hx.1.symm, hz.1.1.symm⟩,
      ⟨(heq hx hxr).symm, (heq hz.1 hxr).symm⟩, hz.2.2.ne⟩
  · refine path6 G u (B.parent y) y x z (B.parent z) hyu.symm
      (B.parent_adj y hy.1) hy.2.2.symm hz.2.2 (B.parent_adj z hz.1).symm
      huy' nux huz (fun he => hna hu hzr (fun he' => hyz' (he'.trans huy).symm) he.symm)
      (hna hx hyr hy.2.1.symm) (hna hz.1 hyr hyz') np hn
      (fun he => hna hy.1 hzr hyz'.symm he.symm)
      (fun he => hna hx hzr hz.2.1.symm he.symm) ?_
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_false_eq_true, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨heq hu hyr, hne, fun h => hy.2.1 (h ▸ huy), fun h => hyz' (h ▸ huy).symm,
      heq hu hzr⟩,
      ⟨(heq hy.1 hyr).symm, (heq hx hyr).symm, (heq hz.1 hyr).symm, hyz'⟩,
      ⟨hy.2.2.ne.symm, hyz, heq hy.1 hzr⟩, ⟨hz.2.2.ne, heq hx hzr⟩, heq hz.1 hzr⟩

variable [DecidableRel G.Adj]

private def roots (B : Branches G) : Finset α := univ.filter (G.Adj B.root)
private def children (B : Branches G) : Finset α :=
  univ.filter (fun x => x ≠ B.root ∧ ¬ G.Adj B.root x)
private def branch (B : Branches G) (a : α) : Finset α :=
  (children B).filter (fun x => B.parent x = a)

omit [DecidableEq α] in
@[simp] private lemma mem_roots (B : Branches G) (a : α) :
    a ∈ roots B ↔ G.Adj B.root a := by simp [roots]

@[simp] private lemma mem_children (B : Branches G) (x : α) :
    x ∈ children B ↔ Outer G B.root x := by simp [children, Outer]

@[simp] private lemma mem_branch (B : Branches G) (a x : α) :
    x ∈ branch B a ↔ Outer G B.root x ∧ B.parent x = a := by simp [branch]

private lemma root_count (B : Branches G) :
    indepNeighborsCard G B.root ≤ (roots B).card := by
  obtain ⟨S, ha, -, hn⟩ := exists_indepNeighbors G B.root
  rw [← hn]
  exact card_le_card (fun x hx => (mem_roots B x).mpr (ha x hx))

private lemma parent_mem_branch (B : Branches G) (hc : SquareFree G)
    {a x : α} (ha : G.Adj B.root a) (hax : G.Adj a x) :
    x ∈ branch B a ∨ x = B.root ∨ G.Adj B.root x := by
  by_cases hx : Outer G B.root x
  · exact Or.inl ((mem_branch B a x).mpr ⟨hx, (B.parent_eq hc hx ha hax).symm⟩)
  · right
    by_cases he : x = B.root
    · exact Or.inl he
    · exact Or.inr (by_contra (fun hn => hx ⟨he, hn⟩))

omit [Fintype α] [DecidableRel G.Adj] in
private lemma clique_near_parent (B : Branches G) (hc : SquareFree G)
    {a x y : α} (ha : G.Adj B.root a) (hax : G.Adj a x) (hay : G.Adj a y)
    (hx : x = B.root ∨ G.Adj B.root x) (hy : y = B.root ∨ G.Adj B.root y) :
    x = y ∨ G.Adj x y := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact Or.inl rfl
  · exact Or.inr hy
  · exact Or.inr hx.symm
  · exact Or.inl (common_eq G hc hx hax.symm hy hay.symm ha.ne)

private noncomputable def penalty (B : Branches G) (a : α) : ℕ :=
  open scoped Classical in
  if ∃ x ∈ branch B a, ∃ y ∈ branch B a, G.Adj x y then 1 else 0

private lemma parent_count (B : Branches G) (hc : SquareFree G)
    {a : α} (ha : G.Adj B.root a) :
    indepNeighborsCard G a + penalty B a ≤ (branch B a).card + 1 := by
  classical
  obtain ⟨S, hSA, hSI, hSc⟩ := exists_indepNeighbors G a
  let S₁ := S.filter (· ∈ branch B a)
  let S₂ := S.filter (· ∉ branch B a)
  have h₁ : S₁.card + penalty B a ≤ (branch B a).card := by
    have hsub : S₁ ⊆ branch B a := fun x hx => (mem_filter.mp hx).2
    by_cases h : ∃ x ∈ branch B a, ∃ y ∈ branch B a, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      have hlt : S₁.card < (branch B a).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro he
        have hmem (u : α) (hu : u ∈ branch B a) : u ∈ S :=
          (mem_filter.mp (show u ∈ S₁ by rwa [he])).1
        exact hSI (hmem x hx) (hmem y hy) hxy.ne hxy
      have : penalty B a = 1 := by
        simp only [penalty, if_pos (show ∃ x ∈ branch B a, ∃ y ∈ branch B a, G.Adj x y from
          ⟨x, hx, y, hy, hxy⟩)]
      omega
    · simpa only [penalty, if_neg h, add_zero] using card_le_card hsub
  have h₂ : S₂.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hxS, hxn⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyn⟩ := mem_filter.mp hy
    rcases clique_near_parent B hc ha (hSA x hxS) (hSA y hyS)
      ((parent_mem_branch B hc ha (hSA x hxS)).resolve_left hxn)
      ((parent_mem_branch B hc ha (hSA y hyS)).resolve_left hyn) with he | he
    · exact he
    · exact by_contra (fun h => hSI hxS hyS h he)
  have hs : S₁.card + S₂.card = S.card := card_filter_add_card_filter_not _
  omega

omit [DecidableRel G.Adj] in
private lemma clique_near_child (B : Branches G) (hc : SquareFree G)
    {u x y : α} (hu : Outer G B.root u) (hux : G.Adj u x) (huy : G.Adj u y)
    (hx : ¬ Cross B u x) (hy : ¬ Cross B u y) : x = y ∨ G.Adj x y := by
  have aux {z : α} (haz : G.Adj u z) (hn : ¬ Cross B u z) :
      z = B.parent u ∨ (Outer G B.root z ∧ B.parent u = B.parent z) := by
    by_cases hz : Outer G B.root z
    · right
      exact ⟨hz, by_contra (fun hp => hn ⟨hz, hp, haz⟩)⟩
    · left
      have hne : z ≠ B.root := fun he => hu.2 (he ▸ haz.symm)
      have hz' : G.Adj B.root z := by_contra (fun hn => hz ⟨hne, hn⟩)
      exact B.parent_eq hc hu hz' haz.symm
  rcases aux hux hx with rfl | ⟨hx, hpx⟩ <;> rcases aux huy hy with rfl | ⟨hy, hpy⟩
  · exact Or.inl rfl
  · exact Or.inr (hpy.symm ▸ B.parent_adj y hy)
  · exact Or.inr (hpx.symm ▸ (B.parent_adj x hx).symm)
  · exact Or.inl (B.same_branch hc hx hy (hpx.symm.trans hpy) hux huy
      (fun he => hu.2 (he ▸ B.root_adj x hx)))

omit [DecidableRel G.Adj] in
private lemma parent_colors_triple (B : Branches G) (hc : SquareFree G)
    {x y z : α} (hx : Outer G B.root x) (hy : Cross B x y) (hz : Cross B x z)
    (hyz : y ≠ z) :
    ({B.parent x, B.parent y, B.parent z} : Finset α).card = 3 := by
  have hd1 := hy.2.1
  have hd2 := hz.2.1
  have hd3 := active_colors B hc hx hy hz hyz
  simp [Finset.card_insert_of_notMem, hd1, hd2, hd3]

private lemma active_roots (B : Branches G) (hc : SquareFree G) (hp : SimpleGraph.path G ≤ 5)
    {x : α} (hx : Outer G B.root x) (ha : Active B x) : (roots B).card = 3 := by
  classical
  obtain ⟨y,z,hy,hz,hyz,hn⟩ := ha
  let T : Finset α := {B.parent x, B.parent y, B.parent z}
  have hs : T ⊆ roots B := by
    intro a ha
    have := B.root_adj x hx
    have := B.root_adj y hy.1
    have := B.root_adj z hz.1
    simpa [T] using (show G.Adj B.root a by
      simp only [T, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
  have hT : T.card = 3 := parent_colors_triple B hc hx hy hz hyz
  suffices he : T = roots B by rwa [← he]
  apply eq_of_subset_of_card_le hs
  by_contra h
  have hlt : T.card < (roots B).card := by omega
  obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hw' := (mem_roots B w).mp hw
  have hwyz := active_colors B hc hx hy hz hyz
  simp only [T, mem_insert, mem_singleton, not_or] at hwn
  by_cases hz' : G.Adj (B.parent z) w
  · have hy' : ¬ G.Adj (B.parent y) w := by
      intro ha
      exact hwyz (common_eq G hc (B.root_adj y hy.1) ha
        (B.root_adj z hz.1) hz' hw'.ne)
    have := extend_at_root B hc hx hz hy hyz.symm (fun h => hn h.symm)
      hw' hwn.1 hwn.2.2 hwn.2.1 hy'
    omega
  · have := extend_at_root B hc hx hy hz hyz hn hw' hwn.1 hwn.2.1 hwn.2.2 hz'
    omega

private lemma cross_card (B : Branches G) (hc : SquareFree G)
    {u : α} (hu : Outer G B.root u) (S : Finset α) [DecidablePred (Cross B u)] :
    (S.filter (Cross B u)).card ≤ ((roots B).erase (B.parent u)).card := by
  apply card_le_card_of_injOn B.parent
  · intro y hy
    have hyC : Cross B u y := (mem_filter.mp hy).2
    exact mem_erase.mpr ⟨hyC.2.1.symm, (mem_roots B _).mpr (B.root_adj y hyC.1)⟩
  · intro y hy z hz he
    have hyC : Cross B u y := (mem_filter.mp hy).2
    have hzC : Cross B u z := (mem_filter.mp hz).2
    exact B.same_branch hc hyC.1 hzC.1 he hyC.2.2 hzC.2.2
      (fun heq => hu.2 (heq ▸ B.root_adj y hyC.1))

omit [DecidableRel G.Adj] in
private lemma local_split (B : Branches G) (hc : SquareFree G)
    {u : α} (hu : Outer G B.root u) (S : Finset α)
    [DecidablePred (Cross B u)]
    (hSA : ∀ x ∈ S, G.Adj u x) (hSI : G.IsIndepSet (S : Set α)) :
    S.card ≤ 1 + (S.filter (Cross B u)).card := by
  have h₂ : (S.filter (fun x => ¬ Cross B u x)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hxS, hxn⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyn⟩ := mem_filter.mp hy
    rcases clique_near_child B hc hu (hSA x hxS) (hSA y hyS) hxn hyn with he | he
    · exact he
    · exact by_contra (fun h => hSI hxS hyS h he)
  have hsplit := card_filter_add_card_filter_not (s := S) (Cross B u)
  omega

private lemma child_count (B : Branches G) (hc : SquareFree G) (hp : SimpleGraph.path G ≤ 5)
    {u : α} (hu : Outer G B.root u) :
    indepNeighborsCard G u ≤ 2 + (open scoped Classical in if Active B u then 1 else 0) := by
  classical
  obtain ⟨S, hSA, hSI, hSc⟩ := exists_indepNeighbors G u
  have hsplit := local_split B hc hu S hSA hSI
  by_cases h : Active B u
  · have hroots := active_roots B hc hp hu h
    have h₁ := cross_card B hc hu S
    rw [card_erase_of_mem ((mem_roots B _).mpr (B.root_adj u hu)), hroots] at h₁
    simp only [if_pos h]
    omega
  · have h₁ : (S.filter (Cross B u)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨hxS, hxC⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
      by_contra hxy
      exact h ⟨x,y,hxC,hyC,hxy,hSI hxS hyS hxy⟩
    simp only [if_neg h]
    omega

private lemma child_count_roots (B : Branches G) (hc : SquareFree G)
    {u : α} (hu : Outer G B.root u) :
    indepNeighborsCard G u ≤ (roots B).card := by
  classical
  obtain ⟨S, hSA, hSI, hSc⟩ := exists_indepNeighbors G u
  have hsplit := local_split B hc hu S hSA hSI
  have h₁ := cross_card B hc hu S
  have hmem := (mem_roots B _).mpr (B.root_adj u hu)
  have hpos := card_pos.mpr ⟨_, hmem⟩
  rw [card_erase_of_mem hmem] at h₁
  omega

private lemma end_branch_count (B : Branches G) (hc : SquareFree G)
    (hp : SimpleGraph.path G ≤ 5) {a : α} (ha : EndBranch B a) :
    (branch B a).card ≤ 2 + penalty B a := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,hyz,hn,rfl⟩ := ha
  let U := branch B (B.parent y)
  let Sy := U.filter (G.Adj y)
  let Sz := U.filter (G.Adj z)
  have hyU : y ∈ U := (mem_branch B _ _).mpr ⟨hy.1, rfl⟩
  have hsub : U ⊆ insert y (Sy ∪ Sz) := by
    intro u hu
    obtain ⟨hu', hup⟩ := (mem_branch B _ _).mp hu
    by_cases h : u = y
    · subst u
      exact mem_insert_self y (Sy ∪ Sz)
    by_cases h' : G.Adj y u
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hu, h'⟩))
    by_cases h'' : G.Adj z u
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hu, h''⟩))
    have := extend_at_branch B hc hx hy hz hyz hn hu' hup h
      (fun ha => h' ha.symm) (fun ha => h'' ha.symm)
    omega
  have hz1 : Sz.card ≤ 1 := by
    rw [card_le_one]
    intro u hu v hv
    obtain ⟨huU, huA⟩ := mem_filter.mp hu
    obtain ⟨hvU, hvA⟩ := mem_filter.mp hv
    obtain ⟨hu', hup⟩ := (mem_branch B _ _).mp huU
    obtain ⟨hv', hvp⟩ := (mem_branch B _ _).mp hvU
    exact B.same_branch hc hu' hv' (hup.trans hvp.symm) huA hvA
      (fun he => hz.1.2 (he ▸ B.root_adj u hu'))
  have hy1 : Sy.card ≤ penalty B (B.parent y) := by
    by_cases hE : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v
    · have hpen : penalty B (B.parent y) = 1 := by exact if_pos hE
      rw [hpen, card_le_one]
      intro u hu v hv
      obtain ⟨huU, huA⟩ := mem_filter.mp hu
      obtain ⟨hvU, hvA⟩ := mem_filter.mp hv
      obtain ⟨hu', hup⟩ := (mem_branch B _ _).mp huU
      obtain ⟨hv', hvp⟩ := (mem_branch B _ _).mp hvU
      exact B.same_branch hc hu' hv' (hup.trans hvp.symm) huA hvA
        (fun he => hy.1.2 (he ▸ B.root_adj u hu'))
    · have hSy : Sy = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨huU, huA⟩ := mem_filter.mp hu
        exact hE ⟨y, hyU, u, huU, huA⟩
      rw [hSy, card_empty]
      exact Nat.zero_le _
  have hu : U.card ≤ (insert y (Sy ∪ Sz)).card := card_le_card hsub
  have hins := card_insert_le y (Sy ∪ Sz)
  have hun := card_union_le (s := Sy) (t := Sz)
  change U.card ≤ _
  omega

private noncomputable def activeChildren (B : Branches G) : Finset α :=
  open scoped Classical in (children B).filter (Active B)

private lemma branch_sum (B : Branches G) :
    ∑ a ∈ roots B, (branch B a).card = (children B).card := by
  classical
  unfold branch
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  apply filter_true_of_mem
  intro x hx
  exact (mem_roots B _).mpr (B.root_adj x ((mem_children B x).mp hx))

private lemma eq_parent_of_not_end (B : Branches G) (hc : SquareFree G)
    (hk : (roots B).card = 3)
    {x y z a : α} (hx : Outer G B.root x) (hy : Cross B x y) (hz : Cross B x z)
    (hyz : y ≠ z) (hn : ¬ G.Adj y z) (ha : a ∈ roots B) (hE : ¬ EndBranch B a) :
    B.parent x = a := by
  let T : Finset α := {B.parent x, B.parent y, B.parent z}
  have hs : T ⊆ roots B := by
    intro u hu
    simp only [T, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (mem_roots B _).mpr (B.root_adj x hx)
    · exact (mem_roots B _).mpr (B.root_adj y hy.1)
    · exact (mem_roots B _).mpr (B.root_adj z hz.1)
  have hT : T.card = 3 := parent_colors_triple B hc hx hy hz hyz
  have he : T = roots B := eq_of_subset_of_card_le hs (by omega)
  rw [← he] at ha
  simp only [T, mem_insert, mem_singleton] at ha
  rcases ha with h | h | h
  · exact h.symm
  · exact (hE ⟨x,y,z,hx,hy,hz,hyz,hn,h.symm⟩).elim
  · exact (hE ⟨x,z,y,hx,hz,hy,hyz.symm,fun h => hn h.symm,h.symm⟩).elim

private lemma active_sum (B : Branches G) (hc : SquareFree G)
    (hp : SimpleGraph.path G ≤ 5) :
    (activeChildren B).card ≤ (roots B).card + 3 + ∑ a ∈ roots B, penalty B a := by
  classical
  have implies (x) (hx : x ∈ activeChildren B) : Outer G B.root x ∧ Active B x := by
    simpa [activeChildren] using hx
  by_cases hnon : (activeChildren B).Nonempty
  · obtain ⟨u, hu⟩ := hnon
    obtain ⟨huO, huA⟩ := implies u hu
    have hk := active_roots B hc hp huO huA
    by_cases he : ∀ a ∈ roots B, EndBranch B a
    · have hsum : ∑ a ∈ roots B, (branch B a).card ≤
          ∑ a ∈ roots B, (2 + penalty B a) :=
        sum_le_sum (fun a ha => end_branch_count B hc hp (he a ha))
      rw [branch_sum B, sum_add_distrib, sum_const, smul_eq_mul, hk] at hsum
      have hs : (activeChildren B).card ≤ (children B).card :=
        card_le_card (filter_subset _ _)
      omega
    · push Not at he
      obtain ⟨a, ha, hn⟩ := he
      obtain ⟨v,w,hv,hw,hvw,hnvw⟩ := huA
      have hq : B.parent u = a := eq_parent_of_not_end B hc hk huO hv hw hvw hnvw ha hn
      have hab : a ≠ B.parent v := hq ▸ hv.2.1
      have hmaps : ∀ x ∈ activeChildren B, ∃ y ∈ branch B (B.parent v), G.Adj x y := by
        intro x hx
        obtain ⟨hxO,s,t,hs,ht,hst,hnst⟩ := implies x hx
        have hxa := eq_parent_of_not_end B hc hk hxO hs ht hst hnst ha hn
        let T : Finset α := {B.parent x, B.parent s, B.parent t}
        have hT : T.card = 3 := parent_colors_triple B hc hxO hs ht hst
        have hsub : T ⊆ roots B := by
          intro b hb
          simp only [T, mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact (mem_roots B _).mpr (B.root_adj x hxO)
          · exact (mem_roots B _).mpr (B.root_adj s hs.1)
          · exact (mem_roots B _).mpr (B.root_adj t ht.1)
        have hTr : T = roots B := eq_of_subset_of_card_le hsub (by omega)
        have hvm : B.parent v ∈ T := hTr.symm ▸ (mem_roots B _).mpr (B.root_adj v hv.1)
        simp only [T, mem_insert, mem_singleton] at hvm
        rcases hvm with h | h | h
        · exact (hab (hxa.symm.trans h.symm)).elim
        · exact ⟨s, (mem_branch B _ _).mpr ⟨hs.1,h.symm⟩, hs.2.2⟩
        · exact ⟨t, (mem_branch B _ _).mpr ⟨ht.1,h.symm⟩, ht.2.2⟩
      let f (x : α) : α := if hx : x ∈ activeChildren B then (hmaps x hx).choose else x
      have hcard : (activeChildren B).card ≤ (branch B (B.parent v)).card := by
        apply card_le_card_of_injOn f
        · intro x hx
          have hx' : x ∈ activeChildren B := hx
          simpa [f, hx'] using (hmaps x hx').choose_spec.1
        · intro x hx y hy hxy
          have hx' : x ∈ activeChildren B := hx
          have hy' : y ∈ activeChildren B := hy
          have get (z : α) (hz : z ∈ activeChildren B) : G.Adj z (f z) := by
            simpa [f, hz] using (hmaps z hz).choose_spec.2
          have hax : B.parent x = a := by
            obtain ⟨hxO, s,t,hs,ht,hst,hnst⟩ := implies x hx'
            exact eq_parent_of_not_end B hc hk hxO hs ht hst hnst ha hn
          have hay : B.parent y = a := by
            obtain ⟨hyO,s,t,hs,ht,hst,hnst⟩ := implies y hy'
            exact eq_parent_of_not_end B hc hk hyO hs ht hst hnst ha hn
          have hfr : Outer G B.root (f x) := by
            have hm : f x ∈ branch B (B.parent v) := by
              simpa [f, hx'] using (hmaps x hx').choose_spec.1
            exact ((mem_branch B _ _).mp hm).1
          exact B.same_branch hc (implies x hx').1 (implies y hy').1
            (hax.trans hay.symm) (get x hx').symm (hxy ▸ (get y hy').symm)
            (fun he => hfr.2 (he ▸ B.root_adj x (implies x hx').1))
      have hcb := end_branch_count B hc hp (show EndBranch B (B.parent v) from
        ⟨u,v,w,huO,hv,hw,hvw,hnvw,rfl⟩)
      have hpen : penalty B (B.parent v) ≤ ∑ b ∈ roots B, penalty B b :=
        single_le_sum (fun b _ => Nat.zero_le (penalty B b))
          ((mem_roots B _).mpr (B.root_adj v hv.1))
      omega
  · have : activeChildren B = ∅ := not_nonempty_iff_eq_empty.mp hnon
    simp [this]

private lemma partition_counts (B : Branches G) :
    (roots B).card + (children B).card + 1 = Fintype.card α ∧
    (∑ x, indepNeighborsCard G x) = indepNeighborsCard G B.root +
      (∑ x ∈ roots B, indepNeighborsCard G x) +
      (∑ x ∈ children B, indepNeighborsCard G x) := by
  classical
  have hsplit : roots B ∪ children B = (univ : Finset α).erase B.root := by
    ext x
    simp only [mem_union, mem_roots, mem_children, mem_erase, mem_univ, and_true, Outer]
    by_cases h : G.Adj B.root x
    · simp [h, h.ne.symm]
    · simp [h]
  have hd : Disjoint (roots B) (children B) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ((mem_children B x).mp hy).2 ((mem_roots B x).mp hx)
  have hcard : (roots B).card + (children B).card + 1 = Fintype.card α := by
    have h := card_union_of_disjoint hd
    rw [hsplit, card_erase_of_mem (mem_univ B.root), card_univ] at h
    have : Nonempty α := ⟨B.root⟩
    have hpos := Fintype.card_pos (α := α)
    omega
  have htotal : ∑ x, indepNeighborsCard G x = indepNeighborsCard G B.root +
      (∑ x ∈ roots B, indepNeighborsCard G x) +
      (∑ x ∈ children B, indepNeighborsCard G x) := by
    have hi := sum_erase_add (s := (univ : Finset α)) (indepNeighborsCard G) (mem_univ B.root)
    rw [← hsplit, sum_union hd] at hi
    omega
  exact ⟨hcard, htotal⟩

private lemma branches_count (B : Branches G) (hc : SquareFree G)
    (hp : SimpleGraph.path G ≤ 5) : ∑ x, indepNeighborsCard G x ≤ 3 * Fintype.card α := by
  classical
  obtain ⟨hcard, htotal⟩ := partition_counts B
  have hr := root_count B
  have hparents : ∑ x ∈ roots B, (indepNeighborsCard G x + penalty B x) ≤
      ∑ x ∈ roots B, ((branch B x).card + 1) :=
    sum_le_sum (fun x hx => parent_count B hc ((mem_roots B x).mp hx))
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, branch_sum B] at hparents
  have hchildren : ∑ x ∈ children B, indepNeighborsCard G x ≤
      ∑ x ∈ children B, (2 + if Active B x then 1 else 0) :=
    sum_le_sum (fun x hx => child_count B hc hp ((mem_children B x).mp hx))
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul, mul_one] at hchildren
  change _ ≤ _ + (activeChildren B).card at hchildren
  have ha := active_sum B hc hp
  omega

omit [DecidableEq α] in
private lemma exists_branches (G : SimpleGraph α) [Nonempty α] (hG : G.Connected)
    {c : α} (hc : G.eccent c = G.radius) (hr : G.radius.toNat ≤ 2) :
    ∃ B : Branches G, B.root = c := by
  classical
  have hfar (x : α) : G.dist c x ≤ 2 := by
    have hh : G.edist c x ≤ G.radius := hc ▸ G.edist_le_eccent
    exact (ENat.toNat_le_toNat hh (G.radius_ne_top_iff.mpr hG)).trans hr
  have hparent : ∀ x, Outer G c x → ∃ a, G.Adj c a ∧ G.Adj a x := by
    intro x hx
    have hd₁ : G.dist c x ≠ 0 := fun he => hx.1 ((hG.dist_eq_zero_iff.mp he).symm)
    have hd₂ : G.dist c x ≠ 1 := fun he => hx.2 (dist_eq_one_iff_adj.mp he)
    have hd : G.dist c x = 2 := by have := hfar x; omega
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist c x
    rw [hd] at hw
    cases w with
    | nil => simp at hw
    | @cons _ a _ h wa =>
      cases wa with
      | nil => simp at hw
      | @cons _ b _ h' wb =>
        cases wb with
        | nil => exact ⟨a, h, h'⟩
        | cons h'' tail => simp only [Walk.length_cons] at hw; omega
  let p (x : α) : α := if hx : Outer G c x then (hparent x hx).choose else c
  let B : Branches G := ⟨c,p,fun x hx => by simpa [p, hx] using (hparent x hx).choose_spec.1,
    fun x hx => by simpa [p,hx] using (hparent x hx).choose_spec.2⟩
  exact ⟨B, rfl⟩

omit [DecidableEq α] in
private lemma l_le_of_sum (G : SimpleGraph α) [Nonempty α] {d : ℕ}
    (hs : ∑ x, indepNeighborsCard G x ≤ d * Fintype.card α) :
    G.l ≤ (d : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  change (∑ x, (indepNeighborsCard G x : ℝ)) / (Fintype.card α : ℝ) ≤ (d : ℝ)
  exact (div_le_iff₀ hpos).mpr (by exact_mod_cast hs)

private lemma l_le_three (G : SimpleGraph α) [Nonempty α] (hG : G.Connected)
    (hc : SquareFree G) (hr : G.radius.toNat ≤ 2) (hp : SimpleGraph.path G ≤ 5) :
    G.l ≤ 3 := by
  classical
  obtain ⟨c, hcR⟩ := G.exists_eccent_eq_radius
  obtain ⟨B, -⟩ := exists_branches G hG hcR hr
  exact_mod_cast l_le_of_sum G (branches_count B hc hp)

private lemma l_le_two (G : SimpleGraph α) [Nonempty α] (hG : G.Connected)
    (hc : SquareFree G) (hr : G.radius.toNat ≤ 1) : G.l ≤ 2 := by
  classical
  obtain ⟨c, hcR⟩ := G.exists_eccent_eq_radius
  obtain ⟨B, hB⟩ := exists_branches G hG hcR (hr.trans (by decide))
  have hno (x : α) : ¬ Outer G B.root x := by
    intro hx
    have he : G.edist c x ≤ G.radius := hcR ▸ G.edist_le_eccent
    have hd : G.dist c x ≤ 1 :=
      (ENat.toNat_le_toNat he (G.radius_ne_top_iff.mpr hG)).trans hr
    rw [hB] at hx
    have h₀ : G.dist c x ≠ 0 := fun he => hx.1 ((hG.dist_eq_zero_iff.mp he).symm)
    have h₁ : G.dist c x ≠ 1 := fun he => hx.2 (dist_eq_one_iff_adj.mp he)
    omega
  have hX : children B = ∅ := by
    ext x
    simp [hno]
  have hpa : ∑ a ∈ roots B, indepNeighborsCard G a ≤ (roots B).card := by
    have hl : ∑ a ∈ roots B, indepNeighborsCard G a ≤ ∑ a ∈ roots B, 1 := by
      apply sum_le_sum
      intro a ha
      have h := parent_count B hc ((mem_roots B a).mp ha)
      simp [branch, hX] at h
      omega
    simpa using hl
  obtain ⟨hcount, hsum⟩ := partition_counts B
  rw [hX, sum_empty, add_zero] at hsum
  simp only [hX, card_empty, add_zero] at hcount
  have hroot := root_count B
  have ht : ∑ x, indepNeighborsCard G x ≤ 2 * Fintype.card α := by omega
  exact_mod_cast l_le_of_sum G ht

private lemma l_le_of_small_center (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hG : G.Connected) (hc : SquareFree G) (hr : G.radius.toNat ≤ 2)
    {c : α} (hcenter : G.eccent c = G.radius) {d : ℕ} (hd : 2 ≤ d)
    (hdegree : (univ.filter (G.Adj c)).card + 1 ≤ d) : G.l ≤ (d : ℝ) := by
  obtain ⟨B, hB⟩ := exists_branches G hG hcenter hr
  have hrootcard : (roots B).card + 1 ≤ d := by simpa [roots, hB] using hdegree
  obtain ⟨hcount, hsum⟩ := partition_counts B
  have hroot := root_count B
  have hpa : ∑ a ∈ roots B, indepNeighborsCard G a ≤
      (children B).card + (roots B).card := by
    have hl : ∑ a ∈ roots B, indepNeighborsCard G a ≤
        ∑ a ∈ roots B, ((branch B a).card + 1) :=
      sum_le_sum (fun a ha => Nat.le_trans (Nat.le_add_right _ _)
        (parent_count B hc ((mem_roots B a).mp ha)))
    simpa [sum_add_distrib, branch_sum B] using hl
  have hch : ∑ x ∈ children B, indepNeighborsCard G x ≤ (children B).card * (roots B).card := by
    have hl : ∑ x ∈ children B, indepNeighborsCard G x ≤
        ∑ _ ∈ children B, (roots B).card :=
      sum_le_sum (fun _ hx => child_count_roots B hc ((mem_children B _).mp hx))
    simpa using hl
  apply l_le_of_sum G
  calc
    ∑ x, indepNeighborsCard G x ≤
        (roots B).card * 2 + (children B).card * ((roots B).card + 1) := by
      rw [Nat.mul_add, Nat.mul_one, hsum]
      omega
    _ ≤ (roots B).card * d + (children B).card * d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hrootcard)
    _ ≤ d * Fintype.card α := by
      rw [← Nat.add_mul, Nat.mul_comm d]
      exact Nat.mul_le_mul_right _ (by omega)

end OMA.W133Gap

namespace OMA.W133NoFive

open SimpleGraph

private def NoC4 {α : Type} (G : SimpleGraph α) : Prop :=
  ∀ a b c d : α, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False

private def NoC5 {α : Type} (G : SimpleGraph α) : Prop :=
  ∀ a b c d e : α, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e → False

/-- `f 0, …, f (m - 1)` is an induced path inside `A`. -/
private def IP {α : Type} (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (m : ℕ) : Prop :=
  (∀ i, i < m → f i ∈ A) ∧ (∀ i j, i < m → j < m → f i = f j → i = j) ∧
  (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i))

/-- `W` is an independent set of neighbours of `v` inside `A`. -/
private def Fan {α : Type} (G : SimpleGraph α) (A : Finset α) (v : α) (W : Finset α) : Prop :=
  W ⊆ A ∧ (∀ x ∈ W, G.Adj v x) ∧ (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y)

/-- `lam v` is the largest size of an independent set of neighbours of `v` inside `A`. -/
private def IsLam {α : Type} (G : SimpleGraph α) (A : Finset α) (lam : α → ℕ) : Prop :=
  ∀ v, (∀ W, Fan G A v W → W.card ≤ lam v) ∧ ∃ W, Fan G A v W ∧ W.card = lam v

private lemma exists_lam {α : Type} (G : SimpleGraph α) (A : Finset α) :
    ∃ lam : α → ℕ, IsLam G A lam := by
  classical
  have h : ∀ v, ∃ k, (∀ W, Fan G A v W → W.card ≤ k) ∧ ∃ W, Fan G A v W ∧ W.card = k := by
    intro v
    have hne : (A.powerset.filter (fun W => Fan G A v W)).Nonempty := by
      refine ⟨∅, ?_⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.empty_subset _, Finset.empty_subset _, ?_, ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
    obtain ⟨W0, hW0, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    rw [Finset.mem_filter] at hW0
    refine ⟨W0.card, ?_, W0, hW0.2, rfl⟩
    intro W hW
    apply hmax
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hW.1, hW⟩
  choose lam hlam using h
  exact ⟨lam, hlam⟩

/-- A set of naturals in a window of length `N` with no two consecutive elements has at most
`(N + 1) / 2` elements. -/
private lemma card_nonconsec (T : Finset ℕ) (c N : ℕ) (h1 : ∀ a ∈ T, c ≤ a ∧ a < c + N)
    (h2 : ∀ a ∈ T, ∀ b ∈ T, a + 1 ≠ b) : 2 * T.card ≤ N + 1 := by
  have h : T.card ≤ (Finset.range ((N + 1) / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun a => (a - c) / 2) ?_ ?_
    · intro a ha
      have ha' : a ∈ T := ha
      have := h1 a ha'
      show (a - c) / 2 ∈ Finset.range ((N + 1) / 2)
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      have ha' : a ∈ T := ha
      have hb' : b ∈ T := hb
      have hab' : (a - c) / 2 = (b - c) / 2 := hab
      have := h1 a ha'
      have := h1 b hb'
      have := h2 a ha' b hb'
      have := h2 b hb' a ha'
      omega
  rw [Finset.card_range] at h
  omega

private lemma IP_rev {α : Type} (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (m : ℕ)
    (hP : IP G A f m) : IP G A (fun i => f (m - 1 - i)) m := by
  obtain ⟨hPA, hinj, hadj⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    show f (m - 1 - i) ∈ A
    exact hPA _ (by omega)
  · intro i j hi hj hij
    have hij' : f (m - 1 - i) = f (m - 1 - j) := hij
    have := hinj _ _ (by omega) (by omega) hij'
    omega
  · intro i j hi hj
    show G.Adj (f (m - 1 - i)) (f (m - 1 - j)) ↔ i + 1 = j ∨ j + 1 = i
    rw [hadj _ _ (by omega) (by omega)]
    omega

/-- The count at the end `f 0` of an induced path: either a vertex of the fan `W` extends the
path at that end, or the path has at least `2 * W.card + 1` vertices. -/
private lemma front {α : Type} (G : SimpleGraph α) (hC4 : NoC4 G) (hC5 : NoC5 G)
    (A : Finset α) (f : ℕ → α) (m : ℕ) (hP : IP G A f m) (hm : 2 ≤ m) (W : Finset α)
    (hW : Fan G A (f 0) W) :
    (∃ g : ℕ → α, IP G A g (m + 1) ∧ g m = f (m - 1)) ∨ W.card ≤ 1 ∨ 2 * W.card + 1 ≤ m := by
  classical
  obtain ⟨hPA, hinj, hadj⟩ := hP
  obtain ⟨hWA, hWadj, hWind⟩ := hW
  have hx1 : G.Adj (f 0) (f 1) := (hadj 0 1 (by omega) (by omega)).2 (Or.inl rfl)
  have hoff : ∀ w ∈ W, w ≠ f 1 → ∀ j, j < m → w ≠ f j := by
    intro w hw hw1 j hj hwj
    have h := hWadj w hw
    rw [hwj] at h
    have h2 := (hadj 0 j (by omega) hj).1 h
    have hj1 : j = 1 := by omega
    rw [hj1] at hwj
    exact hw1 hwj
  by_cases hext : ∃ w ∈ W, w ≠ f 1 ∧ ∀ i, 1 ≤ i → i < m → ¬ G.Adj w (f i)
  · left
    obtain ⟨w, hw, hw1, hfree⟩ := hext
    have hg0 : (fun i => if i = 0 then w else f (i - 1)) 0 = w := by simp
    have hgs : ∀ i, 0 < i → (fun i => if i = 0 then w else f (i - 1)) i = f (i - 1) := by
      intro i hi
      have hi0 : i ≠ 0 := by omega
      simp [hi0]
    generalize (fun i => if i = 0 then w else f (i - 1)) = g at hg0 hgs
    refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, hg0]
        exact hWA hw
      · rw [hgs i h0]
        exact hPA _ (by omega)
    · intro i j hi hj hij
      rcases Nat.eq_zero_or_pos i with h0 | h0 <;> rcases Nat.eq_zero_or_pos j with h1 | h1
      · omega
      · rw [h0, hg0, hgs j h1] at hij
        exact absurd hij (hoff w hw hw1 (j - 1) (by omega))
      · rw [h1, hg0, hgs i h0] at hij
        exact absurd hij.symm (hoff w hw hw1 (i - 1) (by omega))
      · rw [hgs i h0, hgs j h1] at hij
        have := hinj (i - 1) (j - 1) (by omega) (by omega) hij
        omega
    · intro i j hi hj
      rcases Nat.eq_zero_or_pos i with h0 | h0 <;> rcases Nat.eq_zero_or_pos j with h1 | h1
      · rw [h0, h1]
        constructor
        · intro h
          exact (G.irrefl h).elim
        · intro h
          omega
      · rw [h0, hg0, hgs j h1]
        constructor
        · intro h
          by_contra hne
          exact hfree (j - 1) (by omega) (by omega) h
        · intro h
          have hj1 : j - 1 = 0 := by omega
          rw [hj1]
          exact (hWadj w hw).symm
      · rw [h1, hg0, hgs i h0]
        constructor
        · intro h
          by_contra hne
          exact hfree (i - 1) (by omega) (by omega) h.symm
        · intro h
          have hi1 : i - 1 = 0 := by omega
          rw [hi1]
          exact hWadj w hw
      · rw [hgs i h0, hgs j h1, hadj (i - 1) (j - 1) (by omega) (by omega)]
        omega
    · exact hgs m (by omega)
  · right
    push Not at hext
    have hbad : (W.filter (fun w => ¬ (w ≠ f 1 ∧ ¬ G.Adj w (f 1)))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      have ha' : a = f 1 ∨ G.Adj a (f 1) := by
        by_contra h
        push Not at h
        exact ha.2 ⟨h.1, h.2⟩
      have hb' : b = f 1 ∨ G.Adj b (f 1) := by
        by_contra h
        push Not at h
        exact hb.2 ⟨h.1, h.2⟩
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact hab (ha'.trans hb'.symm)
      · rw [← ha'] at hb'
        exact hWind b hb.1 a ha.1 (Ne.symm hab) hb'
      · rw [← hb'] at ha'
        exact hWind a ha.1 b hb.1 hab ha'
      · exact hC4 (f 0) a (f 1) b (hWadj a ha.1) ha' hb'.symm (hWadj b hb.1).symm hx1.ne hab
    have hclean : ∀ w ∈ W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1)),
        ∃ i, 4 ≤ i ∧ i < m ∧ G.Adj w (f i) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwW, hw1, hwq⟩ := hw
      obtain ⟨i, hi1, him, hi⟩ := hext w hwW hw1
      refine ⟨i, ?_, him, hi⟩
      by_contra hlt
      have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hwq hi
      · exact hC4 (f 0) w (f 2) (f 1) (hWadj w hwW) hi
          ((hadj 2 1 (by omega) (by omega)).2 (Or.inr rfl)) hx1.symm
          (fun h => by have := hinj 0 2 (by omega) (by omega) h; omega) hw1
      · exact hC5 (f 0) w (f 3) (f 2) (f 1) (hWadj w hwW) hi
          ((hadj 3 2 (by omega) (by omega)).2 (Or.inr rfl))
          ((hadj 2 1 (by omega) (by omega)).2 (Or.inr rfl)) hx1.symm
          (fun h => by have := hinj 0 3 (by omega) (by omega) h; omega)
          (fun h => by have := hinj 0 2 (by omega) (by omega) h; omega)
          (hoff w hwW hw1 2 (by omega)) hw1
          (fun h => by have := hinj 3 1 (by omega) (by omega) h; omega)
    choose! b hb using hclean
    have hmemC : ∀ w, w ∈ W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1)) → w ∈ W ∧ w ≠ f 1 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact ⟨hw.1, hw.2.1⟩
    have hinjb : Set.InjOn b (W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1)) : Finset α) := by
      intro w hw w' hw' hbb
      have hw2 := hmemC w hw
      have hw2' := hmemC w' hw'
      have e := hb w hw
      have e' := hb w' hw'
      by_contra hne
      rw [← hbb] at e'
      exact hC4 (f 0) w (f (b w)) w' (hWadj w hw2.1) e.2.2 e'.2.2.symm (hWadj w' hw2'.1).symm
        (fun h => by have := hinj 0 (b w) (by omega) (by omega) h; omega) hne
    have hTcard := Finset.card_image_of_injOn hinjb
    have h1 : ∀ a ∈ (W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1))).image b,
        4 ≤ a ∧ a < 4 + (m - 4) := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      have := hb w hw
      omega
    have h2 : ∀ a ∈ (W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1))).image b,
        ∀ a' ∈ (W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1))).image b, a + 1 ≠ a' := by
      intro a ha a' ha' h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 ha'
      have hw2 := hmemC w hw
      have hw2' := hmemC w' hw'
      have e := hb w hw
      have e' := hb w' hw'
      have e1 := e'.2.2
      rw [← h] at e1
      have hlt : b w + 1 < m := by omega
      exact hC5 (f 0) w (f (b w)) (f (b w + 1)) w' (hWadj w hw2.1) e.2.2
        ((hadj (b w) (b w + 1) (by omega) hlt).2 (Or.inl rfl)) e1.symm (hWadj w' hw2'.1).symm
        (fun h => by have := hinj 0 (b w) (by omega) (by omega) h; omega)
        (fun h => by have := hinj 0 (b w + 1) (by omega) hlt h; omega)
        (hoff w hw2.1 hw2.2 (b w + 1) hlt)
        (fun hww => by rw [hww] at h; omega)
        (fun h => hoff w' hw2'.1 hw2'.2 (b w) (by omega) h.symm)
    have hT := card_nonconsec _ 4 (m - 4) h1 h2
    have hsplit := Finset.card_filter_add_card_filter_not (s := W)
      (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1))
    by_cases hW1 : W.card ≤ 1
    · left
      exact hW1
    · right
      have hpos : 0 < (W.filter (fun w => w ≠ f 1 ∧ ¬ G.Adj w (f 1))).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
      have := hb w hw
      omega

/-- Deleting `v` lowers the sum of the local independence numbers by at most `2 * lam v`. -/
private lemma prune {α : Type} [DecidableEq α] (G : SimpleGraph α) (hC4 : NoC4 G)
    (A : Finset α) (v : α) (hv : v ∈ A) (lam lam' : α → ℕ)
    (hlam : IsLam G A lam) (hlam' : IsLam G (A.erase v) lam') :
    ∑ x ∈ A, lam x ≤ ∑ x ∈ A.erase v, lam' x + 2 * lam v := by
  classical
  have hloss : ∀ x ∈ A.erase v, lam x ≤ lam' x + 1 := by
    intro x hx
    obtain ⟨W, hW, hWc⟩ := (hlam x).2
    have hF : Fan G (A.erase v) x (W.erase v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hW.1 hy.2⟩
      · intro y hy
        exact hW.2.1 y (Finset.mem_of_mem_erase hy)
      · intro y hy z hz hyz
        exact hW.2.2 y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
    have h1 := (hlam' x).1 _ hF
    have h2 : W.card - 1 ≤ (W.erase v).card := Finset.pred_card_le_card_erase
    omega
  have hkeep : ∀ x W, Fan G A x W → v ∉ W → W.card ≤ lam' x := by
    intro x W hW hvW
    apply (hlam' x).1
    exact ⟨fun y hy => Finset.mem_erase.2 ⟨fun h => hvW (h ▸ hy), hW.1 hy⟩, hW.2.1, hW.2.2⟩
  have hLadj : ∀ x ∈ (A.erase v).filter (fun x => lam' x < lam x), G.Adj v x := by
    intro x hx
    obtain ⟨-, hlt⟩ := Finset.mem_filter.1 hx
    by_contra hnadj
    obtain ⟨W, hW, hWc⟩ := (hlam x).2
    have := hkeep x W hW (fun h => hnadj (hW.2.1 v h).symm)
    omega
  have hLfan : Fan G A v ((A.erase v).filter (fun x => lam' x < lam x)) := by
    refine ⟨?_, hLadj, ?_⟩
    · intro x hx
      exact Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
    · intro x hx y hy hxy hadj
      obtain ⟨-, hlt⟩ := Finset.mem_filter.1 hx
      have hyA := (Finset.mem_filter.1 hy).1
      have hvx := hLadj x hx
      have hvy := hLadj y hy
      obtain ⟨W, hW, hWc⟩ := (hlam x).2
      by_cases hvW : v ∈ W
      · have hyW : y ∉ W := fun h => hW.2.2 v hvW y h hvy.ne hvy
        have hyW' : y ∉ W.erase v := fun h => hyW (Finset.mem_of_mem_erase h)
        have hF : Fan G (A.erase v) x (insert y (W.erase v)) := by
          refine ⟨?_, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.1 hz with hzy | hz
            · rw [hzy]
              exact hyA
            · rw [Finset.mem_erase] at hz ⊢
              exact ⟨hz.1, hW.1 hz.2⟩
          · intro z hz
            rcases Finset.mem_insert.1 hz with hzy | hz
            · rw [hzy]
              exact hadj
            · exact hW.2.1 z (Finset.mem_of_mem_erase hz)
          · intro z hz z' hz' hne
            rcases Finset.mem_insert.1 hz with hzy | hz <;>
              rcases Finset.mem_insert.1 hz' with hzy' | hz'
            · exact absurd (hzy.trans hzy'.symm) hne
            · rw [hzy]
              intro h
              exact hC4 x v y z' (hW.2.1 v hvW) hvy h
                (hW.2.1 z' (Finset.mem_of_mem_erase hz')).symm hadj.ne
                (Finset.mem_erase.1 hz').1.symm
            · rw [hzy']
              intro h
              exact hC4 x v y z (hW.2.1 v hvW) hvy h.symm
                (hW.2.1 z (Finset.mem_of_mem_erase hz)).symm hadj.ne
                (Finset.mem_erase.1 hz).1.symm
            · exact hW.2.2 z (Finset.mem_of_mem_erase hz) z' (Finset.mem_of_mem_erase hz') hne
        have h1 := (hlam' x).1 _ hF
        have h2 : (insert y (W.erase v)).card = (W.erase v).card + 1 :=
          Finset.card_insert_of_notMem hyW'
        have h3 : (W.erase v).card = W.card - 1 := Finset.card_erase_of_mem hvW
        have h4 : 0 < W.card := Finset.card_pos.2 ⟨v, hvW⟩
        omega
      · have := hkeep x W hW hvW
        omega
  have hLcard := (hlam v).1 _ hLfan
  have hs : ∑ x ∈ A.erase v, lam x ≤
      ∑ x ∈ A.erase v, lam' x + ((A.erase v).filter (fun x => lam' x < lam x)).card := by
    have hpt : ∀ x ∈ A.erase v, lam x ≤ lam' x + (if lam' x < lam x then 1 else 0) := by
      intro x hx
      have := hloss x hx
      split_ifs <;> omega
    calc ∑ x ∈ A.erase v, lam x
        ≤ ∑ x ∈ A.erase v, (lam' x + (if lam' x < lam x then 1 else 0)) := Finset.sum_le_sum hpt
      _ = ∑ x ∈ A.erase v, lam' x + ∑ x ∈ A.erase v, (if lam' x < lam x then 1 else 0) :=
          Finset.sum_add_distrib
      _ = ∑ x ∈ A.erase v, lam' x + ((A.erase v).filter (fun x => lam' x < lam x)).card := by
          rw [Finset.card_filter]
  have hsplit : lam v + ∑ x ∈ A.erase v, lam x = ∑ x ∈ A, lam x := Finset.add_sum_erase A lam hv
  omega

/-- The induced path theorem for graphs with no 4-cycle and no 5-cycle. -/
private theorem core {α : Type} [DecidableEq α] (G : SimpleGraph α) (hC4 : NoC4 G) (hC5 : NoC5 G)
    (d g : ℕ) (hd : 1 ≤ d) (hg : g = 2 * d ∨ g = 2 * d + 1) :
    ∀ (k : ℕ) (A : Finset α), A.card = k → ∀ lam : α → ℕ, IsLam G A lam →
      g * A.card < ∑ v ∈ A, lam v → ∃ (f : ℕ → α) (m : ℕ), IP G A f m ∧ g + 3 ≤ m := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA lam _ hsum
    rw [Finset.card_eq_zero] at hA
    subst hA
    simp at hsum
  | succ k ih =>
    intro A hA lam hlam hsum
    by_cases hlow : ∃ v ∈ A, lam v ≤ d
    · obtain ⟨v, hv, hvd⟩ := hlow
      obtain ⟨lam', hlam'⟩ := exists_lam G (A.erase v)
      have hcard : (A.erase v).card = k := by
        rw [Finset.card_erase_of_mem hv, hA]
        rfl
      have hpr := prune G hC4 A v hv lam lam' hlam hlam'
      have hsum' : g * (A.erase v).card < ∑ x ∈ A.erase v, lam' x := by
        rw [hcard]
        rw [hA] at hsum
        have h3 : g * (k + 1) = g * k + g := by ring
        rw [h3] at hsum
        rcases hg with hg | hg <;> omega
      obtain ⟨f, m, hP, hm⟩ := ih (A.erase v) hcard lam' hlam' hsum'
      exact ⟨f, m, ⟨fun i hi => Finset.mem_of_mem_erase (hP.1 i hi), hP.2.1, hP.2.2⟩, hm⟩
    · push Not at hlow
      have hy : ∃ y ∈ A, g < lam y := by
        by_contra hno
        push Not at hno
        have h1 := Finset.sum_le_card_nsmul A lam g hno
        rw [smul_eq_mul, Nat.mul_comm] at h1
        exact absurd hsum (not_lt.2 h1)
      obtain ⟨y, hyA, hyg⟩ := hy
      have hQ1 : ∃ f : ℕ → α, IP G A f 1 ∧ f (1 - 1) = y := by
        refine ⟨fun _ => y, ⟨fun _ _ => hyA, ?_, ?_⟩, rfl⟩
        · intro i j hi hj _
          omega
        · intro i j hi hj
          constructor
          · intro h
            exact (G.irrefl h).elim
          · intro h
            omega
      have hQb : ∀ m, (∃ f : ℕ → α, IP G A f m ∧ f (m - 1) = y) → m ≤ A.card := by
        rintro m ⟨f, ⟨hPA, hinj, -⟩, -⟩
        have h := Finset.card_le_card_of_injOn (s := Finset.range m) (t := A) f
          (by
            intro i hi
            have hi' : i < m := by simpa using hi
            show f i ∈ A
            exact hPA i hi')
          (by
            intro i hi j hj hij
            have hi' : i < m := by simpa using hi
            have hj' : j < m := by simpa using hj
            exact hinj i j hi' hj' hij)
        rwa [Finset.card_range] at h
      have hQM := Nat.findGreatest_spec (P := fun m => ∃ f : ℕ → α, IP G A f m ∧ f (m - 1) = y)
        (hQb 1 hQ1) hQ1
      have hmax : ∀ m, (∃ f : ℕ → α, IP G A f m ∧ f (m - 1) = y) →
          m ≤ Nat.findGreatest (fun m => ∃ f : ℕ → α, IP G A f m ∧ f (m - 1) = y) A.card :=
        fun m hm => Nat.le_findGreatest (hQb m hm) hm
      generalize Nat.findGreatest (fun m => ∃ f : ℕ → α, IP G A f m ∧ f (m - 1) = y) A.card = M
        at hQM hmax
      obtain ⟨f, hP, hfy⟩ := hQM
      have hM1 : 1 ≤ M := hmax 1 hQ1
      obtain ⟨W, hW, hWc⟩ := (hlam (f 0)).2
      have hf0 : f 0 ∈ A := hP.1 0 (by omega)
      have hWd : d + 1 ≤ W.card := by
        rw [hWc]
        exact hlow (f 0) hf0
      have hM2 : 2 ≤ M := by
        by_contra hlt
        have hM : M = 1 := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < W.card)
        have hf0y : f 0 = y := by
          rw [← hfy, hM]
        have hwy : G.Adj y w := hf0y ▸ hW.2.1 w hw
        have hQ2 : ∃ f : ℕ → α, IP G A f 2 ∧ f (2 - 1) = y := by
          refine ⟨fun i => if i = 0 then w else y, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro i _
            by_cases h : i = 0
            · simp [h, hW.1 hw]
            · simp [h, hyA]
          · intro i j hi hj hij
            by_cases h : i = 0 <;> by_cases h' : j = 0
            · omega
            · simp [h, h'] at hij
              exact absurd hij hwy.ne'
            · simp [h, h'] at hij
              exact absurd hij hwy.ne
            · omega
          · intro i j hi hj
            by_cases h : i = 0 <;> by_cases h' : j = 0
            · simp [h, h']
            · have hj1 : j = 1 := by omega
              simp [h, hj1, hwy.symm]
            · have hi1 : i = 1 := by omega
              simp [h', hi1, hwy]
            · have hi1 : i = 1 := by omega
              have hj1 : j = 1 := by omega
              simp [hi1, hj1]
          · simp
        have := hmax 2 hQ2
        omega
      rcases front G hC4 hC5 A f M hP hM2 W hW with ⟨g', hg', hg'y⟩ | hW1 | hWM
      · exfalso
        have hQ : ∃ f : ℕ → α, IP G A f (M + 1) ∧ f (M + 1 - 1) = y := by
          refine ⟨g', hg', ?_⟩
          rw [Nat.add_sub_cancel, hg'y, hfy]
        have := hmax _ hQ
        omega
      · omega
      · have hMd : 2 * d + 3 ≤ M := by omega
        rcases hg with hg | hg
        · exact ⟨f, M, hP, by omega⟩
        · by_cases hbig : 2 * d + 4 ≤ M
          · exact ⟨f, M, hP, by omega⟩
          · have hrev := IP_rev G A f M hP
            obtain ⟨Y, hY, hYc⟩ := (hlam y).2
            have hY' : Fan G A ((fun i => f (M - 1 - i)) 0) Y := by
              show Fan G A (f (M - 1 - 0)) Y
              rw [Nat.sub_zero, hfy]
              exact hY
            rcases front G hC4 hC5 A _ M hrev hM2 Y hY' with ⟨g', hg', -⟩ | hY1 | hYM
            · exact ⟨g', M + 1, hg', by omega⟩
            · omega
            · omega

private lemma isLam_univ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    IsLam G Finset.univ (indepNeighborsCard G) := by
  intro v
  constructor
  · intro W hW
    exact OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.card_le_indepNeighborsCard
      G v W hW.2.1
      (fun x hx y hy hxy => hW.2.2 x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hxy)
  · obtain ⟨S, hS, hI, hc⟩ :=
      OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G v
    exact ⟨S, ⟨Finset.subset_univ _, hS,
      fun x hx y hy hxy => hI (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy⟩, hc⟩

/-- No 4-cycle, no 5-cycle and an induced path on six vertices: `l G ≤ path G - 2`. -/
private theorem noFive_bound {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hC4 : NoC4 G) (hC5 : NoC5 G) (hp : 6 ≤ SimpleGraph.path G) :
    (2 : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ) := by
  classical
  have key : ∑ v, indepNeighborsCard G v ≤ (SimpleGraph.path G - 2) * Fintype.card α := by
    by_contra hlt
    push Not at hlt
    obtain ⟨f, m, hP, hm⟩ := core G hC4 hC5 ((SimpleGraph.path G - 2) / 2) (SimpleGraph.path G - 2)
      (by omega) (by omega) (Finset.univ.card) Finset.univ rfl (indepNeighborsCard G)
      (isLam_univ G) (by rw [Finset.card_univ]; exact hlt)
    have := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.le_path_of_fun
      G f m hP.2.1 hP.2.2
    omega
  have hkey : (∑ v, (indepNeighborsCard G v : ℝ)) ≤
      ((SimpleGraph.path G : ℝ) - 2) * Fintype.card α := by
    have h : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤
        (((SimpleGraph.path G - 2) * Fintype.card α : ℕ) : ℝ) := by exact_mod_cast key
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ SimpleGraph.path G), Nat.cast_sum] at h
    exact_mod_cast h
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  by_cases hn : Fintype.card α = 0
  · have hp' : (6 : ℝ) ≤ (SimpleGraph.path G : ℝ) := by exact_mod_cast hp
    simp only [hn, Nat.cast_zero, div_zero]
    linarith
  · have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
    exact hkey

end OMA.W133NoFive

namespace OMAGraph133RadiusLayers
open SimpleGraph Finset

section Geometry
variable {V : Type*} (G : SimpleGraph V)

/-- Two distinct vertices have at most one common neighbour when there is no square. -/
theorem common_eq (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {x p s t : V}
    (hs : G.Adj x s) (hsp : G.Adj s p) (ht : G.Adj x t)
    (htp : G.Adj t p) (hxp : x ≠ p) : s = t := by
  by_contra hst
  exact hC ⟨x, s, p, t, hs.ne, hxp, ht.ne, hsp.ne, hst,
    htp.ne.symm, hs, hsp, htp.symm, ht.symm⟩

/-- At an eccentricity-at-most-two center an outer vertex has extended distance two. -/
theorem outer_edist_two {c x : V} (hc : G.eccent c ≤ 2)
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) : G.edist c x = 2 := by
  apply le_antisymm (G.edist_le_eccent.trans hc)
  by_contra h
  have hd : G.edist c x ≤ 1 := ENat.lt_two_iff.mp (lt_of_not_ge h)
  rcases (G.edist_le_one_iff_adj_or_eq).mp hd with he | he
  · exact hx.2 he
  · exact hx.1 he.symm

/-- Every outer vertex has a unique parent among the root's neighbors. -/
theorem outer_has_unique_parent (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    {c x : V} (hc : G.eccent c ≤ 2) (hx : (x ≠ c ∧ ¬ G.Adj c x)) :
    ∃! a, (G.Adj c a ∧ G.Adj a x) := by
  obtain ⟨_, _, a, ha⟩ := (G.edist_eq_two_iff.mp
    (outer_edist_two G hc hx))
  have hpa := G.mem_commonNeighbors.mp ha
  refine ⟨a, ⟨hpa.1, hpa.2.symm⟩, ?_⟩
  intro b hb
  exact common_eq G hC hb.1 hb.2 hpa.1 hpa.2.symm hx.1.symm

/-- No outer edge can lie inside one fiber of the parent relation. -/
theorem outer_edge_parents_ne (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) {c x y a b : V}
    (ha : (G.Adj c a ∧ G.Adj a x)) (hb : (G.Adj c b ∧ G.Adj b y))
    (hxy : G.Adj x y) : a ≠ b := by
  intro h
  subst b
  exact hT ⟨a, x, y, ha.2, hxy, hb.2.symm⟩

/-- Every outer vertex has at most one neighbor in any fixed parent fiber. -/
theorem fixed_fiber_neighbor_unique (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {c x y z b : V}
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) (hy : (G.Adj c b ∧ G.Adj b y)) (hz : (G.Adj c b ∧ G.Adj b z))
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  exact common_eq G hC hxy hy.2.symm hxz hz.2.symm
    (fun he => hx.2 (he.symm ▸ hy.1))

/-- All edges are either center-to-inner, parent-to-outer, or outer-to-outer.
This is the geometric edge partition behind the counting identity. -/
theorem edge_partition (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) {c x y : V} (hxy : G.Adj x y) :
    (x = c ∧ G.Adj c y) ∨ (y = c ∧ G.Adj c x) ∨
    ((y ≠ c ∧ ¬ G.Adj c y) ∧ (G.Adj c x ∧ G.Adj x y)) ∨
    ((x ≠ c ∧ ¬ G.Adj c x) ∧ (G.Adj c y ∧ G.Adj y x)) ∨
    ((x ≠ c ∧ ¬ G.Adj c x) ∧ (y ≠ c ∧ ¬ G.Adj c y)) := by
  classical
  by_cases hxc : x = c
  · exact Or.inl ⟨hxc, hxc ▸ hxy⟩
  by_cases hyc : y = c
  · exact Or.inr (Or.inl ⟨hyc, hyc ▸ hxy.symm⟩)
  by_cases hcx : G.Adj c x
  · have hcy : ¬ G.Adj c y := fun h => hT ⟨c, x, y, hcx, hxy, h.symm⟩
    exact Or.inr (Or.inr (Or.inl ⟨⟨hyc, hcy⟩, hcx, hxy⟩))
  by_cases hcy : G.Adj c y
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hxc, hcx⟩, hcy, hxy.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hxc, hcx⟩, ⟨hyc, hcy⟩⟩)))

end Geometry

variable {V : Type*} [Fintype V]

/-- The radius-two root and parent edges have cardinality exactly (n-1);
all remaining edges are edges of the induced outer subgraph. -/
theorem edge_count_eq (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2) :
    Nat.card G.edgeSet = Fintype.card V - 1 +
      Nat.card (G.induce {x | (x ≠ c ∧ ¬ G.Adj c x)}).edgeSet := by
  classical
  let prev : V → V := fun x =>
    if hx : (x ≠ c ∧ ¬ G.Adj c x) then Classical.choose (outer_has_unique_parent G hC hc hx).exists
    else c
  have hparent (x : V) (hx : (x ≠ c ∧ ¬ G.Adj c x)) : (G.Adj c (prev x) ∧ G.Adj (prev x) x) := by
    simp only [prev, dif_pos hx]
    exact Classical.choose_spec (outer_has_unique_parent G hC hc hx).exists
  have hprevInner (x : V) (hx : G.Adj c x) : prev x = c := by
    have hno : ¬ (x ≠ c ∧ ¬ G.Adj c x) := fun h => h.2 hx
    simp only [prev, dif_neg hno]
  have hprevAdj (x : V) (hx : x ≠ c) : G.Adj (prev x) x := by
    by_cases hxO : (x ≠ c ∧ ¬ G.Adj c x)
    · exact (hparent x hxO).2
    · have hh : G.Adj c x := by
        by_contra hn
        exact hxO ⟨hx, hn⟩
      rw [hprevInner x hh]
      exact hh
  have hprevNotOuter (x : V) : ¬ (prev x ≠ c ∧ ¬ G.Adj c (prev x)) := by
    by_cases hx : (x ≠ c ∧ ¬ G.Adj c x)
    · exact fun hh => hh.2 (hparent x hx).1
    · simp only [prev, dif_neg hx]
      exact fun hh => hh.1 rfl

  let treeEdges := (Finset.univ.erase c).image (fun x => s(x, prev x))
  let outerVerts : Finset V := Finset.univ.filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v)
  let inOuter : Sym2 V → Prop := fun e => e.toFinset ⊆ outerVerts

  have hinj : Set.InjOn (fun x => (s(x, prev x) : Sym2 V))
      ↑(Finset.univ.erase c : Finset V) := by
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · have hxne := (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1
      have hyne := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1
      have hn := hprevNotOuter y
      rw [← h.1] at hn
      have hcx : G.Adj c x := by
        by_contra hno
        exact hn ⟨hxne,hno⟩
      exact (hyne (h.2.symm.trans (hprevInner x hcx))).elim

  have hcardTree : treeEdges.card = Fintype.card V - 1 := by
    change ((Finset.univ.erase c).image (fun x => s(x, prev x))).card = _
    rw [Finset.card_image_iff.mpr hinj, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ]

  have htree : treeEdges = G.edgeFinset.filter (fun e => ¬ inOuter e) := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      have hxne := (Finset.mem_erase.mp hx).1
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (G.mem_edgeSet.mpr (hprevAdj x hxne).symm), ?_⟩
      intro h
      have hv : prev x ∈ (s(x,prev x) : Sym2 V).toFinset :=
        Sym2.mem_toFinset.mpr (by simp)
      have hmem := h hv
      exact hprevNotOuter x (Finset.mem_filter.mp hmem).2
    · intro he
      obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
      obtain ⟨heG,hno⟩ := Finset.mem_filter.mp he
      have hxy : G.Adj x y := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG)
      rcases edge_partition G hT hxy with h | h | h | h | h
      · refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
          ⟨h.2.ne.symm, Finset.mem_univ _⟩, ?_⟩
        change s(y,prev y) = s(x,y)
        rw [h.1, hprevInner y h.2]
        exact Sym2.eq_swap
      · refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr
          ⟨h.2.ne.symm, Finset.mem_univ _⟩, ?_⟩
        change s(x,prev x) = s(x,y)
        rw [h.1, hprevInner x h.2]
      · have heq : prev y = x := common_eq G hC (hparent y h.1).1
          (hparent y h.1).2 h.2.1 h.2.2 h.1.1.symm
        refine Finset.mem_image.mpr
          ⟨y, Finset.mem_erase.mpr ⟨h.1.1, Finset.mem_univ _⟩, ?_⟩
        change s(y,prev y) = s(x,y)
        rw [heq]
        exact Sym2.eq_swap
      · have heq : prev x = y := common_eq G hC (hparent x h.1).1
          (hparent x h.1).2 h.2.1 h.2.2 h.1.1.symm
        refine Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨h.1.1, Finset.mem_univ _⟩, ?_⟩
        change s(x,prev x) = s(x,y)
        rw [heq]
      · exfalso
        apply hno
        intro v hv
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩

  have houterSet : (↑outerVerts : Set V) = {x | (x ≠ c ∧ ¬ G.Adj c x)} := by
    ext x
    simp [outerVerts]
  have houterCard : (G.edgeFinset.filter inOuter).card =
      Nat.card (G.induce (↑outerVerts : Set V)).edgeSet := by
    change (G.edgeFinset.filter (fun e => e.toFinset ⊆ outerVerts)).card = _
    rw [G.card_filter_edgeFinset_toFinset_subset outerVerts,
      SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hGcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hcount := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) inOuter
  rw [← htree, hcardTree, houterCard, houterSet, ← hGcard] at hcount
  omega

/-- The induced outer graph has degree at most the center degree minus one. -/
theorem outer_neighbor_card_le_center_sub_one (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) :
    Nat.card ((G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).neighborSet x) ≤
      Nat.card (G.neighborSet c) - 1 := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  let par (v : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : V :=
    Classical.choose (outer_has_unique_parent G hC hc v.property).exists
  have hp (v : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : (G.Adj c (par v) ∧ G.Adj (par v) v.val) :=
    Classical.choose_spec (outer_has_unique_parent G hC hc v.property).exists
  let S := (G.neighborFinset c).erase (par x)
  have hxmem : par x ∈ G.neighborFinset c :=
    (G.mem_neighborFinset c (par x)).mpr (hp x).1
  let f (y : H.neighborSet x) : {a : V // a ∈ S} :=
    ⟨par y.val, Finset.mem_erase.mpr
      ⟨(outer_edge_parents_ne G hT (hp x) (hp y.val) y.property).symm,
        (G.mem_neighborFinset c (par y.val)).mpr (hp y.val).1⟩⟩
  have hinj : Function.Injective f := by
    intro y z he
    have heq : par y.val = par z.val := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply fixed_fiber_neighbor_unique G hC x.property (hp y.val) ?_ y.property z.property
    rw [heq]
    exact hp z.val
  have hle := Fintype.card_le_of_injective f hinj
  change Fintype.card (H.neighborSet x) ≤ Fintype.card {a : V // a ∈ S} at hle
  rw [Fintype.card_coe] at hle
  change Fintype.card (H.neighborSet x) ≤ ((G.neighborFinset c).erase (par x)).card at hle
  rw [Finset.card_erase_of_mem hxmem, G.card_neighborFinset_eq_degree,
    ← G.card_neighborSet_eq_degree] at hle
  simpa only [Nat.card_eq_fintype_card] using hle

/-- Handshaking in the outer graph converts the degree cap to an edge cap. -/
theorem outer_edges_double_le (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2) :
    2 * Nat.card (G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).edgeSet ≤
      (Nat.card (G.neighborSet c) - 1) * Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  have hsum : ∑ x, H.degree x = 2 * Nat.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  calc
    2 * Nat.card H.edgeSet = ∑ x, H.degree x := hsum.symm
    _ ≤ ∑ _x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (Nat.card (G.neighborSet c) - 1) := by
      apply Finset.sum_le_sum
      intro x _
      have hh := outer_neighbor_card_le_center_sub_one G c hT hC hc x
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hh
      exact hh
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- The exact cardinality of the center, inner and outer layers. -/
theorem center_layer_card_count (G : SimpleGraph V) (c : V) :
    Fintype.card V = 1 + Nat.card (G.neighborSet c) +
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  let W := (Finset.univ : Finset V).erase c
  have hinner : W.filter (G.Adj c) = G.neighborFinset c := by
    ext x
    simp only [W, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  have hOuter : W.filter (fun x => ¬ G.Adj c x) =
      (Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v) := by
    ext x
    simp [W]
  have hOuterCard : ((Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v)).card =
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := W) (G.Adj c)
  rw [hinner, hOuter, hOuterCard, G.card_neighborFinset_eq_degree,
    ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h
  have hcW : W.card = Fintype.card V - 1 := by simp [W]
  rw [hcW] at h
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

/-- If edge density exceeds the center degree, the outer layer has more than
d(d-1) vertices, where d is the center degree. -/
theorem dense_center_outer_card_gt (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (hpos : 1 ≤ Nat.card (G.neighborSet c))
    (hdense : Nat.card (G.neighborSet c) * Fintype.card V < 2 * Nat.card G.edgeSet) :
    Nat.card (G.neighborSet c) * (Nat.card (G.neighborSet c) - 1) <
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  set d := Nat.card (G.neighborSet c) with hd
  set s := Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} with hs
  set e := Nat.card (G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).edgeSet with he
  have hN : Fintype.card V = 1+d+s := center_layer_card_count G c
  have hNsub : Fintype.card V - 1 = d+s := by omega
  have hE : Nat.card G.edgeSet = Fintype.card V - 1 + e := edge_count_eq G c hT hC hc
  have hCap : 2*e ≤ (d-1)*s := outer_edges_double_le G c hT hC hc
  have hd1 : d-1+1 = d := by omega
  have hs1 : (d-1)*s+s = d*s := by
    calc
      (d-1)*s+s = (d-1)*s+1*s := by simp
      _ = (d-1+1)*s := (Nat.add_mul _ _ _).symm
      _ = d*s := by rw [hd1]
  have hdsq : d*(d-1)+d = d*d := by
    calc
      d*(d-1)+d = d*(d-1)+d*1 := by simp
      _ = d*((d-1)+1) := (Nat.mul_add _ _ _).symm
      _ = d*d := by rw [hd1]
  rw [hE, hNsub, hN] at hdense
  have h1 : d*(1+d+s) = d+d*d+d*s := by ring
  have h2 : 2*(d+s+e) = 2*d+2*s+2*e := by ring
  rw [h1,h2] at hdense
  omega

/-- Strict density above the center degree forces more than d(d-1) outer
vertices to attain the maximum possible outer degree d-1. -/
theorem dense_center_saturated_card_gt (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (hpos : 2 ≤ Nat.card (G.neighborSet c))
    (hdense : Nat.card (G.neighborSet c) * Fintype.card V < 2 * Nat.card G.edgeSet) :
    Nat.card (G.neighborSet c) * (Nat.card (G.neighborSet c) - 1) <
      Nat.card {x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} //
        Nat.card ((G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).neighborSet x) =
          Nat.card (G.neighborSet c) - 1} := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  set d := Nat.card (G.neighborSet c) with hd
  set s := Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} with hs
  set e := Nat.card H.edgeSet with he
  let P : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} → Prop :=
    fun x => Nat.card (H.neighborSet x) = d-1
  set k := Nat.card {x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} // P x} with hk
  change d*(d-1) < k
  have hN : Fintype.card V = 1+d+s := center_layer_card_count G c
  have hNsub : Fintype.card V - 1 = d+s := by omega
  have hE : Nat.card G.edgeSet = Fintype.card V - 1 + e := edge_count_eq G c hT hC hc
  have hcap (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : H.degree x ≤ d-1 := by
    have hh := outer_neighbor_card_le_center_sub_one G c hT hC hc x
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hh
    exact hh
  have hP (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : P x ↔ H.degree x = d-1 := by
    simp only [P, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have hsumLe : ∑ x, H.degree x ≤ ∑ x, ((d-2) + (if P x then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    have hx := hcap x
    by_cases hp : P x
    · rw [if_pos hp, (hP x).mp hp]
      omega
    · rw [if_neg hp, add_zero]
      have hn : H.degree x ≠ d-1 := fun heq => hp ((hP x).mpr heq)
      omega
  have hsum : ∑ x, H.degree x = 2*e := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card, he, Nat.card_eq_fintype_card]
  have hsumConst : (∑ _x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (d-2)) = (d-2)*s := by
    simp [hs, Nat.card_eq_fintype_card, Nat.mul_comm]
  have hsumP : (∑ x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (if P x then 1 else 0)) = k := by
    rw [← Finset.card_filter]
    rw [hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_add_distrib, hsumConst, hsumP, hsum] at hsumLe
  have hd1 : d-1+1 = d := by omega
  have hd2 : d-2+2 = d := by omega
  have hprod : (d-2)*s+2*s = d*s := by rw [← Nat.add_mul, hd2]
  have hdsq : d*(d-1)+d = d*d := by
    calc
      d*(d-1)+d = d*(d-1)+d*1 := by simp
      _ = d*((d-1)+1) := (Nat.mul_add _ _ _).symm
      _ = d*d := by rw [hd1]
  rw [hE, hNsub, hN] at hdense
  have h1 : d*(1+d+s) = d+d*d+d*s := by ring
  have h2 : 2*(d+s+e) = 2*d+2*s+2*e := by ring
  rw [h1,h2] at hdense
  omega

end OMAGraph133RadiusLayers

namespace Graph133.PublicPruning

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing a vertex removes one summand from each relevant degree. -/
lemma degree_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) (x : V) :
    (A.filter (G.Adj x)).card = ((A.erase v).filter (G.Adj x)).card +
      (if G.Adj x v then 1 else 0) := by
  simp only [Finset.card_filter]
  exact (A.sum_erase_add (fun z => if G.Adj x z then (1 : ℕ) else 0) hv).symm

/-- Erasing a vertex deletes exactly its incident edges twice from the degree sum. -/
lemma degree_sum_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) :
    (∑ x ∈ A, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        2 * (A.filter (G.Adj v)).card := by
  have hsum : (∑ x ∈ A.erase v, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degree_erase_add G A hv x)
  have hadj : (∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0 : ℕ)) =
      (A.filter (G.Adj v)).card := by
    calc
      _ = ∑ x ∈ A.erase v, (if G.Adj v x then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj x v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v x := fun hvx => h hvx.symm
          simp [h, h']
      _ = ∑ x ∈ A, (if G.Adj v x then 1 else 0 : ℕ) := by
        simpa [G.irrefl] using (A.sum_erase_add (fun x => if G.Adj v x then (1 : ℕ) else 0) hv)
      _ = (A.filter (G.Adj v)).card := (Finset.card_filter (G.Adj v) A).symm
  rw [← A.sum_erase_add (fun x => (A.filter (G.Adj x)).card) hv, hsum, hadj]
  omega

/-- Peeling vertices of degree at most `t` preserves strictly positive edge excess. -/
lemma exists_core_from_degree_sum [DecidableEq V] (t : ℕ) (A : Finset V)
    (h : 2 * t * A.card < ∑ v ∈ A, (A.filter (G.Adj v)).card) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      ∀ v ∈ U, t + 1 ≤ (U.filter (G.Adj v)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hne : A.Nonempty := by
      by_contra hA
      have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [he] at h
    by_cases hg : ∀ v ∈ A, t + 1 ≤ (A.filter (G.Adj v)).card
    · exact ⟨A, hne, Subset.rfl, hg⟩
    · push Not at hg
      obtain ⟨v, hv, hd⟩ := hg
      have hcard : (A.erase v).card + 1 = A.card := by
        rw [Finset.card_erase_of_mem hv]
        have : 0 < A.card := Finset.card_pos.mpr hne
        omega
      have hm := degree_sum_erase_add G A hv
      have hdeg : (A.filter (G.Adj v)).card ≤ t := by omega
      have hmul : 2 * t * A.card = 2 * t * (A.erase v).card + 2 * t := by
        rw [← hcard]
        ring
      have hs : 2 * t * (A.erase v).card <
          ∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card := by omega
      obtain ⟨U, hU, hsub, hmin⟩ := ih (A.erase v) (Finset.erase_ssubset hv) hs
      exact ⟨U, hU, hsub.trans (Finset.erase_subset v A), hmin⟩

/-- The finite-set degree agrees with the degree in the induced graph. -/
lemma filter_card_eq_induce_degree (A : Finset V) (v : A) :
    (A.filter (G.Adj v)).card = (G.induce (A : Set V)).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : ((G.induce (A : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (fun x => x ∈ A)) = A.filter (G.Adj v) := by
    ext x
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.subtype_apply, Finset.mem_filter]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨y.property, hxy⟩
    · rintro ⟨hx, hvx⟩
      exact ⟨⟨x, hx⟩, hvx, rfl⟩
  rw [← hmap, Finset.card_map]

/-- Handshaking in the induced graph, expressed as a finite-set degree sum. -/
lemma degree_sum_eq_twice_induce_edges (A : Finset V) :
    (∑ v ∈ A, (A.filter (G.Adj v)).card) =
      2 * Nat.card (G.induce (A : Set V)).edgeSet := by
  classical
  calc
    _ = ∑ v : A, (A.filter (G.Adj v)).card := by
      rw [← Finset.sum_attach A (fun v => (A.filter (G.Adj v)).card)]
      rfl
    _ = ∑ v : A, (G.induce (A : Set V)).degree v := by
      apply Finset.sum_congr rfl
      intro v _
      exact filter_card_eq_induce_degree G A v
    _ = 2 * Nat.card (G.induce (A : Set V)).edgeSet := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
        Nat.card_eq_fintype_card]
      rfl

/-- A strict edge excess produces a nonempty induced core of minimum degree at least `t+1`. -/
lemma exists_dense_core_of_edge_count [DecidableEq V] (t : ℕ) (A : Finset V)
    (h : t * A.card < Nat.card (G.induce (A : Set V)).edgeSet) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      ∀ v ∈ U, t + 1 ≤ (U.filter (G.Adj v)).card := by
  apply exists_core_from_degree_sum G t A
  rw [degree_sum_eq_twice_induce_edges]
  have hm : 2 * t * A.card = 2 * (t * A.card) := by ring
  omega

end Graph133.PublicPruning

namespace Graph133.CenterObstruction

open SimpleGraph Finset OMAGraph133RadiusLayers Graph133.PublicPruning

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- An outer core of minimum degree t+1 forces a path on t+5 vertices if
the center has at least t+3 branches. -/
theorem long_path_from_outer_core [DecidableRel G.Adj] (c : V) {t : ℕ}
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (ht : 2 ≤ t) (hd : t+3 ≤ Nat.card (G.neighborSet c))
    (U : Finset V) (someU : U.Nonempty) (outerU : ∀ v ∈ U, (v ≠ c ∧ ¬G.Adj c v))
    (minimum : ∀ v ∈ U, t+1 ≤ (U.filter (G.Adj v)).card) : t+5 ≤ G.path := by
  classical
  let PathIn (A : Finset V) (f : ℕ → V) (m : ℕ) : Prop :=
    (∀ i < m, f i ∈ A) ∧
    (∀ i j, i < m → j < m → f i = f j → i = j) ∧
    (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
  let consFun (x : V) (f : ℕ → V) (i : ℕ) : V := Nat.casesOn i x f

  have prepend {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) {x : V}
      (hx : x ∈ A) (hfront : G.Adj x (f 0)) (fresh : ∀ i < m, x ≠ f i)
      (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
      PathIn A (consFun x f) (m+1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact hx
      · exact P.1 i (by omega)
    · rintro (_ | i) (_ | j) hi hj he
      · rfl
      · exact False.elim (fresh j (by omega) he)
      · exact False.elim (fresh i (by omega) he.symm)
      · exact congrArg Nat.succ (P.2.1 i j (by omega) (by omega) he)
    · rintro (_ | i) (_ | j) hi hj
      · simp [consFun]
      · change G.Adj x (f j) ↔ 0 + 1 = j.succ ∨ j.succ + 1 = 0
        by_cases hj0 : j = 0
        · simp [hj0, hfront]
        · simp [hj0, clear j (by omega) (by omega)]
      · change G.Adj (f i) x ↔ i.succ + 1 = 0 ∨ 0 + 1 = i.succ
        by_cases hi0 : i = 0
        · simp [hi0, hfront.symm]
        · have hna : ¬ G.Adj (f i) x := fun h => clear i (by omega) (by omega) h.symm
          simp [hi0, hna]
      · change G.Adj (f i) (f j) ↔ _ 
        rw [P.2.2 i j (by omega) (by omega)]
        omega

  have free_front {A : Finset V} {f : ℕ → V} {m t : ℕ}
      (P : PathIn A f m)
      (hm : 0 < m) (ht : 2 ≤ t) (hm' : m ≤ t+1)
      (hd : t ≤ (A.filter (G.Adj (f 0))).card) :
      ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m, x ≠ f i) ∧
        (∀ i, 0 < i → i < m → ¬G.Adj x (f i)) := by
    let N := A.filter (G.Adj (f 0))
    have hN : t ≤ N.card := hd
    by_cases hm1 : m = 1
    · have hne : N.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
      refine ⟨x, hxA, hx0.symm, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by omega
        simpa [this] using hx0.ne.symm
      · intro i hi him
        omega
    have h01 : G.Adj (f 0) (f 1) := (P.2.2 0 1 hm (by omega)).mpr (by omega)
    have h1N : f 1 ∈ N := mem_filter.mpr ⟨P.1 _ (by omega), h01⟩
    let B := N.erase (f 1)
    let I := Ico 3 m
    have free : ∃ x ∈ B, ∀ j ∈ I, ¬G.Adj x (f j) := by
      by_contra! h
      let idx (v : V) := if hv : v ∈ B then (h v hv).choose else 0
      have spec (v : V) (hv : v ∈ B) : idx v ∈ I ∧ G.Adj v (f (idx v)) := by
        simpa [idx, hv] using (h v hv).choose_spec
      have small : B.card ≤ I.card := by
        apply card_le_card_of_injOn idx
        · exact fun v hv => (spec v hv).1
        · intro x hx y hy eq
          have xN := (mem_filter.mp (mem_erase.mp hx).2).2
          have yN := (mem_filter.mp (mem_erase.mp hy).2).2
          have xj := (spec x hx).2
          have yj := (spec y hy).2
          rw [← eq] at yj
          obtain ⟨hj3, hjm⟩ := mem_Ico.mp (spec x hx).1
          exact common_eq G hC xN xj yN yj (fun he => by
            have := P.2.1 0 (idx x) hm hjm he
            omega)
      have bcard : B.card + 1 = N.card := card_erase_add_one h1N
      have icard : I.card = m - 3 := Nat.card_Ico 3 m
      omega
    obtain ⟨x, hx, clear⟩ := free
    obtain ⟨hne, hxN⟩ := mem_erase.mp hx
    obtain ⟨hxA, hx0⟩ := mem_filter.mp hxN
    refine ⟨x, hxA, hx0.symm, ?_, ?_⟩
    · intro i hi he
      have hadj : G.Adj (f 0) (f i) := he ▸ hx0
      have := (P.2.2 0 i hm hi).mp hadj
      have ii : i = 1 := by omega
      exact hne (ii ▸ he)
    · intro i hi him hiadj
      by_cases i1 : i = 1
      · subst i
        exact hT ⟨f 0, x, f 1, hx0, hiadj, h01.symm⟩
      by_cases i2 : i = 2
      · subst i
        have h12 := (P.2.2 1 2 (by omega) him).mpr (by omega)
        exact hne (common_eq G hC hx0 hiadj h01 h12 (fun he => by
          have := P.2.1 0 2 hm him he
          omega))
      exact clear i (mem_Ico.mpr ⟨by omega, him⟩) hiadj

  have rooted_path {A : Finset V} {t : ℕ}
      (ht : 2 ≤ t)
      (degree : ∀ v ∈ A, t ≤ (A.filter (G.Adj v)).card) {y : V} (hy : y ∈ A) :
      ∃ f, PathIn A f (t+2) ∧ f (t+1) = y := by
    have grow (k : ℕ) (hk : k ≤ t+1) : ∃ f, PathIn A f (k+1) ∧ f k = y := by
      induction k with
      | zero =>
        refine ⟨fun _ => y, ⟨fun _ _ => hy, fun i j hi hj _ => by omega, ?_⟩, rfl⟩
        intro i j hi hj
        constructor
        · exact fun h => False.elim (G.irrefl h)
        · intro h
          omega
      | succ k ih =>
        obtain ⟨f, P, hr⟩ := ih (by omega)
        obtain ⟨x, hx, hxf, fresh, clear⟩ := free_front P (by omega) ht hk
          (degree _ (P.1 0 (by omega)))
        exact ⟨consFun x f, prepend P hx hxf fresh clear, hr⟩
    exact grow (t+1) (by omega)

  have reverse {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) :
      PathIn A (fun i => f (m-1-i)) m := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun i hi => P.1 _ (by omega)
    · intro i j hi hj h
      have := P.2.1 (m-1-i) (m-1-j) (by omega) (by omega) h
      omega
    · intro i j hi hj
      rw [P.2.2 _ _ (by omega) (by omega)]
      omega

  have prepend_three {A : Finset V} {f : ℕ → V} {m : ℕ}
      (P : PathIn A f m) {a c b : V} (hca : G.Adj c a) (hbc : G.Adj b c)
      (hba : b ≠ a) (hba' : ¬G.Adj b a) (hfront : G.Adj a (f 0))
      (afresh : ∀ i < m, a ≠ f i) (cfresh : ∀ i < m, c ≠ f i) (bfresh : ∀ i < m, b ≠ f i)
      (aclear : ∀ i, 0 < i → i < m → ¬G.Adj a (f i))
      (cclear : ∀ i < m, ¬G.Adj c (f i)) (bclear : ∀ i < m, ¬G.Adj b (f i)) :
      ∃ q, PathIn univ q (m+3) := by
    have P0 : PathIn univ f m := ⟨fun i _ => mem_univ (f i), P.2.1, P.2.2⟩
    have P1 := prepend P0 (mem_univ a) hfront afresh aclear
    have P2 : PathIn univ (consFun c (consFun a f)) (m+2) := by
      refine prepend (A := (univ : Finset V)) (f := consFun a f) (m := m+1)
        P1 (mem_univ c) hca ?_ ?_
      · rintro (_ | i) hi
        · exact hca.ne
        · exact cfresh _ (by omega)
      · rintro (_ | i) hi him
        · omega
        · exact cclear _ (by omega)
    refine ⟨_, prepend P2 (mem_univ b) hbc ?_ ?_⟩
    · rintro (_ | _ | i) hi
      · exact hbc.ne
      · exact hba
      · exact bfresh _ (by omega)
    · rintro (_ | _ | i) hi him
      · omega
      · exact hba'
      · exact bclear _ (by omega)

  obtain ⟨y, hy⟩ := someU
  let col (v : V) := if hv : (v ≠ c ∧ ¬G.Adj c v) then (outer_has_unique_parent G hC hc hv).exists.choose else c
  have parent (v : V) (hv : (v ≠ c ∧ ¬G.Adj c v)) : (G.Adj c (col v) ∧ G.Adj (col v) v) := by
    simpa [col, hv] using (outer_has_unique_parent G hC hc hv).exists.choose_spec
  have only_parent {v a : V} (hv : (v ≠ c ∧ ¬G.Adj c v)) (hx : (G.Adj c a ∧ G.Adj a v)) : col v = a :=
    (outer_has_unique_parent G hC hc hv).unique (parent v hv) hx
  let a := col y
  obtain ⟨hca, hay⟩ := parent y (outerU _ hy)
  let keep (v : V) : Prop := v = y ∨ ¬G.Adj a v
  let B := U.filter keep
  have hyB : y ∈ B := mem_filter.mpr ⟨hy, Or.inl rfl⟩
  have minB (v : V) (hv : v ∈ B) : t ≤ (B.filter (G.Adj v)).card := by
    let N := U.filter (G.Adj v)
    have hvU : v ∈ U := (mem_filter.mp hv).1
    have bound : t+1 ≤ N.card := minimum _ hvU
    have loss : (N.filter (fun z => ¬keep z)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      obtain ⟨hxN, hxdel⟩ := mem_filter.mp hx
      obtain ⟨hzN, hzdel⟩ := mem_filter.mp hz
      have hax : G.Adj a x := by by_contra h; exact hxdel (Or.inr h)
      have haz : G.Adj a z := by by_contra h; exact hzdel (Or.inr h)
      exact fixed_fiber_neighbor_unique G hC (outerU _ hvU) ⟨hca, hax⟩ ⟨hca, haz⟩
        (mem_filter.mp hxN).2 (mem_filter.mp hzN).2
    have eq : N.filter keep = B.filter (G.Adj v) := by
      ext z
      simp [N, B, and_assoc, and_left_comm, and_comm]
    have total := card_filter_add_card_filter_not (s := N) keep
    rw [eq] at total
    omega
  obtain ⟨f, Pf, root⟩ := rooted_path ht minB hyB
  let k := t+2
  let g (i : ℕ) := f (k-1-i)
  have P : PathIn B g k := reverse Pf
  have gy : g 0 = y := by simpa [g, k] using root
  have og (i : ℕ) (hi : i < k) : (g i ≠ c ∧ ¬G.Adj c (g i)) :=
    outerU _ (mem_filter.mp (P.1 i hi)).1
  let S := (range k).image (fun i => col (g i))
  let L := (G.neighborSet c).toFinset
  have lcard : L.card = Nat.card (G.neighborSet c) := by
    simp [L, Set.toFinset_card, Nat.card_eq_fintype_card]
  have scard : S.card ≤ k := (card_image_le).trans (by simp)
  have room : S.card < L.card := by dsimp [k] at scard; omega
  obtain ⟨b, hb, hbu⟩ := exists_mem_notMem_of_card_lt_card room
  have hb' : b ∈ (L : Set V) := hb
  rw [show (L : Set V) = G.neighborSet c from Set.coe_toFinset _] at hb'
  have hcb : G.Adj c b := hb'
  have unused (i : ℕ) (hi : i < k) : col (g i) ≠ b :=
    fun he => hbu (mem_image.mpr ⟨i, mem_range.mpr hi, he⟩)
  have hba : b ≠ a := by
    intro eq
    apply unused 0 (by dsimp [k]; omega)
    simpa [gy, a] using eq.symm
  have aclear (i : ℕ) (hi : 0 < i) (him : i < k) : ¬G.Adj a (g i) := by
    rcases (mem_filter.mp (P.1 i him)).2 with he | hn
    · have bad := P.2.1 i 0 him (by omega) (he.trans gy.symm)
      omega
    · exact hn
  have afresh (i : ℕ) (hi : i < k) : a ≠ g i := fun he => (og i hi).2 (he ▸ hca)
  have cfresh (i : ℕ) (hi : i < k) : c ≠ g i := (og i hi).1.symm
  have bfresh (i : ℕ) (hi : i < k) : b ≠ g i := fun he => (og i hi).2 (he ▸ hcb)
  have bclear (i : ℕ) (hi : i < k) : ¬G.Adj b (g i) :=
    fun he => unused i hi (only_parent (og i hi) ⟨hcb, he⟩)
  obtain ⟨q, Q⟩ := prepend_three P (a := a) (c := c) (b := b) hca hcb.symm hba
    (fun h => hT ⟨b,a,c,h,hca.symm,hcb⟩) (gy ▸ hay) afresh cfresh bfresh aclear
    (fun i hi => (og i hi).2) bclear
  exact OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.le_path_of_fun
    G q (k+3) Q.2.1 Q.2.2

/-- Every nonempty induced part of the outer graph has a low-degree vertex. -/
theorem large_center_degenerate (c : V) (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hc : G.eccent c ≤ 2) (hp : 6 ≤ G.path)
    (hd : G.path - 1 ≤ Nat.card (G.neighborSet c)) (U : Finset V) (hU : U.Nonempty)
    (hout : ∀ v ∈ U, (v ≠ c ∧ ¬G.Adj c v)) :
    ∃ x ∈ U, Nat.card {v : V // v ∈ U ∧ G.Adj x v} ≤ G.path-4 := by
  classical
  by_contra! bad
  have hdeg (v : V) (hv : v ∈ U) : G.path-4+1 ≤ (U.filter (G.Adj v)).card := by
    have eq : Nat.card {x : V // x ∈ U ∧ G.Adj v x} = (U.filter (G.Adj v)).card := by
      let e : {x : V // x ∈ U ∧ G.Adj v x} ≃ ↥(U.filter (G.Adj v)) :=
        Equiv.subtypeEquivRight (fun _ => mem_filter.symm)
      exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
    simpa only [← eq, Nat.succ_le_iff] using bad v hv
  have long := long_path_from_outer_core G c hT hC hc (by omega : 2 ≤ G.path-4)
    (by omega) U hU hout hdeg
  omega

/-- A center with at least p-1 branches has at most (p-4)s outer edges. -/
theorem large_center_outer_edges_le (c : V) (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hc : G.eccent c ≤ 2) (hp : 6 ≤ G.path)
    (hd : G.path - 1 ≤ Nat.card (G.neighborSet c)) :
    Nat.card (G.induce {v | (v ≠ c ∧ ¬G.Adj c v)}).edgeSet ≤
      (G.path-4) * Nat.card {v : V // (v ≠ c ∧ ¬G.Adj c v)} := by
  classical
  by_contra! bad
  let O : Set V := {v | (v ≠ c ∧ ¬G.Adj c v)}
  let A := O.toFinset
  have hA : (A : Set V) = O := Set.coe_toFinset O
  have hcar : A.card = Nat.card {v : V // (v ≠ c ∧ ¬G.Adj c v)} := by
    exact (Set.toFinset_card O).trans Nat.card_eq_fintype_card.symm
  have he : (G.path-4)*A.card < Nat.card (G.induce (A : Set V)).edgeSet := by
    rw [hA, hcar]
    exact bad
  obtain ⟨U, hne, hsub, hmin⟩ := exists_dense_core_of_edge_count G (G.path-4) A he
  have ho (v : V) (hv : v ∈ U) : (v ≠ c ∧ ¬G.Adj c v) := by
    have hx : v ∈ (A : Set V) := hsub hv
    rw [hA] at hx
    exact hx
  have long := long_path_from_outer_core G c hT hC hc (by omega : 2 ≤ G.path-4)
    (by omega) U hne ho hmin
  omega

end Graph133.CenterObstruction

namespace OursH1
open SimpleGraph Finset

variable {V : Type}

/-- Outer vertex: neither the center nor a neighbour of it. -/
private abbrev Outer (G : SimpleGraph V) (c v : V) : Prop := v ≠ c ∧ ¬G.Adj c v

/-- Induced path given by a function on the first `m` naturals. -/
private def PathF (G : SimpleGraph V) (f : ℕ → V) (m : ℕ) : Prop :=
  (∀ i j, i < m → j < m → f i = f j → i = j) ∧
  (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i))

/-- Append a vertex at position `m`. -/
private def snoc (f : ℕ → V) (m : ℕ) (u : V) : ℕ → V := fun k => if k = m then u else f k

private theorem snoc_lt {f : ℕ → V} {m k : ℕ} {u : V} (hk : k < m) : snoc f m u k = f k := by
  simp [snoc, show k ≠ m by omega]

private theorem snoc_eq {f : ℕ → V} {m : ℕ} {u : V} : snoc f m u m = u := by simp [snoc]

private theorem PathF.snoc' {G : SimpleGraph V} {f : ℕ → V} {m : ℕ} (P : PathF G f m) (hm : 0 < m)
    {u : V} (hlast : G.Adj (f (m - 1)) u) (fresh : ∀ k < m, f k ≠ u)
    (clear : ∀ k, k + 1 < m → ¬G.Adj (f k) u) : PathF G (snoc f m u) (m + 1) := by
  have key : ∀ b < m, (G.Adj (f b) u ↔ b + 1 = m) := by
    intro b hb
    by_cases h : b + 1 = m
    · have hb' : b = m - 1 := by omega
      subst hb'
      exact ⟨fun _ => h, fun _ => hlast⟩
    · exact ⟨fun h' => absurd h' (clear b (by omega)), fun h' => absurd h' h⟩
  refine ⟨?_, ?_⟩
  · intro a b ha hb h
    by_cases hA : a = m <;> by_cases hB : b = m
    · omega
    · subst hA
      rw [snoc_eq, snoc_lt (by omega)] at h
      exact absurd h.symm (fresh b (by omega))
    · subst hB
      rw [snoc_eq, snoc_lt (by omega)] at h
      exact absurd h (fresh a (by omega))
    · rw [snoc_lt (by omega), snoc_lt (by omega)] at h
      exact P.1 a b (by omega) (by omega) h
  · intro a b ha hb
    by_cases hA : a = m <;> by_cases hB : b = m
    · subst hA; subst hB
      simp only [snoc_eq, SimpleGraph.irrefl, false_iff]
      omega
    · subst hA
      rw [snoc_eq, snoc_lt (by omega), adj_comm, key b (by omega)]
      constructor <;> intro h <;> omega
    · subst hB
      rw [snoc_eq, snoc_lt (by omega), key a (by omega)]
      constructor <;> intro h <;> omega
    · rw [snoc_lt (by omega), snoc_lt (by omega)]
      exact P.2 a b (by omega) (by omega)

section Weave
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
  (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
  {c : V} (hc : G.eccent c ≤ 2)

/-- The weaving invariant. `Xu` used full vertices, `J` used parents, `Yo` old partners,
`Yr` the most recent partner. -/
private structure Inv (G : SimpleGraph V) (c i : V) (X : Finset V) (f : ℕ → V) (m : ℕ)
    (Xu J Yo Yr : Finset V) : Prop where
  path : PathF G f m
  pos : 0 < m
  mem : ∀ k < m, f k ∈ J ∨ f k ∈ Xu ∨ f k ∈ Yo ∨ f k ∈ Yr
  xu : Xu ⊆ X
  jj : ∀ a ∈ J, G.Adj c a ∧ a ≠ i
  yy : ∀ y, y ∈ Yo ∨ y ∈ Yr →
    Outer G c y ∧ (∃ a ∈ J, G.Adj a y) ∧ ∀ x ∈ X, G.Adj y x → x ∈ Xu

include hC hc in
private theorem parent_eq {y a b : V} (hy : Outer G c y) (ha : G.Adj c a) (hay : G.Adj a y)
    (hb : G.Adj c b) (hby : G.Adj b y) : a = b :=
  (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).unique ⟨ha, hay⟩ ⟨hb, hby⟩

include hC in
private theorem ffu {y b u w : V} (hy : Outer G c y) (hb : G.Adj c b) (hbu : G.Adj b u)
    (hbw : G.Adj b w) (hyu : G.Adj y u) (hyw : G.Adj y w) : u = w :=
  OMAGraph133RadiusLayers.fixed_fiber_neighbor_unique G hC hy ⟨hb, hbu⟩ ⟨hb, hbw⟩ hyu hyw

variable {i : V} (hci : G.Adj c i) {X : Finset V}
  (hX : ∀ x ∈ X, Outer G c x ∧ G.Adj i x)
  (hfull : ∀ x ∈ X, ∀ a, G.Adj c a → a ≠ i → ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y)

include hT hC hc hci hX hfull in
/-- From a full vertex: add its partner in a fresh fiber and that fiber's parent. -/
private theorem stepB {f : ℕ → V} {m : ℕ} {Xu J Yo Yr : Finset V}
    (I : Inv G c i X f m Xu J Yo Yr) (hx : f (m - 1) ∈ Xu)
    (hr : ∀ y ∈ Yr, G.Adj y (f (m - 1)))
    (room : Yo.card < (G.neighborFinset c).card - 1 - J.card) :
    ∃ g a R, Inv G c i X g (m + 1 + 1) Xu (insert a J) (Yo ∪ Yr) {R} ∧
      g (m + 1 + 1 - 1) ∈ insert a J ∧ ∀ y ∈ ({R} : Finset V), G.Adj (g (m + 1 + 1 - 1)) y := by
  set x := f (m - 1) with hxdef
  have hxX : x ∈ X := I.xu hx
  obtain ⟨hxo, hix⟩ := hX x hxX
  let A := ((G.neighborFinset c).erase i) \ J
  have hAcard : (G.neighborFinset c).card - 1 - J.card ≤ A.card := by
    have h1 := card_le_card_sdiff_add_card (s := (G.neighborFinset c).erase i) (t := J)
    have h2 := card_erase_of_mem (show i ∈ G.neighborFinset c by simpa using hci)
    change _ ≤ (((G.neighborFinset c).erase i) \ J).card
    omega
  have memA : ∀ a ∈ A, G.Adj c a ∧ a ≠ i ∧ a ∉ J := by
    intro a ha
    simp only [A, mem_sdiff, mem_erase] at ha
    exact ⟨by simpa using ha.1.2, ha.1.1, ha.2⟩
  have yne : ∀ y, y ∈ Yo ∨ y ∈ Yr → y ≠ x := by
    intro y hy he
    obtain ⟨hyo, ⟨b, hbJ, hby⟩, -⟩ := I.yy y hy
    exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 (he ▸ hby) hci hix)
  -- a good fiber
  obtain ⟨a, haA, hgood⟩ : ∃ a ∈ A, ∀ y ∈ Yo, ∀ R, Outer G c R → G.Adj x R → G.Adj a R →
      ¬G.Adj y R := by
    by_contra! h
    let idx (a : V) : V := if ha : a ∈ A then (h a ha).choose else x
    have spec : ∀ a ∈ A, idx a ∈ Yo ∧ ∃ R, Outer G c R ∧ G.Adj x R ∧ G.Adj a R ∧
        G.Adj (idx a) R := by
      intro a ha
      simp only [idx, dif_pos ha]
      exact (h a ha).choose_spec
    have small : A.card ≤ Yo.card := by
      apply card_le_card_of_injOn idx (fun a ha => (spec a ha).1)
      intro a1 h1 a2 h2 he
      obtain ⟨hy1, R1, o1, x1, a1R, y1⟩ := spec a1 h1
      obtain ⟨-, R2, o2, x2, a2R, y2⟩ := spec a2 h2
      have he' : idx a1 = idx a2 := he
      rw [← he'] at y2
      have hR : R1 = R2 := OMAGraph133RadiusLayers.common_eq G hC x1 y1.symm x2 y2.symm
        (yne _ (Or.inl hy1)).symm
      subst hR
      exact parent_eq hC hc o1 (memA a1 h1).1 a1R (memA a2 h2).1 a2R
    omega
  obtain ⟨hca, hai, haJ⟩ := memA a haA
  obtain ⟨R, hRo, hxR, haR⟩ := hfull x hxX a hca hai
  have hRgood : ∀ y ∈ Yo, ¬G.Adj y R := fun y hy => hgood y hy R hRo hxR haR
  -- step 1: append R
  have P1 := I.path.snoc' I.pos (u := R) hxR
    (by
      intro k hk he
      rcases I.mem k hk with h | h | h | h
      · exact hRo.2 (he ▸ (I.jj _ h).1)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        rw [he] at hik
        exact hai (parent_eq hC hc hRo hca haR hci hik)
      · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
        rw [he] at hby
        exact haJ (parent_eq hC hc hRo hca haR (I.jj b hbJ).1 hby ▸ hbJ)
      · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
        rw [he] at hby
        exact haJ (parent_eq hC hc hRo hca haR (I.jj b hbJ).1 hby ▸ hbJ))
    (by
      intro k hk hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact haJ (parent_eq hC hc hRo (I.jj _ h).1 hadj hca haR ▸ h)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        have := ffu hC hRo hci hik hix hadj.symm hxR.symm
        have := I.path.1 k (m - 1) (by omega) (by omega) this
        omega
      · exact hRgood _ h hadj
      · exact hT ⟨f k, x, R, hr _ h, hxR, hadj.symm⟩)
  set g1 := snoc f m R
  have g1m : g1 m = R := snoc_eq
  have g1lt : ∀ k < m, g1 k = f k := fun k hk => snoc_lt hk
  have outerMem : ∀ k < m, f k ∈ J ∨ Outer G c (f k) := by
    intro k hk
    rcases I.mem k hk with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (hX _ (I.xu h)).1
    · exact Or.inr (I.yy _ (Or.inl h)).1
    · exact Or.inr (I.yy _ (Or.inr h)).1
  -- step 2: append a
  have P2 := P1.snoc' (by omega) (u := a) (by simpa [g1m] using haR.symm)
    (by
      intro k hk he
      by_cases hkm : k = m
      · subst hkm; rw [g1m] at he; exact hRo.2 (he ▸ hca)
      · rw [g1lt k (by omega)] at he
        rcases outerMem k (by omega) with h | h
        · exact haJ (he ▸ h)
        · exact h.2 (he ▸ hca))
    (by
      intro k hk hadj
      rw [g1lt k (by omega)] at hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact hT ⟨c, f k, a, (I.jj _ h).1, hadj, hca.symm⟩
      · obtain ⟨hko, hik⟩ := hX _ (I.xu h)
        exact hai (parent_eq hC hc hko hca hadj.symm hci hik)
      · obtain ⟨hko, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
        exact haJ (parent_eq hC hc hko (I.jj b hbJ).1 hby hca hadj.symm ▸ hbJ)
      · obtain ⟨hko, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
        exact haJ (parent_eq hC hc hko (I.jj b hbJ).1 hby hca hadj.symm ▸ hbJ))
  refine ⟨snoc g1 (m + 1) a, a, R, ⟨P2, by omega, ?_, I.xu, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    by_cases h1 : k = m + 1
    · subst h1; rw [snoc_eq]; exact Or.inl (mem_insert_self _ _)
    rw [snoc_lt (by omega)]
    by_cases h2 : k = m
    · subst h2; rw [g1m]; exact Or.inr (Or.inr (Or.inr (mem_singleton_self _)))
    rw [g1lt k (by omega)]
    rcases I.mem k (by omega) with h | h | h | h
    · exact Or.inl (mem_insert_of_mem h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (mem_union_left _ h)))
    · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨hca, hai⟩
    · exact I.jj b hb
  · intro y hy
    rcases hy with hy | hy
    · have hy' : y ∈ Yo ∨ y ∈ Yr := mem_union.mp hy
      obtain ⟨hyo, ⟨b, hbJ, hby⟩, hyx⟩ := I.yy y hy'
      exact ⟨hyo, ⟨b, mem_insert_of_mem hbJ, hby⟩, hyx⟩
    · rw [mem_singleton] at hy
      subst hy
      refine ⟨hRo, ⟨a, mem_insert_self _ _, haR⟩, ?_⟩
      intro x' hx' hadj
      have := ffu hC hRo hci (hX x' hx').2 hix hadj hxR.symm
      rw [this]; exact hx
  · simp only [Nat.add_sub_cancel, snoc_eq]; exact mem_insert_self _ _
  · intro y hy
    rw [mem_singleton] at hy
    subst hy
    simpa [snoc_eq] using haR

include hT hC hc hci hX hfull in
/-- From a parent: add the partner of a fresh full vertex in this fiber, then that vertex. -/
private theorem stepA {f : ℕ → V} {m : ℕ} {Xu J Yo Yr : Finset V}
    (I : Inv G c i X f m Xu J Yo Yr) (ha : f (m - 1) ∈ J)
    (hr : ∀ y ∈ Yr, G.Adj (f (m - 1)) y)
    (room : Yo.card < X.card - Xu.card) :
    ∃ g x L, Inv G c i X g (m + 1 + 1) (insert x Xu) J (Yo ∪ Yr) {L} ∧
      g (m + 1 + 1 - 1) ∈ insert x Xu ∧ ∀ y ∈ ({L} : Finset V), G.Adj y (g (m + 1 + 1 - 1)) := by
  set a := f (m - 1) with hadef
  obtain ⟨hca, hai⟩ := I.jj a ha
  let A := X \ Xu
  have hAcard : X.card - Xu.card ≤ A.card := by
    have := card_le_card_sdiff_add_card (s := X) (t := Xu)
    change _ ≤ (X \ Xu).card
    omega
  obtain ⟨x, hxA, hgood⟩ : ∃ x ∈ A, ∀ y ∈ Yo, ∀ L, Outer G c L → G.Adj x L → G.Adj a L →
      ¬G.Adj y L := by
    by_contra! h
    let idx (x : V) : V := if hx : x ∈ A then (h x hx).choose else a
    have spec : ∀ x ∈ A, idx x ∈ Yo ∧ ∃ L, Outer G c L ∧ G.Adj x L ∧ G.Adj a L ∧
        G.Adj (idx x) L := by
      intro x hx
      simp only [idx, dif_pos hx]
      exact (h x hx).choose_spec
    have small : A.card ≤ Yo.card := by
      apply card_le_card_of_injOn idx (fun x hx => (spec x hx).1)
      intro x1 h1 x2 h2 he
      obtain ⟨hy1, L1, o1, x1L, a1L, y1⟩ := spec x1 h1
      obtain ⟨-, L2, o2, x2L, a2L, y2⟩ := spec x2 h2
      have he' : idx x1 = idx x2 := he
      rw [← he'] at y2
      have hyo := (I.yy _ (Or.inl hy1)).1
      have hL : L1 = L2 := ffu hC hyo hca a1L a2L y1 y2
      subst hL
      have h1X := (mem_sdiff.mp h1).1
      have h2X := (mem_sdiff.mp h2).1
      exact ffu hC o1 hci (hX x1 h1X).2 (hX x2 h2X).2 x1L.symm x2L.symm
    omega
  have hxX : x ∈ X := (mem_sdiff.mp hxA).1
  have hxU : x ∉ Xu := (mem_sdiff.mp hxA).2
  obtain ⟨hxo, hix⟩ := hX x hxX
  obtain ⟨L, hLo, hxL, haL⟩ := hfull x hxX a hca hai
  have hLgood : ∀ y ∈ Yo, ¬G.Adj y L := fun y hy => hgood y hy L hLo hxL haL
  have P1 := I.path.snoc' I.pos (u := L) haL
    (by
      intro k hk he
      rcases I.mem k hk with h | h | h | h
      · exact hLo.2 (he ▸ (I.jj _ h).1)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        rw [he] at hik
        exact hai (parent_eq hC hc hLo hca haL hci hik)
      · exact hxU ((I.yy _ (Or.inl h)).2.2 x hxX (he ▸ hxL.symm))
      · exact hxU ((I.yy _ (Or.inr h)).2.2 x hxX (he ▸ hxL.symm)))
    (by
      intro k hk hadj
      rcases I.mem k (by omega) with h | h | h | h
      · have := parent_eq hC hc hLo (I.jj _ h).1 hadj hca haL
        have := I.path.1 k (m - 1) (by omega) (by omega) this
        omega
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        have := ffu hC hLo hci hik hix hadj.symm hxL.symm
        exact hxU (this ▸ h)
      · exact hLgood _ h hadj
      · exact hT ⟨a, f k, L, hr _ h, hadj, haL.symm⟩)
  set g1 := snoc f m L
  have g1m : g1 m = L := snoc_eq
  have g1lt : ∀ k < m, g1 k = f k := fun k hk => snoc_lt hk
  have P2 := P1.snoc' (by omega) (u := x) (by simpa [g1m] using hxL.symm)
    (by
      intro k hk he
      by_cases hkm : k = m
      · subst hkm; rw [g1m] at he; exact hxL.ne he.symm
      · rw [g1lt k (by omega)] at he
        rcases I.mem k (by omega) with h | h | h | h
        · exact hxo.2 (he ▸ (I.jj _ h).1)
        · exact hxU (he ▸ h)
        · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
          rw [he] at hby
          exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 hby hci hix)
        · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
          rw [he] at hby
          exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 hby hci hix))
    (by
      intro k hk hadj
      rw [g1lt k (by omega)] at hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact (I.jj _ h).2 (parent_eq hC hc hxo (I.jj _ h).1 hadj hci hix)
      · exact hT ⟨i, f k, x, (hX _ (I.xu h)).2, hadj, hix.symm⟩
      · exact hxU ((I.yy _ (Or.inl h)).2.2 x hxX hadj)
      · exact hxU ((I.yy _ (Or.inr h)).2.2 x hxX hadj))
  refine ⟨snoc g1 (m + 1) x, x, L, ⟨P2, by omega, ?_, ?_, I.jj, ?_⟩, ?_, ?_⟩
  · intro k hk
    by_cases h1 : k = m + 1
    · subst h1; rw [snoc_eq]; exact Or.inr (Or.inl (mem_insert_self _ _))
    rw [snoc_lt (by omega)]
    by_cases h2 : k = m
    · subst h2; rw [g1m]; exact Or.inr (Or.inr (Or.inr (mem_singleton_self _)))
    rw [g1lt k (by omega)]
    rcases I.mem k (by omega) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_insert_of_mem h))
    · exact Or.inr (Or.inr (Or.inl (mem_union_left _ h)))
    · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hxX
    · exact I.xu hz
  · intro y hy
    rcases hy with hy | hy
    · have hy' : y ∈ Yo ∨ y ∈ Yr := mem_union.mp hy
      obtain ⟨hyo, hJ, hyx⟩ := I.yy y hy'
      exact ⟨hyo, hJ, fun z hz hadj => mem_insert_of_mem (hyx z hz hadj)⟩
    · rw [mem_singleton] at hy
      subst hy
      refine ⟨hLo, ⟨a, ha, haL⟩, ?_⟩
      intro z hz hadj
      have := ffu hC hLo hci (hX z hz).2 hix hadj hxL.symm
      rw [this]; exact mem_insert_self _ _
  · simp only [Nat.add_sub_cancel, snoc_eq]; exact mem_insert_self _ _
  · intro y hy
    rw [mem_singleton] at hy
    subst hy
    simpa [snoc_eq] using hxL.symm

include hT hC hc hci hX hfull in
/-- After `t` rounds the woven path has `4t + 1` vertices and ends at a full vertex. -/
private theorem reach (hXd : (G.neighborFinset c).card ≤ X.card) (x0 : V) (hx0 : x0 ∈ X) :
    ∀ t, 3 * t ≤ (G.neighborFinset c).card + 1 →
      ∃ f m Xu J Yo Yr, Inv G c i X f m Xu J Yo Yr ∧ 4 * t + 1 ≤ m ∧
        f (m - 1) ∈ Xu ∧ (∀ y ∈ Yr, G.Adj y (f (m - 1))) ∧
        Xu.card ≤ t + 1 ∧ J.card ≤ t ∧ Yo.card ≤ 2 * t - 1 ∧ Yo.card + Yr.card ≤ 2 * t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => x0, 1, {x0}, ∅, ∅, ∅, ⟨⟨?_, ?_⟩, by omega, ?_, ?_, ?_, ?_⟩,
      by omega, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · intro a b ha hb _; omega
    · intro a b ha hb
      simp only [SimpleGraph.irrefl, false_iff]
      omega
    · intro k _; exact Or.inr (Or.inl (mem_singleton_self _))
    · simpa using hx0
    · simp
    · simp
  | succ t ih =>
    intro ht
    obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, hx, hr, cX, cJ, cY, cYr⟩ := ih (by omega)
    obtain ⟨g, a, R, I2, ha2, hr2⟩ := stepB hT hC hc hci hX hfull I hx hr (by omega)
    have cU := card_union_le Yo Yr
    obtain ⟨g', x, L, I3, hx3, hr3⟩ := stepA hT hC hc hci hX hfull I2 ha2 hr2 (by
      have := card_insert_le a J
      omega)
    refine ⟨g', m + 1 + 1 + 1 + 1, insert x Xu, insert a J, Yo ∪ Yr ∪ {R}, {L}, I3, by omega,
      hx3, hr3, ?_, ?_, ?_, ?_⟩
    · have := card_insert_le x Xu; omega
    · have := card_insert_le a J; omega
    · have := card_union_le (Yo ∪ Yr) {R}; simp only [card_singleton] at this; omega
    · have := card_union_le (Yo ∪ Yr) {R}; simp only [card_singleton] at this ⊢; omega

include hT hC hc hci hX hfull in
/-- The weaving gives an induced path on `d + 3` vertices. -/
private theorem long_path (hd : 4 ≤ (G.neighborFinset c).card)
    (hXd : (G.neighborFinset c).card ≤ X.card) :
    (G.neighborFinset c).card + 3 ≤ G.path := by
  obtain ⟨x0, hx0⟩ : X.Nonempty := card_pos.mp (by omega)
  have finish : ∀ f m, PathF G f m → (G.neighborFinset c).card + 3 ≤ m →
      (G.neighborFinset c).card + 3 ≤ G.path := fun f m P hm =>
    le_trans hm (OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.le_path_of_fun
      G f m P.1 P.2)
  generalize hdd : (G.neighborFinset c).card = d at *
  by_cases hα : d + 3 ≤ 4 * ((d + 1) / 3) + 1
  · obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, -⟩ :=
      reach hT hC hc hci hX hfull (hdd ▸ hXd) x0 hx0 ((d + 1) / 3) (by omega)
    exact finish f m I.path (by omega)
  · obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, hx, hr, cX, cJ, cY, cYr⟩ :=
      reach hT hC hc hci hX hfull (hdd ▸ hXd) x0 hx0 ((d - 1) / 3) (by omega)
    obtain ⟨g, a, R, I2, -, -⟩ := stepB hT hC hc hci hX hfull I hx hr (by rw [hdd]; omega)
    have hsmall : d ≤ 4 * ((d - 1) / 3) := by
      have : d ≤ 9 := by omega
      interval_cases d <;> omega
    exact finish g _ I2.path (by omega)

end Weave

/- From the leaf hypotheses to the weaving. -/

variable [Fintype V] [DecidableEq V]

/-- Outer degree as a `Finset` count. -/
private theorem card_outer_nbr (G : SimpleGraph V) (c x : V) (hx : Outer G c x)
    [DecidablePred (Outer G c)] [DecidableRel G.Adj] :
    Nat.card ((G.induce {v | Outer G c v}).neighborSet ⟨x, hx⟩) =
      (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩, (Finset.mem_filter.mp y.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {G : SimpleGraph V}

/-- A full outer vertex meets every other fiber. -/
private theorem full_hits (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    {c : V} (hc : G.eccent c ≤ 2) [DecidableRel G.Adj] {x a0 a : V} (hx : Outer G c x)
    (hfull : (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1)
    (hc0 : G.Adj c a0) (h0x : G.Adj a0 x) (ha : G.Adj c a) (hne : a ≠ a0) :
    ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y := by
  classical
  by_contra hno
  push_neg at hno
  let par : V → V := fun y =>
    if h : Outer G c y then (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc h).exists.choose
    else c
  have spec : ∀ y, Outer G c y → G.Adj c (par y) ∧ G.Adj (par y) y := by
    intro y hy
    simp only [par, dif_pos hy]
    exact (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).exists.choose_spec
  let NO := univ.filter (fun y => Outer G c y ∧ G.Adj x y)
  have hmaps : ∀ y ∈ NO, par y ∈ ((G.neighborFinset c).erase a0).erase a := by
    intro y hy
    simp only [NO, mem_filter, mem_univ, true_and] at hy
    obtain ⟨h1, h2⟩ := spec y hy.1
    simp only [mem_erase, mem_neighborFinset]
    refine ⟨?_, ?_, h1⟩
    · intro h; rw [h] at h2; exact hno y hy.1 hy.2 h2
    · exact (OMAGraph133RadiusLayers.outer_edge_parents_ne G hT ⟨hc0, h0x⟩ ⟨h1, h2⟩ hy.2).symm
  have hinj : Set.InjOn par NO := by
    intro y1 hy1 y2 hy2 he
    simp only [NO, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy1 hy2
    obtain ⟨p1, q1⟩ := spec y1 hy1.1
    obtain ⟨p2, q2⟩ := spec y2 hy2.1
    rw [he] at p1 q1
    exact OMAGraph133RadiusLayers.fixed_fiber_neighbor_unique G hC hx ⟨p1, q1⟩ ⟨p2, q2⟩ hy1.2 hy2.2
  have hle := card_le_card_of_injOn par hmaps hinj
  have ha_mem : a ∈ (G.neighborFinset c).erase a0 := by simp [hne, ha]
  have ha0_mem : a0 ∈ G.neighborFinset c := by simp [hc0]
  rw [card_erase_of_mem ha_mem, card_erase_of_mem ha0_mem] at hle
  have : 2 ≤ (G.neighborFinset c).card := by
    have := card_le_card (show {a, a0} ⊆ G.neighborFinset c by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [ha, hc0])
    rwa [card_pair hne] at this
  change NO.card = _ at hfull
  omega

/-- Core: degree `d ≥ 4` center with more than `d(d-1)` full outer vertices gives `d + 3 ≤ p`. -/
private theorem core (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    {c : V} (hc : G.eccent c ≤ 2) [DecidableRel G.Adj]
    (hd : 4 ≤ (G.neighborFinset c).card)
    (hfull : (G.neighborFinset c).card * ((G.neighborFinset c).card - 1) <
      (univ.filter (fun x => Outer G c x ∧ (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card =
        (G.neighborFinset c).card - 1)).card) :
    (G.neighborFinset c).card + 3 ≤ G.path := by
  classical
  let par : V → V := fun y =>
    if h : Outer G c y then (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc h).exists.choose
    else c
  have spec : ∀ y, Outer G c y → G.Adj c (par y) ∧ G.Adj (par y) y := by
    intro y hy
    simp only [par, dif_pos hy]
    exact (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).exists.choose_spec
  set Full := univ.filter (fun x => Outer G c x ∧
    (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1)
  have memFull : ∀ x ∈ Full, Outer G c x ∧
      (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1 := by
    intro x hx
    exact (mem_filter.mp hx).2
  obtain ⟨i, hi, hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Full) (t := G.neighborFinset c) (f := par) (n := (G.neighborFinset c).card - 1)
    (fun x hx => by simpa using (spec x (memFull x hx).1).1) hfull
  have hci : G.Adj c i := by simpa using hi
  set X := Full.filter (fun y => par y = i)
  have hX : ∀ x ∈ X, Outer G c x ∧ G.Adj i x := by
    intro x hx
    obtain ⟨hxF, hpx⟩ := mem_filter.mp hx
    have := spec x (memFull x hxF).1
    exact ⟨(memFull x hxF).1, hpx ▸ this.2⟩
  have hXf : ∀ x ∈ X, ∀ a, G.Adj c a → a ≠ i → ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y := by
    intro x hx a ha hai
    obtain ⟨hxF, -⟩ := mem_filter.mp hx
    exact full_hits hT hC hc (memFull x hxF).1 (memFull x hxF).2 hci (hX x hx).2 ha hai
  exact long_path hT hC hc hci hX hXf hd (by omega)

end OursH1

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H1_R2

open SimpleGraph

private lemma close_sat_center {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hC : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (hT : ¬ ∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hr : G.radius.toNat = 2) (hp6 : 6 ≤ SimpleGraph.path G)
    {c : α} (hc : G.eccent c = G.radius) (hd : Nat.card (G.neighborSet c) = SimpleGraph.path G - 2)
    (hfull :
      let d := Nat.card (G.neighborSet c)
      let O : Set α := {x | x ≠ c ∧ ¬G.Adj c x}
      d * (d - 1) < Nat.card {x : O // Nat.card ((G.induce O).neighborSet x) = d - 1}) :
    False := by
  classical
  have hr' : G.radius = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
  have hc2 : G.eccent c ≤ 2 := by rw [hc, hr']
  have hdc : (G.neighborFinset c).card = SimpleGraph.path G - 2 := by
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hd]
  dsimp only at hfull
  rw [hd] at hfull
  have key : (G.neighborFinset c).card * ((G.neighborFinset c).card - 1) <
      (Finset.univ.filter (fun x => OursH1.Outer G c x ∧
        (Finset.univ.filter (fun y => OursH1.Outer G c y ∧ G.Adj x y)).card =
          (G.neighborFinset c).card - 1)).card := by
    rw [hdc]
    refine lt_of_lt_of_le hfull ?_
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun x => ⟨x.1.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.1.2, by rw [← OursH1.card_outer_nbr G c x.1.1 x.1.2]; exact x.2⟩⟩) ?_
    intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (Subtype.ext h)
  have := OursH1.core hT hC hc2 (by omega) key
  omega

/-- Radius two, induced-path order exactly six, containing a 5-cycle, every center of degree at least four. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    G.radius.toNat = 2 →
    SimpleGraph.path G = 6 →
    (∀ c, G.eccent c = G.radius → SimpleGraph.path G - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v : α, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ)

/-- Radius two, path order at least seven, girth exactly five, with large centers and degenerate outer graph. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (¬ ∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.radius.toNat = 2 →
    7 ≤ SimpleGraph.path G →
    (∀ c, G.eccent c = G.radius → SimpleGraph.path G - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v : α, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (∀ c, G.eccent c = G.radius →
      let d := Nat.card (G.neighborSet c)
      let t := SimpleGraph.path G - 4
      SimpleGraph.path G - 1 ≤ d ∧ t * (d + 1) + 2 < t * Nat.card {x : α // x ≠ c ∧ ¬G.Adj c x} ∧
      ∀ U : Finset α, U.Nonempty → (∀ v ∈ U, v ≠ c ∧ ¬G.Adj c v) →
        ∃ x ∈ U, Nat.card {v : α // v ∈ U ∧ G.Adj x v} ≤ t) →
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ)

/-- Radius two, path order at least seven, containing a 5-cycle and a triangle, every center of degree at least `path G - 2`. -/
def H3 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.radius.toNat = 2 →
    7 ≤ SimpleGraph.path G →
    (∀ c, G.eccent c = G.radius → SimpleGraph.path G - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v : α, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H1 := by
  intro h1 h2 h3 α _ _ _ G hconn hC4 hr hp hv hdense
  classical
  by_cases hcenter : ∀ c, G.eccent c = G.radius → SimpleGraph.path G - 2 ≤ Nat.card (G.neighborSet c)
  · by_cases h5 : ∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
    · by_cases hp6 : SimpleGraph.path G = 6
      · exact h1 G hconn hC4 h5 hr hp6 hcenter hv hdense
      · have hp7 : 7 ≤ SimpleGraph.path G := by omega
        by_cases h3c : ∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
        · exact h3 G hconn hC4 h5 h3c hr hp7 hcenter hv hdense
        · have hr' : G.radius = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
          have at_center {c : α} (hc : G.eccent c = G.radius) : G.eccent c ≤ 2 := by rw [hc, hr']
          by_cases eq_center : ∃ c, G.eccent c = G.radius ∧ Nat.card (G.neighborSet c) = SimpleGraph.path G - 2
          · obtain ⟨c, hc, hd⟩ := eq_center
            have hsat := OMAGraph133RadiusLayers.dense_center_saturated_card_gt G c h3c hC4 (at_center hc)
              (by omega) (by rw [hd]; simpa only [hr] using hdense)
            exact (close_sat_center G hC4 h3c hr hp hc hd hsat).elim
          · apply h2 G hconn hC4 h5 h3c hr hp7 hcenter hv hdense
            intro c hc
            let d := Nat.card (G.neighborSet c)
            let s := Nat.card {x : α // x ≠ c ∧ ¬G.Adj c x}
            let t := SimpleGraph.path G - 4
            let e := Nat.card (G.induce {x | x ≠ c ∧ ¬G.Adj c x}).edgeSet
            have leC := hcenter c hc
            have neC : d ≠ SimpleGraph.path G - 2 := fun he => eq_center ⟨c, hc, he⟩
            have high : SimpleGraph.path G - 1 ≤ d := by dsimp [d] at *; omega
            have edgeBound : e ≤ t * s :=
              Graph133.CenterObstruction.large_center_outer_edges_le G c h3c hC4 (at_center hc) hp high
            have n_eq : Fintype.card α = 1 + d + s := OMAGraph133RadiusLayers.center_layer_card_count G c
            have m_eq : Nat.card G.edgeSet = d + s + e := by
              have h := OMAGraph133RadiusLayers.edge_count_eq G c h3c hC4 (at_center hc)
              change Nat.card G.edgeSet = Fintype.card α - 1 + e at h
              omega
            have gap : SimpleGraph.path G - G.radius.toNat = t + 2 := by dsimp [t]; omega
            have strict := hdense
            rw [gap, n_eq, m_eq] at strict
            have expand : (t + 2) * (1 + d + s) = t * (d + 1) + t * s + 2 * (1 + d + s) := by ring
            rw [expand] at strict
            refine ⟨high, ?_, ?_⟩
            · change t * (d + 1) + 2 < t * s
              omega
            · intro U hU hout
              exact Graph133.CenterObstruction.large_center_degenerate G c h3c hC4 (at_center hc) hp high
                U hU hout
    · have hb := OMA.W133NoFive.noFive_bound G
        (fun a b c d hab hbc hcd hda hac hbd =>
          hC4 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩)
        (fun a b c d e hab hbc hcd hde hea hac had hbd hbe hce =>
          h5 ⟨a, b, c, d, e, hac, had, hbd, hbe, hce, hab, hbc, hcd, hde, hea⟩) hp
      rw [hr]
      exact_mod_cast hb
  · push Not at hcenter
    obtain ⟨c, hcR, hdeg⟩ := hcenter
    have he : Nat.card (G.neighborSet c) = (Finset.univ.filter (G.Adj c)).card := by
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
        ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    have hl : G.l ≤ ((SimpleGraph.path G - 2 : ℕ) : ℝ) := by
      apply OMA.W133Gap.l_le_of_small_center G hconn hC4 (by omega) hcR (by omega)
      omega
    rw [Nat.cast_sub (by omega : 2 ≤ SimpleGraph.path G)] at hl
    rw [hr]
    push_cast at hl ⊢
    linarith

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H1_R2
