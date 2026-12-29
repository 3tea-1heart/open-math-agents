import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
# Erdős第151問の H(n) = 24 の場合

この150頂点グラフは、Stefano Coniglio、Fabio Furini、Ivana Ljubić、
Pablo San Segundo、Johannes Thüerauf、Emiliano Traversiによる循環グラフを参考に構成した。
Source: https://arxiv.org/abs/2608.18769
Certificate: https://github.com/fabiofurini/ramsey-number-lower-bounds/blob/main/lower-bounds/certificates/R_3_24_graphSize_150.clq
Graph record: https://www.ramseygraphs.org/graph/3-24-150-1

剰余類と色を使って三角形を排除し、独立集合の各側の射影を30頂点の補助グラフで評価する。
補助グラフに10点の独立集合が存在しないことは、候補点を取る場合と除く場合に分け、
Leanカーネルで検証する。
-/

namespace Ramsey150

open Finset SimpleGraph
open scoped BigOperators

private abbrev Base := Fin 50
private abbrev Vertex := Base × Fin 3

private def side (a : Base) : Fin 2 := ⟨a.val / 25, by omega⟩
private def column (a : Base) : Fin 25 := ⟨a.val % 25, by omega⟩
private def residue (a : Base) : Fin 5 := ⟨a.val % 5, by omega⟩
private def nextColor (z : Fin 3) : Fin 3 := ⟨(z.val + 1) % 3, by omega⟩

private theorem column_residue (a : Base) : (column a).val % 5 = (residue a).val := by
  simp only [column, residue]
  omega

private theorem base_ext {a b : Base} (hp : side a = side b) (hj : column a = column b) :
    a = b := by
  have hp' := congrArg Fin.val hp
  have hj' := congrArg Fin.val hj
  simp only [side, column] at hp' hj'
  apply Fin.ext
  omega

private def near (a b : Fin 25) : Prop :=
  let d := (b.val + 25 - a.val) % 25
  d = 1 ∨ d = 7 ∨ d = 18 ∨ d = 24

private theorem near_symm {a b : Fin 25} (h : near a b) : near b a := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  rcases h with h | h | h | h
  · right; right; right; omega
  · right; right; left; omega
  · right; left; omega
  · left; omega

private theorem near_residue_ne {a b : Fin 25} (h : near a b) : a.val % 5 ≠ b.val % 5 := by
  unfold near at h
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem near_unique {a b c : Fin 25} (hab : near a b) (hac : near a c)
    (hbc : b.val % 5 = c.val % 5) : b = c := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply Fin.ext
  omega

private theorem near_triangle {a b c : Fin 25} (hab : near a b) (hac : near a c)
    (hbc : near b c) : False := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private def forward (x y : Vertex) : Prop := x.1 < y.1 ∧ nextColor x.2 = y.2
private def inner (x y : Vertex) : Prop :=
  residue x.1 = residue y.1 ∧ (forward x y ∨ forward y x)
private def outer (x y : Vertex) : Prop :=
  side x.1 = side y.1 ∧ near (column x.1) (column y.1)

private theorem outer_residue_ne {x y : Vertex} (h : outer x y) :
    residue x.1 ≠ residue y.1 := by
  intro he
  apply near_residue_ne h.2
  rw [column_residue, column_residue, he]

private theorem outer_symm {x y : Vertex} (h : outer x y) : outer y x :=
  ⟨h.1.symm, near_symm h.2⟩

private theorem inner_symm {x y : Vertex} (h : inner x y) : inner y x :=
  ⟨h.1.symm, h.2.symm⟩

private theorem inner_base_ne {x y : Vertex} (h : inner x y) : x.1 ≠ y.1 := by
  intro he
  rcases h.2 with h | h
  · exact (ne_of_lt h.1) he
  · exact (ne_of_lt h.1) he.symm

private def G150 : SimpleGraph Vertex where
  Adj x y := outer x y ∨ inner x y
  symm := ⟨fun _ _ h => h.elim (Or.inl ∘ outer_symm) (Or.inr ∘ inner_symm)⟩
  loopless := ⟨fun _ h => h.elim (fun h => outer_residue_ne h rfl)
    (fun h => inner_base_ne h rfl)⟩

private theorem outer_outer_inner {x y z : Vertex} (hxy : outer x y)
    (hxz : outer x z) (hyz : inner y z) : False := by
  apply inner_base_ne hyz
  apply base_ext (hxy.1.symm.trans hxz.1)
  apply near_unique hxy.2 hxz.2
  rw [column_residue, column_residue, hyz.1]

private theorem inner_triangle {x y z : Vertex} (hxy : inner x y)
    (hxz : inner x z) (hyz : inner y z) : False := by
  rcases hxy.2 with hxy | hyx <;> rcases hxz.2 with hxz | hzx <;>
    rcases hyz.2 with hyz | hzy <;>
    simp only [forward, Fin.lt_def, nextColor, Fin.ext_iff] at * <;> omega

private theorem no_triangle {x y z : Vertex}
    (hxy : G150.Adj x y) (hxz : G150.Adj x z) (hyz : G150.Adj y z) : False := by
  rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz <;> rcases hyz with hyz | hyz
  · exact near_triangle hxy.2 hxz.2 hyz.2
  · exact outer_outer_inner hxy hxz hyz
  · exact outer_outer_inner (outer_symm hxy) hyz hxz
  · exact outer_residue_ne hxy (hxz.1.trans hyz.1.symm)
  · exact outer_outer_inner (outer_symm hxz) (outer_symm hyz) hxy
  · exact outer_residue_ne hxz (hxy.1.trans hyz.1)
  · exact outer_residue_ne hyz (hxy.1.symm.trans hxz.1)
  · exact inner_triangle hxy hxz hyz

private theorem triangle_free : G150.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
  exact no_triangle (ht.1 (by simp) (by simp) hab)
    (ht.1 (by simp) (by simp) hac) (ht.1 (by simp) (by simp) hbc)



private def auxLink (a b : Nat) : Bool :=
  bif Nat.blt a 25 then
    bif Nat.blt b 25 then
      let d := Nat.mod (Nat.sub (Nat.add b 25) a) 25
      Nat.beq d 1 || Nat.beq d 7 || Nat.beq d 18 || Nat.beq d 24
    else Nat.beq b (25 + (a % 5))
  else
    Nat.blt b 25 && Nat.beq a (25 + (b % 5))

private def auxAdj (a b : Fin 30) : Bool := auxLink a.val b.val

private def auxCheck : Nat → List (Fin 30) → Nat → Bool
  | 0, xs, k => Nat.blt xs.length k
  | _ + 1, [], k => Nat.blt 0 k
  | r + 1, a :: xs, k =>
    Nat.blt (xs.length + 1) k ||
      (Nat.blt 0 k && auxCheck r xs k &&
       auxCheck r (xs.filter fun b => !(auxAdj a b)) (k-1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem auxCheck_ok : auxCheck 30 (List.finRange 30) 10 = true := by
  decide +kernel

private theorem auxCheck_bound (sel : Fin 30 → Bool)
    (hi : ∀ a b, sel a = true → sel b = true → auxAdj a b = false)
    (r : Nat) (xs : List (Fin 30)) (k : Nat)
    (hc : auxCheck r xs k = true) :
    (xs.filter sel).length < k := by
  induction r generalizing xs k with
  | zero =>
    simp only [auxCheck, Nat.blt_eq] at hc
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hc
  | succ r ih =>
    cases xs with
    | nil =>
      simp only [auxCheck, Nat.blt_eq] at hc
      exact hc
    | cons a xs =>
      simp only [auxCheck, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hc
      rcases hc with hc | ⟨⟨hk, hs⟩, ht⟩
      · exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hc
      cases ha : sel a with
      | false =>
        simpa only [List.filter_cons, ha, Bool.false_eq_true, if_false] using ih xs k hs
      | true =>
        have hh : (xs.filter fun b => !(auxAdj a b)).filter sel = xs.filter sel := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro b _
          cases hb : sel b with
          | false => rfl
          | true => simp only [hi a b ha hb, Bool.not_false, Bool.and_self]
        have hb := ih _ _ ht
        rw [hh] at hb
        simp only [List.filter_cons, ha, if_true, List.length_cons]
        omega

private theorem auxLoop (a : Fin 30) : auxAdj a a = false := by
  have h : ∀ b : Fin 30, auxAdj b b = false := by decide +kernel
  exact h a

private theorem auxBound (s : Finset (Fin 30))
    (hind : (s : Set (Fin 30)).Pairwise (fun a b => auxAdj a b = false)) :
    s.card ≤ 9 := by
  let sel : Fin 30 → Bool := fun a => decide (a ∈ s)
  have hi (a b : Fin 30) (ha : sel a = true) (hb : sel b = true) : auxAdj a b = false := by
    by_cases he : a = b
    · subst b
      exact auxLoop a
    exact hind (show a ∈ s from of_decide_eq_true ha)
      (show b ∈ s from of_decide_eq_true hb) he
  have ht := auxCheck_bound sel hi _ _ _ auxCheck_ok
  have hs : s = ((List.finRange 30).filter sel).toFinset := by
    ext a
    simp [sel]
  rw [hs]
  exact Nat.le_trans (List.toFinset_card_le _) (Nat.le_of_lt_succ ht)



-- 同じ剰余類にある異なる位置では、色を1つ進める写像で色数を比較する
private def bases (s : Finset Vertex) : Finset Base := s.image Prod.fst

private def fiber (s : Finset Vertex) (a : Base) : Finset (Fin 3) :=
  univ.filter fun z => (a, z) ∈ s

private theorem mem_fiber {s : Finset Vertex} {a : Base} {z : Fin 3} :
    z ∈ fiber s a ↔ (a, z) ∈ s := by simp [fiber]

private theorem fiber_pos {s : Finset Vertex} {a : Base} (ha : a ∈ bases s) :
    0 < (fiber s a).card := by
  obtain ⟨⟨b, z⟩, hz, h⟩ := mem_image.mp ha
  change b = a at h
  subst b
  exact card_pos.mpr ⟨z, mem_fiber.mpr hz⟩

private theorem nextColor_inj : Function.Injective nextColor := by
  intro a b h
  have he := congrArg Fin.val h
  simp only [nextColor] at he
  apply Fin.ext
  omega

private theorem pair_bound_of_lt {s : Finset Vertex}
    (hs : G150.IsIndepSet (s : Set Vertex)) {a b : Base}
    (hlt : a < b) (hr : residue a = residue b) :
    (fiber s a).card + (fiber s b).card ≤ 3 := by
  have hd : Disjoint ((fiber s a).image nextColor) (fiber s b) := by
    rw [Finset.disjoint_left]
    intro z hz hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hne : (a, w) ≠ (b, nextColor w) :=
      fun h => (ne_of_lt hlt) (congrArg Prod.fst h)
    exact hs (mem_fiber.mp hw) (mem_fiber.mp hb) hne
      (Or.inr ⟨hr, Or.inl ⟨hlt, rfl⟩⟩)
  have h := card_le_univ (((fiber s a).image nextColor) ∪ fiber s b)
  rw [card_union_of_disjoint hd, card_image_of_injective _ nextColor_inj, Fintype.card_fin] at h
  exact h

private theorem pair_bound {s : Finset Vertex}
    (hs : G150.IsIndepSet (s : Set Vertex)) {a b : Base}
    (hne : a ≠ b) (hr : residue a = residue b) :
    (fiber s a).card + (fiber s b).card ≤ 3 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pair_bound_of_lt hs h hr
  · rw [Nat.add_comm]
    exact pair_bound_of_lt hs h hr.symm

private def heavy (s : Finset Vertex) : Finset Base :=
  (bases s).filter fun a => 2 ≤ (fiber s a).card

private def full (s : Finset Vertex) : Finset Base :=
  (bases s).filter fun a => 3 ≤ (fiber s a).card

private theorem residue_heavy_inj {s : Finset Vertex}
    (hs : G150.IsIndepSet (s : Set Vertex)) :
    Set.InjOn residue (heavy s : Set Base) := by
  intro a ha b hb hr
  by_contra hne
  have hp := pair_bound hs hne hr
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  omega

private theorem heavy_bound {s : Finset Vertex}
    (hs : G150.IsIndepSet (s : Set Vertex)) : (heavy s).card ≤ 5 := by
  have h := card_le_univ ((heavy s).image residue)
  rw [card_image_of_injOn (residue_heavy_inj hs), Fintype.card_fin] at h
  exact h

private theorem card_fiber_filter (s : Finset Vertex) (a : Base) :
    (s.filter fun x => x.1 = a).card = (fiber s a).card := by
  apply card_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hm, he⟩ := mem_filter.mp hx
    apply mem_fiber.mpr
    simpa only [← he] using hm
  · intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  · intro z hz
    exact ⟨(a, z), mem_filter.mpr ⟨mem_fiber.mp hz, rfl⟩, rfl⟩

private theorem count_colors (s : Finset Vertex) :
    s.card = (bases s).card + (heavy s).card + (full s).card := by
  rw [card_eq_sum_card_image Prod.fst s]
  calc
    _ = ∑ a ∈ bases s, ((1 : Nat) + (if 2 ≤ (fiber s a).card then 1 else 0) +
        (if 3 ≤ (fiber s a).card then 1 else 0)) := by
      apply sum_congr rfl
      intro a ha
      rw [card_fiber_filter]
      have hp := fiber_pos ha
      have hle : (fiber s a).card ≤ 3 := by simpa using card_le_univ (fiber s a)
      split <;> split <;> omega
    _ = _ := by simp [heavy, full, sum_add_distrib]

private def colTag (j : Fin 25) : Fin 30 := ⟨j.val, by omega⟩
private def padTag (c : Fin 5) : Fin 30 := ⟨25 + c.val, by omega⟩

private instance (a b : Fin 25) : Decidable (near a b) := by unfold near; infer_instance

private theorem aux_columns : ∀ a b : Fin 25,
    auxAdj (colTag a) (colTag b) = false ↔ ¬ near a b := by decide +kernel

private theorem aux_column_pad : ∀ (j : Fin 25) (c : Fin 5),
    auxAdj (colTag j) (padTag c) = false ↔ j.val % 5 ≠ c.val := by decide +kernel

private theorem aux_pad_column : ∀ (j : Fin 25) (c : Fin 5),
    auxAdj (padTag c) (colTag j) = false ↔ j.val % 5 ≠ c.val := by decide +kernel

private theorem aux_pads : ∀ a b : Fin 5, auxAdj (padTag a) (padTag b) = false := by
  decide +kernel

private def projected (s : Finset Vertex) (p : Fin 2) : Finset (Fin 30) :=
  ((bases s).filter fun a => side a = p).image fun a => colTag (column a)

private noncomputable def gaps (s : Finset Vertex) (p : Fin 2) : Finset (Fin 5) := by
  classical
  exact univ.filter fun c => ∀ a ∈ bases s, side a = p → residue a ≠ c

private theorem mem_gaps {s : Finset Vertex} {p : Fin 2} {c : Fin 5} :
    c ∈ gaps s p ↔ ∀ a ∈ bases s, side a = p → residue a ≠ c := by
  simp [gaps]

private noncomputable def padded (s : Finset Vertex) (p : Fin 2) : Finset (Fin 30) :=
  projected s p ∪ (gaps s p).image padTag

-- 各側の射影に、現れない剰余類を表す点を追加しても辺は生じない
private theorem padded_indep {s : Finset Vertex} (hs : G150.IsIndepSet (s : Set Vertex))
    (p : Fin 2) : (padded s p : Set (Fin 30)).Pairwise (fun a b => auxAdj a b = false) := by
  intro x hx y hy _
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hau, hap⟩ := mem_filter.mp ha
    obtain ⟨hbu, hbp⟩ := mem_filter.mp hb
    apply (aux_columns _ _).mpr
    intro hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hau
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hbu
    have houter : outer u v := ⟨hap.trans hbp.symm, hab⟩
    have hne : u ≠ v := fun e => outer_residue_ne houter (by rw [e])
    exact hs hu hv hne (Or.inl houter)
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    apply (aux_column_pad _ _).mpr
    rw [column_residue]
    intro he
    exact mem_gaps.mp hc a (mem_filter.mp ha).1 (mem_filter.mp ha).2 (Fin.ext he)
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    apply (aux_pad_column _ _).mpr
    rw [column_residue]
    intro he
    exact mem_gaps.mp hc a (mem_filter.mp ha).1 (mem_filter.mp ha).2 (Fin.ext he)
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    exact aux_pads a b

private theorem padded_card (s : Finset Vertex) (p : Fin 2) :
    (padded s p).card = ((bases s).filter fun a => side a = p).card + (gaps s p).card := by
  have hd : Disjoint (projected s p) ((gaps s p).image padTag) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨c, _, he⟩ := mem_image.mp hy
    have hv := congrArg Fin.val he
    have hj := (column a).isLt
    simp only [colTag, padTag] at hv
    omega
  unfold padded
  rw [card_union_of_disjoint hd]
  unfold projected
  have hp : Function.Injective padTag := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [padTag] at hv
    apply Fin.ext
    omega
  rw [card_image_of_injective _ hp]
  congr 1
  apply card_image_of_injOn
  intro a ha b hb he
  exact base_ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    (Fin.ext (congrArg (fun j : Fin 30 => j.val) he))

private theorem split_side (s : Finset Base) :
    s.card = (s.filter fun a => side a = 0).card + (s.filter fun a => side a = 1).card := by
  rw [card_eq_sum_card_fiberwise (f := side) (t := (univ : Finset (Fin 2))) (fun _ _ => mem_univ _)]
  rw [Fin.sum_univ_two]

-- 一つの位置に3色すべてがあるとき、反対側の同じ剰余類には位置がない
private theorem full_le_gaps {s : Finset Vertex} (hs : G150.IsIndepSet (s : Set Vertex))
    {p q : Fin 2} (hpq : p ≠ q) :
    ((full s).filter fun a => side a = p).card ≤ (gaps s q).card := by
  apply card_le_card_of_injOn residue
  · intro a ha
    obtain ⟨hfa, hpa⟩ := mem_filter.mp ha
    have h3 := (mem_filter.mp hfa).2
    apply mem_gaps.mpr
    intro b hb hqb hres
    have hne : a ≠ b := by
      intro he
      exact hpq (hpa.symm.trans (he ▸ hqb))
    have hpair := pair_bound hs hne hres.symm
    have hp := fiber_pos hb
    omega
  · intro a ha b hb he
    apply residue_heavy_inj hs ?_ ?_ he
    · have hfa := mem_filter.mp (mem_filter.mp ha).1
      exact mem_filter.mpr ⟨hfa.1, by have := hfa.2; omega⟩
    · have hfb := mem_filter.mp (mem_filter.mp hb).1
      exact mem_filter.mpr ⟨hfb.1, by have := hfb.2; omega⟩

private theorem independent_bound (s : Finset Vertex) (hs : G150.IsIndepSet (s : Set Vertex)) :
    s.card ≤ 23 := by
  have h0 := auxBound (padded s 0) (padded_indep hs 0)
  have h1 := auxBound (padded s 1) (padded_indep hs 1)
  rw [padded_card] at h0 h1
  have ht0 := full_le_gaps hs (p := 0) (q := 1) (by decide)
  have ht1 := full_le_gaps hs (p := 1) (q := 0) (by decide)
  have hh := heavy_bound hs
  rw [count_colors s, split_side (bases s), split_side (full s)]
  omega



private def embedding {n : Nat} (hn : n ≤ 150) : Fin n ↪ Vertex where
  toFun a := (⟨a.val % 50, by omega⟩, ⟨a.val / 50, by have := a.isLt; omega⟩)
  inj' := by
    intro a b he
    have hmod := congrArg (fun x : Vertex => x.1.val) he
    have hdiv := congrArg (fun x : Vertex => x.2.val) he
    change a.val % 50 = b.val % 50 at hmod
    change a.val / 50 = b.val / 50 at hdiv
    apply Fin.ext
    omega

theorem H_le {n : Nat} (hn : n ≤ 150) : Erdos151.H n ≤ 23 := by
  let e := embedding hn
  let F := G150.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G150).isContained
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨t, ht⟩ := hk F hF
    have hi : G150.IsIndepSet (t.map e : Set Vertex) := by
      intro x hx y hy hne hadj
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact ht.isIndepSet hu hv (fun he => hne (congrArg e he)) hadj
    simpa [ht.card_eq] using independent_bound (t.map e) hi

end Ramsey150



-- Credit: @huurou (分割、PR #396664)
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hH _ hn
  have h := Ramsey150.H_le (n := n) (by omega)
  omega
