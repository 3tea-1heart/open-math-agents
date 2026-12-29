import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3
import Mathlib

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R3 of step GracefulLabeling.graceful_tree_conjecture.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3

open SimpleGraph Finset

-- Both questions concern the position of zero in a tree that is already graceful.
-- They are motivated by F. Van Bussel, Discrete Mathematics 277 (2004), 193–218.
-- H1 asks whether every obstruction at a leaf next to a fork is within radius two.
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W)
    [DecidableRel S.Adj] (p u : W), S.IsTree → S.Adj p u → (∀ y, S.Adj p y → y = u) →
    let m := S.edgeFinset.card
    let good := fun g : W → ℕ => Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d
    (∃ g, good g) → (¬∃ g, good g ∧ g p = 0) →
    (∃ x y, S.Adj u x ∧ S.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y) →
    (∀ x, x = u ∨ S.Adj u x ∨ ∃ y, S.Adj u y ∧ S.Adj y x)

-- In radius two, does the obstruction force exactly two nontrivial star arms
-- besides the indicated leaf? No classification by the sizes of those arms is needed.
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W)
    [DecidableRel S.Adj] (p u : W), S.IsTree → S.Adj p u → (∀ y, S.Adj p y → y = u) →
    let m := S.edgeFinset.card
    let good := fun g : W → ℕ => Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d
    (∃ g, good g) → (¬∃ g, good g ∧ g p = 0) →
    (∃ x y, S.Adj u x ∧ S.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y) →
    (∀ x, x = u ∨ S.Adj u x ∨ ∃ y, S.Adj u y ∧ S.Adj y x) →
    ∃ v w, v ≠ p ∧ w ≠ p ∧ v ≠ w ∧ S.Adj u v ∧ S.Adj u w ∧
      (∀ y, S.Adj u y → y = p ∨ y = v ∨ y = w) ∧
      ((∃ z, S.Adj v z ∧ z ≠ u) ∧ (∀ z, S.Adj v z → z ≠ u → ∀ x, S.Adj z x → x = v)) ∧
      ((∃ z, S.Adj w z ∧ z ≠ u) ∧ (∀ z, S.Adj w z → z ≠ u → ∀ x, S.Adj z x → x = w))


-- Leave a gap of r labels at k. The edge lengths must split at a possibly
-- different point t. This extends the single-leaf gap idea attributed to
-- Pegg in the MathWorld entry on the graceful tree conjecture.
lemma shift_inj {k r x y : ℕ}
    (he : (if x < k then x else x+r) = (if y < k then y else y+r)) : x = y := by
  split_ifs at he <;> omega

lemma shift_avoids {k r z x : ℕ} (hz : z < r) :
    (if x < k then x else x+r) ≠ k+z := by
  split <;> omega

lemma shift_distance {k r t x y : ℕ}
    (h : (x < k ∧ k ≤ y ∨ y < k ∧ k ≤ x) ↔ t ≤ Nat.dist x y) :
    Nat.dist (if x < k then x else x+r) (if y < k then y else y+r) =
      if t ≤ Nat.dist x y then Nat.dist x y + r else Nat.dist x y := by
  by_cases hh : t ≤ Nat.dist x y
  · rw [if_pos hh]
    have : x < k ∧ k ≤ y ∨ y < k ∧ k ≤ x := h.mpr hh
    simp only [Nat.dist]
    split_ifs <;> omega
  · rw [if_neg hh]
    have : ¬(x < k ∧ k ≤ y ∨ y < k ∧ k ≤ x) := mt h.mp hh
    simp only [Nat.dist]
    split_ifs <;> omega

lemma from_Icc {m t r d : ℕ} (ht : 1 ≤ t) (ht' : t ≤ m+1)
    (hd : d ∈ Icc 1 (m+r)) :
    (∃ i ∈ Icc 1 m, d = if t ≤ i then i+r else i) ∨ (∃ z : Fin r, d = t+z.val) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  by_cases h : d < t
  · exact Or.inl ⟨d, mem_Icc.mpr ⟨h1, by omega⟩, by rw [if_neg (by omega)]⟩
  by_cases h' : t+r ≤ d
  · exact Or.inl ⟨d-r, mem_Icc.mpr (by omega), by rw [if_pos (by omega)]; omega⟩
  exact Or.inr ⟨⟨d-t, by omega⟩, by dsimp; omega⟩


lemma stay_path {V : Type} {T : SimpleGraph V} {s : Set V}
    (hkeep : ∀ x y z, T.Adj x y → T.Adj y z → x ≠ z → y ∈ s)
    {x y : V} (w : T.Walk x y) (hp : w.IsPath) (hx : x ∈ s) (hy : y ∈ s) :
    (T.induce s).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x v y hxv w ih =>
    have hv : v ∈ s := by
      cases w with
      | nil => exact hy
      | @cons _ z _ hvz w' =>
        apply hkeep x v z hxv hvz
        have he := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons, Walk.support_cons] at he
        exact fun h => he.1 (by simp [h])
    exact (induce_adj.mpr hxv : (T.induce s).Adj ⟨x,hx⟩ ⟨v,hv⟩).reachable.trans
      (ih hp.of_cons hv hy)

lemma keep_tree {V : Type} {T : SimpleGraph V} (ht : T.IsTree) {s : Set V}
    (hs : s.Nonempty) (hkeep : ∀ x y z, T.Adj x y → T.Adj y z → x ≠ z → y ∈ s) :
    (T.induce s).IsTree := by
  have : Nonempty s := hs.to_subtype
  refine ⟨⟨?_⟩, ht.isAcyclic.induce s⟩
  intro u v
  obtain ⟨w, hw, _⟩ := ht.existsUnique_path u.val v.val
  exact stay_path hkeep w hw u.property v.property


-- Choose a support vertex p, deleting its pendant neighbours. Prefer one
-- whose remaining neighbour still has at least two other neighbours.
lemma prefer_fork {V : Type} [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)
    {v a b a' : V} (hva : T.Adj v a) (hvb : T.Adj v b) (hac : T.Adj a a')
    (ha : a' ≠ v) (hab : a ≠ b) :
    ∃ (s : Set V) (p u : s), (T.induce s).IsTree ∧
      (T.induce s).Adj p u ∧ (∀ y, (T.induce s).Adj p y → y = u) ∧
      (∃ z, z ∉ s) ∧ (∀ z, z ∉ s → T.Adj p.val z ∧ ∀ y, T.Adj z y → y = p.val) ∧
      ((∃ x y, (T.induce s).Adj u x ∧ (T.induce s).Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y) ∨
       ¬∃ (b c : V), T.Adj b c ∧ (∃ z, T.Adj b z ∧ z ≠ c) ∧
         (∀ z, T.Adj b z → z ≠ c → ∀ w, T.Adj z w → w = b) ∧
         (∃ x y, T.Adj c x ∧ T.Adj c y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y)) := by
  classical
  let tip := fun p u : V => T.Adj p u ∧ (∃ z, T.Adj p z ∧ z ≠ u) ∧
      (∀ z, T.Adj p z → z ≠ u → ∀ w, T.Adj z w → w = p)
  let fork := fun p u : V => ∃ x y, T.Adj u x ∧ T.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y
  have hex : ∃ p u, tip p u := by
    let C : Set V := {x | ∃ i j, T.Adj x i ∧ T.Adj x j ∧ i ≠ j}
    have hv : v ∈ C := ⟨a,b,hva,hvb,hab⟩
    have ha' : a ∈ C := ⟨a',v,hac,hva.symm,ha⟩
    have hct : (T.induce C).IsTree := keep_tree ht ⟨v,hv⟩
      (fun x y z hxy hyz hxz => ⟨x,z,hxy.symm,hyz,hxz⟩)
    have : Nontrivial C := ⟨⟨⟨v,hv⟩,⟨a,ha'⟩,fun e => hva.ne (congrArg Subtype.val e)⟩⟩
    obtain ⟨p, hp⟩ := hct.exists_vert_degree_one_of_nontrivial
    obtain ⟨q,hq,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hp
    have only : ∀ x ∈ C, T.Adj p.val x → x = q.val := by
      intro x hx hadj
      exact congrArg Subtype.val (hu ⟨x,hx⟩ (induce_adj.mpr hadj))
    refine ⟨p.val,q.val,induce_adj.mp hq,?_,?_⟩
    · obtain ⟨x,y,hx,hy,hxy⟩ := p.property
      by_cases he : x = q.val
      · exact ⟨y,hy,he ▸ hxy.symm⟩
      exact ⟨x,hx,he⟩
    · intro z hz hneq w hw
      exact of_not_not (fun hn => hneq (only z ⟨w,p.val,hw,hz.symm,hn⟩ hz))
  have choose : ∃ p u, tip p u ∧ (fork p u ∨ ¬∃ b c, tip b c ∧ fork b c) := by
    by_cases h : ∃ b c, tip b c ∧ fork b c
    · obtain ⟨p,u,h1,h2⟩ := h
      exact ⟨p,u,h1,Or.inl h2⟩
    obtain ⟨p,u,hpu⟩ := hex
    exact ⟨p,u,hpu,Or.inr h⟩
  obtain ⟨p,u,⟨hpu,⟨z,hz,hzu⟩,hp⟩,hbest⟩ := choose
  let s : Set V := {x | T.Adj p x → x = u}
  have p0 : p ∈ s := fun e => (e.ne rfl).elim
  have u0 : u ∈ s := fun _ => rfl
  have outside : ∀ x, x ∉ s → T.Adj p x ∧ ∀ y, T.Adj x y → y = p := by
    intro x hx
    have hadj : T.Adj p x := of_not_not (fun hn => hx (fun h => False.elim (hn h)))
    exact ⟨hadj, hp x hadj (fun he => hx (fun _ => he))⟩
  have ht' : (T.induce s).IsTree := by
    apply keep_tree ht ⟨p,p0⟩
    intro x y w hxy hyw hxw
    by_contra hy
    have h := (outside y hy).2
    exact hxw ((h x hxy.symm).trans (h w hyw).symm)
  refine ⟨s,⟨p,p0⟩,⟨u,u0⟩,ht',induce_adj.mpr hpu,
    fun y hy => Subtype.ext (y.property (induce_adj.mp hy)),⟨z,fun h => hzu (h hz)⟩,
    outside,?_⟩
  rcases hbest with hf | hn
  · left
    have lift : ∀ x, T.Adj u x → x ∈ s := by
      intro x hx
      by_contra hc
      exact hpu.ne ((outside x hc).2 u hx.symm).symm
    obtain ⟨x,y,hx,hy,hxp,hyp,hxy⟩ := hf
    exact ⟨⟨x,lift _ hx⟩,⟨y,lift _ hy⟩,induce_adj.mpr hx,induce_adj.mpr hy,
      fun e => hxp (congrArg Subtype.val e), fun e => hyp (congrArg Subtype.val e),
      fun e => hxy (congrArg Subtype.val e)⟩
  · right
    rintro ⟨b,c,hbc,hz',h',h''⟩
    exact hn ⟨b,c,⟨hbc,hz',h'⟩,h''⟩


lemma lift_fork {V : Type} {T : SimpleGraph V} {s : Set V} {p : s}
    (outside : ∀ z, z ∉ s → T.Adj p.val z ∧ ∀ y, T.Adj z y → y = p.val)
    (h : ∃ b c : s, b ≠ p ∧ ¬(T.induce s).Adj b p ∧
      (T.induce s).Adj b c ∧ (∃ z, (T.induce s).Adj b z ∧ z ≠ c) ∧
      (∀ z, (T.induce s).Adj b z → z ≠ c → ∀ w, (T.induce s).Adj z w → w = b) ∧
      (∃ x y, (T.induce s).Adj c x ∧ (T.induce s).Adj c y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y)) :
    ∃ b c : V, (∀ z, z ∉ s → b ≠ z ∧ ¬ T.Adj b z) ∧ T.Adj b c ∧ (∃ z, T.Adj b z ∧ z ≠ c) ∧
      (∀ z, T.Adj b z → z ≠ c → ∀ w, T.Adj z w → w = b) ∧
      (∃ x y, T.Adj c x ∧ T.Adj c y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y) := by
  obtain ⟨b,c,hbp,hb,hbc,⟨u,hu,huc⟩,hstar,⟨x,y,hx,hy,hxb,hyb,hxy⟩⟩ := h
  refine ⟨b.val,c.val,?_,induce_adj.mp hbc,
    ⟨u.val,induce_adj.mp hu,fun e => huc (Subtype.ext e)⟩,?_,
    ⟨x.val,y.val,induce_adj.mp hx,induce_adj.mp hy,
      fun e => hxb (Subtype.ext e),fun e => hyb (Subtype.ext e),
      fun e => hxy (Subtype.ext e)⟩⟩
  · intro z hz
    exact ⟨fun e => hz (e ▸ b.property), fun hadj => hbp (Subtype.ext ((outside z hz).2 _ hadj.symm))⟩
  intro z hz hzc w hw
  have hz' : z ∈ s := by
    by_contra hn
    exact hbp (Subtype.ext ((outside z hn).2 _ hz.symm))
  have hw' : w ∈ s := by
    by_contra hn
    have he := (outside w hn).2 z hw.symm
    exact hb (induce_adj.mpr (he ▸ hz))
  exact congrArg Subtype.val (hstar ⟨z,hz'⟩ (induce_adj.mpr hz)
    (fun e => hzc (congrArg Subtype.val e)) ⟨w,hw'⟩ (induce_adj.mpr hw))

lemma head_neighbour {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {x y : V} (hne : x ≠ y) : ∃ z, T.Adj x z := by
  obtain ⟨w,_⟩ := ht.existsUnique_path x y
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons h _ => exact ⟨_,h⟩

lemma remove_one {V : Type} [Fintype V] (p : V) (s : Set V) [DecidablePred (· ∈ s)]
    (he : ∀ z, z ∉ s ↔ z = p) : Fintype.card s + 1 = Fintype.card V := by
  let _ : Unique {z : V // z ∉ s} :=
    ⟨⟨⟨p, (he _).mpr rfl⟩⟩, fun z => Subtype.ext ((he _).mp z.property)⟩
  have h := Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ s))
  rw [Fintype.card_sum] at h
  change Fintype.card s + Fintype.card {z : V // z ∉ s} = Fintype.card V at h
  have one : Fintype.card {z : V // z ∉ s} = 1 := Fintype.card_unique
  rw [one] at h
  exact h

lemma extend_zero {V : Type} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    [DecidableRel S.Adj] (ht : S.IsTree) (s : Set V) [DecidablePred (· ∈ s)]
    (hs : (S.induce s).IsTree) (p : V) (u : s) (hp : S.Adj p u.val)
    (he : ∀ z, z ∉ s ↔ z = p)
    (good : ∃ g : s → ℕ, (Function.Injective g ∧ (∀ v, g v ≤ (S.induce s).edgeFinset.card) ∧
      ∀ d ∈ Icc 1 (S.induce s).edgeFinset.card, ∃ x y, (S.induce s).Adj x y ∧
        Nat.dist (g x) (g y) = d) ∧ g u = 0) :
    ∃ f : V → ℕ, (Function.Injective f ∧ (∀ v, f v ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧
        Nat.dist (f x) (f y) = d) ∧ f p = 0 := by
  obtain ⟨g,⟨hg,hb,hd⟩,hu⟩ := good
  have cnt : (S.induce s).edgeFinset.card + 1 = S.edgeFinset.card := by
    have h := remove_one p s he
    have h' := ht.card_edgeFinset
    have h'' := hs.card_edgeFinset
    have hpos : 0 < Fintype.card s := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  let f : V → ℕ := fun x => if hx : x ∈ s then S.edgeFinset.card - g ⟨x,hx⟩ else 0
  have fp : f p = 0 := dif_neg ((he _).mpr rfl)
  have old (x : s) : f x.val = S.edgeFinset.card - g x := by
    dsimp only [f]
    rw [dif_pos x.property]
  refine ⟨f, ⟨?_,?_,?_⟩, fp⟩
  · intro x y eq
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · rw [old ⟨x,hx⟩, old ⟨y,hy⟩] at eq
      have := hb ⟨x,hx⟩
      have := hb ⟨y,hy⟩
      exact congrArg Subtype.val (hg (show g ⟨x,hx⟩ = g ⟨y,hy⟩ by omega))
    · rw [old ⟨x,hx⟩, (he y).mp hy, fp] at eq
      have := hb ⟨x,hx⟩
      omega
    · rw [old ⟨y,hy⟩, (he x).mp hx, fp] at eq
      have := hb ⟨y,hy⟩
      omega
    · exact ((he x).mp hx).trans ((he y).mp hy).symm
  · intro x
    unfold f
    split <;> omega
  · intro d h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    by_cases e : d = S.edgeFinset.card
    · refine ⟨p,u.val,hp,?_⟩
      rw [fp,old,hu]; simp only [Nat.dist]; omega
    obtain ⟨x,y,hxy,hd'⟩ := hd d (mem_Icc.mpr (by omega))
    refine ⟨x.val,y.val,induce_adj.mp hxy,?_⟩
    rw [old,old,← hd']
    have := hb x
    have := hb y
    simp only [Nat.dist]
    omega

-- If a zero obstruction runs along a chain, delete its end and recur.
-- In the reverse direction a distant star remains prunable after each lift.
lemma find_switch (h1 : H1) (h2 : H2) (M : ℕ)
    (sm : ∀ {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      G.IsTree → Fintype.card X < M →
      ∃ g : X → ℕ, Function.Injective g ∧ (∀ w, g w ≤ G.edgeFinset.card) ∧
        ∀ d ∈ Icc 1 G.edgeFinset.card, ∃ x y, G.Adj x y ∧ Nat.dist (g x) (g y) = d)
    (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W)
      [DecidableRel S.Adj] (p u : W), S.IsTree → Fintype.card W < M → Fintype.card W ≤ n →
      S.Adj p u → (∀ y, S.Adj p y → y = u) →
      (¬∃ g : W → ℕ, (Function.Injective g ∧ (∀ v, g v ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) ∧
        g p = 0) →
      ∃ b c : W, b ≠ p ∧ ¬ S.Adj b p ∧
        S.Adj b c ∧ (∃ z, S.Adj b z ∧ z ≠ c) ∧
        (∀ z, S.Adj b z → z ≠ c → ∀ w, S.Adj z w → w = b) ∧
        (∃ x y, S.Adj c x ∧ S.Adj c y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y) := by
  classical
  induction n with
  | zero =>
    intro W _ _ S _ p u _ _ h
    have := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨p⟩)
    omega
  | succ n ih =>
    intro W _ _ S _ p u hs hlt hle hp hu hbad
    have hg := sm S hs hlt
    by_cases hf : ∃ x y, S.Adj u x ∧ S.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y
    · have hr := h1 S p u hs hp hu hg hbad hf
      obtain ⟨v,w,hv,hw,hvw,huv,huw,_,⟨hvz,hstar⟩,_⟩ := h2 S p u hs hp hu hg hbad hf hr
      exact ⟨v,u,hv,fun e => huv.ne (hu _ e.symm).symm,huv.symm,hvz,hstar,
        p,w,hp.symm,huw,hv.symm,hvw.symm,hw.symm⟩
    let s : Set W := {x | x ≠ p}
    have he : ∀ x, x ∉ s ↔ x = p := by simp [s]
    have hu' : u ∈ s := hp.ne.symm
    let q : s := ⟨u,hu'⟩
    have ht : (S.induce s).IsTree := by
      apply keep_tree hs ⟨u,hu'⟩
      intro x y z hxy hyz hxz
      change y ≠ p
      rintro rfl
      exact hxz ((hu _ hxy.symm).trans (hu _ hyz).symm)
    have hout : ∀ z, z ∉ s → S.Adj q.val z ∧ ∀ y, S.Adj z y → y = q.val := by
      intro z hz
      rw [(he z).mp hz]
      exact ⟨hp.symm,hu⟩
    have hn := remove_one p s he
    have hbad' := mt (extend_zero S hs s ht p q hp he) hbad
    have lt : Fintype.card s < M := by omega
    have nextq : ∃ z, (S.induce s).Adj q z := by
      obtain ⟨g,hg'⟩ := sm (S.induce s) ht lt
      have hne : g q ≠ 0 := fun eq => hbad' ⟨g,hg',eq⟩
      obtain ⟨_,hb,hd⟩ := hg'
      have := hb q
      obtain ⟨x,y,hxy,_⟩ := hd 1 (mem_Icc.mpr (by omega))
      by_cases h : q = x
      · exact ⟨y,h.symm ▸ hxy⟩
      exact head_neighbour ht h
    obtain ⟨z,hz⟩ := nextq
    have hleaf : ∀ y, (S.induce s).Adj q y → y = z := by
      intro y hy
      by_contra hne
      exact hf ⟨y.val,z.val,induce_adj.mp hy,induce_adj.mp hz,y.property,z.property,
        fun e => hne (Subtype.ext e)⟩
    obtain ⟨b,c,hbc,hsw⟩ := lift_fork hout
      (ih (S.induce s) q z ht lt (by omega) hz hleaf hbad')
    exact ⟨b,c,(hbc p ((he p).mpr rfl)).1,(hbc p ((he p).mpr rfl)).2,hsw⟩


-- For each old length we only need one witness obeying the cut. Its new
-- length is unchanged below t and increases by r above or at t. The r new
-- edges fill the interval starting at t = k - g p.
lemma bundle {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (ht : T.IsTree) (s : Set V) [DecidablePred (· ∈ s)]
    (p : s) (hs : (T.induce s).IsTree) (hz : ∀ z, z ∉ s → T.Adj p.val z)
    (g : s → ℕ) (hg : Function.Injective g)
    (hb : ∀ x, g x ≤ (T.induce s).edgeFinset.card)
    (k : ℕ) (hk : g p < k) (hm : k ≤ (T.induce s).edgeFinset.card+1)
    (hd : ∀ d ∈ Icc 1 (T.induce s).edgeFinset.card,
      ∃ x y, (T.induce s).Adj x y ∧ Nat.dist (g x) (g y) = d ∧
      ((g x < k ∧ k ≤ g y ∨ g y < k ∧ k ≤ g x) ↔ k-g p ≤ d)) :
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  classical
  let R := {z : V // z ∉ s}
  let r := Fintype.card R
  let e : R ≃ Fin r := Fintype.equivFin R
  let f : V → ℕ := fun x =>
    if h : x ∈ s then
      if g ⟨x,h⟩ < k then g ⟨x,h⟩ else g ⟨x,h⟩+r
    else k + (e ⟨x,h⟩).val
  have old (x : s) : f x.val = if g x < k then g x else g x+r := by
    dsimp only [f]
    rw [dif_pos x.property]
  have newv (z : R) : f z.val = k+(e z).val := by
    dsimp only [f]
    rw [dif_neg z.property]
  have cnt : (T.induce s).edgeFinset.card + r = T.edgeFinset.card := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ s))
    rw [Fintype.card_sum] at h
    change Fintype.card s + r = Fintype.card V at h
    have h1 := hs.card_edgeFinset
    have h2 := ht.card_edgeFinset
    omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · rw [old ⟨x,hx⟩, old ⟨y,hy⟩] at h
      exact congrArg Subtype.val (hg (shift_inj h))
    · rw [old ⟨x,hx⟩, newv ⟨y,hy⟩] at h
      exact False.elim (shift_avoids (e ⟨y,hy⟩).isLt h)
    · rw [old ⟨y,hy⟩, newv ⟨x,hx⟩] at h
      exact False.elim (shift_avoids (e ⟨x,hx⟩).isLt h.symm)
    · rw [newv ⟨x,hx⟩, newv ⟨y,hy⟩] at h
      exact congrArg Subtype.val (e.injective (Fin.ext (Nat.add_left_cancel h)))
  · intro x
    rw [← cnt]
    by_cases hx : x ∈ s
    · rw [old ⟨x,hx⟩]
      have := hb ⟨x,hx⟩
      split <;> omega
    · rw [newv ⟨x,hx⟩]
      have := (e ⟨x,hx⟩).isLt
      omega
  · intro d h
    rw [← cnt] at h
    obtain ⟨i,hi,hdi⟩ | ⟨z,hz'⟩ :=
      from_Icc (t := k-g p) (by omega) (by omega) h
    · obtain ⟨x,y,hxy,he,hc⟩ := hd i hi
      rw [← he] at hc
      refine ⟨x.val,y.val,induce_adj.mp hxy,?_⟩
      rw [old, old, shift_distance hc, he, hdi]
    · let v := e.symm z
      refine ⟨p.val,v.val,hz v.val v.property,?_⟩
      rw [old, if_pos hk, newv, show e v = z from e.apply_symm_apply z]
      simp only [Nat.dist]
      omega

lemma index_parts {W : Type} [Fintype W] {v p u w : W}
    (hpv : v ≠ p) (huv : u ≠ v) (hup : u ≠ p)
    (hwv : w ≠ v) (hwp : w ≠ p) (hwu : w ≠ u)
    (A B : Set W) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (pa : ∀ x ∈ A, x ≠ v ∧ x ≠ p ∧ x ≠ u ∧ x ≠ w)
    (pb : ∀ x ∈ B, x ≠ v ∧ x ≠ p ∧ x ≠ u ∧ x ≠ w)
    (hd : ∀ x ∈ A, x ∉ B)
    (hc : ∀ x, x = v ∨ x = p ∨ x = u ∨ x = w ∨ x ∈ A ∨ x ∈ B) :
    let a := Fintype.card A
    let b := Fintype.card B
    Fintype.card W = a+b+4 ∧ ∃ e : W → ℕ, Function.Injective e ∧
      (∀ x, e x ≤ a+b+3) ∧ (∀ i ≤ a+b+3, ∃ x, e x = i) ∧
      e v = 0 ∧ e p = 1 ∧ e u = 2 ∧ e w = 3 ∧
      (∀ x, 4 ≤ e x → e x ≤ b+3 → x ∈ B) ∧ (∀ x, b+4 ≤ e x → x ∈ A) := by
  classical
  intro a b
  let j : A ≃ Fin a := Fintype.equivFin A
  let l : B ≃ Fin b := Fintype.equivFin B
  let e := fun x : W =>
    if x = v then 0 else if x = p then 1 else if x = u then 2 else if x = w then 3
    else if h : x ∈ B then (l ⟨x,h⟩).val+4
    else if h : x ∈ A then (j ⟨x,h⟩).val+b+4 else 0
  have ev : e v = 0 := by simp [e]
  have ep : e p = 1 := by simp [e,hpv.symm]
  have eu : e u = 2 := by simp [e,huv,hup]
  have ew : e w = 3 := by simp [e,hwv,hwp,hwu]
  have ea (x : A) : e x.val = (j x).val+b+4 := by
    obtain ⟨h1,h2,h3,h4⟩ := pa x.val x.property
    simp [e,h1,h2,h3,h4,hd x.val x.property,x.property]
  have eb (x : B) : e x.val = (l x).val+4 := by
    obtain ⟨h1,h2,h3,h4⟩ := pb x.val x.property
    simp [e,h1,h2,h3,h4,x.property]
  have pall (x : W) : (e x = 0 ∧ x = v) ∨ (e x = 1 ∧ x = p) ∨
      (e x = 2 ∧ x = u) ∨ (e x = 3 ∧ x = w) ∨
      (b+4 ≤ e x ∧ e x ≤ a+b+3 ∧ x ∈ A) ∨ (4 ≤ e x ∧ e x ≤ b+3 ∧ x ∈ B) := by
    rcases hc x with rfl|rfl|rfl|rfl|ha|hb
    · exact Or.inl ⟨ev,rfl⟩
    · exact Or.inr (Or.inl ⟨ep,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨eu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ew,rfl⟩)))
    · right; right; right; right; left
      rw [ea ⟨x,ha⟩]
      have := (j ⟨x,ha⟩).isLt
      exact ⟨by omega,by omega,ha⟩
    · right; right; right; right; right
      rw [eb ⟨x,hb⟩]
      have := (l ⟨x,hb⟩).isLt
      exact ⟨by omega,by omega,hb⟩
  have bnd (x : W) : e x ≤ a+b+3 := by rcases pall x with h|h|h|h|h|h <;> omega
  have getA (x : W) (h : b+4 ≤ e x) : x ∈ A := by
    rcases pall x with he|he|he|he|he|he <;> first | exact he.2.2 | omega
  have getB (x : W) (h : 4 ≤ e x) (h' : e x ≤ b+3) : x ∈ B := by
    rcases pall x with he|he|he|he|he|he <;> first | exact he.2.2 | omega
  have inj : Function.Injective e := by
    intro x y eq
    by_cases ha : b+4 ≤ e x
    · let x' : A := ⟨x,getA x ha⟩
      let y' : A := ⟨y,getA y (by omega)⟩
      rw [ea x', ea y'] at eq
      exact congrArg Subtype.val (j.injective (show j x' = j y' from Fin.ext (by omega)))
    by_cases hb : 4 ≤ e x
    · let x' : B := ⟨x,getB x hb (by omega)⟩
      let y' : B := ⟨y,getB y (by omega) (by omega)⟩
      rw [eb x', eb y'] at eq
      exact congrArg Subtype.val (l.injective (show l x' = l y' from Fin.ext (by omega)))
    rcases pall x with h|h|h|h|h|h <;> rcases pall y with h'|h'|h'|h'|h'|h' <;>
      first | exact h.2.trans h'.2.symm | omega
  have sur (i : ℕ) (hi : i ≤ a+b+3) : ∃ x, e x = i := by
    by_cases ha : b+4 ≤ i
    · let z : Fin a := ⟨i-(b+4),by omega⟩
      refine ⟨(j.symm z).val,?_⟩
      rw [ea,j.apply_symm_apply]
      dsimp only [z]; omega
    by_cases hb : 4 ≤ i
    · let z : Fin b := ⟨i-4,by omega⟩
      refine ⟨(l.symm z).val,?_⟩
      rw [eb,l.apply_symm_apply]
      dsimp only [z]; omega
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by omega with rfl|rfl|rfl|rfl
    · exact ⟨v,ev⟩
    · exact ⟨p,ep⟩
    · exact ⟨u,eu⟩
    · exact ⟨w,ew⟩
  refine ⟨?_,e,inj,bnd,sur,ev,ep,eu,ew,getB,getA⟩
  let f : W → Fin (a+b+4) := fun x => ⟨e x,by have := bnd x; omega⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => inj (congrArg Fin.val h),?_⟩
    intro i
    obtain ⟨x,hx⟩ := sur i.val (by omega)
    exact ⟨x,Fin.ext hx⟩
  exact (Fintype.card_congr (Equiv.ofBijective f bij)).trans (Fintype.card_fin _)

-- Enumerate the two hubs, the distinguished leaf and the centre by
-- 0, 3, 1 and 2 respectively. Give indices 4 through b+3 to the smaller arm.
lemma index_stars {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W)
    [DecidableRel S.Adj] {p u : W} (hs : S.IsTree) (hp : S.Adj p u)
    (hu : ∀ y, S.Adj p y → y = u)
    (hr : (∀ x, x = u ∨ S.Adj u x ∨ ∃ y, S.Adj u y ∧ S.Adj y x))
    (hpair :
      ∃ v w, v ≠ p ∧ w ≠ p ∧ v ≠ w ∧ S.Adj u v ∧ S.Adj u w ∧
      (∀ y, S.Adj u y → y = p ∨ y = v ∨ y = w) ∧
      ((∃ z, S.Adj v z ∧ z ≠ u) ∧ (∀ z, S.Adj v z → z ≠ u → ∀ x, S.Adj z x → x = v)) ∧
      ((∃ z, S.Adj w z ∧ z ≠ u) ∧ (∀ z, S.Adj w z → z ≠ u → ∀ x, S.Adj z x → x = w))) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ a ∧ S.edgeFinset.card = a+b+3 ∧
      ∃ e : W → ℕ, Function.Injective e ∧ (∀ x, e x ≤ S.edgeFinset.card) ∧
        (∀ i ≤ S.edgeFinset.card, ∃ x, e x = i) ∧ e p = 1 ∧
        ∀ x y, ((e x = 2 ∧ (e y = 0 ∨ e y = 1 ∨ e y = 3)) ∨
          (e x = 3 ∧ 4 ≤ e y ∧ e y ≤ b+3) ∨ (e x = 0 ∧ b+4 ≤ e y)) → S.Adj x y := by
  classical
  let C : W → Set W := fun v => {z | S.Adj v z ∧ z ≠ u}
  let star := fun v => (∃ z, S.Adj v z ∧ z ≠ u) ∧
    (∀ z, S.Adj v z → z ≠ u → ∀ x, S.Adj z x → x = v)
  have ordered : ∃ v w, v ≠ p ∧ w ≠ p ∧ v ≠ w ∧ S.Adj u v ∧ S.Adj u w ∧
      (∀ y, S.Adj u y → y = p ∨ y = v ∨ y = w) ∧ star v ∧ star w ∧
      Fintype.card (C w) ≤ Fintype.card (C v) := by
    obtain ⟨v,w,hv,hw,hvw,huv,huw,hy,hvs,hws⟩ := hpair
    rcases le_total (Fintype.card (C w)) (Fintype.card (C v)) with h|h
    · exact ⟨v,w,hv,hw,hvw,huv,huw,hy,hvs,hws,h⟩
    refine ⟨w,v,hw,hv,hvw.symm,huw,huv,?_,hws,hvs,h⟩
    intro y ha
    exact (hy _ ha).imp_right Or.symm
  obtain ⟨v,w,hv,hw,hvw,huv,huw,hy,⟨_,hv'⟩,⟨⟨z,hz,hzu⟩,hw'⟩,hord⟩ := ordered
  have hsmall : 1 ≤ Fintype.card (C w) := Fintype.card_pos_iff.mpr ⟨⟨z,hz,hzu⟩⟩
  have sep (r : W) (hru : S.Adj u r)
      (hr' : ∀ z, S.Adj r z → z ≠ u → ∀ x, S.Adj z x → x = r)
      (x : W) (hx : x ∈ C r) : x ≠ v ∧ x ≠ p ∧ x ≠ u ∧ x ≠ w := by
    have sep' (y : W) (hadj : S.Adj u y) : x ≠ y := by
      rintro rfl
      exact hru.ne (hr' _ hx.1 hx.2 _ hadj.symm)
    exact ⟨sep' v huv,sep' p hp.symm,hx.2,sep' w huw⟩
  have disj : ∀ x ∈ C v, x ∉ C w := by
    intro x hx hx'
    exact hvw (hv' _ hx.1 hx.2 _ hx'.1.symm).symm
  have cover : ∀ x, x = v ∨ x = p ∨ x = u ∨ x = w ∨ x ∈ C v ∨ x ∈ C w := by
    intro x
    by_cases h : x = u
    · exact Or.inr (Or.inr (Or.inl h))
    rcases hr x with he|he|⟨y,huy,hyx⟩
    · exact False.elim (h he)
    · rcases hy x he with he'|he'|he' <;> simp [he']
    rcases hy y huy with rfl|rfl|rfl
    · exact False.elim (h (hu _ hyx))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyx,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyx,h⟩))))
  obtain ⟨hc,e,hinj,hb,hsur,ev,ep,eu,ew,eb,ea⟩ :=
    index_parts hv huv.ne hp.ne.symm hvw.symm hw huw.ne.symm
      (C v) (C w) (sep _ huv hv') (sep _ huw hw') disj cover
  have cnt : S.edgeFinset.card = Fintype.card (C v) + Fintype.card (C w) + 3 := by
    have := hs.card_edgeFinset
    omega
  refine ⟨_,_,hsmall,hord,cnt,e,hinj,cnt.symm ▸ hb,cnt.symm ▸ hsur,ep,?_⟩
  intro x y h
  rcases h with ⟨hx,hy'⟩|⟨hx,hl,hb'⟩|⟨hx,hb'⟩
  · rw [hinj (hx.trans eu.symm)]
    rcases hy' with he|he|he
    · exact hinj (he.trans ev.symm) ▸ huv
    · exact hinj (he.trans ep.symm) ▸ hp.symm
    · exact hinj (he.trans ew.symm) ▸ huw
  · rw [hinj (hx.trans ew.symm)]
    exact (eb y hl hb').1
  · rw [hinj (hx.trans ev.symm)]
    exact (ea y hb').1


-- Odd smaller arm: reverse its interval of edge lengths across a middle cut.
set_option maxHeartbeats 800000 in
lemma odd_grid (a b : ℕ) (hb : 1 ≤ b) (ha : b ≤ a) (hodd : b % 2 = 1) :
    let m := a+b+3
    ∃ (L : ℕ → ℕ) (k : ℕ),
      (∀ i ≤ m, ∀ j ≤ m, L i = L j → i = j) ∧ (∀ i ≤ m, L i ≤ m) ∧
      L 1 < k ∧ k ≤ m+1 ∧
      ∀ d ∈ Icc 1 m, ∃ i j, i ≤ m ∧ j ≤ m ∧
        ((i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨
          (i = 3 ∧ 4 ≤ j ∧ j ≤ b+3) ∨ (i = 0 ∧ b+4 ≤ j)) ∧
        Nat.dist (L i) (L j) = d ∧
        ((L i < k ∧ k ≤ L j ∨ L j < k ∧ k ≤ L i) ↔ k-L 1 ≤ d) := by
  let L := fun i : ℕ =>
    if i ≤ 1 then i else if i = 2 then b+4 else if i = 3 then b+3
    else if i ≤ b+3 then i-2 else if i = b+4 then b+2 else i
  let k := b/2+3
  have h0 : L 0 = 0 := by simp [L]
  have h1 : L 1 = 1 := by simp [L]
  have h2 : L 2 = b+4 := by simp [L]
  have h3 : L 3 = b+3 := by simp [L]
  intro m
  refine ⟨L,k,?_,?_,by rw [h1]; unfold k; omega,by unfold m k; omega,?_⟩
  · intro i _ j _ he
    unfold L at he
    split_ifs at he <;> omega
  · intro i hi
    unfold L
    unfold m at *
    split_ifs <;> omega
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  unfold m at *
  unfold k
  by_cases h : d = 1
  · refine ⟨2,3,by omega,by omega,by omega,?_⟩
    rw [h1,h2,h3]; simp only [Nat.dist]; omega
  by_cases h' : d = b+3
  · refine ⟨2,1,by omega,by omega,by omega,?_⟩
    rw [h1,h2]; simp only [Nat.dist]; omega
  by_cases h'' : d = b+4
  · refine ⟨2,0,by omega,by omega,by omega,?_⟩
    rw [h1,h2,h0]; simp only [Nat.dist]; omega
  by_cases hz : d = b+2
  · refine ⟨0,b+4,by omega,by omega,by omega,?_⟩
    have he : L (b+4) = b+2 := by unfold L; split_ifs <;> omega
    rw [h1,h0,he]; simp only [Nat.dist]; omega
  by_cases hg : b+5 ≤ d
  · refine ⟨0,d,by omega,by omega,by omega,?_⟩
    have he : L d = d := by unfold L; split_ifs <;> omega
    rw [h1,h0,he]; simp only [Nat.dist]; omega
  refine ⟨3,b+5-d,by omega,by omega,by omega,?_⟩
  have he : L (b+5-d) = b+3-d := by unfold L; split_ifs <;> omega
  rw [h1,h3,he]; simp only [Nat.dist]; omega


-- Even smaller arm: reserve 5, 8, ... for leaves at hub 0.
-- Below the central label the remaining two residue classes go to hub 3.
set_option maxHeartbeats 1200000 in
lemma even_grid (a b : ℕ) (hb : 1 ≤ b) (ha : b ≤ a) (heven : b % 2 = 0) :
    let m := a+b+3
    ∃ (L : ℕ → ℕ) (k : ℕ),
      (∀ i ≤ m, ∀ j ≤ m, L i = L j → i = j) ∧ (∀ i ≤ m, L i ≤ m) ∧
      L 1 < k ∧ k ≤ m+1 ∧
      ∀ d ∈ Icc 1 m, ∃ i j, i ≤ m ∧ j ≤ m ∧
        ((i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨
          (i = 3 ∧ 4 ≤ j ∧ j ≤ b+3) ∨ (i = 0 ∧ b+4 ≤ j)) ∧
        Nat.dist (L i) (L j) = d ∧
        ((L i < k ∧ k ≤ L j ∨ L j < k ∧ k ≤ L i) ↔ k-L 1 ≤ d) := by
  let l := b/2
  have hl : b = 2*l := by unfold l; omega
  let L := fun i : ℕ =>
    if i ≤ 0 then 0 else if i ≤ 1 then 2 else if i ≤ 2 then 3*l+3
    else if i ≤ 3 then 3 else if i ≤ 4 then 1 else if i ≤ 5 then 4
    else if i ≤ b+3 then i + (i-6)/2
    else if i ≤ 3*l+3 then 5+3*(i-(b+4)) else i
  have h0 : L 0 = 0 := by simp [L]
  have h1 : L 1 = 2 := by simp [L]
  have h2 : L 2 = 3*l+3 := by simp [L]
  have h3 : L 3 = 3 := by simp [L]
  have h4 : L 4 = 1 := by simp [L]
  have h5 : L 5 = 4 := by simp [L]
  intro m
  refine ⟨L,5,?_,?_,by rw [h1]; omega,by unfold m; omega,?_⟩
  · intro i _ j _ he
    unfold L at he
    split_ifs at he <;> omega
  · intro i hi
    unfold L
    unfold m at *
    split_ifs <;> omega
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  unfold m at *
  by_cases ha1 : d = 1
  · refine ⟨3,5,by omega,by omega,by omega,?_⟩
    rw [h1,h3,h5]; simp only [Nat.dist]; omega
  by_cases ha2 : d = 2
  · refine ⟨3,4,by omega,by omega,by omega,?_⟩
    rw [h1,h3,h4]; simp only [Nat.dist]; omega
  by_cases h3l : d = 3*l
  · refine ⟨2,3,by omega,by omega,by omega,?_⟩
    rw [h1,h2,h3]; simp only [Nat.dist]; omega
  by_cases hs : d = 3*l+1
  · refine ⟨2,1,by omega,by omega,by omega,?_⟩
    rw [h1,h2]; simp only [Nat.dist]; omega
  by_cases htop : d = 3*l+3
  · refine ⟨2,0,by omega,by omega,by omega,?_⟩
    rw [h1,h2,h0]; simp only [Nat.dist]; omega
  by_cases hhigh : 3*l+4 ≤ d
  · refine ⟨0,d,by omega,by omega,by omega,?_⟩
    have he : L d = d := by unfold L; split_ifs <;> omega
    rw [h1,h0,he]; simp only [Nat.dist]; omega
  by_cases hr : d % 3 = 2
  · let j := b+4+(d-5)/3
    have lj : b+4 ≤ j := by unfold j; omega
    have hj : j ≤ 3*l+3 := by unfold j; omega
    refine ⟨0,j,by omega,by omega,by omega,?_⟩
    have he : L j = d := by unfold L; split_ifs <;> unfold j at * <;> omega
    rw [h1,h0,he]; simp only [Nat.dist]; omega
  let j := 6+2*((d-3)/3)+d%3
  have lj : 6 ≤ j := by unfold j; omega
  have hj : j ≤ b+3 := by unfold j; omega
  refine ⟨3,j,by omega,by omega,by omega,?_⟩
  have he : L j = d+3 := by unfold L; split_ifs <;> unfold j at * <;> omega
  rw [h1,h3,he]; simp only [Nat.dist]; omega

lemma number_grid (a b : ℕ) (hb : 1 ≤ b) (ha : b ≤ a) :
    let m := a+b+3
    ∃ (L : ℕ → ℕ) (k : ℕ),
      (∀ i ≤ m, ∀ j ≤ m, L i = L j → i = j) ∧ (∀ i ≤ m, L i ≤ m) ∧
      L 1 < k ∧ k ≤ m+1 ∧
      ∀ d ∈ Icc 1 m, ∃ i j, i ≤ m ∧ j ≤ m ∧
        ((i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨
          (i = 3 ∧ 4 ≤ j ∧ j ≤ b+3) ∨ (i = 0 ∧ b+4 ≤ j)) ∧
        Nat.dist (L i) (L j) = d ∧
        ((L i < k ∧ k ≤ L j ∨ L j < k ∧ k ≤ L i) ↔ k-L 1 ≤ d) := by
  by_cases ho : b % 2 = 1
  · exact odd_grid a b hb ha ho
  exact even_grid a b hb ha (by omega)

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H2 := by
  classical
  rintro h1 h2 V _ _ T _ ht ⟨v,a,b,c,a',b',c',hva,hvb,_,haa,_,_,ha,_,_,hab,_,_⟩ ih
  obtain ⟨s,p,u,hs,hpu,hu,⟨z,hz⟩,hout,hchoice⟩ :=
    prefer_fork T ht hva hvb haa ha hab
  have smaller : Fintype.card s < Fintype.card V := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ s))
    rw [Fintype.card_sum] at h
    change Fintype.card s + Fintype.card {x : V // x ∉ s} = Fintype.card V at h
    have hpos : 0 < Fintype.card {x : V // x ∉ s} := Fintype.card_pos_iff.mpr ⟨⟨z,hz⟩⟩
    omega
  have hgr := ih (T.induce s) hs smaller
  let m := (T.induce s).edgeFinset.card
  let good := fun g : s → ℕ => Function.Injective g ∧ (∀ x, g x ≤ m) ∧
    ∀ d ∈ Icc 1 m, ∃ x y, (T.induce s).Adj x y ∧ Nat.dist (g x) (g y) = d
  have hang : ∀ z, z ∉ s → T.Adj p.val z := fun w hw => (hout w hw).1
  by_cases he : ∃ g, good g ∧ g p = 0
  · obtain ⟨g,⟨hg,hb,hd⟩,hp⟩ := he
    refine bundle T ht s p hs hang g hg hb (m+1) (by omega) le_rfl ?_
    intro d h
    obtain ⟨x,y,hxy,hxy'⟩ := hd d h
    refine ⟨x,y,hxy,hxy',?_⟩
    have := hb x
    have := hb y
    obtain ⟨_,hdm⟩ := mem_Icc.mp h
    omega
  by_cases hf : ∃ x y, (T.induce s).Adj u x ∧ (T.induce s).Adj u y ∧
      x ≠ p ∧ y ≠ p ∧ x ≠ y
  · have hr := h1 (T.induce s) p u hs hpu hu hgr he hf
    have hpair := h2 (T.induce s) p u hs hpu hu hgr he hf hr
    obtain ⟨r,t,ht',hr',hm,e,hei,heb,hes,hep,hadj⟩ :=
      index_stars (T.induce s) hs hpu hu hr hpair
    obtain ⟨L,k,hL,hLb,hk,hk',hd⟩ := number_grid r t ht' hr'
    rw [← hm] at hL hLb hk' hd
    refine bundle T ht s p hs hang (fun x => L (e x))
      (fun x y eq => hei (hL _ (heb x) _ (heb y) eq))
      (fun x => hLb _ (heb x)) k (by rw [hep]; exact hk) hk' ?_
    intro d h
    obtain ⟨i,j,hi,hj,hE,hD,hcut⟩ := hd d h
    obtain ⟨x,hx⟩ := hes i hi
    obtain ⟨y,hy⟩ := hes j hj
    refine ⟨x,y,hadj x y (by rw [hx,hy]; exact hE),?_,?_⟩
    · rw [hx,hy]; exact hD
    · rw [hx,hy,hep]; exact hcut
  · obtain ⟨b',c',_,hsw⟩ := lift_fork hout
      (find_switch h1 h2 (Fintype.card V) ih (Fintype.card s)
        (T.induce s) p u hs smaller le_rfl hpu hu he)
    exact False.elim ((hchoice.resolve_left hf) ⟨b',c',hsw⟩)

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3

