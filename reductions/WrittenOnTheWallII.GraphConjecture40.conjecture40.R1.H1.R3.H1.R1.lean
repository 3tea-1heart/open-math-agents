import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3

/-!
# Two systems of representatives and cyclic rows

Choose distinct starts, then distinct ends after deleting each chosen start from its row.
The counting hypothesis guarantees both choices. A balanced set of rows uses the same
points as starts and ends. These sets capture both repeated undirected edges and cycles.

Minimize the size of their union C. Replacing one start on C by an unused start destroys
at least one cyclic row and creates none. Thus every point offered by a cyclic row must
be used on both sides, even after changing the representatives while preserving C.
Every nonempty balanced subset also has an offer outside its own points. For C itself
this gives an internal point of the complementary paths, on two distinct exterior rows.

The residual exchanges ask for a decrease in cyclic row count in the presence of a
reversed pair and in the case of simple directed cycles respectively.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H1_R1

open Finset SimpleGraph
open scoped Classical

variable {T B : Type} [Fintype T] [DecidableEq T] [DecidableEq B]

omit [DecidableEq T] in
private theorem choose_pair (A : T → Finset B)
    (hp : ∀ S : Finset B, (univ.filter (fun t => (A t \ S).card ≤ 1)).card ≤ S.card) :
    ∃ f g : T → B, (Function.Injective f ∧ Function.Injective g ∧
      ∀ r, f r ∈ A r ∧ g r ∈ A r ∧ f r ≠ g r) := by
  have pick (L : T → Finset B) (hle : ∀ t, (A t \ L t).card ≤ 1) :
      ∃ f : T → B, Function.Injective f ∧ ∀ t, f t ∈ L t := by
    apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
    intro U
    refine le_trans (card_le_card ?_) (hp (U.biUnion L))
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _, le_trans (card_le_card ?_) (hle t)⟩
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ha, fun h => hn (mem_biUnion.mpr ⟨t,ht,h⟩)⟩
  obtain ⟨f,hf,mf⟩ := pick A (by simp)
  obtain ⟨g,hg,mg⟩ := pick (fun t => (A t).erase (f t)) (by
    intro t
    apply le_trans _ (le_of_eq (card_singleton (f t)))
    apply card_le_card
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact mem_singleton.mpr (by_contra fun h => hn (mem_erase.mpr ⟨h,ha⟩)))
  exact ⟨f,g,hf,hg,fun t => ⟨mf t,(mem_erase.mp (mg t)).2,(mem_erase.mp (mg t)).1.symm⟩⟩

variable {A : T → Finset B} {f g : T → B}

section
variable {cyclic : (T → B) → (T → B) → Finset T}
    (in_cycle : ∀ {f g : T → B} {t : T},
      t ∈ cyclic f g ↔ ∃ S : Finset T, t ∈ S ∧ S.image f = S.image g)

include in_cycle

omit [Fintype T] [DecidableEq T] in
private theorem flip : cyclic f g = cyclic g f := by
  ext t
  simp only [in_cycle, eq_comm (a := _root_.Finset.image f _)]

omit [Fintype T] [DecidableEq T] in
private theorem balanced : (cyclic f g).image f = (cyclic f g).image g := by
  have incl (p q : T → B) : (cyclic p q).image p ⊆ (cyclic p q).image q := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨S,hs,he⟩ := (in_cycle).mp ht
    have h : p t ∈ S.image q := he ▸ mem_image_of_mem p hs
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact mem_image.mpr ⟨u,(in_cycle).mpr ⟨S,hu,he⟩,eq⟩
  exact Subset.antisymm (incl f g) (by rw [flip in_cycle]; exact incl g f)

omit [Fintype T] in
private theorem replace_start (h : (Function.Injective f ∧ Function.Injective g ∧
      ∀ r, f r ∈ A r ∧ g r ∈ A r ∧ f r ≠ g r)) {t : T} (ht : t ∈ cyclic f g)
    {x : B} (hx : x ∈ A t) (free : ¬ ∃ i, f i = x) :
    ∃ p : T → B, (Function.Injective p ∧ Function.Injective g ∧
      ∀ r, p r ∈ A r ∧ g r ∈ A r ∧ p r ≠ g r) ∧ (cyclic p g).card < (cyclic f g).card := by
  let p (i : T) := if i = t then x else f i
  have old (i : T) (hi : i ≠ t) : p i = f i := if_neg hi
  have pt : p t = x := if_pos rfl
  have used : ∀ i ∈ cyclic f g, ∃ j ∈ cyclic f g, f j = g i := by
    intro i hi
    apply mem_image.mp
    rw [balanced in_cycle]
    exact mem_image_of_mem g hi
  have valid : (Function.Injective p ∧ Function.Injective g ∧
      ∀ r, p r ∈ A r ∧ g r ∈ A r ∧ p r ≠ g r) := by
    refine ⟨?_,h.2.1,?_⟩
    · intro i j eq
      by_cases hi : i = t
      · subst i
        by_contra hj
        rw [pt,old j (Ne.symm hj)] at eq
        exact free ⟨j,eq.symm⟩
      by_cases hj : j = t
      · subst j
        rw [old i hi,pt] at eq
        exact (free ⟨i,eq⟩).elim
      rw [old i hi,old j hj] at eq
      exact h.1 eq
    · intro i
      by_cases hi : i = t
      · subst i
        rw [pt]
        obtain ⟨j,_,hj⟩ := used t ht
        exact ⟨hx,(h.2.2 t).2.1,fun he => free ⟨j,hj.trans he.symm⟩⟩
      rw [old i hi]
      exact h.2.2 i
  have avoid : t ∉ cyclic p g := by
    intro bad
    let D := cyclic p g ∩ cyclic f g
    have td : t ∈ D := mem_inter.mpr ⟨bad,ht⟩
    have sub : D.image g ⊆ (D.erase t).image f := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨ip,io⟩ := mem_inter.mp hi
      obtain ⟨j,jo,je⟩ := used i io
      have gp : g i ∈ (cyclic p g).image p := by
        rw [balanced in_cycle]
        exact mem_image_of_mem g ip
      obtain ⟨k,kp,ke⟩ := mem_image.mp gp
      have kn : k ≠ t := by
        rintro rfl
        rw [pt] at ke
        exact free ⟨j,je.trans ke.symm⟩
      rw [old k kn] at ke
      have kj := h.1 (ke.trans je.symm)
      subst j
      exact mem_image.mpr ⟨k,mem_erase.mpr ⟨kn,mem_inter.mpr ⟨kp,jo⟩⟩,ke⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ h.2.1, card_image_of_injective _ h.1] at le
    exact (not_lt_of_ge le) (card_erase_lt_of_mem td)
  have same : (cyclic p g).image f = (cyclic p g).image g := by
    refine Eq.trans (image_congr ?_) (balanced in_cycle (f := p) (g := g))
    intro i hi
    exact (old i (fun e => avoid (e ▸ hi))).symm
  have sub : cyclic p g ⊆ cyclic f g := fun i hi => (in_cycle).mpr ⟨_,hi,same⟩
  exact ⟨p,valid,card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨t,ht,avoid⟩)⟩

omit [DecidableEq T] in
private theorem exterior (h : (Function.Injective f ∧ Function.Injective g ∧
      ∀ r, f r ∈ A r ∧ g r ∈ A r ∧ f r ≠ g r))
    (hp : ∀ S : Finset B, (univ.filter (fun t => (A t \ S).card ≤ 1)).card ≤ S.card)
    (sat : ∀ a b : T → B, (Function.Injective a ∧ Function.Injective b ∧
      ∀ r, a r ∈ A r ∧ b r ∈ A r ∧ a r ≠ b r) → cyclic a b = cyclic f g →
      ∀ i ∈ cyclic f g, ∀ y ∈ A i, (∃ j, a j = y) ∧ (∃ k, b k = y)) (hc : (cyclic f g).Nonempty) :
    ∃ t ∈ cyclic f g, ∃ i ∉ cyclic f g, ∃ j ∉ cyclic f g, i ≠ j ∧ f i = g j ∧ f i ∈ A t := by
  let C := cyclic f g
  obtain ⟨u,hu⟩ := hc
  have hu' : f u ∈ C.image f := mem_image_of_mem f hu
  have ext : ∃ t ∈ C, ∃ x ∈ A t, x ∉ C.image f := by
    by_contra! no
    have le : C.card ≤ ((C.image f).erase (f u)).card := by
      refine le_trans (card_le_card ?_) (hp _)
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,le_trans (card_le_card ?_) (card_singleton (f u)).le⟩
      intro x hx
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
      exact mem_singleton.mpr (by_contra fun ne => hn (mem_erase.mpr ⟨ne,no t ht x ha⟩))
    exact (not_lt_of_ge le) ((card_erase_lt_of_mem hu').trans_eq (card_image_of_injective _ h.1))
  obtain ⟨t,ht,x,hx,out⟩ := ext
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := sat f g h rfl t ht x hx
  have eq := hi.trans hj.symm
  refine ⟨t,ht,i,fun e => out (mem_image.mpr ⟨i,e,hi⟩),j,?_,?_,eq,hi.symm ▸ hx⟩
  · intro e
    apply out
    unfold C
    rw [balanced in_cycle]
    exact mem_image.mpr ⟨j,e,hj⟩
  · rintro rfl
    exact (h.2.2 i).2.2 eq

private theorem finish (h : (Function.Injective f ∧ Function.Injective g ∧
      ∀ r, f r ∈ A r ∧ g r ∈ A r ∧ f r ≠ g r)) (empty : cyclic f g = ∅) :
    let G := fromRel (fun x y : B => ∃ t, (f t, g t) = (x, y))
    Function.Injective (fun t => s(f t,g t)) ∧ G.IsAcyclic ∧
    ∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c := by
  intro G
  have impossible (S : Finset T) (hs : S.Nonempty) (he : S.image f = S.image g) : False := by
    obtain ⟨t,ht⟩ := hs
    have ht' : t ∈ cyclic f g := (in_cycle).mpr ⟨_,ht,he⟩
    simp [empty] at ht'
  let out (x y : B) := ∃ t, f t = x ∧ g t = y
  have cases_adj {x y : B} (ha : G.Adj x y) : out x y ∨ out y x := by
    simpa only [out, Prod.mk.injEq] using (fromRel_adj _ _ _).mp ha |>.2
  have right {x y z : B} (a : out x y) (b : out x z) : y = z := by
    obtain ⟨i,hi,rfl⟩ := a
    obtain ⟨j,hj,rfl⟩ := b
    exact congrArg g (h.1 (hi.trans hj.symm))
  have left {x y z : B} (a : out y x) (b : out z x) : y = z := by
    obtain ⟨i,rfl,hi⟩ := a
    obtain ⟨j,rfl,hj⟩ := b
    exact congrArg f (h.2.1 (hi.trans hj.symm))
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    rcases Sym2.eq_iff.mp eq with he | ⟨a,b⟩
    · exact h.1 he.1
    · exact (impossible {i,j} (by simp) (by simp [a,b,Finset.pair_comm])).elim
  · intro u p hp
    have step (x : B) (hx : x ∈ p.support) : ∃ t, f t = x ∧ g t ∈ p.support := by
      let q := p.rotate x hx
      have hq : q.IsCycle := hp.rotate hx
      have hm (i : ℕ) : q.getVert i ∈ p.support :=
        (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support i)
      rcases cases_adj (Walk.adj_snd hq.not_nil) with ⟨i,hi,he⟩ | a
      · exact ⟨i,hi,he.symm ▸ (show q.snd ∈ p.support from hm 1)⟩
      rcases cases_adj (Walk.adj_penultimate hq.not_nil).symm with ⟨i,hi,he⟩ | b
      · exact ⟨i,hi,he.symm ▸ (show q.penultimate ∈ p.support from hm (q.length - 1))⟩
      exact (hq.snd_ne_penultimate (left a b)).elim
    let S := univ.filter fun t => f t ∈ p.support
    have sub : S.image g ⊆ S.image f := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj,hj'⟩ := step (f i) (mem_filter.mp hi).2
      have ji := h.1 hj
      subst j
      obtain ⟨k,hk,_⟩ := step (g i) hj'
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk.symm ▸ hj'⟩,hk⟩
    obtain ⟨i,hi,_⟩ := step u p.start_mem_support
    apply impossible S ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ p.start_mem_support⟩⟩
    exact (eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ h.1,card_image_of_injective _ h.2.1])).symm
  · intro x a b c ha hb hc
    rcases cases_adj ha with aa | aa <;> rcases cases_adj hb with bb | bb <;>
      rcases cases_adj hc with cc | cc <;> solve
      | exact Or.inl (right aa bb)
      | exact Or.inl (left aa bb)
      | exact Or.inr (Or.inl (right aa cc))
      | exact Or.inr (Or.inl (left aa cc))
      | exact Or.inr (Or.inr (right bb cc))
      | exact Or.inr (Or.inr (left bb cc))

end

/-- Exchange when two rows use the same pair in opposite directions. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B) (f g : T → B),
    (∀ S : Finset B, (univ.filter (fun t => (A t \ S).card ≤ 1)).card ≤ S.card) →
    let pair := fun (a b : T → B) =>
      Function.Injective a ∧ Function.Injective b ∧ ∀ i, a i ∈ A i ∧ b i ∈ A i ∧ a i ≠ b i
    let rows := fun (a b : T → B) =>
      univ.filter fun i => ∃ S : Finset T, i ∈ S ∧ S.image a = S.image b
    pair f g →
    (∀ a b, pair a b → rows a b = rows f g →
      ∀ i ∈ rows f g, ∀ y ∈ A i, (∃ j, a j = y) ∧ (∃ k, b k = y)) →
    (∃ t ∈ rows f g, ∃ i ∉ rows f g, ∃ j ∉ rows f g,
      i ≠ j ∧ f i = g j ∧ f i ∈ A t) →
    (∃ a b, f a = g b ∧ g a = f b) →
    ∃ p q, pair p q ∧ (rows p q).card < (rows f g).card

/-- Exchange when all cyclic components have length at least three. -/
def H2 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B) (f g : T → B),
    (∀ S : Finset B, (univ.filter (fun t => (A t \ S).card ≤ 1)).card ≤ S.card) →
    let pair := fun (a b : T → B) =>
      Function.Injective a ∧ Function.Injective b ∧ ∀ i, a i ∈ A i ∧ b i ∈ A i ∧ a i ≠ b i
    let rows := fun (a b : T → B) =>
      univ.filter fun i => ∃ S : Finset T, i ∈ S ∧ S.image a = S.image b
    pair f g →
    (∀ a b, pair a b → rows a b = rows f g →
      ∀ i ∈ rows f g, ∀ y ∈ A i, (∃ j, a j = y) ∧ (∃ k, b k = y)) →
    (∃ t ∈ rows f g, ∃ i ∉ rows f g, ∃ j ∉ rows f g,
      i ≠ j ∧ f i = g j ∧ f i ∈ A t) →
    (∀ a b, f a = g b → g a ≠ f b) →
    ∃ p q, pair p q ∧ (rows p q).card < (rows f g).card

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3.H1 := by
  intro h1 h2 T B _ _ _ _ A hp
  obtain ⟨f₀,g₀,h₀⟩ := choose_pair A hp
  let cyclic (a b : T → B) := univ.filter fun i =>
    ∃ S : Finset T, i ∈ S ∧ S.image a = S.image b
  have in_cycle {f g : T → B} {t : T} :
      t ∈ cyclic f g ↔ ∃ S : Finset T, t ∈ S ∧ S.image f = S.image g := by
    simp [cyclic]
  let D := univ.filter fun z : (T → B) × (T → B) => (Function.Injective z.1 ∧ Function.Injective z.2 ∧
      ∀ r, z.1 r ∈ A r ∧ z.2 r ∈ A r ∧ z.1 r ≠ z.2 r)
  obtain ⟨⟨f,g⟩,hm,best⟩ := exists_min_image D
    (fun z => (cyclic z.1 z.2).card) ⟨(f₀,g₀),mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have h : (Function.Injective f ∧ Function.Injective g ∧
      ∀ r, f r ∈ A r ∧ g r ∈ A r ∧ f r ≠ g r) := (mem_filter.mp hm).2
  have low (p q : T → B) (v : (Function.Injective p ∧ Function.Injective q ∧
      ∀ r, p r ∈ A r ∧ q r ∈ A r ∧ p r ≠ q r)) : (cyclic f g).card ≤ (cyclic p q).card :=
    best (p,q) (mem_filter.mpr ⟨mem_univ _,v⟩)
  have sat : ∀ a b : T → B, (Function.Injective a ∧ Function.Injective b ∧
      ∀ r, a r ∈ A r ∧ b r ∈ A r ∧ a r ≠ b r) → cyclic a b = cyclic f g →
      ∀ i ∈ cyclic f g, ∀ y ∈ A i, (∃ j, a j = y) ∧ (∃ k, b k = y) := by
    intro p q v eq t ht x hx
    rw [← eq] at ht
    constructor
    · by_contra free
      obtain ⟨p',v',lt⟩ := replace_start in_cycle v ht hx free
      rw [eq] at lt
      exact (low p' q v').not_gt lt
    · by_contra free
      have w : (Function.Injective q ∧ Function.Injective p ∧
      ∀ r, q r ∈ A r ∧ p r ∈ A r ∧ q r ≠ p r) :=
        ⟨v.2.1,v.1,fun i => ⟨(v.2.2 i).2.1,(v.2.2 i).1,(v.2.2 i).2.2.symm⟩⟩
      rw [flip in_cycle] at ht
      obtain ⟨q',w',lt⟩ := replace_start in_cycle w ht hx free
      rw [flip in_cycle (f := q),eq] at lt
      exact (low q' p w').not_gt lt
  have empty : cyclic f g = ∅ := by
    by_contra ne
    have contact := exterior in_cycle h hp sat (nonempty_iff_ne_empty.mpr ne)
    have better : ∃ p q : T → B, (Function.Injective p ∧ Function.Injective q ∧
      ∀ r, p r ∈ A r ∧ q r ∈ A r ∧ p r ≠ q r) ∧ (cyclic p q).card < (cyclic f g).card := by
      by_cases rev : ∃ a b, f a = g b ∧ g a = f b
      · exact h1 T B A f g hp h sat contact rev
      exact h2 T B A f g hp h sat contact (fun a b e d => rev ⟨a,b,e,d⟩)
    obtain ⟨p,q,v,lt⟩ := better
    exact (low p q v).not_gt lt
  exact ⟨fun t => (f t,g t), h.2.2, finish in_cycle h empty⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H1_R1
