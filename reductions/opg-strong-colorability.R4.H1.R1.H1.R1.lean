import OMAReductions.R_opg_strong_colorability_R4_H1_R1

-- Reduction opg-strong-colorability.R4.H1.R1.H1.R1 of step opg-strong-colorability.R4.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_strong_colorability_R4_H1_R1_H1_R1

open Finset

/-
A local cut criterion for resolving a single conflict

A cell (i,t) represents color t in block i. An absent color contributes
an isolated cell. The only equal-color edge runs from (x,a) to (y,a).
Only blocks whose a-cell has an incident edge count toward the threshold.

For an auxiliary color g, mark blocks M to move their a to a row t.
The bits P indicate which blocks will then interchange a and g.
The last condition on L asks for one removable row in each nonempty
subset of marks. That row must avoid all eligible destinations on its
own side in the subset. Induction in peel_assign picks the rows, and
grid_switch implements both permutations and checks all edges.

At five active a-cells the two endpoint lists already have witnesses
among x, y and z. H1 asks for at most two marks there. With six or more,
H2 uses the off-component edge inequality obtained by minimality.
In both cases Q supplies at least D colors absent at a nonendpoint u
whose two-color components there avoid the endpoints.
-/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 3 ≤ D →
  let C := Fin (2*D)
  ∀ (E : V × C → V × C → Prop) [DecidableRel E] (x y z u : V) (a b : C),
  (∀ i j, E i j → E j i) → (∀ i j, E i j → i.1 ≠ j.1) →
  (∀ i, (univ.filter (E i)).card ≤ D) →
  E (x,a) (y,a) → (∀ i j t, E (i,t) (j,t) → t = a ∧ (i = x ∧ j = y ∨ i = y ∧ j = x)) →
  z ≠ x → z ≠ y → b ≠ a → (∀ j, ¬ E (x,a) (j,b)) → (∀ j, ¬ E (y,a) (j,b)) →
  2 ≤ (univ.filter (fun j => E (z,a) (j,b))).card →
  (∀ i ∈ ({x,y,z} : Finset V), ∀ t, t ≠ a → ∃ j, E (i,a) (j,t) ∨ E (i,t) (j,a)) →
  (∀ S : Set V, x ∈ S → y ∉ S → ∃ L : Finset C, a ∈ L ∧
    ∀ r ∈ L, ∀ s, (s ∉ L ∨ s = a) → ∃ i j, i ∈ S ∧ j ∉ S ∧ E (i,r) (j,s)) →
  (∃ j t, E (u,a) (j,t)) →
  (univ.filter fun i => (univ.filter (E (i,a))).Nonempty).card = 5 →
  (∀ t, t ≠ a → (∀ j, ¬ E (x,a) (j,t)) → E (y,a) (x,t) ∨ E (z,a) (x,t)) →
  (∀ t, t ≠ a → (∀ j, ¬ E (y,a) (j,t)) → E (x,a) (y,t) ∨ E (z,a) (y,t)) →
  (∃ Q : Finset C, D ≤ Q.card ∧ ∀ t ∈ Q, t ≠ a ∧ (∀ j, ¬ E (u,a) (j,t)) ∧
    ∃ S : Set V, u ∈ S ∧ x ∉ S ∧ y ∉ S ∧ ∀ i j, E (i,a) (j,t) → (i ∈ S ↔ j ∈ S)) →
  ∃ g, g ≠ a ∧ ∃ (P : V → Bool) (M : Finset V),
    M ⊆ {x,y,z} ∧
    (x ∉ M ∨ y ∉ M) ∧ (x ∈ M ∨ y ∈ M ∨ P x ≠ P y) ∧
    (∀ i ∉ M, ∀ j, E (i,a) (j,g) → P i = P j) ∧
    let L := fun i t => t ≠ a ∧ t ≠ g ∧ (∀ j, ¬ E (i,a) (j,t)) ∧
      (∀ j, E (i,t) (j,g) → P i = P j) ∧ ∀ j ∉ M, E (i,t) (j,a) → P i ≠ P j
    ∀ A : Finset V, A ⊆ M → A.Nonempty → ∃ i ∈ A, ∃ t, L i t ∧
      ∀ j ∈ A, ∀ s, L j s → E (i,t) (j,s) → P i ≠ P j

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ), 2 ≤ D →
  let C := Fin (2*D)
  ∀ (E : V × C → V × C → Prop) [DecidableRel E] (x y z u : V) (a b : C),
  (∀ i j, E i j → E j i) → (∀ i j, E i j → i.1 ≠ j.1) →
  (∀ i, (univ.filter (E i)).card ≤ D) →
  E (x,a) (y,a) → (∀ i j t, E (i,t) (j,t) → t = a ∧ (i = x ∧ j = y ∨ i = y ∧ j = x)) →
  z ≠ x → z ≠ y → b ≠ a → (∀ j, ¬ E (x,a) (j,b)) → (∀ j, ¬ E (y,a) (j,b)) →
  2 ≤ (univ.filter (fun j => E (z,a) (j,b))).card →
  (∀ i ∈ ({x,y,z} : Finset V), ∀ t, t ≠ a → ∃ j, E (i,a) (j,t) ∨ E (i,t) (j,a)) →
  (∀ S : Set V, x ∈ S → y ∉ S → ∃ L : Finset C, a ∈ L ∧
    ∀ r ∈ L, ∀ s, (s ∉ L ∨ s = a) → ∃ i j, i ∈ S ∧ j ∉ S ∧ E (i,r) (j,s)) →
  (∃ j t, E (u,a) (j,t)) →
  6 ≤ (univ.filter fun i => (univ.filter (E (i,a))).Nonempty).card →
  (∃ Q : Finset C, D ≤ Q.card ∧ ∀ t ∈ Q, t ≠ a ∧ (∀ j, ¬ E (u,a) (j,t)) ∧
    ∃ S : Set V, u ∈ S ∧ x ∉ S ∧ y ∉ S ∧ ∀ i j, E (i,a) (j,t) → (i ∈ S ↔ j ∈ S)) →
  (∀ t, t ≠ b → ∀ S : Finset V, x ∉ S → y ∉ S →
    (∀ i j, E (i,a) (j,t) → (i ∈ S ↔ j ∈ S)) →
    (∑ i ∈ S, (univ.filter fun j => E (i,a) (j,b)).card) ≤
      ∑ i ∈ S, (univ.filter fun j => E (i,t) (j,b)).card) →
  ∃ g, g ≠ a ∧ ∃ (P : V → Bool) (M : Finset V),
    (x ∉ M ∨ y ∉ M) ∧ (x ∈ M ∨ y ∈ M ∨ P x ≠ P y) ∧
    (∀ i ∉ M, ∀ j, E (i,a) (j,g) → P i = P j) ∧
    let L := fun i t => t ≠ a ∧ t ≠ g ∧ (∀ j, ¬ E (i,a) (j,t)) ∧
      (∀ j, E (i,t) (j,g) → P i = P j) ∧ ∀ j ∉ M, E (i,t) (j,a) → P i ≠ P j
    ∀ A : Finset V, A ⊆ M → A.Nonempty → ∃ i ∈ A, ∃ t, L i t ∧
      ∀ j ∈ A, ∀ s, L j s → E (i,t) (j,s) → P i ≠ P j

-- Complete a blockwise injection after restoring vertices with no incident edges.
lemma fill_back {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {p : V → V}
    (size : ∀ a, (univ.filter fun i => p i = a).card ≤ 2*D)
    (d : V → Fin (2*D)) (S : Finset V)
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → d i = d j → i = j) :
    ∃ f : V → Fin (2*D), (∀ i j, p i = p j → f i = f j → i = j) ∧ ∀ i ∈ S, f i = d i := by
  by_cases full : ∀ i, i ∈ S
  · exact ⟨d,fun i j => inj _ (full i) _ (full j),fun _ _ => rfl⟩
  push Not at full
  obtain ⟨v,hv⟩ := full
  let T := S.filter fun i => p i = p v
  have ss : T ⊂ univ.filter (fun i => p i = p v) := by
    refine ⟨filter_subset_filter _ (subset_univ _),?_⟩
    intro h
    exact hv (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ v,rfl⟩))).1
  have small : (T.image d).card < (univ : Finset (Fin (2*D))).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt ((card_lt_card ss).trans_le (size _))
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card small
  let e := Function.update d v a
  have fix (i : V) (hi : i ∈ S) : e i = d i :=
    Function.update_of_ne (show i ≠ v from fun h => hv (h ▸ hi)) _ _
  have fresh (j : V) (hj : j ∈ S) (pj : p j = p v) (he : e j = e v) : False :=
    ha (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,pj⟩,(fix j hj).symm.trans
      (he.trans (Function.update_self _ _ _))⟩)
  have next : ∀ i ∈ insert v S, ∀ j ∈ insert v S, p i = p j → e i = e j → i = j := by
    intro i hi j hj pp he
    rcases mem_insert.mp hi with rfl|mi <;> rcases mem_insert.mp hj with rfl|mj
    · rfl
    · exact (fresh _ mj pp.symm he.symm).elim
    · exact (fresh _ mi pp he).elim
    · exact inj _ mi _ mj pp ((fix _ mi).symm.trans (he.trans (fix _ mj)))
  obtain ⟨f,bf,hf⟩ := fill_back size e (insert v S) next
  exact ⟨f,bf,fun i hi => (hf i (mem_insert_of_mem hi)).trans (fix i hi)⟩
termination_by Fintype.card V - S.card
decreasing_by
  have := card_le_univ (insert v S)
  have := card_insert_of_notMem hv
  omega

-- The four-color configuration forced in the degree-two, five-holder case.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma repair4 {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {p : V → V} {R : V → V → Prop} [DecidableRel R]
    {c : V → Fin (2*D)} {x y z l m r s : V} {β : Fin (2*D)} :
  let nb (R : V → V → Prop) [DecidableRel R] (i : V) : Finset V := univ.filter (R i)
  let holds (c : V → Fin (2*D)) (α : Fin (2*D)) := univ.filter fun i => c i = α
  let free (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (i : V) :=
    univ.filter fun t => t ≠ c i ∧ ∀ w, R i w → c w ≠ t
  let Unique (p : V → V) (c : V → Fin (2*D)) :=
    ∀ i j, p i = p j → c i = c j → i = j
  let Sole (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  let hit (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α : Fin (2*D)) (i : V) :=
    ∀ t ∈ free R c i, ∃ v, p v = p i ∧ c v = t ∧ ∃ w, R v w ∧ c w = α
  let CutRule (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ A : Set V, p x ∈ A → p y ∉ A →
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b
  let Rule (p : V → V) (R : V → V → Prop) (_bound : ℕ) (x y : V) :=
    ∀ d : V → Fin (2*D), Unique p d → d x = d y → Sole R d x y → CutRule p R d x y
  let RuleAll (p : V → V) (R : V → V → Prop) (_bound : ℕ) :=
    ∀ i j, R i j → Rule p R D i j
  (D = 2) →
    (∀ i j, R i j → R j i) →
    (∀ i j, R i j → p i ≠ p j) →
    (∀ i, (nb R i).card ≤ D) →
    (RuleAll p R D) →
    (Unique p c) →
    (Sole R c x y) →
    (c x = c y) →
    (c z = c x) →
    (R x y) →
    (p z ≠ p x) →
    (p z ≠ p y) →
    (p l = p x) →
    (p m = p y) →
    (p r = p x) →
    (p s = p y) →
    (c r = β) →
    (c s = β) →
    (β ≠ c x) →
    (c l ≠ c x) →
    (c m ≠ c x) →
    (c l ≠ β) →
    (c m ≠ β) →
    (c l ≠ c m) →
    (R y l) →
    (R x m) →
    (R z r) →
    (R z s) →
    ((holds c (c x)).card = 5) →
    (hit p R c (c x) z) →
    ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
  classical
  intro nb holds free Unique Sole hit CutRule Rule RuleAll
  let pal (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (i : V) :=
    (nb R i).image c

  have end_size {c : V → Fin (2*D)} {x y : V}
      (deg : ∀ i, (nb R i).card ≤ D) (xy : R x y) (eq : c x = c y) :
      D ≤ (free R c x).card := by
    have h : c x ∈ pal R c x :=
      mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, xy⟩, eq.symm⟩
    have e : free R c x = (insert (c x) (pal R c x))ᶜ := by
      ext t
      simp [free, pal, nb]
    rw [e, insert_eq_of_mem h, card_compl, Fintype.card_fin]
    have le : (pal R c x).card ≤ D := card_image_le.trans (deg x)
    omega

  have endpoint {c : V → Fin (2*D)} {x y : V}
      (bc : Unique p c) (pxy : p x ≠ p y) (cut : CutRule p R c x y) :
      hit p R c (c x) x := by
    obtain ⟨L,hx,hL⟩ := cut {p x} rfl (Ne.symm pxy)
    intro t ht
    have mem : t ∈ L := by
      by_contra out
      obtain ⟨i,j,hi,_,ij,ci,cj⟩ := hL (c x) hx t (.inl out)
      have e := bc i x hi ci
      subst i
      exact (mem_filter.mp ht).2.2 j ij cj
    obtain ⟨i,j,hi,_,ij,ci,cj⟩ := hL t mem (c x) (.inr rfl)
    exact ⟨i,hi,ci,j,ij,cj⟩

  let charged (p : V → V) (R : V → V → Prop) [DecidableRel R]
      (c : V → Fin (2*D)) (α : Fin (2*D)) (i : V) : Finset V :=
    ((holds c α).biUnion (nb R)).filter (fun v => p v = p i)

  have endpoint_charge {c : V → Fin (2*D)} {x y : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (pxy : p x ≠ p y) (cut : CutRule p R c x y)
      (xy : R x y) (eq : c x = c y) :
      D+1 ≤ (charged p R c (c x) x).card := by
    have mem : x ∈ charged p R c (c x) x := mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,eq.symm⟩,mem_filter.mpr ⟨mem_univ _,sym _ _ xy⟩⟩,rfl⟩
    have h : (free R c x).card ≤ ((charged p R c (c x) x).erase x).card := by
      apply card_le_card_of_surjOn c
      intro t ht
      obtain ⟨v,pv,cv,w,vw,cw⟩ := endpoint bc pxy cut t ht
      have ne : v ≠ x := fun e => (mem_filter.mp ht).2.1 (cv.symm.trans (congrArg c e))
      exact ⟨v,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_biUnion.mpr ⟨w,
        mem_filter.mpr ⟨mem_univ _,cw⟩,mem_filter.mpr ⟨mem_univ _,sym _ _ vw⟩⟩,pv⟩⟩,cv⟩
    have := end_size deg xy eq
    have := card_erase_add_one mem
    omega

  let Links (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (α β : Fin (2*D)) (A : Set V) :=
    ∀ i j, R i j → c i = α → c j = β → (p i ∈ A ↔ p j ∈ A)

  have swap_side {c : V → Fin (2*D)} {α β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (A : Set V)
      (same : ∀ i j, R i j → c i = c j → c i = α ∧ ¬ (p i ∈ A ↔ p j ∈ A))
      (closed : Links p R c α β A) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    classical
    let e := Equiv.swap α β
    let d := fun i => if p i ∈ A then e (c i) else c i
    have within (i j : V) (ij : R i j) (h : p i ∈ A ↔ p j ∈ A) (eq : d i = d j) : False := by
      have ce : c i = c j := by
        by_cases mj : p j ∈ A
        · exact e.injective (by simpa [d,h,mj] using eq)
        · simpa [d,h,mj] using eq
      exact (same i j ij ce).2 h
    have cross (i j : V) (ij : R i j) (hi : p i ∈ A) (hj : p j ∉ A) (eq : d i = d j) : False := by
      have ce : Equiv.swap α β (c i) = c j := by simpa [d,e,hi,hj] using eq
      by_cases ia : c i = α
      · have jb : c j = β := by rw [← ce,ia,Equiv.swap_apply_left]
        exact hj ((closed i j ij ia jb).mp hi)
      by_cases ib : c i = β
      · have ja : c j = α := by rw [← ce,ib,Equiv.swap_apply_right]
        exact hj ((closed j i (sym _ _ ij) ja ib).mpr hi)
      rw [Equiv.swap_apply_of_ne_of_ne ia ib] at ce
      exact ia (same _ _ ij ce).1
    refine ⟨d,?_,?_⟩
    · intro i j hp eq
      apply bc _ _ hp
      by_cases mj : p j ∈ A
      · exact e.injective (by simpa [d,hp,mj] using eq)
      · simpa [d,hp,mj] using eq
    intro i j ij eq
    by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
    · exact within i j ij (iff_of_true hi hj) eq
    · exact cross i j ij hi hj eq
    · exact cross j i (sym _ _ ij) hj hi eq.symm
    · exact within i j ij (iff_of_false hi hj) eq

  let Single (R : V → V → Prop) (c : V → Fin (2*D)) (α : Fin (2*D)) (v u : V) :=
    ∀ j, R v j → c j = α → j = u

  let Out (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (α β : Fin (2*D)) (S : Set V) (i j : V) :=
    p i ∈ S ∧ c i = α ∧ R i j ∧ (p j ∈ S ∨ c j = α ∨ c j = β)

  let Inward (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (α : Fin (2*D)) (S : Set V) (i j : V) :=
    p i ∈ S ∧ p j ∉ S ∧ c j = α ∧ R i j

  let AtMostTwo (R : V → V → Prop) :=
    ∀ i j k l, R i j → R k l → (i,j) ≠ (k,l) →
      ∀ a b, R a b → (a,b) = (i,j) ∨ (a,b) = (k,l)

  -- Move the exceptional edge to a new pair and reapply the cut rule there.
  have transfer {c : V → Fin (2*D)} {x y : V} {u v : V}
      (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
      (bc : Unique p c) (sole : Sole R c x y)
      (pu : p u = p x) (miss : ∀ j, R x j → c j ≠ c u)
      (single : Single R c (c x) u v)
      (cv : c v = c x) (uv : R u v) :
      ∃ d : V → Fin (2*D), Unique p d ∧ Sole R d v u ∧ d v = d u ∧ d v = c x ∧
        ∀ i, d i = c x → i = u ∨ (p i ≠ p x ∧ c i = c x) := by
    classical
    let e := Equiv.swap (c x) (c u)
    let d := fun i => if p i = p x then e (c i) else c i
    have bd : Unique p d := by
      intro i j hp he
      apply bc i j hp
      by_cases hj : p j = p x
      · exact e.injective (by simpa [d,hp,hj] using he)
      · simpa [d,hp,hj] using he
    have vx : p v ≠ p x := fun h => sep _ _ uv (pu.trans h.symm)
    have dv : d v = c x := (if_neg vx).trans cv
    have du : d u = c x := by simp [d,pu,e]
    have diff (i j : V) (ij : R i j) (pi : p i = p x) (pj : p j ≠ p x)
        (same : d i = d j) : i = u ∧ j = v := by
      have eq : c j = e (c i) := by simpa [d,pi,pj] using same.symm
      by_cases a : c i = c x
      · have ix := bc _ _ pi a
        subst i
        exact (miss _ ij (eq.trans (Equiv.swap_apply_left _ _))).elim
      by_cases b : c i = c u
      · have iu := bc _ _ (pi.trans pu.symm) b
        subst i
        exact ⟨rfl,single _ ij (eq.trans (Equiv.swap_apply_right _ _))⟩
      have ce : c i = c j := (eq.trans (Equiv.swap_apply_of_ne_of_ne a b)).symm
      rcases sole _ _ ij ce with h|h
      · exact (a (congrArg c h.1)).elim
      · exact (pj (congrArg p h.2)).elim
    refine ⟨d,bd,?_,dv.trans du.symm,dv,?_⟩
    · intro i j ij same
      by_cases pi : p i = p x <;> by_cases pj : p j = p x
      · exact (sep _ _ ij (pi.trans pj.symm)).elim
      · exact .inr (diff i j ij pi pj same)
      · exact .inl (diff j i (sym _ _ ij) pj pi same.symm).symm
      · have ce : c i = c j := by simpa [d,pi,pj] using same
        rcases sole _ _ ij ce with h|h
        · exact (pi (congrArg p h.1)).elim
        · exact (pj (congrArg p h.2)).elim
    · intro i he
      by_cases pi : p i = p x
      · exact .inl (bd i u (pi.trans pu.symm) (he.trans du.symm))
      · exact .inr ⟨pi,by simpa [d,pi] using he⟩

  have shift_twice {c : V → Fin (2*D)} {x y : V} {β : Fin (2*D)} {u v : V} {S : Set V}
      (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (all : RuleAll p R D)
      (xy : R x y) (ax : p x ∈ S) (ay : p y ∉ S) (eq : c x = c y)
      (sole : Sole R c x y)
      (ins : AtMostTwo (Inward p R c (c x) S)) (outs : AtMostTwo (Out p R c (c x) β S))
      (pu : p u = p x) (ux : c u ≠ c x) (miss : ∀ j, R x j → c j ≠ c u)
      (av : p v ∈ S) (cv : c v = c x) (uv : R u v)
      {q w : V} (pq : p q = p x) (cq : c q ≠ c x) (cw : c w = c x)
      (nw : p w ∉ S) (qw : R q w) (ne : c u ≠ c q) : False := by
    have au : p u ∈ S := pu.symm ▸ ax
    have aq : p q ∈ S := pq.symm ▸ ax
    have ou : Out p R c (c x) β S x y := ⟨ax,rfl,xy,.inr (.inl eq.symm)⟩
    have ov : Out p R c (c x) β S v u := ⟨av,cv,sym _ _ uv,.inl au⟩
    have ix : Inward p R c (c x) S x y := ⟨ax,ay,eq.symm,xy⟩
    have iq : Inward p R c (c x) S q w := ⟨aq,nw,cw,qw⟩
    have diff : (x,y) ≠ (v,u) := fun e => ay ((Prod.mk.inj e).2.symm ▸ au)
    have diff' : (x,y) ≠ (q,w) := fun e => cq (congrArg c (congrArg Prod.fst e).symm)
    have vx := sep _ _ (sym _ _ uv)
    have nvx : p v ≠ p x := by rwa [pu] at vx
    have rules (i j : V) (ij : R i j) (ci : c i = c x) (aj : p j ∈ S) :
        p j = p x ∧ (j = u → i = v) := by
      by_cases ai : p i ∈ S
      · rcases outs _ _ _ _ ou ov diff i j ⟨ai,ci,ij,.inl aj⟩ with e|e
        · exact (ay ((Prod.mk.inj e).2 ▸ aj)).elim
        · exact ⟨(congrArg p (congrArg Prod.snd e)).trans pu, fun _ => congrArg Prod.fst e⟩
      · rcases ins _ _ _ _ ix iq diff' j i ⟨aj,ai,ci,sym _ _ ij⟩ with e|e
        · have jx := congrArg Prod.fst e
          exact ⟨congrArg p jx,fun ju => (ux (congrArg c (ju.symm.trans jx))).elim⟩
        · have jq := congrArg Prod.fst e
          exact ⟨(congrArg p jq).trans pq,fun ju => (ne (congrArg c (ju.symm.trans jq))).elim⟩
    have one : Single R c (c x) u v :=
      fun i ui ci => (rules i u (sym _ _ ui) ci au).2 rfl
    obtain ⟨d,bd,sd,ed,dv,orig⟩ := transfer sym sep bc sole pu miss one cv uv
    have many := endpoint_charge sym deg bd vx (all v u (sym _ _ uv) d bd ed sd) (sym _ _ uv) ed
    have sub : charged p R d (d v) v ⊆ nb R u := by
      intro j hj
      obtain ⟨me,pj⟩ := mem_filter.mp hj
      obtain ⟨i,mi,ni⟩ := mem_biUnion.mp me
      have ij : R i j := (mem_filter.mp ni).2
      have di : d i = c x := (mem_filter.mp mi).2.trans dv
      rcases orig _ di with rfl|⟨_,ci⟩
      · exact mem_filter.mpr ⟨mem_univ _,ij⟩
      · have e := (rules i j ij ci (pj.symm ▸ av)).1
        exact (nvx (pj.symm.trans e)).elim
    exact (Nat.not_succ_le_self D) (many.trans ((card_le_card sub).trans (deg u)))

  have one_impossible {c : V → Fin (2*D)} {x y : V} {β : Fin (2*D)} {S : Set V}
      (twoD : 2 ≤ D) (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (all : RuleAll p R D)
      (xy : R x y) (ax : p x ∈ S) (ay : p y ∉ S) (eq : c x = c y)
      (sole : Sole R c x y)
      (ins : AtMostTwo (Inward p R c (c x) S)) (outs : AtMostTwo (Out p R c (c x) β S)) :
      False := by
    have hit' := endpoint bc (sep _ _ xy) (all x y xy c bc eq sole)
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (twoD.trans (end_size deg xy eq))
    obtain ⟨_,na,ma⟩ := mem_filter.mp ha
    obtain ⟨_,nb',mb⟩ := mem_filter.mp hb
    obtain ⟨u,pu,cu,v,uv,cv⟩ := hit' a ha
    obtain ⟨q,pq,cq,w,qw,cw⟩ := hit' b hb
    subst a b
    have au : p u ∈ S := pu.symm ▸ ax
    have aq : p q ∈ S := pq.symm ▸ ax
    by_cases av : p v ∈ S <;> by_cases aw : p w ∈ S
    · have ou : Out p R c (c x) β S x y := ⟨ax,rfl,xy,.inr (.inl eq.symm)⟩
      have ov : Out p R c (c x) β S v u := ⟨av,cv,sym _ _ uv,.inl au⟩
      have ow : Out p R c (c x) β S w q := ⟨aw,cw,sym _ _ qw,.inl aq⟩
      have diff : (x,y) ≠ (v,u) := fun e => ay ((Prod.mk.inj e).2.symm ▸ au)
      rcases outs _ _ _ _ ou ov diff w q ow with e|e
      · exact ay ((Prod.mk.inj e).2 ▸ aq)
      · exact ab (congrArg c (Prod.mk.inj e).2.symm)
    · exact shift_twice sym sep deg bc all xy ax ay eq sole ins outs
        pu na ma av cv uv pq nb' cw aw qw ab
    · exact shift_twice sym sep deg bc all xy ax ay eq sole ins outs
        pq nb' mb aw cw qw pu na cv av uv ab.symm
    · have ix : Inward p R c (c x) S x y := ⟨ax,ay,eq.symm,xy⟩
      have iu : Inward p R c (c x) S u v := ⟨au,av,cv,uv⟩
      have iq : Inward p R c (c x) S q w := ⟨aq,aw,cw,qw⟩
      have diff : (x,y) ≠ (u,v) := fun e => na (congrArg c (Prod.mk.inj e).1.symm)
      rcases ins _ _ _ _ ix iu diff q w iq with e|e
      · exact nb' (congrArg c (Prod.mk.inj e).1)
      · exact ab (congrArg c (Prod.mk.inj e).1.symm)

  -- A side with few incoming edges permits a whole-side exchange.
  have small_side {c : V → Fin (2*D)} {α β : Fin (2*D)} {S : Set V}
      (twoD : 2 ≤ D) (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (all : RuleAll p R D) (ne : β ≠ α)
      (block : ∀ i j, R i j → c i = c j → c i = α ∧ ¬ (p i ∈ S ↔ p j ∈ S))
      (ins : AtMostTwo (Inward p R c α S)) (outs : AtMostTwo (Out p R c α β S)) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    by_cases links : Links p R c α β S
    · exact swap_side sym bc S block links
    by_cases conflict : ∃ i j, R i j ∧ c i = c j ∧ p i ∈ S
    · obtain ⟨x,y,xy,eq,ax⟩ := conflict
      obtain ⟨cx,diff⟩ := block x y xy eq
      have ay : p y ∉ S := fun h => diff (iff_of_true ax h)
      subst α
      have uniq (i j : V) (ij : R i j) (same : c i = c j) (ai : p i ∈ S) : i = x ∧ j = y := by
        by_contra check
        have pair : (x,y) ≠ (i,j) := fun e => check (Prod.mk.inj e.symm)
        obtain ⟨ci,sp⟩ := block i j ij same
        have aj : p j ∉ S := fun h => sp (iff_of_true ai h)
        have ou : Out p R c (c x) β S x y := ⟨ax,rfl,xy,.inr (.inl eq.symm)⟩
        have ov : Out p R c (c x) β S i j := ⟨ai,ci,ij,.inr (.inl (same.symm.trans ci))⟩
        have ix : Inward p R c (c x) S x y := ⟨ax,ay,eq.symm,xy⟩
        have iq : Inward p R c (c x) S i j := ⟨ai,aj,same.symm.trans ci,ij⟩
        apply links
        intro a b ab ca cb
        constructor
        · intro aS
          rcases outs _ _ _ _ ou ov pair a b ⟨aS,ca,ab,.inr (.inr cb)⟩ with e|e
          · exact (ne (cb.symm.trans ((congrArg c (Prod.mk.inj e).2).trans eq.symm))).elim
          · exact (ne (cb.symm.trans ((congrArg c (Prod.mk.inj e).2).trans (same.symm.trans ci)))).elim
        · intro bS
          by_contra aS
          rcases ins _ _ _ _ ix iq pair b a ⟨bS,aS,ca,sym _ _ ab⟩ with e|e
          · exact ne (cb.symm.trans (congrArg c (Prod.mk.inj e).1))
          · exact ne (cb.symm.trans ((congrArg c (Prod.mk.inj e).1).trans ci))
      have sole : Sole R c x y := by
        intro i j ij same
        by_cases hi : p i ∈ S
        · exact .inl (uniq _ _ ij same hi)
        have hj : p j ∈ S := by
          by_contra h
          exact (block i j ij same).2 (iff_of_false hi h)
        exact .inr (uniq _ _ (sym _ _ ij) same.symm hj).symm
      exact (one_impossible twoD sym sep deg bc all xy ax ay eq sole ins outs).elim
    refine ⟨c,bc,?_⟩
    intro i j ij same
    have ni : p i ∉ S := fun h => conflict ⟨i,j,ij,same,h⟩
    have nj : p j ∉ S := fun h => conflict ⟨j,i,sym _ _ ij,same.symm,h⟩
    exact (block i j ij same).2 (iff_of_false ni nj)

  let others (p : V → V) (x y z : V) : Set V :=
    {l | l ≠ p x ∧ l ≠ p y ∧ l ≠ p z}

  let sideArcs (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (α : Fin (2*D)) (S : Set V) [DecidablePred (· ∈ S)] :=
    univ.filter fun e : V × V => p e.1 ∈ S ∧ c e.1 = α ∧ R e.1 e.2

  have tiny_of_four {A : Finset (V × V)} {Q : V → V → Prop}
      (cap : A.card ≤ 4) (inc' : ∀ i j, Q i j → (i,j) ∈ A)
      {a b : V × V} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
      (na : ¬Q a.1 a.2) (nb' : ¬ Q b.1 b.2) : AtMostTwo Q := by
    have four : (A \ {a,b}).card ≤ 2 := by
      rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),card_pair ab]
      omega
    have me (i j : V) (hij : Q i j) : (i,j) ∈ A \ {a,b} := by
      apply mem_sdiff.mpr
      refine ⟨inc' _ _ hij,?_⟩
      intro h
      have h' : Q (i,j).1 (i,j).2 := hij
      rcases mem_insert.mp h with e|e
      · rw [e] at h'
        exact na h'
      rw [mem_singleton.mp e] at h'
      exact nb' h'
    intro i j k l h1 h2 ne r s hrs
    have eq : ({(i,j),(k,l)} : Finset (V × V)) = A \ {a,b} :=
      eq_of_subset_of_card_le (insert_subset (me _ _ h1) (singleton_subset_iff.mpr (me _ _ h2)))
        (by rwa [card_pair ne])
    have h := me _ _ hrs
    rw [← eq,mem_insert,mem_singleton] at h
    exact h

  -- Reduce the number of exceptional crossing edges by comparing the two directions.
  have side_two {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (hd : D = 2) (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (eq : c x = c y) (pxy : p x ≠ p y) (cz : c z = c x)
      (zx : p z ≠ p x) (zy : p z ≠ p y)
      (n : (holds c (c x)).card = 5) (hz : hit p R c (c x) z)
      {a b : Fin (2*D)} (fa : a ∈ free R c z) (fb : b ∈ free R c z) (ab : a ≠ b)
      (ba : β ≠ a) (bb : β ≠ b)
      (noX : ∀ i, R x i → p i ≠ p z) (noY : ∀ i, R y i → p i ≠ p z) :
      ∀ d : V → Fin (2*D), (∀ i, p i ∈ others p x y z → d i = c i) →
        (∀ i, p i = p z → d i = c i) → AtMostTwo (Out p R d (c x) β (others p x y z)) := by
    intro d ds dz
    classical
    let S := others p x y z
    let E := sideArcs p R c (c x) S
    let A := holds c (c x)
    have sx : x ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have sy : y ∈ A := mem_filter.mpr ⟨mem_univ _,eq.symm⟩
    have sz : z ∈ A := mem_filter.mpr ⟨mem_univ _,cz⟩
    have ss : ({x,y,z} : Finset V) ⊆ A :=
      insert_subset sx (insert_subset sy (singleton_subset_iff.mpr sz))
    have size : (A \ {x,y,z}).card = 2 := by
      have ne1 : x ≠ y := fun e => pxy (congrArg p e)
      have ne2 : x ≠ z := fun e => zx (congrArg p e.symm)
      have ne3 : y ≠ z := fun e => zy (congrArg p e.symm)
      rw [card_sdiff_of_subset ss,show A.card = 5 from n]
      simp [ne1,ne2,ne3]
    let F (i : V) := (nb R i).image (fun j => (i,j))
    have sub : E ⊆ (A \ {x,y,z}).biUnion F := by
      rintro ⟨i,j⟩ he
      obtain ⟨_,⟨ix,iy,iz⟩,ci,ij⟩ := mem_filter.mp he
      have hi : i ∉ ({x,y,z} : Finset V) := by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨fun e => ix (congrArg p e),fun e => iy (congrArg p e),fun e => iz (congrArg p e)⟩
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci⟩,hi⟩,
        mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩,rfl⟩⟩
    have cap : E.card ≤ 4 := by
      have h := (card_le_card sub).trans
        (card_biUnion_le_card_mul _ _ D (fun i _ => card_image_le.trans (deg i)))
      rwa [size,hd] at h
    have get (t : Fin (2*D)) (ft : t ∈ free R c z) (bt : β ≠ t) :
        ∃ e ∈ E, c e.2 = t ∧ ¬Out p R d (c x) β S e.1 e.2 := by
      obtain ⟨v,pv,cv,w,vw,cw⟩ := hz t ft
      have wv := sym _ _ vw
      have sw : p w ∈ S := by
        refine ⟨?_,?_,fun e => sep _ _ wv (e.trans pv.symm)⟩
        · intro e
          exact noX v ((bc w x e cw) ▸ wv) pv
        · intro e
          exact noY v ((bc w y e (cw.trans eq)) ▸ wv) pv
      refine ⟨(w,v),mem_filter.mpr ⟨mem_univ _,sw,cw,wv⟩,cv,?_⟩
      intro h
      rcases h.2.2.2 with s|a|b
      · exact s.2.2 pv
      · exact (mem_filter.mp ft).2.1 (cv.symm.trans (((dz v pv).symm.trans a).trans cz.symm))
      · exact bt (b.symm.trans ((dz v pv).trans cv))
    obtain ⟨i,hi,ci,ni⟩ := get a fa ba
    obtain ⟨j,hj,cj,nj⟩ := get b fb bb
    have ij : i ≠ j := by
      intro e
      exact ab (ci.symm.trans ((congrArg (fun l : V × V => c l.2) e).trans cj))
    apply tiny_of_four cap _ hi hj ij ni nj
    intro i j h
    exact mem_filter.mpr ⟨mem_univ _,h.1,(ds i h.1).symm.trans h.2.1,h.2.2.1⟩

  let Frame (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (x y z l m r s : V) (β : Fin (2*D)) : Prop :=
    (D = 2) ∧
    (∀ i j, R i j → R j i) ∧
    (∀ i j, R i j → p i ≠ p j) ∧
    (∀ i, (nb R i).card ≤ D) ∧
    (RuleAll p R D) ∧
    (Unique p c) ∧
    (Sole R c x y) ∧
    (c x = c y) ∧
    (c z = c x) ∧
    (R x y) ∧
    (p z ≠ p x) ∧
    (p z ≠ p y) ∧
    (p l = p x) ∧
    (p m = p y) ∧
    (p r = p x) ∧
    (p s = p y) ∧
    (c r = β) ∧
    (c s = β) ∧
    (β ≠ c x) ∧
    (c l ≠ c x) ∧
    (c m ≠ c x) ∧
    (c l ≠ β) ∧
    (c m ≠ β) ∧
    (c l ≠ c m) ∧
    (R y l) ∧
    (R x m) ∧
    (R z r) ∧
    (R z s) ∧
    ((holds c (c x)).card = 5) ∧
    (hit p R c (c x) z)

  have degree_two (two : D = 2) (deg : ∀ i, (nb R i).card ≤ D) {a b i j : V}
      (ia : R i a) (ib : R i b) (ab : a ≠ b) (ij : R i j) : j = a ∨ j = b := by
    have e : ({a,b} : Finset V) = nb R i := by
      apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mem_univ _,ia⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ib⟩)))
      rw [card_pair ab,←two]
      exact deg i
    have m : j ∈ nb R i := mem_filter.mpr ⟨mem_univ _,ij⟩
    rwa [← e,mem_insert,mem_singleton] at m

  -- For four colors, label the remaining rows at the endpoints and at z.
  have frame_xx {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β) (j : V) (ij : R x j) : j = y ∨ j = m := by
    have given := f
    obtain ⟨r_two,_,_,r_deg,_,_,_,r_eq,_,r_xy,_,_,_,_,_,_,_,_,_,_,r_ma,_,_,_,_,r_xm,_,_,_,_⟩ := given
    exact degree_two r_two r_deg r_xy r_xm (fun e => r_ma ((congrArg c e.symm).trans r_eq.symm)) ij

  have frame_yy {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β) (j : V) (ij : R y j) : j = x ∨ j = l := by
    have given := f
    obtain ⟨r_two,r_sym,_,r_deg,_,_,_,_,_,r_xy,_,_,_,_,_,_,_,_,_,r_la,_,_,_,_,r_yl,_,_,_,_,_⟩ := given
    exact degree_two r_two r_deg (r_sym _ _ r_xy) r_yl (fun e => r_la (congrArg c e.symm)) ij

  have frame_zz {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β) (j : V) (ij : R z j) : j = r ∨ j = s := by
    have given := f
    obtain ⟨r_two,_,r_sep,r_deg,_,_,_,_,_,r_xy,_,_,_,_,r_pr,r_ps,_,_,_,_,_,_,_,_,_,_,r_zr,r_zs,_,_⟩ := given
    exact degree_two r_two r_deg r_zr r_zs
      (fun e => r_sep _ _ r_xy (r_pr.symm.trans ((congrArg p e).trans r_ps))) ij

  have frame_finish {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (d : V → Fin (2*D)) (bd : Unique p d)
      (away : ∀ i, p i ≠ p x → p i ≠ p y → d i = c i)
      (prevent : ∀ i j, R i j → d i = d j → d i = c x ∧
        ¬(p i ∈ others p x y z ↔ p j ∈ others p x y z))
      (few : AtMostTwo (Inward p R d (c x) (others p x y z))) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨r_two,r_sym,r_sep,r_deg,r_cut,r_bc,_,r_eq,r_cz,r_xy,r_zx,r_zy,r_pl,r_pm,_,_,r_cr,r_cs,r_be,r_la,r_ma,r_lb,r_mb,r_lm,_,_,_,_,r_five,r_hitZ⟩ := given
    have miss (i : V) (zi : R z i) : c i = β := by
      rcases frame_zz f i zi with e|e
      · exact (congrArg c e).trans r_cr
      · exact (congrArg c e).trans r_cs
    have fl : c l ∈ free R c z := mem_filter.mpr
      ⟨mem_univ _,by rw [r_cz]; exact r_la,fun i zi h => r_lb (h.symm.trans (miss i zi))⟩
    have fm : c m ∈ free R c z := mem_filter.mpr
      ⟨mem_univ _,by rw [r_cz]; exact r_ma,fun i zi h => r_mb (h.symm.trans (miss i zi))⟩
    have nx (i : V) (xi : R x i) : p i ≠ p z := by
      rcases frame_xx f i xi with e|e
      · rw [e];exact r_zy.symm
      · rw [e,r_pm];exact r_zy.symm
    have ny (i : V) (yi : R y i) : p i ≠ p z := by
      rcases frame_yy f i yi with e|e
      · rw [e];exact r_zx.symm
      · rw [e,r_pl];exact r_zx.symm
    have out := side_two r_two r_sym r_sep r_deg r_bc r_eq (r_sep _ _ r_xy) r_cz r_zx r_zy
      r_five r_hitZ fl fm r_lm r_lb.symm r_mb.symm nx ny d
      (fun i hi => away _ hi.1 hi.2.1)
      (fun i hi => away _ (by rw [hi];exact r_zx) (by rw [hi];exact r_zy))
    exact small_side r_two.ge r_sym r_sep r_deg bd r_cut r_be prevent few out

  -- Test the available row while keeping the other endpoint fixed.
  have frame_one_slot {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (d : V → Fin (2*D)) (bd : Unique p d)
      (away : ∀ i, p i ≠ p x → p i ≠ p y → d i = c i)
      (dy : d y = c x) (dx : d x ≠ c x) (dl : d l ≠ c x) (dr : d r ≠ c x)
      (shift : ∀ i, d i ≠ c i → d i ≠ c x → ∀ j, R i j → d i ≠ d j) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨r_two,r_sym,r_sep,r_deg,_,_,r_sole,r_eq,r_cz,r_xy,r_zx,r_zy,r_pl,_,r_pr,r_ps,_,r_cs,r_be,_,_,_,_,_,_,_,_,_,_,_⟩ := given
    let S := others p x y z
    have dz : d z = c x := (away z r_zx r_zy).trans r_cz
    have nxy := r_sep _ _ r_xy
    have ny : ∀ i, R y i → d i ≠ c x := by
      intro i yi
      rcases frame_yy f i yi with h|h
      · exact h.symm ▸ dx
      · exact h.symm ▸ dl
    have nz : ∀ i, R z i → d i ≠ c x := by
      intro i zi
      rcases frame_zz f i zi with h|h
      · exact h.symm ▸ dr
      intro di
      subst i
      have e := bd _ _ r_ps (di.trans dy.symm)
      exact r_be (r_cs.symm.trans ((congrArg c e).trans r_eq.symm))
    have neighbor (i j : V) (ij : R i j) (pj : p j ∉ S) (dj : d j = c x)
        (outside : p i ∈ S ∨ d i = c x) : p j = p x := by
      have stay (a : V) (near : ∀ b, R a b → p b ∉ S)
          (avoid : ∀ b, R a b → d b ≠ c x) : j ≠ a := by
        rintro rfl
        exact outside.elim (near i (r_sym _ _ ij)) (avoid i (r_sym _ _ ij))
      have jy : j ≠ y := by
        apply stay _ _ ny
        intro b yb hb
        rcases frame_yy f _ yb with h|h
        · exact hb.1 (congrArg p h)
        · exact hb.1 ((congrArg p h).trans r_pl)
      have jz : j ≠ z := by
        apply stay _ _ nz
        intro b zb hb
        rcases frame_zz f _ zb with h|h
        · exact hb.1 ((congrArg p h).trans r_pr)
        · exact hb.2.1 ((congrArg p h).trans r_ps)
      by_contra jx
      exact pj ⟨jx,fun e => jy (bd _ _ e (dj.trans dy.symm)),
        fun e => jz (bd _ _ e (dj.trans dz.symm))⟩
    apply frame_finish f d bd away
    · intro i j ij he
      have di : d i = c x := by
        by_contra ne
        have ei : d i = c i := Classical.byContradiction (fun h => shift _ h ne _ ij he)
        have ej : d j = c j := Classical.byContradiction
          (fun h => shift _ h (fun e => ne (he.trans e)) _ (r_sym _ _ ij) he.symm)
        rcases r_sole i j ij (ei.symm.trans (he.trans ej)) with h|h
        · exact ne (ei.trans (congrArg c h.1))
        · exact ne (he.trans (ej.trans (congrArg c h.2)))
      refine ⟨di,?_⟩
      intro hh
      by_cases hi : p i ∈ S
      · have hj := hh.mp hi
        have ce := (away i hi.1 hi.2.1).symm.trans (he.trans (away j hj.1 hj.2.1))
        rcases r_sole _ _ ij ce with h|h
        · exact hi.1 (congrArg p h.1)
        · exact hi.2.1 (congrArg p h.1)
      have hj : p j ∉ S := fun h => hi (hh.mpr h)
      have dj := he.symm.trans di
      exact r_sep i j ij ((neighbor _ _ (r_sym _ _ ij) hi di (.inr dj)).trans
        (neighbor _ _ ij hj dj (.inr di)).symm)
    · intro i j a b h1 h2 ne e g h3
      have jx := neighbor _ _ h1.2.2.2 h1.2.1 h1.2.2.1 (.inl h1.1)
      have bx := neighbor _ _ h2.2.2.2 h2.2.1 h2.2.2.1 (.inl h2.1)
      have gx := neighbor _ _ h3.2.2.2 h3.2.1 h3.2.2.1 (.inl h3.1)
      have bj := bd _ _ (bx.trans jx.symm) (h2.2.2.1.trans h1.2.2.1.symm)
      have gj := bd _ _ (gx.trans jx.symm) (h3.2.2.1.trans h1.2.2.1.symm)
      subst b g
      have ia : i ≠ a := fun h => ne (by rw [h])
      rcases degree_two r_two r_deg (r_sym _ _ h1.2.2.2)
        (r_sym _ _ h2.2.2.2) ia (r_sym _ _ h3.2.2.2) with h|h
      · exact .inl (by rw [h])
      · exact .inr (by rw [h])

  have frame_self_turn {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (miss : ∀ j, R r j → c j ≠ c m) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨_,_,r_sep,_,_,r_bc,_,r_eq,_,r_xy,_,_,r_pl,_,r_pr,_,r_cr,_,r_be,r_la,r_ma,r_lb,r_mb,r_lm,_,_,_,_,_,_⟩ := given
    let e := (Equiv.swap (c x) β).trans (Equiv.swap (c x) (c m))
    let d := fun i => if p i = p x then e (c i) else c i
    have bd : Unique p d := by
      intro i j hp he
      apply r_bc _ _ hp
      by_cases hj : p j = p x
      · exact e.injective (by simpa [d,hp,hj] using he)
      · simpa [d,hp,hj] using he
    have off (i : V) (h : p i ≠ p x) : d i = c i := if_neg h
    have xy := r_sep _ _ r_xy
    have dx : d x = β := by simp [d,e,Equiv.swap_apply_of_ne_of_ne r_be r_mb.symm]
    have dr : d r = c m := by simp [d,r_pr,r_cr,e]
    have dl : d l = c l := by
      simp [d,r_pl,e,Equiv.swap_apply_of_ne_of_ne r_la r_lb,Equiv.swap_apply_of_ne_of_ne r_la r_lm]
    have dy := (off _ xy.symm).trans r_eq.symm
    apply frame_one_slot f d bd (fun i h _ => off i h) dy (dx.symm ▸ r_be) (dl.symm ▸ r_la) (dr.symm ▸ r_ma)
    intro i hi da j ij
    have pi : p i = p x := Classical.byContradiction (fun h => hi (off _ h))
    have pj : p j ≠ p x := fun h => r_sep _ _ ij (pi.trans h.symm)
    rw [off _ pj]
    by_cases a : c i = c x
    · have ix := r_bc _ _ pi a
      subst i
      rw [dx]
      rcases frame_xx f _ ij with h|h
      · rw [h,← r_eq];exact r_be
      · rw [h];exact r_mb.symm
    by_cases b : c i = β
    · have ir := r_bc _ _ (pi.trans r_pr.symm) (b.trans r_cr.symm)
      subst i
      rw [dr]
      exact (miss _ ij).symm
    by_cases k : c i = c m
    · exact (da (by simp [d,pi,e,k,Equiv.swap_apply_of_ne_of_ne r_ma r_mb])).elim
    exact (hi (by simp [d,pi,e,Equiv.swap_apply_of_ne_of_ne a b,
      Equiv.swap_apply_of_ne_of_ne a k])).elim

  have frame_cross_turn {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (lm : R l m) (miss : ∀ j, R s j → c j ≠ c m) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨r_two,r_sym,r_sep,r_deg,_,r_bc,_,r_eq,_,r_xy,_,_,r_pl,r_pm,r_pr,r_ps,r_cr,r_cs,r_be,r_la,r_ma,r_lb,r_mb,r_lm,_,r_xm,_,_,_,_⟩ := given
    let e := fun a => if a = p x then Equiv.swap (c x) (c m)
      else if a = p y then Equiv.swap β (c m) else Equiv.refl _
    let d := fun i => e (p i) (c i)
    have bd : Unique p d := by
      intro i j hp he
      apply r_bc _ _ hp
      apply (e (p j)).injective
      simpa only [d,hp] using he
    have xy := r_sep _ _ r_xy
    have off (i : V) (ix : p i ≠ p x) (iy : p i ≠ p y) : d i = c i := by simp [d,e,ix,iy]
    have dx : d x = c m := by simp [d,e]
    have dr : d r = β := by simp [d,e,r_pr,r_cr,Equiv.swap_apply_of_ne_of_ne r_be r_mb.symm]
    have dl : d l = c l := by simp [d,e,r_pl,Equiv.swap_apply_of_ne_of_ne r_la r_lm]
    have dy : d y = c x := by
      simp [d,e,xy.symm,← r_eq,Equiv.swap_apply_of_ne_of_ne r_be.symm r_ma.symm]
    have dm : d m = β := by simp [d,e,r_pm,xy.symm]
    have ds : d s = c m := by simp [d,e,r_ps,xy.symm,r_cs]
    apply frame_one_slot f d bd off dy (dx.symm ▸ r_ma) (dl.symm ▸ r_la) (dr.symm ▸ r_be)
    intro i hi da j ij
    by_cases ix : p i = p x
    · by_cases a : c i = c x
      · have ie := r_bc _ _ ix a
        subst i
        rw [dx]
        rcases frame_xx f _ ij with h|h
        · rw [h,dy];exact r_ma
        · rw [h,dm];exact r_mb
      by_cases b : c i = c m
      · exact (da (by simp [d,e,ix,b])).elim
      exact (hi (by simp [d,e,ix,Equiv.swap_apply_of_ne_of_ne a b])).elim
    have iy : p i = p y := Classical.byContradiction (fun h => hi (off i ix h))
    by_cases a : c i = β
    · have is' := r_bc _ _ (iy.trans r_ps.symm) (a.trans r_cs.symm)
      subst i
      intro h
      have jx : p j = p x := by
        by_contra nj
        have jy : p j ≠ p y := fun he => r_sep _ _ ij (r_ps.trans he.symm)
        exact miss _ ij ((off j nj jy).symm.trans (h.symm.trans ds))
      have ex := bd _ _ jx (h.symm.trans (ds.trans dx.symm))
      subst j
      rcases frame_xx f _ (r_sym _ _ ij) with h|h
      · exact r_be (r_cs.symm.trans ((congrArg c h).trans r_eq.symm))
      · exact r_mb (congrArg c h.symm |>.trans r_cs)
    by_cases b : c i = c m
    · have im := r_bc _ _ (iy.trans r_pm.symm) b
      subst i
      have xl : x ≠ l := fun h => r_la (congrArg c h.symm)
      rw [dm]
      rcases degree_two r_two r_deg (r_sym _ _ r_xm) (r_sym _ _ lm) xl ij with h|h
      · rw [h,dx];exact r_mb.symm
      · rw [h,dl];exact r_lb.symm
    exact (hi (by simp [d,e,xy.symm,iy,Equiv.swap_apply_of_ne_of_ne a b])).elim

  have frame_other {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β) : Frame p R c y x z m l s r β := by
    have given := f
    obtain ⟨r_two,r_sym,r_sep,r_deg,r_cut,r_bc,r_sole,r_eq,r_cz,r_xy,r_zx,r_zy,r_pl,r_pm,r_pr,r_ps,r_cr,r_cs,r_be,r_la,r_ma,r_lb,r_mb,r_lm,r_yl,r_xm,r_zr,r_zs,r_five,r_hitZ⟩ := given
    have hz : hit p R c (c y) z := by rw [← r_eq]; exact r_hitZ
    have n : (holds c (c y)).card = 5 := by rw [← r_eq]; exact r_five
    exact ⟨r_two,r_sym,r_sep,r_deg,r_cut,r_bc,(fun i j e h => (r_sole i j e h).symm),
      r_eq.symm,r_cz.trans r_eq,r_sym _ _ r_xy,r_zy,r_zx,r_pm,r_pl,r_ps,r_pr,r_cs,r_cr,
      fun h => r_be (h.trans r_eq.symm),fun h => r_ma (h.trans r_eq.symm),
      fun h => r_la (h.trans r_eq.symm),r_mb,r_lb,r_lm.symm,r_xm,r_yl,r_zs,r_zr,n,hz⟩

  have frame_adjacent {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (lm : R l m) : ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨r_two,r_sym,_,r_deg,_,_,_,_,r_cz,_,_,_,_,_,_,_,_,_,_,r_la,r_ma,_,_,r_lm,_,_,r_zr,_,_,_⟩ := given
    by_cases ha : ∀ j, R r j → c j ≠ c m
    · exact frame_self_turn f ha
    push Not at ha
    obtain ⟨i,ri,ci⟩ := ha
    apply frame_cross_turn (frame_other f) (r_sym _ _ lm)
    intro j rj cj
    have iz : i ≠ z := fun h => r_ma (ci.symm.trans ((congrArg c h).trans r_cz))
    rcases degree_two r_two r_deg ri (r_sym _ _ r_zr) iz rj with h|h
    · exact r_lm (cj.symm.trans ((congrArg c h).trans ci))
    · exact r_la (cj.symm.trans ((congrArg c h).trans r_cz))

  have frame_separate {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {l m r s : V}
      (f : Frame p R c x y z l m r s β)
      (lm : ¬ R l m) : ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have given := f
    obtain ⟨r_two,r_sym,r_sep,r_deg,_,r_bc,r_sole,r_eq,r_cz,r_xy,r_zx,r_zy,r_pl,r_pm,r_pr,r_ps,r_cr,r_cs,_,_,_,r_lb,r_mb,r_lm,r_yl,r_xm,_,_,_,_⟩ := given
    let S := others p x y z
    let e := fun a => if a = p x then Equiv.swap (c x) (c l)
      else if a = p y then Equiv.swap (c y) (c m) else Equiv.refl _
    let d := fun i => e (p i) (c i)
    have bd : Unique p d := by
      intro i j hp he
      apply r_bc _ _ hp
      apply (e (p j)).injective
      simpa only [d,hp] using he
    have xy := r_sep _ _ r_xy
    have off (i : V) (ix : p i ≠ p x) (iy : p i ≠ p y) : d i = c i := by simp [d,e,ix,iy]
    have dx : d x = c l := by simp [d,e]
    have dl : d l = c x := by simp [d,e,r_pl]
    have dy : d y = c m := by simp [d,e,xy.symm]
    have dm : d m = c x := by simp [d,e,r_pm,xy.symm,r_eq]
    have dz : d z = c x := (off _ r_zx r_zy).trans r_cz
    have old (i j : V) (ij : R i j) (same : d i = d j) : d i ≠ c x → d i = c i := by
      intro di
      by_cases ix : p i = p x
      · by_cases ci : c i = c x
        · have hi := r_bc _ _ ix ci
          subst i
          rcases frame_xx f _ ij with h|h
          · exact (r_lm (dx.symm.trans (same.trans ((congrArg d h).trans dy)))).elim
          · exact (di (same.trans ((congrArg d h).trans dm))).elim
        have cl : c i ≠ c l := fun h => di ((congrArg d
          (r_bc _ _ (ix.trans r_pl.symm) h)).trans dl)
        simp [d,e,ix,Equiv.swap_apply_of_ne_of_ne ci cl]
      by_cases iy : p i = p y
      · by_cases ci : c i = c y
        · have hi := r_bc _ _ iy ci
          subst i
          rcases frame_yy f _ ij with h|h
          · exact (r_lm (dx.symm.trans ((congrArg d h.symm).trans (same.symm.trans dy)))).elim
          · exact (di (same.trans ((congrArg d h).trans dl))).elim
        have cm : c i ≠ c m := fun h => di ((congrArg d
          (r_bc _ _ (iy.trans r_pm.symm) h)).trans dm)
        simp [d,e,iy,xy.symm,Equiv.swap_apply_of_ne_of_ne ci cm]
      exact off _ ix iy
    have only (i : V) (oi : p i ∉ S) (di : d i = c x) : i = l ∨ i = m ∨ i = z := by
      by_cases ix : p i = p x
      · exact .inl (bd _ _ (ix.trans r_pl.symm) (di.trans dl.symm))
      by_cases iy : p i = p y
      · exact .inr (.inl (bd _ _ (iy.trans r_pm.symm) (di.trans dm.symm)))
      have iz : p i = p z := Classical.byContradiction (fun h => oi ⟨ix,iy,h⟩)
      exact .inr (.inr (bd _ _ iz (di.trans dz.symm)))
    have zClear (i : V) (zi : R z i) : p i ∉ S ∧ d i ≠ c x := by
      rcases frame_zz f _ zi with h|h
      · subst i
        exact ⟨fun h => h.1 r_pr,fun he => r_lb
          ((congrArg c (bd _ _ (r_pr.trans r_pl.symm) (he.trans dl.symm))).symm.trans r_cr)⟩
      · subst i
        exact ⟨fun h => h.2.1 r_ps,fun he => r_mb
          ((congrArg c (bd _ _ (r_ps.trans r_pm.symm) (he.trans dm.symm))).symm.trans r_cs)⟩
    apply frame_finish f d bd off
    · intro i j ij he
      have di : d i = c x := by
        by_contra ni
        have ce := (old i j ij he ni).symm.trans (he.trans
          (old j i (r_sym _ _ ij) he.symm (fun h => ni (he.trans h))))
        rcases r_sole _ _ ij ce with h|h
        · exact ni ((old _ _ ij he ni).trans (congrArg c h.1))
        · exact ni ((old _ _ ij he ni).trans ((congrArg c h.1).trans r_eq.symm))
      refine ⟨di,?_⟩
      intro iff'
      by_cases si : p i ∈ S
      · have sj := iff'.mp si
        have ce := (off i si.1 si.2.1).symm.trans (he.trans (off j sj.1 sj.2.1))
        rcases r_sole _ _ ij ce with h|h
        · exact si.1 (congrArg p h.1)
        · exact si.2.1 (congrArg p h.1)
      have sj : p j ∉ S := fun h => si (iff'.mpr h)
      have dj := he.symm.trans di
      have ni : i ≠ z := fun h => (zClear _ (h ▸ ij)).2 dj
      have nj : j ≠ z := fun h => (zClear _ (h ▸ r_sym _ _ ij)).2 di
      have a : i = l ∨ i = m := (only i si di).imp_right (fun h => h.resolve_right ni)
      have b : j = l ∨ j = m := (only j sj dj).imp_right (fun h => h.resolve_right nj)
      rcases a with rfl|rfl <;> rcases b with e|e <;> subst j
      · exact r_sep _ _ ij rfl
      · exact lm ij
      · exact lm (r_sym _ _ ij)
      · exact r_sep _ _ ij rfl
    · have ends (i j : V) (h : Inward p R d (c x) S i j) : j = l ∨ j = m := by
        rcases only _ h.2.1 h.2.2.1 with e|e|e
        · exact .inl e
        · exact .inr e
        · exact ((zClear _ (e ▸ r_sym _ _ h.2.2.2)).1 h.1).elim
      have uniq (i j a b : V) (h : Inward p R d (c x) S i j)
          (h' : Inward p R d (c x) S a b) (e : j = b) : (i,j) = (a,b) := by
        subst b
        obtain ⟨w,wj,sw⟩ : ∃ w, R w j ∧ p w ∉ S := by
          rcases ends _ _ h with e|e
          · exact ⟨y,e.symm ▸ r_yl,fun a => a.2.1 rfl⟩
          · exact ⟨x,e.symm ▸ r_xm,fun a => a.1 rfl⟩
        have iw : i ≠ w := fun e => sw (e ▸ h.1)
        have aw : a ≠ w := fun e => sw (e ▸ h'.1)
        have ae := (degree_two r_two r_deg (r_sym _ _ h.2.2.2)
          (r_sym _ _ wj) iw (r_sym _ _ h'.2.2.2)).resolve_right aw
        rw [ae]
      intro i j a b h1 h2 ne k q h3
      have jb : j ≠ b := fun e => ne (uniq _ _ _ _ h1 h2 e)
      have h : q = j ∨ q = b := by
        rcases ends _ _ h1 with hj|hj <;> rcases ends _ _ h2 with hb|hb
        · exact (jb (hj.trans hb.symm)).elim
        · rw [hj,hb]
          exact ends _ _ h3
        · rw [hj,hb]
          exact (ends _ _ h3).symm
        · exact (jb (hj.trans hb.symm)).elim
      exact h.imp (uniq _ _ _ _ h3 h1) (uniq _ _ _ _ h3 h2)
  intro val_two val_sym val_sep val_deg val_cut val_bc val_sole val_eq val_cz val_xy val_zx val_zy val_pl val_pm val_pr val_ps val_cr val_cs val_be val_la val_ma val_lb val_mb val_lm val_yl val_xm val_zr val_zs val_five val_hitZ
  have f : Frame p R c x y z l m r s β :=
    ⟨val_two,val_sym,val_sep,val_deg,val_cut,val_bc,val_sole,val_eq,val_cz,val_xy,val_zx,val_zy,val_pl,val_pm,val_pr,val_ps,val_cr,val_cs,val_be,val_la,val_ma,val_lb,val_mb,val_lm,val_yl,val_xm,val_zr,val_zs,val_five,val_hitZ⟩
  by_cases h : R l m
  · exact frame_adjacent f h
  · exact frame_separate f h

-- Work with a conflict color all of whose holders are incident to edges.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 5500 in
lemma residual {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {p : V → V} {R : V → V → Prop} [DecidableRel R]
    {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} :
  let nb (R : V → V → Prop) [DecidableRel R] (i : V) : Finset V := univ.filter (R i)
  let free (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (i : V) :=
    univ.filter fun t => t ≠ c i ∧ ∀ w, R i w → c w ≠ t
  let Unique (p : V → V) (c : V → Fin (2*D)) :=
    ∀ i j, p i = p j → c i = c j → i = j
  let Sole (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  let hit (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α : Fin (2*D)) (i : V) :=
    ∀ t ∈ free R c i, ∃ v, p v = p i ∧ c v = t ∧ ∃ w, R v w ∧ c w = α
  let CutRule (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ A : Set V, p x ∈ A → p y ∉ A →
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b
  let Rule (p : V → V) (R : V → V → Prop) (_bound : ℕ) (x y : V) :=
    ∀ d : V → Fin (2*D), Unique p d → d x = d y → Sole R d x y → CutRule p R d x y
  let RuleAll (p : V → V) (R : V → V → Prop) (_bound : ℕ) :=
    ∀ i j, R i j → Rule p R D i j
  let mult (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (β : Fin (2*D)) (i : V) := (univ.filter (fun j => R i j ∧ c j = β)).card
  let weight (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α β : Fin (2*D)) :=
    ∑ i, if c i = α then mult R c β i else 0

  let Opt (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (x y : V) (β : Fin (2*D)) :=
    ∀ d : V → Fin (2*D), Unique p d → d x = d y → Sole R d x y →
      d x = c x → (∀ i, R x i → d i ≠ β) → (∀ i, R y i → d i ≠ β) →
        weight R c (c x) β ≤ weight R d (c x) β
  let awake (R : V → V → Prop) (i : V) := ∃ j, R i j
  ∀ (_h1 : H1) (_h2 : H2) (_two : 2 ≤ D) (_sym : ∀ i j, R i j → R j i)
    (_deg : ∀ i, (nb R i).card ≤ D) (_sep : ∀ i j, R i j → p i ≠ p j)
    (_all : RuleAll p R D) (_xy : R x y) (_bc : Unique p c) (_eq : c x = c y)
    (_sole : Sole R c x y) (_fx : β ∈ free R c x) (_fy : β ∈ free R c y)
    (_cz : c z = c x) (_zx : p z ≠ p x) (_zy : p z ≠ p y)
    (_hz : hit p R c (c x) z) (_rep : 2 ≤ mult R c β z)
    (_active : ∀ i, c i = c x → awake R i) (_best : Opt p R c x y β),
    ∃ f : V → Fin (2*D), Unique p f ∧ ∀ i j, R i j → f i ≠ f j := by
  classical
  intro nb free Unique Sole hit CutRule Rule RuleAll mult weight Opt awake
  let holds (c : V → Fin (2*D)) (α : Fin (2*D)) := univ.filter fun i => c i = α
  let pal (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (i : V) :=
    (nb R i).image c

  have end_size {c : V → Fin (2*D)} {x y : V}
      (deg : ∀ i, (nb R i).card ≤ D) (xy : R x y) (eq : c x = c y) :
      D ≤ (free R c x).card := by
    have h : c x ∈ pal R c x :=
      mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, xy⟩, eq.symm⟩
    have e : free R c x = (insert (c x) (pal R c x))ᶜ := by
      ext t
      simp [free, pal, nb]
    rw [e, insert_eq_of_mem h, card_compl, Fintype.card_fin]
    have le : (pal R c x).card ≤ D := card_image_le.trans (deg x)
    omega

  have endpoint {c : V → Fin (2*D)} {x y : V}
      (bc : Unique p c) (pxy : p x ≠ p y) (cut : CutRule p R c x y) :
      hit p R c (c x) x := by
    obtain ⟨L,hx,hL⟩ := cut {p x} rfl (Ne.symm pxy)
    intro t ht
    have mem : t ∈ L := by
      by_contra out
      obtain ⟨i,j,hi,_,ij,ci,cj⟩ := hL (c x) hx t (.inl out)
      have e := bc i x hi ci
      subst i
      exact (mem_filter.mp ht).2.2 j ij cj
    obtain ⟨i,j,hi,_,ij,ci,cj⟩ := hL t mem (c x) (.inr rfl)
    exact ⟨i,hi,ci,j,ij,cj⟩

  let Links (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (α β : Fin (2*D)) (A : Set V) :=
    ∀ i j, R i j → c i = α → c j = β → (p i ∈ A ↔ p j ∈ A)

  have swap_side {c : V → Fin (2*D)} {α β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (A : Set V)
      (same : ∀ i j, R i j → c i = c j → c i = α ∧ ¬ (p i ∈ A ↔ p j ∈ A))
      (closed : Links p R c α β A) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    classical
    let e := Equiv.swap α β
    let d := fun i => if p i ∈ A then e (c i) else c i
    have within (i j : V) (ij : R i j) (h : p i ∈ A ↔ p j ∈ A) (eq : d i = d j) : False := by
      have ce : c i = c j := by
        by_cases mj : p j ∈ A
        · exact e.injective (by simpa [d,h,mj] using eq)
        · simpa [d,h,mj] using eq
      exact (same i j ij ce).2 h
    have cross (i j : V) (ij : R i j) (hi : p i ∈ A) (hj : p j ∉ A) (eq : d i = d j) : False := by
      have ce : Equiv.swap α β (c i) = c j := by simpa [d,e,hi,hj] using eq
      by_cases ia : c i = α
      · have jb : c j = β := by rw [← ce,ia,Equiv.swap_apply_left]
        exact hj ((closed i j ij ia jb).mp hi)
      by_cases ib : c i = β
      · have ja : c j = α := by rw [← ce,ib,Equiv.swap_apply_right]
        exact hj ((closed j i (sym _ _ ij) ja ib).mpr hi)
      rw [Equiv.swap_apply_of_ne_of_ne ia ib] at ce
      exact ia (same _ _ ij ce).1
    refine ⟨d,?_,?_⟩
    · intro i j hp eq
      apply bc _ _ hp
      by_cases mj : p j ∈ A
      · exact e.injective (by simpa [d,hp,mj] using eq)
      · simpa [d,hp,mj] using eq
    intro i j ij eq
    by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
    · exact within i j ij (iff_of_true hi hj) eq
    · exact cross i j ij hi hj eq
    · exact cross j i (sym _ _ ij) hj hi eq.symm
    · exact within i j ij (iff_of_false hi hj) eq

  let Single (R : V → V → Prop) (c : V → Fin (2*D)) (α : Fin (2*D)) (v u : V) :=
    ∀ j, R v j → c j = α → j = u

  have degree_two (two : D = 2) (deg : ∀ i, (nb R i).card ≤ D) {a b i j : V}
      (ia : R i a) (ib : R i b) (ab : a ≠ b) (ij : R i j) : j = a ∨ j = b := by
    have e : ({a,b} : Finset V) = nb R i := by
      apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mem_univ _,ia⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ib⟩)))
      rw [card_pair ab,←two]
      exact deg i
    have m : j ∈ nb R i := mem_filter.mpr ⟨mem_univ _,ij⟩
    rwa [← e,mem_insert,mem_singleton] at m

  have replace_color {c : V → Fin (2*D)} {x y : V} {u v : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (sole : Sole R c x y) (eq : c x = c y) (pxy : p x ≠ p y) (rule : Rule p R D x y)
      (pv : p v = p x) (fv : c v ∈ free R c x) (single : Single R c (c x) v u)
      (ntv : c v ≠ t) (A : Set V) (ax : p x ∉ A) (ay : p y ∉ A)
      (au : p u ∈ A) (links : Links p R c (c x) t A) :
      t ∈ pal R c v := by
    classical
    let e := Equiv.swap (c x) t
    let d := fun i => if p i ∈ A then e (c i) else c i
    have dx : d x = c x := if_neg ax
    have dy : d y = c y := if_neg ay
    have dv : d v = c v := if_neg (show p v ∉ A by rwa [pv])
    have bd : Unique p d := by
      intro i j hp he
      apply bc i j hp
      by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hp,hj] using he)
      · simpa [d,hp,hj] using he
    have across (i j : V) (ij : R i j) (hi : p i ∈ A) (hj : p j ∉ A)
        (he : d i = d j) : c i = c j := by
      have ee : Equiv.swap (c x) t (c i) = c j := by simpa [d,e,hi,hj] using he
      by_cases ia : c i = c x
      · have jb : c j = t := by rw [← ee,ia,Equiv.swap_apply_left]
        exact (hj ((links _ _ ij ia jb).mp hi)).elim
      by_cases ib : c i = t
      · have ja : c j = c x := by rw [← ee,ib,Equiv.swap_apply_right]
        exact (hj ((links _ _ (sym _ _ ij) ja ib).mpr hi)).elim
      rwa [Equiv.swap_apply_of_ne_of_ne ia ib] at ee
    have sd : Sole R d x y := by
      intro i j ij he
      apply sole i j ij
      by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hi,hj] using he)
      · exact across i j ij hi hj he
      · exact (across j i (sym _ _ ij) hj hi he.symm).symm
      · simpa [d,hi,hj] using he
    obtain ⟨_,va,miss⟩ := mem_filter.mp fv
    have fd : c v ∈ free R d x := by
      refine mem_filter.mpr ⟨mem_univ _,by rw [dx]; exact va,?_⟩
      intro i xi he
      apply miss i xi
      by_cases hi : p i ∈ A
      · apply e.injective
        have ev : e (c v) = c v := Equiv.swap_apply_of_ne_of_ne va ntv
        rw [ev]
        simpa [d,hi] using he
      · simpa [d,hi] using he
    obtain ⟨w,pw,cw,j,wj,dj⟩ := endpoint bd pxy (rule d bd (dx.trans (eq.trans dy.symm)) sd) _ fd
    have wv := bd w v (pw.trans pv.symm) (cw.trans dv.symm)
    subst w
    rw [dx] at dj
    by_cases aj : p j ∈ A
    · have he : e (c j) = c x := by simpa [d,aj] using dj
      have ct : c j = t := e.injective (he.trans (Equiv.swap_apply_right _ _).symm)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,wj⟩,ct⟩
    · have cj : c j = c x := by simpa [d,aj] using dj
      exact (aj ((single j wj cj).symm ▸ au)).elim

  let arcs (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α : Fin (2*D)) :=
    univ.filter fun e : V × V => c e.1 = α ∧ R e.1 e.2

  have arcs_le {c : V → Fin (2*D)} {α : Fin (2*D)}
      :
      (arcs R c α).card ≤ ∑ i ∈ holds c α, (nb R i).card := by
    let f (i : V) := (nb R i).image (fun j => (i,j))
    have sub : arcs R c α ⊆ (holds c α).biUnion f := by
      rintro ⟨i,j⟩ h
      obtain ⟨_,ci,ij⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ci⟩,mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩,rfl⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))

  let shade (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α t : Fin (2*D)) :=
    (arcs R c α).filter (fun e => c e.2 = t)

  let inc (p : V → V) (i : V) (e : V × V) := p e.1 = p i ∨ p e.2 = p i

  let splitAt (p : V → V) (A : Set V) (e : V × V) := ¬(p e.1 ∈ A ↔ p e.2 ∈ A)

  have cross_rule {c : V → Fin (2*D)} {x y : V}
      (sym : ∀ i j, R i j → R j i)
      (cut : CutRule p R c x y) (t : Fin (2*D)) (A : Set V)
      (ax : p x ∈ A) (ay : p y ∉ A) :
      ∃ e ∈ shade R c (c x) t, splitAt p A e := by
    obtain ⟨L,hx,cross⟩ := cut A ax ay
    by_cases ht : t ∈ L
    · obtain ⟨i,j,hi,hj,ij,ci,cj⟩ := cross _ ht (c x) (.inr rfl)
      exact ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cj,sym _ _ ij⟩,ci⟩,
        fun h => hj (h.mpr hi)⟩
    obtain ⟨i,j,hi,hj,ij,ci,cj⟩ := cross _ hx _ (.inl ht)
    exact ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci,ij⟩,cj⟩,
      fun h => hj (h.mp hi)⟩

  have endpoint_inc {c : V → Fin (2*D)} {x y : V}
      (sym : ∀ i j, R i j → R j i) (cut : CutRule p R c x y)
      (pxy : p x ≠ p y) (t : Fin (2*D)) :
      ∃ e ∈ shade R c (c x) t, inc p x e := by
    obtain ⟨e,h,cr⟩ := cross_rule sym cut t {p x} rfl pxy.symm
    exact ⟨e,h,by
      by_contra! no
      exact cr (iff_of_false (fun hi => no (.inl hi)) (fun hj => no (.inr hj)))⟩

  have third_inc {c : V → Fin (2*D)} {x z : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (cz : c z = c x)
      (hz : hit p R c (c x) z) (ne : t ≠ c x) :
      ∃ e ∈ shade R c (c x) t, inc p z e := by
    by_cases h : ∃ j, R z j ∧ c j = t
    · obtain ⟨j,zj,cj⟩ := h
      exact ⟨(z,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cz,zj⟩,cj⟩,.inl rfl⟩
    obtain ⟨i,pi,ci,w,iw,cw⟩ := hz t (mem_filter.mpr ⟨mem_univ _,by rwa [cz],
      fun j zj e => h ⟨j,zj,e⟩⟩)
    exact ⟨(w,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cw,sym _ _ iw⟩,ci⟩,.inr pi⟩

  -- Every nonconflict color costs at least two directed incidences.
  have shade_two {c : V → Fin (2*D)} {x y z : V}
      (sym : ∀ i j, R i j → R j i)
      (xy : R x y) (eq : c x = c y) (pxy : p x ≠ p y)
      (cut : CutRule p R c x y) (rev : CutRule p R c y x)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (t : Fin (2*D)) : 2 ≤ (shade R c (c x) t).card := by
    by_cases eqt : t = c x
    · subst t
      exact one_lt_card.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,xy⟩,eq.symm⟩,
        (y,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm,sym _ _ xy⟩,rfl⟩,
        fun e => pxy (congrArg p (congrArg Prod.fst e))⟩
    obtain ⟨a,ha,ia⟩ := endpoint_inc sym cut pxy t
    have yy := endpoint_inc sym rev pxy.symm t
    rw [← eq] at yy
    obtain ⟨b,hb,ib⟩ := yy
    obtain ⟨e,he,ie⟩ := third_inc sym cz hz eqt
    by_cases ab : a = b
    · subst b
      by_cases ae : a = e
      · subst e
        unfold inc at ia ib ie
        clear * - ia ib ie pxy zx zy
        grind
      exact one_lt_card.mpr ⟨a,ha,e,he,ae⟩
    exact one_lt_card.mpr ⟨a,ha,b,hb,ab⟩

  -- With at most four holders, every available degree and every color bound is tight.
  have exact_budget {c : V → Fin (2*D)} {x : V}
      (deg : ∀ i, (nb R i).card ≤ D)
      (hD : 2 ≤ D) (vs : (holds c (c x)).card ≤ 4)
      (two : ∀ t, 2 ≤ (shade R c (c x) t).card) :
      (holds c (c x)).card = 4 ∧ (∀ i, c i = c x → (nb R i).card = D) ∧
      (∀ t, (shade R c (c x) t).card = 2) := by
    let K := holds c (c x)
    have part : ∑ t, (shade R c (c x) t).card = (arcs R c (c x)).card := by
      simpa only [shade,mem_univ,filter_true] using
        sum_card_fiberwise_eq_card_filter (arcs R c (c x)) univ (fun e => c e.2)
    have min : ∑ _ : Fin (2*D), (2 : ℕ) = 4*D := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    have cap : ∑ _i ∈ K, D = K.card * D := by rw [sum_const,smul_eq_mul]
    have m := sum_le_sum (s:=univ) (fun t _ => two t)
    have u := sum_le_sum (s:=K) (fun i _ => deg i)
    have h : (arcs R c (c x)).card ≤ ∑ i ∈ K, (nb R i).card := arcs_le
    rw [min,part] at m
    rw [cap] at u
    have le : K.card * D ≤ 4*D := Nat.mul_le_mul_right _ vs
    have lo : 4*D ≤ K.card * D := m.trans (h.trans u)
    refine ⟨le_antisymm vs (Nat.le_of_mul_le_mul_right lo (by omega)),?_,?_⟩
    · intro i ci
      have all : ∑ j ∈ K, (nb R j).card = ∑ _j ∈ K, D := by rw [cap]; omega
      exact (sum_eq_sum_iff_of_le (fun j _ => deg j)).mp all i (mem_filter.mpr ⟨mem_univ _,ci⟩)
    · intro t
      have all : ∑ _ : Fin (2*D), (2 : ℕ) = ∑ b, (shade R c (c x) b).card := by
        rw [min,part]
        omega
      exact ((sum_eq_sum_iff_of_le (fun b _ => two b)).mp all t (mem_univ _)).symm

  have only_two {S : Finset (V × V)} {a b : V × V} (two : S.card = 2)
      (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) : S = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair ne,two]

  have shapes {x y z : V} {u v : V}
      {S : Finset (V × V)}
      (ux : p u ≠ p x) (uy : p u ≠ p y) (uz : p u ≠ p z)
      (pxy : p x ≠ p y) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (m : (u,v) ∈ S) (two : S.card = 2)
      (hx : ∃ e ∈ S, inc p x e) (hy : ∃ e ∈ S, inc p y e)
      (hz : ∃ e ∈ S, inc p z e)
      (cross : ∀ A : Set V, p x ∈ A → p y ∉ A → ∃ e ∈ S, splitAt p A e) :
      p v = p z ∧ ∀ e ∈ S, (p e.1 ∈ ({p z,p u} : Set V) ↔ p e.2 ∈ ({p z,p u} : Set V)) := by
    have dup : ∃ b ∈ S, (u,v) ≠ b := by
      by_contra! none
      have h : S ⊆ {(u,v)} := fun b hb => mem_singleton.mpr (none _ hb).symm
      have l := card_le_card h
      rw [card_singleton,two] at l
      omega
    obtain ⟨b,hb,ne⟩ := dup
    have ss := only_two two m hb ne
    have cx := cross {p x,p u} (Or.inl rfl) (by simp [pxy.symm,uy.symm])
    have cy := cross ({p y,p u} : Set V)ᶜ (by simp [pxy,ux.symm]) (by simp)
    rw [ss] at hx hy hz cx cy ⊢
    simp [inc,splitAt] at hx hy hz cx cy ⊢
    clear * - hx hy hz cx cy ux uy uz pxy zx zy
    grind

  let hub (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (x : V) (t : Fin (2*D)) (a : V) :=
    ∀ A : Set V, p x ∈ A → Links p R c (c x) t A → a ∈ A

  have links_hub (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (x : V) (t : Fin (2*D)) :
      Links p R c (c x) t {a | hub p R c x t a} := by
    intro i j ij ci cj
    exact ⟨fun h A ax link => (link i j ij ci cj).mp (h A ax link),
      fun h A ax link => (link i j ij ci cj).mpr (h A ax link)⟩

  let inside (p : V → V) (E : Finset (V × V)) (T : Finset V) :=
    E.filter (fun e => p e.1 ∈ T ∧ p e.2 ∈ T)

  -- Count incidences needed to connect block labels, one new label at a time.
  have connected_count {c : V → Fin (2*D)} {x : V}
      (t : Fin (2*D)) (T : Finset V)
      (hx : p x ∈ T) (sub : ∀ a ∈ T, hub p R c x t a)
      (grow : T.card ≤ (inside p (shade R c (c x) t) T).card + 1) :
      ∃ H : Finset V, (∀ a, a ∈ H ↔ hub p R c x t a) ∧
        H.card ≤ (inside p (shade R c (c x) t) H).card + 1 := by
    classical
    generalize hb : Fintype.card V - T.card = k
    induction k using Nat.strong_induction_on generalizing T with
    | h k ih =>
      let E := shade R c (c x) t
      by_cases closed : Links p R c (c x) t (↑T : Set V)
      · exact ⟨T,fun a => ⟨sub a,fun h => h T hx closed⟩,grow⟩
      unfold Links at closed
      push Not at closed
      obtain ⟨i,j,ij,ci,cj,hcr⟩ := closed
      have cr : ¬ (p i ∈ T ↔ p j ∈ T) := by
        change (p i ∈ T ∧ p j ∉ T) ∨ (p i ∉ T ∧ p j ∈ T) at hcr
        tauto
      have l := links_hub p R c x t i j ij ci cj
      have opt : ∃ a, a ∉ T ∧ hub p R c x t a ∧
          p i ∈ insert a T ∧ p j ∈ insert a T := by
        by_cases hi : p i ∈ T
        · have hj : p j ∉ T := fun hj => cr (iff_of_true hi hj)
          exact ⟨p j,hj,l.mp (sub _ hi),mem_insert_of_mem hi,mem_insert_self _ _⟩
        have hj : p j ∈ T := by
          by_contra h
          exact cr (iff_of_false hi h)
        exact ⟨p i,hi,l.mpr (sub _ hj),mem_insert_self _ _,mem_insert_of_mem hj⟩
      obtain ⟨a,ha,reach,ai,aj⟩ := opt
      let U := insert a T
      have more : inside p E T ⊂ inside p E U := by
        constructor
        · intro e he
          obtain ⟨me,li,lj⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨me,mem_insert_of_mem li,mem_insert_of_mem lj⟩
        · intro le
          have m : (i,j) ∈ inside p E U := mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci,ij⟩,cj⟩,ai,aj⟩
          obtain ⟨_,hi,hj⟩ := mem_filter.mp (le m)
          exact cr (iff_of_true hi hj)
      have sz : U.card = T.card+1 := card_insert_of_notMem ha
      have lim : U.card ≤ Fintype.card V := card_le_univ _
      have up : U.card ≤ (inside p E U).card + 1 := by
        have := card_lt_card more
        change T.card ≤ (inside p E T).card + 1 at grow
        omega
      have su : ∀ b ∈ U, hub p R c x t b := by
        intro b mb
        rcases mem_insert.mp mb with rfl|m
        · exact reach
        · exact sub _ m
      exact ih _ (show Fintype.card V - U.card < k by omega) U (mem_insert_of_mem hx) su up rfl

  have hub_y {c : V → Fin (2*D)} {x y : V}
      (sym : ∀ i j, R i j → R j i) (cut : CutRule p R c x y)
      (t : Fin (2*D)) : hub p R c x t (p y) := by
    intro A ax links
    by_contra ay
    obtain ⟨e,he,split⟩ := cross_rule sym cut t A ax ay
    obtain ⟨h,cj⟩ := mem_filter.mp he
    obtain ⟨_,ci,ij⟩ := mem_filter.mp h
    exact split (links _ _ ij ci cj)

  have hub_bound {c : V → Fin (2*D)} {x y z : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (cut : CutRule p R c x y) (pxy : p x ≠ p y)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (ne : t ≠ c x)
      (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ u ∈ U, p u ≠ p x ∧ p u ≠ p y ∧ p u ≠ p z)
      (reach : ∀ u ∈ U, hub p R c x t (p u)) :
      U.card + 2 ≤ (shade R c (c x) t).card := by
    have ini : ∀ a ∈ ({p x} : Finset V), hub p R c x t a := by
      intro a ma
      rw [mem_singleton.mp ma]
      exact fun _ h _ => h
    obtain ⟨H,mem,grow⟩ := connected_count t {p x} (mem_singleton_self _) ini
      (by rw [card_singleton]; omega)
    have inj : Set.InjOn p U := by
      intro i hi j hj e
      exact bc _ _ e ((mem_filter.mp (sub hi)).2.trans (mem_filter.mp (sub hj)).2.symm)
    let W := insert (p x) (insert (p y) (U.image p))
    have add : W.card = U.card+2 := by
      have xout : p x ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).1 e
      have yout : p y ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).2.1 e
      unfold W
      rw [card_insert_of_notMem (by simp [pxy,xout]),card_insert_of_notMem yout,
        card_image_iff.mpr inj]
    have sw : W ⊆ H := by
      apply insert_subset ((mem _).mpr (fun _ ax _ => ax))
      apply insert_subset ((mem _).mpr (hub_y sym cut _))
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem _).mpr (reach i hi)
    let E := shade R c (c x) t
    have low : inside p E H ⊆ E := filter_subset _ _
    change H.card ≤ (inside p E H).card + 1 at grow
    change U.card + 2 ≤ E.card
    by_cases mz : p z ∈ H
    · have out : p z ∉ W := by
        intro h
        have hz' := (mem_insert.mp h).resolve_left zx
        obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_insert.mp hz').resolve_left zy)
        exact (diff i hi).2.2 e
      have h := card_le_card (insert_subset mz sw)
      rw [card_insert_of_notMem out] at h
      have := card_le_card low
      omega
    obtain ⟨e,he,ei⟩ := third_inc sym cz hz ne
    have proper : inside p E H ⊂ E := by
      refine ⟨low,fun sub' => ?_⟩
      obtain ⟨_,li,lj⟩ := mem_filter.mp (sub' he)
      rcases ei with h|h
      · exact mz (h ▸ li)
      · exact mz (h ▸ lj)
    have := card_lt_card proper
    have := card_le_card sw
    omega

  let colorsTo (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (x u : V) : Finset (Fin (2*D)) :=
    univ.filter (fun b => b ≠ c x ∧ hub p R c x b (p u))

  -- Sum the sizes of components containing the endpoints over all colors.
  have reach_budget {c : V → Fin (2*D)} {x y z : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (xy : R x y) (eq : c x = c y)
      (cut : CutRule p R c x y) (rev : CutRule p R c y x) (pxy : p x ≠ p y)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z)
      (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ u ∈ U, p u ≠ p x ∧ p u ≠ p y ∧ p u ≠ p z) :
      (∑ u ∈ U, (colorsTo p R c x u).card) + 4*D ≤ (holds c (c x)).card * D := by
    classical
    let C := fun u => colorsTo p R c x u
    let T := fun t => U.filter (fun u => t ∈ C u)
    have total : ∑ u ∈ U, (C u).card = ∑ t, (T t).card := by
      calc
        _ = ∑ u ∈ U, ∑ t, if t ∈ C u then 1 else 0 := by
          apply sum_congr rfl
          intro u _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [← sum_filter]
          simp [T]
    have byColor (t : Fin (2*D)) : (T t).card + 2 ≤ (shade R c (c x) t).card := by
      by_cases ne : t = c x
      · have h : T t = ∅ := by simp [T,C,colorsTo,ne]
        rw [h, card_empty,zero_add]
        exact shade_two sym xy eq pxy cut rev cz zx zy hz t
      apply hub_bound sym bc cut pxy cz zx zy hz ne _
        ((filter_subset _ _).trans sub) (fun i hi => diff i (mem_filter.mp hi).1)
      intro i hi
      have : t ∈ colorsTo p R c x i := (mem_filter.mp hi).2
      exact (mem_filter.mp this).2.2
    have sum := sum_le_sum (s:=univ) (fun t _ => byColor t)
    have part : ∑ t, (shade R c (c x) t).card = (arcs R c (c x)).card := by
      simpa only [shade,mem_univ,filter_true] using
        sum_card_fiberwise_eq_card_filter (arcs R c (c x)) univ (fun e => c e.2)
    rw [sum_add_distrib,←total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,part,
      show 2*D*2=4*D by omega] at sum
    apply sum.trans
    apply arcs_le.trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul (holds c (c x)) (fun i => (nb R i).card)
      D (fun i _ => deg i)

  have anchor {c : V → Fin (2*D)} {x y : V} {u v : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y) (pxy : p x ≠ p y)
      (rule : Rule p R D x y) (pv : p v = p x) (fv : c v ∈ free R c x)
      (vu : R v u) (cu : c u = c x) (single : Single R c (c x) v u) :
      D ≤ (colorsTo p R c x u).card := by
    classical
    have cut := rule c bc eq sole
    have ca : c x ∈ pal R c v := mem_image.mpr
      ⟨u,mem_filter.mpr ⟨mem_univ _,vu⟩,cu⟩
    have sub : (pal R c v)ᶜ ⊆ colorsTo p R c x u := by
      intro t ht
      have miss := mem_compl.mp ht
      have nt : t ≠ c x := fun e => miss (e.symm ▸ ca)
      refine mem_filter.mpr ⟨mem_univ _,nt,?_⟩
      intro A ax l
      by_cases tv : c v = t
      · exact (l _ _ (sym _ _ vu) cu tv).mpr (by rwa [pv])
      by_contra au
      have ay := hub_y sym cut t A ax l
      have l' : Links p R c (c x) t Aᶜ :=
        fun i j ij ci cj => not_congr (l _ _ ij ci cj)
      exact miss (replace_color sym bc sole eq pxy rule pv fv single
        tv Aᶜ
        (fun h => h ax) (fun h => h ay) au l')
    have lb := card_le_card sub
    have up : (pal R c v).card ≤ D := card_image_le.trans (deg v)
    rw [card_compl,Fintype.card_fin] at lb
    omega

  have anchor_right {c : V → Fin (2*D)} {x y : V} {u v : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y) (pxy : p x ≠ p y)
      (rule : Rule p R D x y) (rev : Rule p R D y x) (pv : p v = p y) (fv : c v ∈ free R c y)
      (vu : R v u) (cu : c u = c x) (single : Single R c (c x) v u) :
      D ≤ (colorsTo p R c x u).card := by
    classical
    have s' : Single R c (c y) v u := by rwa [← eq]
    have lb := anchor sym deg bc (fun i j ij h => (sole _ _ ij h).symm)
      eq.symm pxy.symm rev pv fv vu (cu.trans eq) s'
    apply lb.trans
    apply card_le_card
    intro t ht
    obtain ⟨_,nt,h⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_univ _,by rwa [eq],?_⟩
    intro A ax link
    have ay := hub_y sym (rule c bc eq sole) t A ax link
    exact h A ay (by rwa [← eq])


  let options (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (x : V) (β : Fin (2*D)) (i : V) := (insert β (insert (c x) (colorsTo p R c x i)))ᶜ

  have weight_eq (c : V → Fin (2*D)) (α β : Fin (2*D)) :
      weight R c α β = (shade R c α β).card := by
    have h := sum_card_fiberwise_eq_card_filter (shade R c α β) univ Prod.fst
    simp only [mem_univ,filter_true] at h
    rw [← h]
    apply sum_congr rfl
    intro i _
    by_cases ca : c i = α
    · let B := univ.filter (fun j => R i j ∧ c j = β)
      have e : (shade R c α β).filter (fun e => e.1 = i) = B.image (fun j => (i,j)) := by
        ext ⟨a,b⟩
        by_cases ai : a = i
        · subst a
          simp [shade,arcs,B,ca]
        · simp [ai,Ne.symm ai]
      rw [if_pos ca,e,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    · rw [if_neg ca]
      symm
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨me,ei⟩ := mem_filter.mp he
      exact ca ((congrArg c ei.symm).trans (mem_filter.mp (mem_filter.mp me).1).2.1)

  have deficit {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (xy : R x y) (eq : c x = c y)
      (cut : CutRule p R c x y) (rev : CutRule p R c y x) (pxy : p x ≠ p y)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z)
      (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ u ∈ U, p u ≠ p x ∧ p u ≠ p y ∧ p u ≠ p z) :
      U.card*(2*D) + 4*D + weight R c (c x) β ≤
        (holds c (c x)).card * D + (∑ u ∈ U, (options p R c x β u).card) + 2*U.card + 2 := by
    classical
    let C := fun u => (colorsTo p R c x u).erase β
    let T := fun t => U.filter (fun u => t ∈ C u)
    have total : ∑ u ∈ U, (C u).card = ∑ t, (T t).card := by
      calc
        _ = ∑ u ∈ U, ∑ t, if t ∈ C u then 1 else 0 := by
          apply sum_congr rfl
          intro u _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [← sum_filter]
          simp [T]
    have byColor (t : Fin (2*D)) : (T t).card + 2 + (if t = β then weight R c (c x) β else 0)
        ≤ (shade R c (c x) t).card + (if t = β then 2 else 0) := by
      by_cases tb : t = β
      · have h : T t = ∅ := by simp [T,C,tb]
        rw [h,card_empty,if_pos tb,if_pos tb,weight_eq,tb]
        omega
      simp only [if_neg tb,add_zero]
      by_cases na : t = c x
      · have h : T t = ∅ := by simp [T,C,colorsTo,na]
        rw [h, card_empty,zero_add]
        exact shade_two sym xy eq pxy cut rev cz zx zy hz t
      apply hub_bound sym bc cut pxy cz zx zy hz na _
        ((filter_subset _ _).trans sub) (fun i hi => diff i (mem_filter.mp hi).1)
      intro i hi
      have : t ∈ colorsTo p R c x i := (mem_erase.mp (mem_filter.mp hi).2).2
      exact (mem_filter.mp this).2.2
    have sum := sum_le_sum (s:=univ) (fun t _ => byColor t)
    have part : ∑ t, (shade R c (c x) t).card = (arcs R c (c x)).card := by
      simpa only [shade,mem_univ,filter_true] using
        sum_card_fiberwise_eq_card_filter (arcs R c (c x)) univ (fun e => c e.2)
    simp only [sum_add_distrib,←total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,part,
      sum_ite_eq',mem_univ,if_true] at sum
    have ub : (arcs R c (c x)).card ≤ (holds c (c x)).card * D := by
      apply arcs_le.trans
      simpa only [smul_eq_mul] using sum_le_card_nsmul (holds c (c x)) (fun i => (nb R i).card)
        D (fun i _ => deg i)
    have each (u : V) : 2*D ≤ (C u).card + (options p R c x β u).card + 2 := by
      have e : options p R c x β u = (insert β (insert (c x) (C u)))ᶜ := by
        ext a
        simp only [options,C,mem_compl,mem_insert,mem_erase]
        tauto
      rw [e,card_compl,Fintype.card_fin]
      have := card_insert_le β (insert (c x) (C u))
      have := card_insert_le (c x) (C u)
      omega
    have lo := sum_le_sum (s:=U) (fun u _ => each u)
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at lo
    omega

  let spare (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (x u : V)
      (t : Fin (2*D)) := (shade R c (c x) t).filter (fun e => e.1 ≠ u)

  have spare_bound {c : V → Fin (2*D)} {x y : V} {u : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (cut : CutRule p R c x y) (pxy : p x ≠ p y)
      (ne : t ≠ c x) (out : (colorsTo p R c x u).card = 0)
      (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ u ∈ U, p u ≠ p x ∧ p u ≠ p y )
      (reach : ∀ u ∈ U, hub p R c x t (p u)) :
      U.card + 1 ≤ (spare R c x u t).card := by
    have ini : ∀ a ∈ ({p x} : Finset V), hub p R c x t a := by
      intro a ma
      rw [mem_singleton.mp ma]
      exact fun _ h _ => h
    obtain ⟨H,mem,grow⟩ := connected_count t {p x} (mem_singleton_self _) ini
      (by rw [card_singleton]; omega)
    have inj : Set.InjOn p U := by
      intro i hi j hj e
      exact bc _ _ e ((mem_filter.mp (sub hi)).2.trans (mem_filter.mp (sub hj)).2.symm)
    let W := insert (p x) (insert (p y) (U.image p))
    have add : W.card = U.card+2 := by
      have xout : p x ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).1 e
      have yout : p y ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).2 e
      unfold W
      rw [card_insert_of_notMem (by simp [pxy,xout]),card_insert_of_notMem yout,
        card_image_iff.mpr inj]
    have sw : W ⊆ H := by
      apply insert_subset ((mem _).mpr (fun _ ax _ => ax))
      apply insert_subset ((mem _).mpr (hub_y sym cut _))
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem _).mpr (reach i hi)
    let E := shade R c (c x) t

    have low : inside p E H ⊆ spare R c x u t := by
      intro e he
      obtain ⟨me,li,_⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨me,?_⟩
      intro eu
      rw [eu] at li
      classical
      have m : t ∈ colorsTo p R c x u := mem_filter.mpr ⟨mem_univ _, ne, (mem _).mp li⟩
      exact (card_pos.mpr ⟨t,m⟩).ne' out
    have hi := card_le_card low
    have mw := card_le_card sw
    change H.card ≤ (inside p E H).card + 1 at grow
    omega

  have spare_budget {c : V → Fin (2*D)} {x y : V} {u : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (xy : R x y) (eq : c x = c y) (cut : CutRule p R c x y)
      (pxy : p x ≠ p y) (hu : u ∈ holds c (c x)) (ux : p u ≠ p x) (uy : p u ≠ p y)
      (out : (colorsTo p R c x u).card = 0) (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ w ∈ U, p w ≠ p x ∧ p w ≠ p y) :
      (∑ w ∈ U, (colorsTo p R c x w).card) + 2*D + 1 ≤
        ((holds c (c x)).card-1)*D := by
    classical
    let C := fun u => colorsTo p R c x u
    let T := fun t => U.filter (fun u => t ∈ C u)
    have total : ∑ u ∈ U, (C u).card = ∑ t, (T t).card := by
      calc
        _ = ∑ u ∈ U, ∑ t, if t ∈ C u then 1 else 0 := by
          apply sum_congr rfl
          intro u _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [← sum_filter]
          simp [T]

    have byColor (t : Fin (2*D)) :
        (T t).card + 1 + (if t = c x then 1 else 0) ≤ (spare R c x u t).card := by
      by_cases nt : t = c x
      · have st : T t = ∅ := by simp [T,C,colorsTo,nt]
        rw [st,card_empty,if_pos nt,nt]
        have xu : x ≠ u := fun e => ux (congrArg p e.symm)
        have yu : y ≠ u := fun e => uy (congrArg p e.symm)
        exact one_lt_card.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,rfl,xy⟩,eq.symm⟩,xu⟩,
          (y,x),mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _,eq.symm,sym _ _ xy⟩,rfl⟩,yu⟩,
          fun e => pxy (congrArg p (congrArg Prod.fst e))⟩
      rw [if_neg nt,add_zero]
      apply spare_bound sym bc cut pxy nt out _
        ((filter_subset _ _).trans sub) (fun i hi => diff i (mem_filter.mp hi).1)
      intro i hi
      have : t ∈ colorsTo p R c x i := (mem_filter.mp hi).2
      exact (mem_filter.mp this).2.2
    have sum := sum_le_sum (s:=univ) (fun t _ => byColor t)
    let E := (arcs R c (c x)).filter (fun e => e.1 ≠ u)
    have part : ∑ t, (spare R c x u t).card = E.card := by
      have fiber := sum_card_fiberwise_eq_card_filter E univ (fun e => c e.2)
      simp only [mem_univ,filter_true] at fiber
      rw [← fiber]
      apply sum_congr rfl
      intro i _
      congr 1
      ext e
      simp [spare,shade,E,and_left_comm,and_comm]
    simp only [sum_add_distrib,←total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,part,sum_ite_eq',mem_univ,if_true] at sum
    apply sum.trans
    let f (i : V) := (nb R i).image (fun j => (i,j))
    have incl : E ⊆ ((holds c (c x)).erase u).biUnion f := by
      rintro ⟨i,j⟩ h
      obtain ⟨h,ne⟩ := mem_filter.mp h
      obtain ⟨_,ci,ij⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ci⟩⟩,mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩,rfl⟩⟩
    rw [←card_erase_of_mem hu]
    exact (card_le_card incl).trans (card_biUnion_le_card_mul _ _ D
      (fun i _ => card_image_le.trans (deg i)))

  have guard_or_extra {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c) (pxy : p x ≠ p y)
      (cut : CutRule p R c x y) (bf : β ∈ free R c x) (_cz : c z = c x) :
      (∃ v, p v = p x ∧ c v = β ∧ R v z ∧ Single R c (c x) v z) ∨
      ∃ w v, c w = c x ∧ w ≠ z ∧ R w v ∧ p v = p x ∧ c v = β := by
    obtain ⟨v,pv,cv,w,vw,cw⟩ := endpoint bc pxy cut β bf
    by_cases wz : w = z
    · subst w
      by_cases one : Single R c (c x) v z
      · exact .inl ⟨v,pv,cv,vw,one⟩
      unfold Single at one
      push Not at one
      obtain ⟨i,vi,ci,iz⟩ := one
      exact .inr ⟨i,v,ci,iz,sym _ _ vi,pv,cv⟩
    exact .inr ⟨w,v,cw,wz,sym _ _ vw,pv,cv⟩

  have anchored_z {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y)
      (pxy : p x ≠ p y) (rule : Rule p R D x y) (rev : Rule p R D y x)
      (cz : c z = c x) (fx : β ∈ free R c x) (fy : β ∈ free R c y)
      (rep : 2 ≤ mult R c β z) (small : weight R c (c x) β ≤ 3) :
      D ≤ (colorsTo p R c x z).card := by
    rcases guard_or_extra sym bc pxy (rule c bc eq sole) fx cz with
      ⟨v,pv,cv,vz,one⟩|⟨w,v,cw,wz,wv,pv,cv⟩
    · exact anchor sym deg bc sole eq pxy rule pv (cv.symm ▸ fx) vz cz one
    have back := rev c bc eq.symm (fun i j ij e => (sole _ _ ij e).symm)
    rcases guard_or_extra sym bc pxy.symm back fy (cz.trans eq) with
      ⟨a,pa,ca,az,one⟩|⟨b,a,cb,bz,ba,pa,ca⟩
    · rw [← eq] at one
      exact anchor_right sym deg bc sole eq pxy rule rev pa (ca.symm ▸ fy) az cz one
    rw [weight_eq] at small
    let S := shade R c (c x) β
    let F := univ.filter fun j => R z j ∧ c j = β
    let H := F.image (fun j => (z,j))
    have his : H ⊆ S := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      obtain ⟨_,zj,cj⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cz,zj⟩,cj⟩
    have wh : (w,v) ∉ H := by simp [H,Ne.symm wz]
    have ab : (b,a) ∉ H := by simp [H,Ne.symm bz]
    have ws : (w,v) ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cw,wv⟩,cv⟩
    have bs : (b,a) ∈ S := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,cb.trans eq.symm,ba⟩,ca⟩
    have line : (w,v) ≠ (b,a) := fun e =>
      pxy (pv.symm.trans ((congrArg p (congrArg Prod.snd e)).trans pa))
    have le := card_le_card (insert_subset ws (insert_subset bs his))
    rw [card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro line wh),
      card_insert_of_notMem ab] at le
    have hh : H.card = mult R c β z :=
      card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    change S.card ≤ 3 at small
    omega

  have outsiders_weak {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)} {u : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (xy : R x y) (eq : c x = c y)
      (pxy : p x ≠ p y) (rule : Rule p R D x y) (rev : Rule p R D y x)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (fx : β ∈ free R c x) (fy : β ∈ free R c y)
      (rep : 2 ≤ mult R c β z) (n : (holds c (c x)).card = 5)
      (cu : c u = c x) (ux : p u ≠ p x) (uy : p u ≠ p y) (uz : p u ≠ p z) :
      (colorsTo p R c x u).card < D := by
    classical
    let A := holds c (c x)
    let h := fun i => (colorsTo p R c x i).card
    have cut := rule c bc eq sole
    have back := rev c bc eq.symm (fun i j ij e => (sole _ _ ij e).symm)
    have hu : u ∈ A := mem_filter.mpr ⟨mem_univ _,cu⟩
    by_contra! ge
    have one := deficit (β:=β) sym deg bc xy eq cut back pxy cz zx zy hz {u}
      (singleton_subset_iff.mpr hu) (by simp [ux,uy,uz])
    rw [card_singleton,n,sum_singleton] at one
    have op : (options p R c x β u).card + h u + 1 ≤ 2*D := by
      have e : c x ∉ colorsTo p R c x u := by simp [colorsTo]
      have lo := card_le_card (subset_insert β (insert (c x) (colorsTo p R c x u)))
      rw [card_insert_of_notMem e] at lo
      unfold options h
      rw [card_compl,Fintype.card_fin]
      have ub := card_le_univ (insert β (insert (c x) (colorsTo p R c x u)))
      rw [Fintype.card_fin] at ub
      omega
    change D ≤ h u at ge
    have zhigh := anchored_z sym deg bc sole eq pxy rule rev cz fx fy rep (by omega)
    have few : ({x,y,z,u} : Finset V).card ≤ 4 := by
      have := card_insert_le x ({y,z,u} : Finset V)
      have := card_insert_le y ({z,u} : Finset V)
      have := card_insert_le z ({u} : Finset V)
      have := card_singleton u
      omega
    obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y,z,u} : Finset V).card < A.card by rw [show A.card = 5 from n];omega)
    have cv := (mem_filter.mp hv).2
    simp only [mem_insert,mem_singleton,not_or] at out
    have vx : p v ≠ p x := fun e => out.1 (bc _ _ e cv)
    have vy : p v ≠ p y := fun e => out.2.1 (bc _ _ e (cv.trans eq))
    have vz : p v ≠ p z := fun e => out.2.2.1 (bc _ _ e (cv.trans cz.symm))
    have uv : u ≠ v := Ne.symm out.2.2.2
    have ext := reach_budget sym deg bc xy eq cut back pxy cz zx zy hz {u,v}
      (insert_subset hu (singleton_subset_iff.mpr hv)) (by simp [ux,uy,uz,vx,vy,vz])
    rw [n,sum_insert (by simp [uv]),sum_singleton] at ext
    have o : (colorsTo p R c x v).card = 0 := by
      unfold h at ge
      omega
    have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _,cz⟩
    have spareB := spare_budget sym deg bc xy eq cut pxy hv vx vy o {u,z}
      (insert_subset hu (singleton_subset_iff.mpr hzA)) (by simp [ux,uy,zx,zy])
    have nz : u ≠ z := fun e => uz (congrArg p e)
    rw [n,sum_insert (by simp [nz]),sum_singleton] at spareB
    unfold h at ge
    omega

  -- Interchange a color on off-components to remove incoming blockers together.
  have replace_all {c : V → Fin (2*D)} {x y : V} {v : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (sole : Sole R c x y) (eq : c x = c y) (pxy : p x ≠ p y) (rule : Rule p R D x y)
      (pv : p v = p x) (fv : c v ∈ free R c x)
      (ntv : c v ≠ t) (A : Set V) (ax : p x ∉ A) (ay : p y ∉ A)
      (au : ∀ j, R v j → c j = c x → p j ∈ A) (links : Links p R c (c x) t A) :
      t ∈ pal R c v := by
    classical
    let e := Equiv.swap (c x) t
    let d := fun i => if p i ∈ A then e (c i) else c i
    have dx : d x = c x := if_neg ax
    have dy : d y = c y := if_neg ay
    have dv : d v = c v := if_neg (show p v ∉ A by rwa [pv])
    have bd : Unique p d := by
      intro i j hp he
      apply bc i j hp
      by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hp,hj] using he)
      · simpa [d,hp,hj] using he
    have across (i j : V) (ij : R i j) (hi : p i ∈ A) (hj : p j ∉ A)
        (he : d i = d j) : c i = c j := by
      have ee : Equiv.swap (c x) t (c i) = c j := by simpa [d,e,hi,hj] using he
      by_cases ia : c i = c x
      · have jb : c j = t := by rw [← ee,ia,Equiv.swap_apply_left]
        exact (hj ((links _ _ ij ia jb).mp hi)).elim
      by_cases ib : c i = t
      · have ja : c j = c x := by rw [← ee,ib,Equiv.swap_apply_right]
        exact (hj ((links _ _ (sym _ _ ij) ja ib).mpr hi)).elim
      rwa [Equiv.swap_apply_of_ne_of_ne ia ib] at ee
    have sd : Sole R d x y := by
      intro i j ij he
      apply sole i j ij
      by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hi,hj] using he)
      · exact across i j ij hi hj he
      · exact (across j i (sym _ _ ij) hj hi he.symm).symm
      · simpa [d,hi,hj] using he
    obtain ⟨_,va,miss⟩ := mem_filter.mp fv
    have fd : c v ∈ free R d x := by
      refine mem_filter.mpr ⟨mem_univ _,by rw [dx]; exact va,?_⟩
      intro i xi he
      apply miss i xi
      by_cases hi : p i ∈ A
      · apply e.injective
        have ev : e (c v) = c v := Equiv.swap_apply_of_ne_of_ne va ntv
        rw [ev]
        simpa [d,hi] using he
      · simpa [d,hi] using he
    obtain ⟨w,pw,cw,j,wj,dj⟩ := endpoint bd pxy (rule d bd (dx.trans (eq.trans dy.symm)) sd) _ fd
    have wv := bd w v (pw.trans pv.symm) (cw.trans dv.symm)
    subst w
    rw [dx] at dj
    by_cases aj : p j ∈ A
    · have he : e (c j) = c x := by simpa [d,aj] using dj
      have ct : c j = t := e.injective (he.trans (Equiv.swap_apply_right _ _).symm)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,wj⟩,ct⟩
    · have cj : c j = c x := by simpa [d,aj] using dj
      exact (aj (au j wj cj)).elim

  have price {c : V → Fin (2*D)} {x y : V} {v : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y) (pxy : p x ≠ p y)
      (rule : Rule p R D x y) (pv : p v = p x) (fv : c v ∈ free R c x)
      (B : Finset V) (all : ∀ j, j ∈ B ↔ R v j ∧ c j = c x) :
      D + B.card ≤ (∑ i ∈ B, (colorsTo p R c x i).card) + 1 := by
    classical
    have cut := rule c bc eq sole
    obtain ⟨a,pa,ca,w,aw,cw⟩ := endpoint bc pxy cut _ fv
    have av := bc a v (pa.trans pv.symm) ca
    subst a
    have ca : c x ∈ pal R c v := mem_image.mpr
      ⟨w,mem_filter.mpr ⟨mem_univ _,aw⟩,cw⟩
    have sub : (pal R c v)ᶜ ⊆ B.biUnion (colorsTo p R c x) := by
      intro t ht
      have miss := mem_compl.mp ht
      have nt : t ≠ c x := fun e => miss (e.symm ▸ ca)
      apply mem_biUnion.mpr
      by_contra! none
      let A : Set V := {a | ¬hub p R c x t a}
      have ax : p x ∉ A := fun h => h (fun _ h' _ => h')
      have ay : p y ∉ A := fun h => h (hub_y sym cut t)
      have links : Links p R c (c x) t A := fun i j ij ci cj =>
        not_congr (links_hub p R c x t _ _ ij ci cj)
      have au (i : V) (vi : R v i) (ci : c i = c x) : p i ∈ A :=
        fun h => none i ((all i).mpr ⟨vi,ci⟩) (mem_filter.mpr ⟨mem_univ _,nt,h⟩)
      have ntv : c v ≠ t := fun e => ax (pv ▸ (links _ _ (sym _ _ aw) cw e).mp (au _ aw cw))
      exact miss (replace_all sym bc sole eq pxy rule pv fv ntv A ax ay au links)
    have le := (card_le_card sub).trans card_biUnion_le
    rw [card_compl,Fintype.card_fin] at le
    have incl : pal R c v ⊆ insert (c x) ((nb R v \ B).image c) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      by_cases h : i ∈ B
      · exact mem_insert.mpr (.inl ((all _).mp h).2)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,h⟩))
    have loc : B ⊆ nb R v := fun i hi => mem_filter.mpr ⟨mem_univ _,((all i).mp hi).1⟩
    have eff := (card_le_card incl).trans (card_insert_le _ _)
    have cap : ((nb R v \ B).image c).card ≤ (nb R v).card - B.card := by
      rw [← card_sdiff_of_subset loc]
      exact card_image_le
    have := card_le_card loc
    have := deg v
    omega

  -- With five holders, endpoint demands have witnesses inside the distinguished triple.
  have endpoint_three {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (xy : R x y) (eq : c x = c y)
      (sep : ∀ i j, R i j → p i ≠ p j)
      (rule : Rule p R D x y) (rev : Rule p R D y x)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (fx : β ∈ free R c x) (fy : β ∈ free R c y)
      (rep : 2 ≤ mult R c β z) (n : (holds c (c x)).card = 5)
      (t : Fin (2*D)) (ft : t ∈ free R c x) :
      ∃ v, p v = p x ∧ c v = t ∧ (R y v ∨ R z v) := by
    have pxy := sep _ _ xy
    have cut := rule c bc eq sole
    have back := rev c bc eq.symm (fun i j ij e => (sole _ _ ij e).symm)
    obtain ⟨v,pv,cv,w,vw,cw⟩ := endpoint bc pxy cut _ ft
    refine ⟨v,pv,cv,?_⟩
    by_contra none
    let B := univ.filter (fun j => R v j ∧ c j = c x)
    have all (j : V) : j ∈ B ↔ R v j ∧ c j = c x := by simp [B]
    have sub : B ⊆ holds c (c x) := fun i hi => mem_filter.mpr ⟨mem_univ _,((all _).mp hi).2⟩
    have diff (i : V) (hi : i ∈ B) : p i ≠ p x ∧ p i ≠ p y ∧ p i ≠ p z := by
      obtain ⟨vi,ci⟩ := (all _).mp hi
      have iv := sym _ _ vi
      refine ⟨fun h => sep _ _ iv (h.trans pv.symm),?_,?_⟩
      · intro e
        exact none (.inl ((bc i y e (ci.trans eq)) ▸ iv))
      · intro e
        exact none (.inr ((bc i z e (ci.trans cz.symm)) ▸ iv))
    have bound := reach_budget sym deg bc xy eq cut back pxy cz zx zy hz B sub diff
    rw [n] at bound
    have high := price sym deg bc sole eq pxy rule pv (cv.symm ▸ ft) B all
    have wm : w ∈ B := (all _).mpr ⟨vw,cw⟩
    have small : B.card ≤ 1 := by omega
    have only : B = {w} := eq_of_subset_of_card_le
      (fun j hj => mem_singleton.mpr (card_le_one.mp small _ hj _ wm))
      (by rw [card_singleton]; exact card_pos.mpr ⟨_,wm⟩)
    rw [only,card_singleton,sum_singleton] at high
    obtain ⟨wx,wy,wz⟩ := diff _ wm
    have low := outsiders_weak sym deg bc sole xy eq pxy rule rev cz zx zy hz fx fy rep n cw wx wy wz
    omega

  -- Exclude the equality configuration by paired exchanges on its four blocks.
  have five {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (hD : 2 ≤ D) (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (xy : R x y) (eq : c x = c y)
      (rule : Rule p R D x y) (rev : Rule p R D y x)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (bf : β ∈ free R c x)
      (repeatB : 2 ≤ (univ.filter fun j => R z j ∧ c j = β).card) :
      5 ≤ (holds c (c x)).card := by
    have pxy := sep _ _ xy
    have cut := rule c bc eq sole
    have back := rev c bc eq.symm (fun i j ij e => (sole _ _ ij e).symm)
    by_contra! lt
    obtain ⟨four,full,two⟩ := exact_budget deg hD (show (holds c (c x)).card ≤ 4 by omega)
      (shade_two sym xy eq pxy cut back cz zx zy hz)
    have few : ({x,y,z} : Finset V).card ≤ 3 := by
      have := card_insert_le x ({y,z} : Finset V)
      have := card_insert_le y ({z} : Finset V)
      have := card_singleton z
      omega
    obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y,z} : Finset V).card < (holds c (c x)).card by omega)
    have cu := (mem_filter.mp hu).2
    simp only [mem_insert,mem_singleton,not_or] at out
    have ux : p u ≠ p x := fun h => out.1 (bc _ _ h cu)
    have uy : p u ≠ p y := fun h => out.2.1 (bc _ _ h (cu.trans eq))
    have uz : p u ≠ p z := fun h => out.2.2 (bc _ _ h (cu.trans cz.symm))
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp repeatB
    have za : (z,a) ∈ shade R c (c x) β := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,cz,(mem_filter.mp ha).2.1⟩,(mem_filter.mp ha).2.2⟩
    have zb : (z,b) ∈ shade R c (c x) β := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,cz,(mem_filter.mp hb).2.1⟩,(mem_filter.mp hb).2.2⟩
    have beta_source (i j : V) (ci : c i = c x) (ij : R i j) (cj : c j = β) : i = z := by
      have m : (i,j) ∈ shade R c (c x) β :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci,ij⟩,cj⟩
      rw [only_two (two _) za zb (fun h => ab (congrArg Prod.snd h))] at m
      rcases mem_insert.mp m with h|h
      · exact congrArg Prod.fst h
      · exact congrArg Prod.fst (mem_singleton.mp h)
    obtain ⟨v,pv,cv,w,vw,cw⟩ := endpoint bc pxy cut β bf
    have single : Single R c (c x) v z := fun i vi ci => beta_source i v ci (sym _ _ vi) cv
    have zv : R z v := (single w vw cw) ▸ sym _ _ vw
    have structured (j : V) (uj : R u j) :
        p j = p z ∧ Links p R c (c x) (c j) {p z,p u} := by
      have ja : c j ≠ c x := by
        intro e
        rcases sole u j uj (cu.trans e.symm) with h|h
        · exact out.1 h.1
        · exact out.2.1 h.1
      have m : (u,j) ∈ shade R c (c x) (c j) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cu,uj⟩,rfl⟩
      have hy := endpoint_inc sym back pxy.symm (c j)
      rw [← eq] at hy
      obtain ⟨pj,l⟩ := shapes ux uy uz pxy zx zy m (two _) (endpoint_inc sym cut pxy _)
        hy (third_inc sym cz hz ja) (cross_rule sym cut _)
      exact ⟨pj,fun i k ik ci ck => l (i,k)
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci,ik⟩,ck⟩)⟩
    have inj : Set.InjOn c (nb R u) := by
      intro i hi j hj he
      exact bc _ _ ((structured i (mem_filter.mp hi).2).1.trans
        (structured j (mem_filter.mp hj).2).1.symm) he
    have sub : insert (c z) (pal R c u) ⊆ pal R c v := by
      intro t ht
      rcases mem_insert.mp ht with rfl|m
      · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,sym _ _ zv⟩,rfl⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      have uj := (mem_filter.mp hj).2
      have ne : c v ≠ c j := fun e => out.2.2 (beta_source _ _ cu uj (e.symm.trans cv))
      have fv : c v ∈ free R c x := cv.symm ▸ bf
      exact replace_color sym bc sole eq pxy rule pv fv single ne {p z,p u}
        (by simp [zx.symm,ux.symm]) (by simp [zy.symm,uy.symm]) (Or.inl rfl) (structured _ uj).2
    have outside : c z ∉ pal R c u := by
      intro ht
      obtain ⟨j,hj,e⟩ := mem_image.mp ht
      rcases sole u j (mem_filter.mp hj).2 (cu.trans (e.trans cz).symm) with h|h
      · exact out.1 h.1
      · exact out.2.1 h.1
    have h := (card_le_card sub).trans (show (pal R c v).card ≤ D from
      card_image_le.trans (deg v))
    have size : (pal R c u).card = D := (card_image_iff.mpr inj).trans (full u cu)
    rw [card_insert_of_notMem outside,size] at h
    omega

  -- In degree two the forced incidences give the four-color configuration.
  have two_five {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (two : D = 2) (sym : ∀ i j, R i j → R j i)
      (sep : ∀ i j, R i j → p i ≠ p j) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (sole : Sole R c x y) (xy : R x y) (eq : c x = c y)
      (cut : RuleAll p R D)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z) (fx : β ∈ free R c x) (fy : β ∈ free R c y)
      (rep : 2 ≤ mult R c β z) (n : (holds c (c x)).card = 5) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    have ax := endpoint_three sym deg bc sole xy eq sep (cut x y xy) (cut y x (sym _ _ xy))
      cz zx zy hz fx fy rep n
    have ay := endpoint_three sym deg bc (fun i j h e => (sole _ _ h e).symm)
      (sym _ _ xy) eq.symm sep (cut y x (sym _ _ xy)) (cut x y xy) (cz.trans eq)
      zy zx (by rwa [←eq]) fy fx rep (by rwa [←eq])
    obtain ⟨r,pr,cr,yr⟩ := ax β fx
    obtain ⟨s,ps,cs,xs⟩ := ay β fy
    have zr := yr.resolve_left (fun h => (mem_filter.mp fy).2.2 r h cr)
    have zs := xs.resolve_left (fun h => (mem_filter.mp fx).2.2 s h cs)
    have rs : r ≠ s := fun e => sep _ _ xy (pr.symm.trans ((congrArg p e).trans ps))
    have only (i : V) (zi : R z i) : c i = β := by
      rcases degree_two two deg zr zs rs zi with h|h
      · exact (congrArg c h).trans cr
      · exact (congrArg c h).trans cs
    obtain ⟨a,fa,na⟩ := exists_mem_notMem_of_card_lt_card
      (show ({β} : Finset (Fin (2*D))).card < (free R c x).card by
        rw [card_singleton]; exact two.ge.trans (end_size deg xy eq))
    obtain ⟨b,fb,nb'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({β} : Finset (Fin (2*D))).card < (free R c y).card by
        rw [card_singleton]; exact two.ge.trans (end_size deg (sym _ _ xy) eq.symm))
    obtain ⟨l,pl,ca,yl⟩ := ax a fa
    obtain ⟨m,pm,cb,xm⟩ := ay b fb
    subst a b
    have lb : c l ≠ β := fun e => na (mem_singleton.mpr e)
    have mb : c m ≠ β := fun e => nb' (mem_singleton.mpr e)
    have yl' := yl.resolve_right (fun h => lb (only _ h))
    have xm' := xm.resolve_right (fun h => mb (only _ h))
    exact repair4 two sym sep deg cut bc sole eq cz xy zx zy pl pm pr ps cr cs
      (mem_filter.mp fx).2.1 (mem_filter.mp fa).2.1
      (fun h => (mem_filter.mp fb).2.1 (h.trans eq)) lb mb ((mem_filter.mp fb).2.2 _ yl')
      yl' xm' zr zs n hz

  let live (p : V → V) (R : V → V → Prop) [DecidableRel R]
      (c : V → Fin (2*D)) (x : V) (t : Fin (2*D)) :=
    (shade R c (c x) t).filter (fun e => c e.2 ∈ insert (c x) (colorsTo p R c x e.1))

  -- Keep only edges in the component containing the endpoints.
  have flow_bound {c : V → Fin (2*D)} {x y : V} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (bc : Unique p c)
      (cut : CutRule p R c x y) (pxy : p x ≠ p y)
      (ne : t ≠ c x)
      (U : Finset V) (sub : U ⊆ holds c (c x))
      (diff : ∀ u ∈ U, p u ≠ p x ∧ p u ≠ p y )
      (reach : ∀ u ∈ U, hub p R c x t (p u)) :
      U.card + 1 ≤ (live p R c x t).card := by
    classical
    have ini : ∀ a ∈ ({p x} : Finset V), hub p R c x t a := by
      intro a ma
      rw [mem_singleton.mp ma]
      exact fun _ h _ => h
    obtain ⟨H,mem,grow⟩ := connected_count t {p x} (mem_singleton_self _) ini
      (by rw [card_singleton]; omega)
    have inj : Set.InjOn p U := by
      intro i hi j hj e
      exact bc _ _ e ((mem_filter.mp (sub hi)).2.trans (mem_filter.mp (sub hj)).2.symm)
    let W := insert (p x) (insert (p y) (U.image p))
    have add : W.card = U.card+2 := by
      have xout : p x ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).1 e
      have yout : p y ∉ U.image p := by
        intro h
        obtain ⟨i,hi,e⟩ := mem_image.mp h
        exact (diff i hi).2 e
      unfold W
      rw [card_insert_of_notMem (by simp [pxy,xout]),card_insert_of_notMem yout,
        card_image_iff.mpr inj]
    have sw : W ⊆ H := by
      apply insert_subset ((mem _).mpr (fun _ ax _ => ax))
      apply insert_subset ((mem _).mpr (hub_y sym cut _))
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem _).mpr (reach i hi)
    let E := shade R c (c x) t


    have low : inside p E H ⊆ live p R c x t := by
      intro e he
      obtain ⟨me,li,_⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨me,mem_insert_of_mem ?_⟩
      have cj : c e.2 = t := (mem_filter.mp me).2
      rw [cj]
      exact mem_filter.mpr ⟨mem_univ _,ne,(mem _).mp li⟩
    have hi := card_le_card low
    have mw := card_le_card sw
    change H.card ≤ (inside p E H).card + 1 at grow
    omega

  -- Some other holder has more retained neighbors than retained colors.
  have excess {c : V → Fin (2*D)} {x y : V}
      (sym : ∀ i j, R i j → R j i) (deg : ∀ i, (nb R i).card ≤ D)
      (bc : Unique p c) (xy : R x y) (eq : c x = c y) (cut : CutRule p R c x y)
      (pxy : p x ≠ p y) (sole : Sole R c x y) :
      ∃ u, c u = c x ∧ p u ≠ p x ∧ p u ≠ p y ∧ (colorsTo p R c x u).card <
        ((nb R u).filter fun j => c j ∈ colorsTo p R c x u).card := by
    classical
    let U := holds c (c x) \ {x,y}
    have sub : U ⊆ holds c (c x) := sdiff_subset
    have diff (u : V) (hu : u ∈ U) : p u ≠ p x ∧ p u ≠ p y := by
      have cu := (mem_filter.mp (sub hu)).2
      have out := (mem_sdiff.mp hu).2
      simp only [mem_insert,mem_singleton,not_or] at out
      exact ⟨fun h => out.1 (bc _ _ h cu),fun h => out.2 (bc _ _ h (cu.trans eq))⟩
    let C := fun u => colorsTo p R c x u
    let T := fun t => U.filter (fun u => t ∈ C u)
    have total : ∑ u ∈ U, (C u).card = ∑ t, (T t).card := by
      calc
        _ = ∑ u ∈ U, ∑ t, if t ∈ C u then 1 else 0 := by
          apply sum_congr rfl
          intro u _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [← sum_filter]
          simp [T]

    have byColor (t : Fin (2*D)) :
        (T t).card + 1 + (if t = c x then 1 else 0) ≤ (live p R c x t).card := by
      by_cases nt : t = c x
      · have st : T t = ∅ := by simp [T,C,colorsTo,nt]
        rw [st,card_empty,if_pos nt,nt]
        exact one_lt_card.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,rfl,xy⟩,eq.symm⟩,mem_insert.mpr (.inl eq.symm)⟩,
          (y,x),mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _,eq.symm,sym _ _ xy⟩,rfl⟩,mem_insert_self _ _⟩,
          fun e => pxy (congrArg p (congrArg Prod.fst e))⟩
      rw [if_neg nt,add_zero]
      apply flow_bound sym bc cut pxy nt _
        ((filter_subset _ _).trans sub) (fun i hi => diff i (mem_filter.mp hi).1)
      intro i hi
      have : t ∈ colorsTo p R c x i := (mem_filter.mp hi).2
      exact (mem_filter.mp this).2.2
    have sum := sum_le_sum (s:=univ) (fun t _ => byColor t)
    let E := (arcs R c (c x)).filter (fun e => c e.2 ∈ insert (c x) (C e.1))
    have part : ∑ t, (live p R c x t).card = E.card := by
      have fiber := sum_card_fiberwise_eq_card_filter E univ (fun e => c e.2)
      simp only [mem_univ,filter_true] at fiber
      rw [← fiber]
      apply sum_congr rfl
      intro i _
      congr 1
      ext e
      simp [live,shade,E,C,and_assoc,and_comm]
    simp only [sum_add_distrib,←total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,part,sum_ite_eq',mem_univ,if_true] at sum
    by_contra! no
    let O (i : V) := ((nb R i).filter (fun j => c j ∈ insert (c x) (C i))).image
      (fun j => (i,j))
    have cap (i : V) : (O i).card ≤ D :=
      card_image_le.trans ((card_le_card (filter_subset _ _)).trans (deg i))
    have ub : (U.biUnion O).card ≤ ∑ i ∈ U, (C i).card := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro i hi
      obtain ⟨ix,iy⟩ := diff i hi
      have ci := (mem_filter.mp (sub hi)).2
      apply card_image_le.trans
      refine (card_le_card ?_).trans (no i ci ix iy)
      intro j hj
      obtain ⟨jn,col⟩ := mem_filter.mp hj
      apply mem_filter.mpr
      refine ⟨jn,(mem_insert.mp col).resolve_left ?_⟩
      intro cj
      rcases sole _ _ (mem_filter.mp jn).2 (ci.trans cj.symm) with e|e
      · exact ix (congrArg p e.1)
      · exact iy (congrArg p e.1)
    have subE : E ⊆ O x ∪ (O y ∪ U.biUnion O) := by
      rintro ⟨i,j⟩ h
      obtain ⟨h,mem⟩ := mem_filter.mp h
      obtain ⟨_,ci,ij⟩ := mem_filter.mp h
      have li : (i,j) ∈ O i := mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,mem⟩,rfl⟩
      by_cases ix : i = x
      · subst i
        exact mem_union_left _ li
      apply mem_union_right
      by_cases iy : i = y
      · subst i
        exact mem_union_left _ li
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,ci⟩,by simp [ix,iy]⟩,li⟩)
    have := card_le_card subE
    have := card_union_le (O x) (O y ∪ U.biUnion O)
    have := card_union_le (O y) (U.biUnion O)
    have := cap x
    have := cap y
    omega

  -- Removing the retained colors still leaves at least D missing colors.
  have porous {c : V → Fin (2*D)} {x : V} {u : V}
      (deg : ∀ i, (nb R i).card ≤ D) (cu : c u = c x)
      (large : (colorsTo p R c x u).card <
        ((nb R u).filter fun j => c j ∈ colorsTo p R c x u).card) :
      D ≤ (free R c u \ colorsTo p R c x u).card := by
    classical
    let C := colorsTo p R c x u
    let H := (nb R u).filter fun j => c j ∈ C
    let T := (nb R u \ H).image c
    have h : C.card < H.card := large
    have sub : H ⊆ nb R u := filter_subset _ _
    have le : T.card ≤ (nb R u).card - H.card := by
      rw [← card_sdiff_of_subset sub]
      exact card_image_le
    have dom : (insert (c x) (C ∪ T))ᶜ ⊆ free R c u \ C := by
      intro t ht
      obtain ⟨ne,nh,nt⟩ : t ≠ c x ∧ t ∉ C ∧ t ∉ T := by
        simpa only [mem_compl,mem_insert,mem_union,not_or] using ht
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => ne (e.trans cu),?_⟩,nh⟩
      intro j uj cj
      have jn : j ∈ nb R u := mem_filter.mpr ⟨mem_univ _,uj⟩
      exact nt (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨jn,fun jh => nh (cj ▸ (mem_filter.mp jh).2)⟩,cj⟩)
    have cap := card_le_card dom
    rw [card_compl,Fintype.card_fin] at cap
    have := card_insert_le (c x) (C ∪ T)
    have := card_union_le C T
    have := card_le_card sub
    have := deg u
    change D ≤ (free R c u \ C).card
    omega

  let room (E : V × Fin (2*D) → V × Fin (2*D) → Prop) (a g : Fin (2*D))
      (P : V → Bool) (M : Finset V) (i : V) (t : Fin (2*D)) :=
    t ≠ a ∧ t ≠ g ∧ (∀ j, ¬ E (i,a) (j,t)) ∧
    (∀ j, E (i,t) (j,g) → P i = P j) ∧
    ∀ j ∉ M, E (i,t) (j,a) → P i ≠ P j

  let peel (E : V × Fin (2*D) → V × Fin (2*D) → Prop) (a g : Fin (2*D))
      (P : V → Bool) (M : Finset V) :=
    ∀ A : Finset V, A ⊆ M → A.Nonempty → ∃ i ∈ A, ∃ t, room E a g P M i t ∧
      ∀ j ∈ A, ∀ s, room E a g P M j s → E (i,t) (j,s) → P i ≠ P j

  -- Choose one row safe against all the remaining possibilities, then recurse.
  have peel_assign {E : V × Fin (2*D) → V × Fin (2*D) → Prop} {a g : Fin (2*D)} {P : V → Bool} {M : Finset V}
      (sym : ∀ i j, E i j → E j i) (hp : peel E a g P M)
      (A : Finset V) (sub : A ⊆ M) :
      ∃ f : V → Fin (2*D), (∀ i ∈ A, room E a g P M i (f i)) ∧
        ∀ i ∈ A, ∀ j ∈ A, E (i,f i) (j,f j) → P i ≠ P j := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases ha : A.Nonempty
      · obtain ⟨i,hi,t,ht,anti⟩ := hp A sub ha
        obtain ⟨f,allowed,good⟩ := ih (A.erase i) (erase_ssubset hi)
          ((erase_subset _ _).trans sub)
        let k := Function.update f i t
        have ki : k i = t := by simp [k]
        have ok (j : V) (hj : j ∈ A) : room E a g P M j (k j) := by
          by_cases ji : j = i
          · rwa [ji,ki]
          rw [show k j = f j from Function.update_of_ne ji _ _]
          exact allowed _ (mem_erase.mpr ⟨ji,hj⟩)
        refine ⟨k,ok,?_⟩
        intro r hr s hs e
        by_cases ri : r = i
        · subst r
          rw [ki] at e
          exact anti _ hs _ (ok _ hs) e
        by_cases si : s = i
        · subst s
          rw [ki] at e
          exact (anti _ hr _ (ok _ hr) (sym _ _ e)).symm
        rw [show k r = f r from Function.update_of_ne ri _ _,
          show k s = f s from Function.update_of_ne si _ _] at e
        exact good r (mem_erase.mpr ⟨ri,hr⟩) s (mem_erase.mpr ⟨si,hs⟩) e
      exact ⟨fun _ => a,fun i hi => (ha ⟨i,hi⟩).elim,fun i hi => (ha ⟨i,hi⟩).elim⟩

  let grid (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
      (u v : V × Fin (2*D)) :=
    ∃ i j, p i = u.1 ∧ c i = u.2 ∧ p j = v.1 ∧ c j = v.2 ∧ R i j

  have grid_sym (p : V → V) (c : V → Fin (2*D)) (sym : ∀ i j, R i j → R j i) :
      ∀ i j, grid p R c i j → grid p R c j i := by
    rintro _ _ ⟨u,v,pu,cu,pv,cv,r⟩
    exact ⟨v,u,pv,cv,pu,cu,sym _ _ r⟩

  -- Exchange the chosen rows before interchanging a and g on the selected side.
  have grid_switch {c : V → Fin (2*D)} {x y : V} {g : Fin (2*D)} {M : Finset V} {P : V → Bool}
      (sym : ∀ i j, R i j → R j i)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y)
      (ga : g ≠ c x) (skip : p x ∉ M ∨ p y ∉ M)
      (split : p x ∈ M ∨ p y ∈ M ∨ P (p x) ≠ P (p y))
      (safe : ∀ i ∉ M, ∀ j, grid p R c (i,c x) (j,g) → P i = P j)
      (hp : peel (grid p R c) (c x) g P M) :
      ∃ d : V → Fin (2*D), Unique p d ∧ ∀ i j, R i j → d i ≠ d j := by
    obtain ⟨f,ok,good⟩ := peel_assign (grid_sym p c sym) hp M (Subset.refl M)
    let e (i : V) := Equiv.swap (c x) (f i)
    let d := fun i => if p i ∈ M then e (p i) (c i) else c i
    let A := {i | P i = true}
    have side (i j : V) : (p i ∈ A ↔ p j ∈ A) ↔ P (p i) = P (p j) := by
      simp [A]
    have bd : Unique p d := by
      intro i j h he
      apply bc i j h
      by_cases m : p j ∈ M
      · exact (e (p j)).injective (by simpa [d,h,m] using he)
      · simpa [d,h,m] using he
    have old (i : V) (h : p i ∉ M) : d i = c i := if_neg h
    have fromA (i : V) (h : p i ∈ M) : d i = c x ↔ c i = f (p i) := by
      have pre : e (p i) (f (p i)) = c x := Equiv.swap_apply_right _ _
      simp only [d,if_pos h]
      exact ⟨fun k => (e (p i)).injective (k.trans pre.symm),fun k => k.symm ▸ pre⟩
    have moved (i : V) (h : p i ∈ M) (a : c i = c x) : d i = f (p i) := by
      simp [d,e,h,a]
    have fixed (i : V) (di : d i ≠ c x) (ci : c i ≠ c x) : d i = c i := by
      by_cases mi : p i ∈ M
      · have ne : c i ≠ f (p i) := fun k => di ((fromA _ mi).mpr k)
        simp [d,e,mi,Equiv.swap_apply_of_ne_of_ne ci ne]
      exact old _ mi
    have pa (i j : V) (ij : R i j) (ci : c i = c x) (cj : c j = c x) :
        (p i ∉ M ∨ p j ∉ M) ∧ (p i ∈ M ∨ p j ∈ M ∨ P (p i) ≠ P (p j)) := by
      rcases sole i j ij (ci.trans cj.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨skip,split⟩
      · exact ⟨skip.symm,split.elim (fun h => .inr (.inl h))
          (Or.imp_right (fun h => .inr h.symm))⟩
    have stays (i j : V) (ij : R i j) (dd : d i = d j) (di : d i ≠ c x) :
        c i ≠ c x := by
      intro ci
      have mi : p i ∈ M := Classical.byContradiction (fun ni => di ((old _ ni).trans ci))
      have dj : d j = f (p i) := dd.symm.trans (moved i mi ci)
      have nj : c j ≠ c x := by
        intro cj
        have mj := (pa _ _ ij ci cj).1.resolve_left (not_not.mpr mi)
        exact di (dd.trans ((old _ mj).trans cj))
      have cj := (fixed j (fun h => di (dd.trans h)) nj).symm.trans dj
      exact (ok _ mi).2.2.1 (p j) ⟨i,j,rfl,ci,rfl,cj,ij⟩
    have cross (i j : V) (ij : R i j) (di : d i = c x) (dj : d j = c x)
        (mi : p i ∈ M) : P (p i) ≠ P (p j) := by
      have ci := (fromA i mi).mp di
      by_cases mj : p j ∈ M
      · exact good _ mi _ mj ⟨i,j,rfl,ci,rfl,(fromA _ mj).mp dj,ij⟩
      exact (ok _ mi).2.2.2.2 _ mj ⟨i,j,rfl,ci,rfl,(old _ mj).symm.trans dj,ij⟩
    apply swap_side (α:=c x) (β:=g) sym bd A
    · intro i j ij dd
      have di : d i = c x := by
        by_contra ni
        have nj : d j ≠ c x := fun h => ni (dd.trans h)
        have ci := stays _ _ ij dd ni
        have cj := stays _ _ (sym _ _ ij) dd.symm nj
        rcases sole _ _ ij ((fixed _ ni ci).symm.trans (dd.trans (fixed _ nj cj))) with h|h
        · exact ci (congrArg c h.1)
        · exact ci ((congrArg c h.1).trans eq.symm)
      have dj := dd.symm.trans di
      refine ⟨di,mt (side _ _).mp ?_⟩
      by_cases mi : p i ∈ M
      · exact cross _ _ ij di dj mi
      by_cases mj : p j ∈ M
      · exact (cross _ _ (sym _ _ ij) dj di mj).symm
      exact ((pa _ _ ij ((old i mi).symm.trans di)
        ((old j mj).symm.trans dj)).2.resolve_left mi).resolve_left mj
    intro i j ij di dj
    have cj : c j = g := by
      by_cases mj : p j ∈ M
      · have ne : c j ≠ c x := fun h => (ok _ mj).2.1 ((moved j mj h).symm.trans dj)
        exact (fixed j (fun h => ga (dj.symm.trans h)) ne).symm.trans dj
      exact (old _ mj).symm.trans dj
    apply (side _ _).mpr
    by_cases mi : p i ∈ M
    · exact (ok _ mi).2.2.2.1 _ ⟨i,j,rfl,(fromA _ mi).mp di,rfl,cj,ij⟩
    exact safe _ mi _ ⟨i,j,rfl,(old _ mi).symm.trans di,rfl,cj,ij⟩

  have cell_eq {c : V → Fin (2*D)}
      (bc : Unique p c) (i j : V) (t : Fin (2*D)) :
      grid p R c (p i,c i) (j,t) ↔ ∃ v, p v = j ∧ c v = t ∧ R i v := by
    constructor
    · rintro ⟨w,v,pw,cw,pv,cv,h⟩
      exact ⟨v,pv,cv,(bc _ _ pw cw) ▸ h⟩
    · rintro ⟨v,pv,cv,h⟩
      exact ⟨i,v,rfl,rfl,pv,cv,h⟩

  -- A block and color determine at most one original vertex.
  have grid_capacity {c : V → Fin (2*D)}
      (bc : Unique p c) (deg : ∀ i, (nb R i).card ≤ D)
      [DecidableRel (grid p R c)] (a : V × Fin (2*D)) :
      (univ.filter (grid p R c a)).card ≤ D := by
    by_cases h : (univ.filter (grid p R c a)).Nonempty
    · obtain ⟨b,hb⟩ := h
      obtain ⟨i,j,pi,ci,_⟩ := (mem_filter.mp hb).2
      apply le_trans _ (deg i)
      apply card_le_card_of_surjOn (fun j => (p j,c j))
      rintro ⟨l,t⟩ hs
      obtain ⟨u,v,pu,cu,pv,cv,uv⟩ := (mem_filter.mp hs).2
      have ui := bc u i (pu.trans pi.symm) (cu.trans ci.symm)
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,ui ▸ uv⟩,Prod.ext pv cv⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

  have grid_count {c : V → Fin (2*D)} {x : V}
      (bc : Unique p c) [DecidableRel (grid p R c)]
      (active : ∀ i, c i = c x → awake R i) :
      (univ.filter fun i => (univ.filter (grid p R c (i,c x))).Nonempty).card =
        (holds c (c x)).card := by
    have inj : Set.InjOn p (holds c (c x)) :=
      fun i hi j hj eq => bc _ _ eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [← card_image_iff.mpr inj]
    congr 1
    ext k
    constructor
    · intro hk
      obtain ⟨j,hj⟩ := (mem_filter.mp hk).2
      obtain ⟨i,_,pi,ci,_⟩ := (mem_filter.mp hj).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ci⟩,pi⟩
    · intro hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      have ci := (mem_filter.mp hi).2
      obtain ⟨j,ij⟩ := active i ci
      exact mem_filter.mpr ⟨mem_univ _,(p j,c j),mem_filter.mpr
        ⟨mem_univ _,i,j,rfl,ci,rfl,rfl,ij⟩⟩

  have grid_double {c : V → Fin (2*D)} {x z : V} {β : Fin (2*D)}
      (bc : Unique p c) [DecidableRel (grid p R c)]
      (cz : c z = c x) {i j : V} (zi : R z i) (zj : R z j) (ci : c i = β)
      (cj : c j = β) (ne : i ≠ j) :
      2 ≤ (univ.filter (fun k => grid p R c (p z,c x) (k,β))).card :=
    one_lt_card.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,z,i,rfl,cz,rfl,ci,zi⟩,
      p j,mem_filter.mpr ⟨mem_univ _,z,j,rfl,cz,rfl,cj,zj⟩,
      fun e => ne (bc i j e (ci.trans cj.symm))⟩

  have grid_hit {c : V → Fin (2*D)} {x z : V}
      (ci : c z = c x) (hz : hit p R c (c x) z) :
      ∀ t, t ≠ c x → ∃ j, grid p R c (p z,c x) (j,t) ∨ grid p R c (p z,t) (j,c x) := by
    intro t ht
    by_cases ok : ∀ j, R z j → c j ≠ t
    · obtain ⟨v,pv,cv,w,vw,cw⟩ := hz t (mem_filter.mpr ⟨mem_univ _,by rwa [ci],ok⟩)
      exact ⟨p w,.inr ⟨v,w,pv,cv,rfl,cw,vw⟩⟩
    push Not at ok
    obtain ⟨j,zj,cj⟩ := ok
    exact ⟨p j,.inl ⟨z,j,rfl,ci,rfl,cj,zj⟩⟩
  -- Swap on a closed set missing the endpoints and apply the original minimum.
  have balance {c : V → Fin (2*D)} {x y : V} {β : Fin (2*D)} {t : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i)
      (bc : Unique p c) (sole : Sole R c x y) (eq : c x = c y) (ne : β ≠ c x)
      (hx : ∀ i, R x i → c i ≠ β) (hy : ∀ i, R y i → c i ≠ β)
      (opt : Opt p R c x y β) (tb : β ≠ t)
      (A : Set V) [DecidablePred (· ∈ A)] (ax : p x ∉ A) (ay : p y ∉ A)
      (links : Links p R c (c x) t A) :
      (∑ i : V, if p i ∈ A ∧ c i = c x then mult R c β i else 0) ≤
        (∑ i : V, if p i ∈ A ∧ c i = t then mult R c β i else 0) := by
    let e := Equiv.swap (c x) t
    let d := fun i => if p i ∈ A then e (c i) else c i
    have dx : d x = c x := if_neg ax
    have dy : d y = c y := if_neg ay
    have bd : Unique p d := by
      intro i j hp he
      apply bc i j hp
      by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hp,hj] using he)
      · simpa [d,hp,hj] using he
    have across (i j : V) (ij : R i j) (hi : p i ∈ A) (hj : p j ∉ A)
        (he : d i = d j) : c i = c j := by
      have ee : Equiv.swap (c x) t (c i) = c j := by simpa [d,e,hi,hj] using he
      by_cases ia : c i = c x
      · have jb : c j = t := by rw [← ee,ia,Equiv.swap_apply_left]
        exact (hj ((links _ _ ij ia jb).mp hi)).elim
      by_cases ib : c i = t
      · have ja : c j = c x := by rw [← ee,ib,Equiv.swap_apply_right]
        exact (hj ((links _ _ (sym _ _ ij) ja ib).mpr hi)).elim
      rwa [Equiv.swap_apply_of_ne_of_ne ia ib] at ee
    have sd : Sole R d x y := by
      intro i j ij he
      apply sole i j ij
      by_cases hi : p i ∈ A <;> by_cases hj : p j ∈ A
      · exact e.injective (by simpa [d,hi,hj] using he)
      · exact across i j ij hi hj he
      · exact (across j i (sym _ _ ij) hj hi he.symm).symm
      · simpa [d,hi,hj] using he


    have beta (i : V) : d i = β ↔ c i = β := by
      by_cases hi : p i ∈ A
      · have ee : e β = β := Equiv.swap_apply_of_ne_of_ne ne tb
        change (if _ then _ else _) = β ↔ _
        rw [if_pos hi]
        exact ⟨fun h => e.injective (h.trans ee.symm),fun h => (congrArg e h).trans ee⟩
      · simp [d,hi]
    have h := opt d bd (dx.trans (eq.trans dy.symm)) sd dx
      (fun i hi e => hx i hi ((beta i).mp e)) (fun i hi e => hy i hi ((beta i).mp e))
    let old := fun i => if p i ∉ A ∧ c i = c x then mult R c β i else 0
    have same (i : V) : mult R d β i = mult R c β i := by simp only [mult,beta]
    have sa : weight R c (c x) β = (∑ i, old i) +
        (∑ i : V, if p i ∈ A ∧ c i = c x then mult R c β i else 0) := by
      unfold weight
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : p i ∈ A <;> simp [old,h]
    have sb : weight R d (c x) β = (∑ i, old i) +
        (∑ i : V, if p i ∈ A ∧ c i = t then mult R c β i else 0) := by
      unfold weight
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [same]
      by_cases h : p i ∈ A
      · have et : e (c i) = c x ↔ c i = t := by
          have e' : e t = c x := Equiv.swap_apply_right _ _
          exact ⟨fun a => e.injective (a.trans e'.symm),fun a => (congrArg e a).trans e'⟩
        simp [old,d,h,et]
      · simp [old,d,h]
    rw [sa,sb] at h
    exact Nat.le_of_add_le_add_left h
  intro h1 h2 two sym deg sep all xy bc eq sole fx fy cz zx zy hz rep active best
  let E := grid p R c
  let A := univ.filter fun i => (univ.filter (E (i,c x))).Nonempty
  have size : A.card = (holds c (c x)).card := grid_count bc active
  have sy := grid_sym p c sym
  have se : ∀ i j, E i j → i.1 ≠ j.1 := by
    rintro i j ⟨l,m,pl,_,pm,_,lm⟩ e
    exact sep _ _ lm (pl.trans (e.trans pm.symm))
  have line : E (p x,c x) (p y,c x) := ⟨x,y,rfl,rfl,rfl,eq.symm,xy⟩
  have mono (i j : V) (t : Fin (2*D)) (e : E (i,t) (j,t)) :
      t = c x ∧ (i = p x ∧ j = p y ∨ i = p y ∧ j = p x) := by
    obtain ⟨l,m,pl,cl,pm,cm,lm⟩ := e
    rcases sole _ _ lm (cl.trans cm.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨cl.symm,.inl ⟨pl.symm,pm.symm⟩⟩
    · exact ⟨cm.symm,.inr ⟨pl.symm,pm.symm⟩⟩
  have miss (i : V) (ci : c i = c x) (f : β ∈ free R c i) (j : V) : ¬E (p i,c x) (j,β) := by
    rw [← ci]
    intro e
    obtain ⟨v,_,cv,iv⟩ := (cell_eq bc i j β).mp e
    exact (mem_filter.mp f).2.2 _ iv cv
  obtain ⟨l,hl,m,hm,lm⟩ := one_lt_card.mp rep
  have dbl := grid_double bc cz (mem_filter.mp hl).2.1 (mem_filter.mp hm).2.1
    (mem_filter.mp hl).2.2 (mem_filter.mp hm).2.2 lm
  have rule := all _ _ xy
  have rev := all _ _ (sym _ _ xy)
  have cut := rule c bc eq sole
  have back := rev c bc eq.symm (fun i j ij e => (sole _ _ ij e).symm)
  have pxy := sep _ _ xy
  have incd (i : V) (hi : i ∈ ({p x,p y,p z} : Finset V)) :
      ∀ t, t ≠ c x → ∃ j, E (i,c x) (j,t) ∨ E (i,t) (j,c x) := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact grid_hit rfl (endpoint bc pxy cut)
    · exact grid_hit eq.symm (by rw [eq];exact endpoint bc pxy.symm back)
    · exact grid_hit cz hz
  have rect (S : Set V) (sx : p x ∈ S) (sy' : p y ∉ S) :
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ r ∈ L, ∀ s, (s ∉ L ∨ s = c x) →
      ∃ i j, i ∈ S ∧ j ∉ S ∧ E (i,r) (j,s) := by
    obtain ⟨L,ha,hL⟩ := cut S sx sy'
    refine ⟨L,ha,?_⟩
    intro r hr s hs
    obtain ⟨i,j,si,sj,ij,ci,cj⟩ := hL _ hr _ hs
    exact ⟨p i,p j,si,sj,i,j,rfl,ci,rfl,cj,ij⟩
  obtain ⟨u,cu,_,_,large⟩ := excess sym deg bc xy eq cut pxy sole
  obtain ⟨w,uw⟩ := active _ cu
  have awakeU : ∃ j t, E (p u,c x) (j,t) := ⟨p w,c w,u,w,rfl,cu,rfl,rfl,uw⟩
  have spareU : ∃ Q : Finset (Fin (2*D)), D ≤ Q.card ∧ ∀ t ∈ Q, t ≠ c x ∧
      (∀ j, ¬ E (p u,c x) (j,t)) ∧ ∃ S : Set V, p u ∈ S ∧ p x ∉ S ∧ p y ∉ S ∧
      ∀ i j, E (i,c x) (j,t) → (i ∈ S ↔ j ∈ S) := by
    refine ⟨_,porous deg cu large,?_⟩
    intro t mt
    obtain ⟨ft,out⟩ := mem_sdiff.mp mt
    have nt := (mem_filter.mp ft).2.1
    have na : t ≠ c x := fun h => nt (h.trans cu.symm)
    refine ⟨na,?_,{j | ¬hub p R c x t j},fun h =>
      out (mem_filter.mpr ⟨mem_univ _,na,h⟩),fun h => h (fun _ a _ => a),
      fun h => h (hub_y sym cut t),?_⟩
    · intro j
      rw [← cu]
      intro e
      obtain ⟨i,_,ci,ui⟩ := (cell_eq bc _ _ _).mp e
      exact (mem_filter.mp ft).2.2 _ ui ci
    · rintro i j ⟨a,b,pa,ca,pb,cb,ab⟩
      change p a = i at pa
      change p b = j at pb
      rw [← pa,← pb]
      exact not_congr (links_hub p R c x t _ _ ab ca cb)
  -- Transfer each weighted sum to the block by color incidence relation.
  have projected (S : Finset V) (r : Fin (2*D)) :
      (∑ i ∈ S, (univ.filter fun j => E (i,r) (j,β)).card) =
      ∑ i : V, if p i ∈ S ∧ c i = r then mult R c β i else 0 := by
    let F (i : V) := univ.filter fun j => E (i,r) (j,β)
    let T := univ.filter fun i => p i ∈ S ∧ c i = r
    have inj : Set.InjOn p T := by
      intro i hi j hj e
      exact bc _ _ e ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm)
    have sub : T.image p ⊆ S := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hv).2.1
    have quiet (i : V) (_ : i ∈ S) (out : i ∉ T.image p) : (F i).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨v,w,pv,cv,_⟩ := (mem_filter.mp hj).2
      change p v = i at pv
      exact out (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by rw [pv];assumption,cv⟩,pv⟩)
    rw [← sum_filter]
    change (∑ i ∈ S, (F i).card) = ∑ i ∈ T, mult R c β i
    rw [← sum_subset sub quiet, sum_image inj]
    apply sum_congr rfl
    intro i hi
    let T' := univ.filter fun j => R i j ∧ c j = β
    have inj' : Set.InjOn p T' := fun j hj k hk e =>
      bc _ _ e ((mem_filter.mp hj).2.2.trans (mem_filter.mp hk).2.2.symm)
    have ci : c i = r := (mem_filter.mp hi).2.2
    have fe : F (p i) = T'.image p := by
      ext j
      constructor
      · intro hj
        have h : grid p R c (p i,c i) (j,β) := by rw [ci];exact (mem_filter.mp hj).2
        obtain ⟨v,pv,cv,iv⟩ := (cell_eq bc _ _ _).mp h
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,iv,cv⟩,pv⟩
      intro hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      obtain ⟨_,iv,cv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_univ _,i,v,rfl,ci,rfl,cv,iv⟩
    rw [fe,card_image_iff.mpr inj']
  have budget (t : Fin (2*D)) (tb : t ≠ β) (S : Finset V) (nx : p x ∉ S) (ny : p y ∉ S)
      (cl : ∀ i j, E (i,c x) (j,t) → (i ∈ S ↔ j ∈ S)) :
      (∑ i ∈ S, (univ.filter fun j => E (i,c x) (j,β)).card) ≤
        ∑ i ∈ S, (univ.filter fun j => E (i,t) (j,β)).card := by
    rw [projected,projected]
    exact balance sym bc sole eq (mem_filter.mp fx).2.1 (mem_filter.mp fx).2.2
      (mem_filter.mp fy).2.2 best tb.symm (↑S : Set V) nx ny
      (fun i j ij ci cj => cl _ _ ⟨i,j,rfl,ci,rfl,cj,ij⟩)
  by_cases n : 6 ≤ A.card
  · obtain ⟨g,ga,P,M,skip,part,safe,choose⟩ := h2 V D two E (p x) (p y) (p z) (p u)
      (c x) β sy se (grid_capacity bc deg) line mono zx zy (mem_filter.mp fx).2.1
      (miss _ rfl fx) (miss _ eq.symm fy) dbl incd rect awakeU n spareU budget
    exact grid_switch sym bc sole eq ga skip part safe choose
  have few := five two sym sep deg bc sole xy eq rule rev cz zx zy hz fx rep
  have fiveA : A.card = 5 := by omega
  have fiveC := size.symm.trans fiveA
  by_cases h : D = 2
  · exact two_five h sym sep deg bc sole xy eq all cz zx zy hz fx fy rep fiveC
  have left (t : Fin (2*D)) (nt : t ≠ c x) (none : ∀ j, ¬ E (p x,c x) (j,t)) :
      E (p y,c x) (p x,t) ∨ E (p z,c x) (p x,t) := by
    have ft : t ∈ free R c x := mem_filter.mpr ⟨mem_univ _,nt,fun i xi ci =>
      none (p i) ⟨x,i,rfl,rfl,rfl,ci,xi⟩⟩
    obtain ⟨v,pv,cv,yv|zv⟩ := endpoint_three sym deg bc sole xy eq sep rule rev cz zx zy hz fx fy rep fiveC t ft
    · exact .inl ⟨y,v,rfl,eq.symm,pv,cv,yv⟩
    · exact .inr ⟨z,v,rfl,cz,pv,cv,zv⟩
  have right (t : Fin (2*D)) (nt : t ≠ c x) (none : ∀ j, ¬ E (p y,c x) (j,t)) :
      E (p x,c x) (p y,t) ∨ E (p z,c x) (p y,t) := by
    have ft : t ∈ free R c y := mem_filter.mpr ⟨mem_univ _,fun e => nt (e.trans eq.symm),
      fun i yi ci => none (p i) ⟨y,i,rfl,eq.symm,rfl,ci,yi⟩⟩
    obtain ⟨v,pv,cv,xv|zv⟩ := endpoint_three sym deg bc
      (fun i j ij e => (sole _ _ ij e).symm) (sym _ _ xy) eq.symm sep rev rule (cz.trans eq)
      zy zx (by rwa [←eq]) fy fx rep (by rwa [←eq]) t ft
    · exact .inl ⟨x,v,rfl,rfl,pv,cv,xv⟩
    · exact .inr ⟨z,v,rfl,cz,pv,cv,zv⟩
  obtain ⟨g,ga,P,M,_,skip,part,safe,choose⟩ := h1 V D (by omega) E (p x) (p y) (p z) (p u)
    (c x) β sy se (grid_capacity bc deg) line mono zx zy (mem_filter.mp fx).2.1
    (miss _ rfl fx) (miss _ eq.symm fy) dbl incd rect awakeU fiveA left right spareU
  exact grid_switch sym bc sole eq ga skip part safe choose

-- Split off isolated vertices, carry the cut and minimum properties across, then fill back.
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R4_H1_R1.H1 := by
  classical
  intro h1 h2 V instV eqV D two p R dr N B E size sym sep deg _allEdges all x y xy _wide
    c ec β ne hx hy minimal z cz zx zy M F rep _many _replace hz
  let free (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (i : V) :=
    univ.filter fun t => t ≠ c i ∧ ∀ w, R i w → c w ≠ t

  let Unique (p : V → V) (c : V → Fin (2*D)) :=
    ∀ i j, p i = p j → c i = c j → i = j

  let Sole (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

  let hit (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α : Fin (2*D)) (i : V) :=
    ∀ t ∈ free R c i, ∃ v, p v = p i ∧ c v = t ∧ ∃ w, R v w ∧ c w = α

  let CutRule (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D)) (x y : V) :=
    ∀ A : Set V, p x ∈ A → p y ∉ A →
      ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ ∀ a ∈ L, ∀ b, (b ∉ L ∨ b = c x) →
        ∃ i j, p i ∈ A ∧ p j ∉ A ∧ R i j ∧ c i = a ∧ c j = b

  let Rule (p : V → V) (R : V → V → Prop) (_bound : ℕ) (x y : V) :=
    ∀ d : V → Fin (2*D), Unique p d → d x = d y → Sole R d x y → CutRule p R d x y

  let RuleAll (p : V → V) (R : V → V → Prop) (_bound : ℕ) :=
    ∀ i j, R i j → Rule p R D i j

  let awake (R : V → V → Prop) (i : V) := ∃ j, R i j

  let mult (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (β : Fin (2*D)) (i : V) := (univ.filter (fun j => R i j ∧ c j = β)).card

  let weight (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D)) (α β : Fin (2*D)) :=
    ∑ i, if c i = α then mult R c β i else 0

  let Opt (p : V → V) (R : V → V → Prop) [DecidableRel R] (c : V → Fin (2*D))
      (x y : V) (β : Fin (2*D)) :=
    ∀ d : V → Fin (2*D), Unique p d → d x = d y → Sole R d x y →
      d x = c x → (∀ i, R x i → d i ≠ β) → (∀ i, R y i → d i ≠ β) →
        weight R c (c x) β ≤ weight R d (c x) β
  have split_idle (p : V → V) (R : V → V → Prop) :
      ∃ q : V → V, (∀ i j, awake R i → awake R j → (q i = q j ↔ p i = p j)) ∧
      ∀ i j, q i = q j → i = j ∨ (awake R i ∧ awake R j) := by
    classical
    let rep (k : V) := if h : ∃ i, awake R i ∧ p i = k then h.choose else k
    have good (i : V) (hi : awake R i) : awake R (rep (p i)) ∧ p (rep (p i)) = p i := by
      have h : ∃ j, awake R j ∧ p j = p i := ⟨i,hi,rfl⟩
      simp only [rep,dif_pos h]
      exact h.choose_spec
    let q (i : V) := if awake R i then rep (p i) else i
    have awake_q (i : V) : awake R (q i) ↔ awake R i := by
      by_cases hi : awake R i
      · exact iff_of_true (by simpa only [q,if_pos hi] using (good _ hi).1) hi
      · simp [q,hi]
    refine ⟨q,?_,?_⟩
    · intro i j hi hj
      simp only [q,if_pos hi,if_pos hj]
      exact ⟨fun e => (good _ hi).2.symm.trans ((congrArg p e).trans (good _ hj).2),congrArg rep⟩
    intro i j e
    have h : awake R i ↔ awake R j := by rw [← awake_q i,e,awake_q j]
    by_cases hi : awake R i
    · exact .inr ⟨hi,h.mp hi⟩
    · exact .inl (by simpa [q,hi,mt h.mpr hi] using e)

  have awake_rule {q : V → V} (sym : ∀ i j, R i j → R j i)
      (size : ∀ a, (univ.filter fun i => p i = a).card ≤ 2*D)
      (same : ∀ i j, awake R i → awake R j → (q i = q j ↔ p i = p j))
      (all : RuleAll p R D) :
      RuleAll q R D ∧ (∀ d : V → Fin (2*D), Unique q d → (∀ i j, R i j → d i ≠ d j) →
        ∃ f : V → Fin (2*D), Unique p f ∧ ∀ i j, R i j → f i ≠ f j) := by
    classical
    have lift (d : V → Fin (2*D)) (bd : Unique q d) :
        ∃ f : V → Fin (2*D), Unique p f ∧ ∀ i, awake R i → f i = d i := by
      let S := univ.filter (awake R)
      obtain ⟨f,bf,fr⟩ := fill_back size d S (fun i hi j hj e =>
        bd i j ((same i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr e))
      exact ⟨f,bf,fun i hi => fr _ (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
    constructor
    · intro x y xy d bd eq sole A ax ay
      obtain ⟨f,bf,fr⟩ := lift d bd
      have sf : Sole R f x y := fun i j ij e => sole _ _ ij
        ((fr _ ⟨j,ij⟩).symm.trans (e.trans (fr _ ⟨i,sym _ _ ij⟩)))
      have xx : awake R x := ⟨_,xy⟩
      have yy : awake R y := ⟨_,sym _ _ xy⟩
      let B : Set V := {k | ∃ i, awake R i ∧ p i = k ∧ q i ∈ A}
      have mem (i : V) (hi : awake R i) : p i ∈ B ↔ q i ∈ A := by
        constructor
        · rintro ⟨j,hj,e,a⟩
          exact (same _ _ hj hi).mpr e ▸ a
        exact fun a => ⟨i,hi,rfl,a⟩
      obtain ⟨T,ht,hh⟩ := all x y xy f bf ((fr _ xx).trans (eq.trans (fr _ yy).symm))
        sf B ((mem _ xx).mpr ax) (mt (mem _ yy).mp ay)
      rw [fr x xx] at ht hh
      refine ⟨T,ht,?_⟩
      intro a ha b hb
      obtain ⟨i,j,ai,aj,ij,fi,fj⟩ := hh _ ha _ hb
      have li : awake R i := ⟨j,ij⟩
      have lj : awake R j := ⟨i,sym _ _ ij⟩
      exact ⟨i,j,(mem _ li).mp ai,mt (mem _ lj).mpr aj,ij,
        (fr _ li).symm.trans fi,(fr _ lj).symm.trans fj⟩
    intro d bd gd
    obtain ⟨f,bf,fr⟩ := lift d bd
    refine ⟨f,bf,?_⟩
    intro i j ij
    rw [fr i ⟨j,ij⟩,fr j ⟨i,sym _ _ ij⟩]
    exact gd _ _ ij

  have restrict_active {c : V → Fin (2*D)} {x y z : V} {β : Fin (2*D)}
      (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
      (size : ∀ a, (univ.filter fun i => p i = a).card ≤ 2*D)
      (all : RuleAll p R D) (xy : R x y) (bc : Unique p c) (eq : c x = c y)
      (sole : Sole R c x y) (fx : β ∈ free R c x) (fy : β ∈ free R c y)
      (cz : c z = c x) (zx : p z ≠ p x) (zy : p z ≠ p y)
      (hz : hit p R c (c x) z)
      (rep : 2 ≤ (univ.filter fun j => R z j ∧ c j = β).card)
      (opt : Opt p R c x y β)
      (result : ∀ (q : V → V) (d : V → Fin (2*D)), (∀ i j, R i j → q i ≠ q j) →
        RuleAll q R D → Unique q d → d x = d y → Sole R d x y →
        β ∈ free R d x → β ∈ free R d y → d z = d x → q z ≠ q x → q z ≠ q y →
        hit q R d (d x) z → 2 ≤ (univ.filter fun j => R z j ∧ d j = β).card →
        (∀ i, d i = d x → awake R i) → Opt q R d x y β →
        ∃ f : V → Fin (2*D), Unique q f ∧ ∀ i j, R i j → f i ≠ f j) :
      ∃ f : V → Fin (2*D), Unique p f ∧ ∀ i j, R i j → f i ≠ f j := by
    classical
    obtain ⟨q,same,dist⟩ := split_idle p R
    obtain ⟨qall,back⟩ := awake_rule sym size same all
    let d := fun i => if awake R i then c i else β
    have keep (i : V) (hi : awake R i) : d i = c i := if_pos hi
    have ax : awake R x := ⟨y,xy⟩
    have ay : awake R y := ⟨x,sym _ _ xy⟩
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) rep)
    have az : awake R z := ⟨j,(mem_filter.mp hj).2.1⟩
    have sq (i j : V) (ij : R i j) : q i ≠ q j :=
      mt (same _ _ ⟨j,ij⟩ ⟨i,sym _ _ ij⟩).mp (sep _ _ ij)
    have bd : Unique q d := by
      intro i j h e
      rcases dist _ _ h with ij|⟨ai,aj⟩
      · exact ij
      rw [keep i ai,keep j aj] at e
      exact bc _ _ ((same i j ai aj).mp h) e
    have sd : Sole R d x y := fun i j ij e => sole _ _ ij
      ((keep i ⟨j,ij⟩).symm.trans (e.trans (keep j ⟨i,sym _ _ ij⟩)))
    have fr (i : V) (hi : awake R i) : free R d i = free R c i := by
      ext t
      simp only [free,mem_filter,mem_univ,true_and,keep _ hi]
      exact and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun ij =>
        by rw [keep j ⟨i,sym _ _ ij⟩]
    have good : hit q R d (d x) z := by
      intro t ht
      rw [fr z az] at ht
      obtain ⟨v,pv,cv,w,vw,cw⟩ := hz _ ht
      have av : awake R v := ⟨w,vw⟩
      exact ⟨v,(same _ _ av az).mpr pv,(keep _ av).trans cv,w,vw,
        (keep _ ⟨v,sym _ _ vw⟩).trans (cw.trans (keep _ ax).symm)⟩
    have rep' : 2 ≤ (univ.filter fun j => R z j ∧ d j = β).card := by
      apply rep.trans
      apply card_le_card
      intro i hi
      obtain ⟨_,zi,ci⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,zi,(keep _ ⟨_,sym _ _ zi⟩).trans ci⟩
    have live (i : V) (di : d i = d x) : awake R i := by
      by_contra h
      exact (mem_filter.mp fx).2.1 ((show d i = β from if_neg h).symm.trans
        (di.trans (keep _ ax)))
    have sameWeight (e f : V → Fin (2*D)) (w : Fin (2*D))
        (ef : ∀ i, awake R i → e i = f i) : weight R e w β = weight R f w β := by
      apply sum_congr rfl
      intro i _
      have mm : mult R e β i = mult R f β i := by
        unfold mult
        congr 1
        ext j
        simp only [mem_filter,mem_univ,true_and]
        exact and_congr_right fun ij => by rw [ef _ ⟨i,sym _ _ ij⟩]
      by_cases ai : awake R i
      · rw [ef _ ai,mm]
      have nil : mult R f β i = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        exact fun j m => ai ⟨j,(mem_filter.mp m).2.1⟩
      simp only [mm,nil,ite_self]
    have od : Opt q R d x y β := by
      intro e be ee es ex bx by'
      obtain ⟨f,bf,hf⟩ := fill_back size e (univ.filter (awake R)) (fun i hi j hj h =>
        be _ _ ((same _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr h))
      have fe (i : V) (hi : awake R i) : f i = e i := hf _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      have fs : Sole R f x y := fun i j ij h =>
        es _ _ ij ((fe _ ⟨j,ij⟩).symm.trans (h.trans (fe _ ⟨i,sym _ _ ij⟩)))
      rw [keep _ ax,sameWeight d c _ keep,← sameWeight f e _ fe]
      exact opt f bf ((fe _ ax).trans (ee.trans (fe _ ay).symm)) fs
        ((fe _ ax).trans (ex.trans (keep _ ax))) (fun i xi hi =>
          bx _ xi ((fe _ ⟨_,sym _ _ xi⟩).symm.trans hi))
        (fun i yi hi => by' _ yi ((fe _ ⟨_,sym _ _ yi⟩).symm.trans hi))
    obtain ⟨f,bf,gf⟩ := result q d sq qall bd
      ((keep _ ax).trans (eq.trans (keep _ ay).symm)) sd (by rwa [fr _ ax]) (by rwa [fr _ ay])
      ((keep _ az).trans (cz.trans (keep _ ax).symm)) (mt (same _ _ az ax).mp zx)
      (mt (same _ _ az ay).mp zy) good rep' live od
    exact back f bf gf
  have rule : RuleAll p R D := fun i j e d bd ed sd => all i j e d ⟨bd,ed,sd⟩
  have fx : β ∈ free R c x := mem_filter.mpr ⟨mem_univ _,ne,hx⟩
  have fy : β ∈ free R c y := mem_filter.mpr ⟨mem_univ _,fun h => ne (h.trans ec.2.1.symm),hy⟩
  have hit_z : hit p R c (c x) z := by
    intro t ht
    apply hz t
    simpa only [free,F,mem_filter,cz] using ht
  have best : Opt p R c x y β := fun d bd ed sd dx bx by' =>
    minimal d ⟨bd,ed,sd⟩ dx bx by'
  apply restrict_active sym sep size rule xy ec.1 ec.2.1 ec.2.2 fx fy cz zx zy hit_z rep best
  intro q d sq qall bd eq sole fx' fy' cz' zx' zy' hz' rep' active od
  exact residual h1 h2 two sym deg sq qall xy bd eq sole fx' fy' cz' zx' zy' hz' rep' active od

end OMA.R_opg_strong_colorability_R4_H1_R1_H1_R1
