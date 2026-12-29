import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Caterpillar theorem of He, Mani, Nie, Tung and Wei, arXiv:2512.11222.
-- We give a direct finite counting argument with a degree-weighted second moment.

namespace OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1

open scoped Classical
open Finset
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private def arc {U : Type} (G : Digraph U) (b : Bool) (x y : U) : Prop :=
  if b then G.Adj x y else G.Adj y x

private noncomputable def nbr (G : Digraph W) (b : Bool) (x : W) :=
  univ.filter (arc G b x)

private noncomputable def deg (G : Digraph W) (b : Bool) (x : W) :=
  (nbr G b x).card

omit [Fintype W] [DecidableEq W] in
private lemma arc_rev (G : Digraph W) (b : Bool) (x y : W) :
    arc G (!b) x y ↔ arc G b y x := by cases b <;> simp [arc]

private lemma amgm (G : Digraph W) (hg : G.IsTournament) (b : Bool) (x : W) :
    4 * deg G b x * deg G (!b) x ≤ Fintype.card W ^ 2 := by
  have hd : Disjoint (nbr G b x) (nbr G (!b) x) := by
    rw [disjoint_left]
    intro y hy hy'
    have h := (mem_filter.mp hy).2
    have h' := (arc_rev G b x y).mp (mem_filter.mp hy').2
    by_cases e : x = y
    · subst y
      cases b <;> exact hg.1 x h
    cases b
    · exact (hg.2 x y e).mp h' h
    · exact (hg.2 x y e).mp h h'
  have le : deg G b x + deg G (!b) x ≤ Fintype.card W := by
    unfold deg
    rw [← card_union_of_disjoint hd]
    exact card_le_univ _
  refine le_trans ?_ (Nat.pow_le_pow_left le 2)
  zify
  nlinarith [sq_nonneg ((deg G b x : ℤ) - deg G (!b) x)]

private lemma reindex (G : Digraph W) (b : Bool) (f : W → ℕ) :
    (∑ x, ∑ y ∈ nbr G (!b) x, f y) = ∑ y, deg G b y * f y := by
  simp only [nbr, sum_filter, arc_rev, deg, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  exact sum_comm

private lemma total (G : Digraph W) (hg : G.IsTournament) (b : Bool) :
    2 * (∑ x, deg G b x) ≤ Fintype.card W ^ 2 := by
  have he : (∑ x, deg G (!b) x) = ∑ x, deg G b x := by
    simpa [deg] using reindex G b (fun _ => 1)
  rw [two_mul, ← congrArg (fun z => z + ∑ x, deg G b x) he, ← sum_add_distrib]
  calc
    _ ≤ ∑ _x : W, Fintype.card W := by
      apply sum_le_sum
      intro x _
      have hd : Disjoint (nbr G (!b) x) (nbr G b x) := by
        rw [disjoint_left]
        intro y hy hy'
        have h := (mem_filter.mp hy').2
        have h' := (arc_rev G b x y).mp (mem_filter.mp hy).2
        by_cases e : x = y
        · subst y
          cases b <;> exact hg.1 x h
        cases b
        · exact (hg.2 x y e).mp h' h
        · exact (hg.2 x y e).mp h h'
      unfold deg
      rw [← card_union_of_disjoint hd]
      exact card_le_univ _
    _ = _ := by simp [sq]

private noncomputable def moment (G : Digraph W) (b : Bool) (f : W → ℕ) :=
  ∑ x, deg G b x * f x ^ 2

private lemma advance (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f g : W → ℕ)
    (h : ∀ x, g x ≤ ∑ y ∈ nbr G (!b) x, f y) :
    4 * moment G b g ≤ Fintype.card W ^ 2 * moment G b f := by
  unfold moment
  rw [← reindex G b (fun x => f x ^ 2), mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  have hc : (∑ y ∈ nbr G (!b) x, f y)^2 ≤
      deg G (!b) x * ∑ y ∈ nbr G (!b) x, f y ^ 2 := by
    simpa [deg] using (sq_sum_le_card_mul_sum_sq (s := nbr G (!b) x) (f := f))
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (h x) 2).trans hc)) ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (amgm G hg b x)

private lemma stay (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f g : W → ℕ)
    (h : ∀ x, g x ≤ deg G b x * f x) :
    4 * moment G (!b) g ≤ Fintype.card W ^ 2 * moment G b f := by
  unfold moment
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h x) 2)) ?_
  rw [show 4 * deg G (!b) x * (deg G b x * f x)^2 =
    4 * deg G b x * deg G (!b) x * (deg G b x * f x ^ 2) by ring]
  exact Nat.mul_le_mul_right _ (amgm G hg b x)

private lemma finish_bound (G : Digraph W) (hg : G.IsTournament) (b : Bool) (f : W → ℕ) :
    2 * (∑ y, deg G b y * f y)^2 ≤ Fintype.card W ^ 2 * moment G b f := by
  have h : (∑ y, deg G b y * f y)^2 ≤ (∑ y, deg G b y) * moment G b f :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := deg G b) (g := fun y => deg G b y * f y ^ 2)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun y _ => le_of_eq (by ring))
  refine le_trans (Nat.mul_le_mul_left 2 h) ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (total G hg b)

private abbrev AtRoot (D : Digraph V) (G : Digraph W) (r : V) (x : W) :=
  {f : D →g G // f r = x}

private noncomputable def loadAt (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (r : V) (x : W) := Fintype.card (AtRoot D G r x)

private lemma load_sum (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj]
    [DecidableRel G.Adj] (r : V) :
    D.homCount G = ∑ x, loadAt D G r x := by
  unfold Digraph.homCount loadAt AtRoot
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv (fun f : D →g G => f r))).symm.trans
    Fintype.card_sigma

private abbrev Rest {U : Type} (a : U) := ({a}ᶜ : Set U)

omit [Fintype V] in
private lemma extend (T : SimpleGraph V) (a c : V) (ha : T.Adj a c)
    (B : Digraph (Rest a)) (hb : B.IsOrientation (T.induce (Rest a))) (b : Bool) :
    ∃ D : Digraph V, D.IsOrientation T ∧ arc D b c a ∧
      ∀ i j, B.Adj i j → D.Adj i.val j.val := by
  let D : Digraph V := ⟨fun x y =>
    if hx : x ≠ a then
      if hy : y ≠ a then B.Adj ⟨x, hx⟩ ⟨y, hy⟩ else b = true ∧ T.Adj x y
    else b = false ∧ T.Adj x y⟩
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    dsimp [D] at h
    split at h
    · split at h
      · exact hb.1 _ _ h
      · exact h.2
    · exact h.2
  · intro x y hxy
    by_cases hx : x ≠ a
    · by_cases hy : y ≠ a
      · simpa [D, hx, hy] using hb.2 ⟨x,hx⟩ ⟨y,hy⟩ hxy
      · cases b <;> simp [D, hx, hy, hxy, hxy.symm]
    · have hy : y ≠ a := by rw [not_ne_iff.mp hx] at hxy; exact hxy.ne.symm
      cases b <;> simp [D, hx, hy, hxy, hxy.symm]
  · cases b <;> simp [arc, D, ha.ne.symm, ha, ha.symm]
  · intro i j h
    have hi : i.val ≠ a := i.property
    have hj : j.val ≠ a := j.property
    simpa [D, hi, hj] using h

private lemma leaf_counts {a : V} (c : Rest a) (D : Digraph V) (B : Digraph (Rest a))
    (G : Digraph W) [DecidableRel D.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
    (b : Bool) (ha : arc D b c.val a) (hs : ∀ i j, B.Adj i j → D.Adj i.val j.val) :
    (∀ x, loadAt D G a x ≤ ∑ y ∈ nbr G (!b) x, loadAt B G c y) ∧
    (∀ y, loadAt D G c.val y ≤ deg G b y * loadAt B G c y) := by
  let res (f : D →g G) : B →g G := ⟨fun i => f i.val, fun {i j} h => f.map_adj' (hs i j h)⟩
  have ar (f : D →g G) : arc G b (f c.val) (f a) := by
    cases b <;> exact f.map_adj' ha
  have uniq {f g : D →g G} (h : res f = res g) (e : f a = g a) : f = g := by
    have ef : f.toFun = g.toFun := by
      funext i
      by_cases hi : i = a
      · subst i; exact e
      · exact congrArg (fun k : B →g G => k ⟨i,hi⟩) h
    cases f; cases g; congr
  constructor
  · intro x
    let enc (f : AtRoot D G a x) : Σ y : ↥(nbr G (!b) x), AtRoot B G c y.val :=
      ⟨⟨f.val c.val, mem_filter.mpr ⟨mem_univ _, (arc_rev G b x _).mpr ((congrArg (arc G b (f.val c.val)) f.property).mp (ar f.val))⟩⟩,
       ⟨res f.val, rfl⟩⟩
    have inj : Function.Injective enc := by
      intro f g h
      exact Subtype.ext (uniq (congrArg (fun z : Σ y : ↥(nbr G (!b) x), AtRoot B G c y.val =>
        z.2.val) h) (f.property.trans g.property.symm))
    have le := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_sigma] at le
    rw [← Finset.sum_attach (nbr G (!b) x) (loadAt B G c)]
    rw [Finset.univ_eq_attach] at le
    exact le
  · intro y
    let enc (f : AtRoot D G c.val y) : ↥(nbr G b y) × AtRoot B G c y :=
      (⟨f.val a, mem_filter.mpr ⟨mem_univ _, (congrArg (fun z => arc G b z (f.val a)) f.property).mp (ar f.val)⟩⟩, ⟨res f.val, f.property⟩)
    have inj : Function.Injective enc := by
      intro f g h
      exact Subtype.ext (uniq (congrArg (fun z : ↥(nbr G b y) × AtRoot B G c y => z.2.val) h)
        (congrArg (fun z : ↥(nbr G b y) × AtRoot B G c y => z.1.val) h))
    simpa only [loadAt, deg, Fintype.card_prod, Fintype.card_coe] using
      Fintype.card_le_of_injective enc inj

private def Live {U : Type} (T : SimpleGraph U) (v : U) : Prop :=
  ∃ x y, T.Adj v x ∧ T.Adj v y ∧ x ≠ y

private def Thin {U : Type} (T : SimpleGraph U) (r : U) : Prop :=
  (∀ x y, T.Adj r x → T.Adj r y → Live T x → Live T y → x = y) ∧
  (∀ z a b c, T.Adj z a → T.Adj z b → T.Adj z c →
    (Live T a ∨ a = r) → (Live T b ∨ b = r) → (Live T c ∨ c = r) →
      a = b ∨ a = c ∨ b = c)

private lemma live_up {U : Type} {T : SimpleGraph U} {l : U} {v : Rest l}
    (h : Live (T.induce (Rest l)) v) : Live T v.val := by
  obtain ⟨x,y,hx,hy,ne⟩ := h
  exact ⟨x.val,y.val,hx,hy,fun e => ne (Subtype.ext e)⟩

private lemma thin_stay {U : Type} {T : SimpleGraph U} {l r : U} (h : Thin T r)
    (hr : r ≠ l) : Thin (T.induce (Rest l)) ⟨r,hr⟩ := by
  constructor
  · exact fun x y hx hy lx ly => Subtype.ext (h.1 _ _ hx hy (live_up lx) (live_up ly))
  · intro z a b c ha hb hc la lb lc
    have lift (x : Rest l) (e : Live (T.induce (Rest l)) x ∨ x = ⟨r,hr⟩) :
        Live T x.val ∨ x.val = r := e.imp live_up (congrArg Subtype.val)
    exact (h.2 _ _ _ _ ha hb hc (lift _ la) (lift _ lb) (lift _ lc)).imp
      Subtype.ext (Or.imp Subtype.ext Subtype.ext)

private lemma thin_move {U : Type} {T : SimpleGraph U} {r : U} (h : Thin T r)
    (u : Rest r) (hu : T.Adj r u.val) : Thin (T.induce (Rest r)) u := by
  constructor
  · intro x y hx hy lx ly
    rcases h.2 u.val x.val y.val r hx hy hu.symm (.inl (live_up lx))
        (.inl (live_up ly)) (.inr rfl) with e|e|e
    · exact Subtype.ext e
    · exact (x.property e).elim
    · exact (y.property e).elim
  · intro z a b c ha hb hc la lb lc
    have lift (x : Rest r) (hx : T.Adj z.val x.val)
        (e : Live (T.induce (Rest r)) x ∨ x = u) : Live T x.val ∨ x.val = r := by
      left
      rcases e with e|rfl
      · exact live_up e
      · exact ⟨z.val,r,hx.symm,hu.symm,z.property⟩
    exact (h.2 _ _ _ _ ha hb hc (lift _ ha la) (lift _ hb lb) (lift _ hc lc)).imp
      Subtype.ext (Or.imp Subtype.ext Subtype.ext)

private lemma delete_leaf {T : SimpleGraph V} [DecidableRel T.Adj] (ht : T.IsTree)
    {a c : V} (ha : T.Adj a c) (hl : ¬ Live T a) :
    (T.induce (Rest a)).IsTree ∧ Fintype.card (Rest a) + 1 = Fintype.card V := by
  have dv : T.degree a = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    ⟨c, ha, fun x hx => by by_contra h; exact hl ⟨x,c,hx,ha,h⟩⟩
  refine ⟨⟨ht.connected.induce_compl_singleton_of_degree_eq_one dv, ht.isAcyclic.induce _⟩, ?_⟩
  have hc : Fintype.card (Rest a) = Fintype.card V - Fintype.card ({a} : Set V) :=
    Fintype.card_compl_set _
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  have ho : Fintype.card ({a} : Set V) = 1 := by simp
  omega

private lemma choose_leaf (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    [Nontrivial V] (h : ∀ z a b c, T.Adj z a → T.Adj z b → T.Adj z c →
      Live T a → Live T b → Live T c → a = b ∨ a = c ∨ b = c) :
    ∃ l r : V, T.Adj l r ∧ ¬ Live T l ∧ Thin T r := by
  let S : Set V := {x | Live T x}
  by_cases hn : Nonempty S
  · have hh : (T.induce S).IsTree := by
      refine SimpleGraph.IsTree.mk (SimpleGraph.Connected.mk (ht.connected.preconnected.induce_of_degree_eq_one ?_)) (ht.isAcyclic.induce _)
      intro v hv x hx y hy
      by_contra ne
      exact hv ⟨x,y,hx,hy,ne⟩
    obtain ⟨r,hr⟩ : ∃ r : S, ∀ x y : S, (T.induce S).Adj r x →
        (T.induce S).Adj r y → x = y := by
      by_cases nt : Nontrivial S
      · obtain ⟨r,hr⟩ := hh.exists_vert_degree_one_of_nontrivial
        obtain ⟨u,_,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hr
        exact ⟨r,fun x y hx hy => (hu x hx).trans (hu y hy).symm⟩
      · rw [not_nontrivial_iff_subsingleton] at nt
        exact ⟨hn.some,fun x y _ _ => Subsingleton.elim _ _⟩
    have one : ∀ x y, T.Adj r.val x → T.Adj r.val y → Live T x → Live T y → x = y :=
      fun x y hx hy lx ly => congrArg Subtype.val (hr ⟨x,lx⟩ ⟨y,ly⟩ hx hy)
    have lr : Live T r.val := r.property
    have th : Thin T r.val := by
      refine ⟨one, ?_⟩
      intro z a b c ha hb hc la lb lc
      have lift (x) (e : Live T x ∨ x = r.val) : Live T x := e.elim id (fun eq => eq.symm ▸ lr)
      exact h z a b c ha hb hc (lift _ la) (lift _ lb) (lift _ lc)
    obtain ⟨x,y,hx,hy,ne⟩ := lr
    by_cases lx : Live T x
    · exact ⟨y,r.val,hy.symm,fun ly => ne (one x y hx hy lx ly),th⟩
    · exact ⟨x,r.val,hx.symm,lx,th⟩
  · have dead (v : V) : ¬ Live T v := fun e => hn ⟨⟨v,e⟩⟩
    obtain ⟨v⟩ := ht.connected.nonempty
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    exact ⟨u,v,hu.symm,dead u,fun x _ _ _ e => (dead x e).elim,
      fun _ a b _ _ _ _ ea eb _ => Or.inl ((ea.resolve_left (dead a)).trans
        (eb.resolve_left (dead b)).symm)⟩

-- The same sign is used for the new edge and for the old degree weight.
-- Moving the root keeps the sign. Adding a side leaf switches it.
private def Rooted {U : Type} [Fintype U] [DecidableEq U] (T : SimpleGraph U)
    (r : U) (n : ℕ) : Prop :=
  ∃ (B : Digraph U) (b : Bool), B.IsOrientation T ∧
    ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj],
      G.IsTournament → 2 * 4^n * moment G b (loadAt B G r) ≤ (Fintype.card W ^ (n+1))^2

private lemma step_arith {n m x y : ℕ} (h : 2 * 4^n * x ≤ (m ^ (n+1))^2)
    (h' : 4*y ≤ m^2*x) : 2 * 4^(n+1) * y ≤ (m ^ (n+1+1))^2 := by
  calc
    _ = 2 * 4^n * (4*y) := by rw [pow_succ]; ring
    _ ≤ 2 * 4^n * (m^2*x) := Nat.mul_le_mul_left _ h'
    _ = m^2 * (2 * 4^n * x) := by ring
    _ ≤ m^2 * (m ^ (n+1))^2 := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ m (n+1)]; ring

private lemma rooted_step (T : SimpleGraph V) {a : V} (c : Rest a) (ha : T.Adj a c.val)
    {n : ℕ} (h : Rooted (T.induce (Rest a)) c n) :
    Rooted T a (n+1) ∧ Rooted T c.val (n+1) := by
  obtain ⟨B,b,hB,hgood⟩ := h
  obtain ⟨D,hd,harc,hs⟩ := extend T a c.val ha B hB b
  constructor
  · refine ⟨D,b,hd,?_⟩
    intro W _ _ G _ hg
    exact step_arith (hgood G hg)
      (advance G hg b _ _ (leaf_counts c D B G b harc hs).1)
  · refine ⟨D,!b,hd,?_⟩
    intro W _ _ G _ hg
    exact step_arith (hgood G hg)
      (stay G hg b _ _ (leaf_counts c D B G b harc hs).2)

omit [Fintype V] [DecidableEq V] in
private lemma small_orient (T : SimpleGraph V) [Subsingleton V] :
    (⟨fun _ _ => False⟩ : Digraph V).IsOrientation T := by
  exact ⟨fun _ _ h => h.elim, fun x y h => (h.ne (Subsingleton.elim x y)).elim⟩

private lemma rooted (n : ℕ) : ∀ {U : Type} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (r : U), Fintype.card U = n+1 →
    T.IsTree → Thin T r → Rooted T r n := by
  induction n with
  | zero =>
    intro U _ _ T _ r hc _ _
    have sub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let D : Digraph U := ⟨fun _ _ => False⟩
    refine ⟨D,true,small_orient T,?_⟩
    intro W _ _ G _ hg
    have hle (x : W) : loadAt D G r x ≤ 1 := by
      apply Fintype.card_le_one_iff_subsingleton.mpr
      constructor
      intro f g
      apply Subtype.ext
      have e : f.val.toFun = g.val.toFun := by
        funext y
        rw [Subsingleton.elim y r]
        exact f.property.trans g.property.symm
      revert e; generalize f.val = p; generalize g.val = q; cases p; cases q; intro e; congr
    simp only [pow_zero, mul_one, Nat.zero_add, pow_one]
    refine le_trans (Nat.mul_le_mul_left 2 ?_) (total G hg true)
    apply sum_le_sum
    intro i _
    have hi := Nat.mul_le_mul_left (deg G true i) (Nat.pow_le_pow_left (hle i) 2)
    rw [one_pow, mul_one] at hi
    exact hi
  | succ n ih =>
    intro U _ _ T _ r hc ht h
    have nt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases e : ∃ l, T.Adj r l ∧ ¬ Live T l
    · obtain ⟨l,hl,dead⟩ := e
      obtain ⟨ht',hc'⟩ := delete_leaf ht hl.symm dead
      have hh := ih (T.induce (Rest l)) ⟨r,hl.ne⟩ (by omega) ht' (thin_stay h hl.ne)
      exact (rooted_step T ⟨r,hl.ne⟩ hl.symm hh).2
    · have live (x : U) (hx : T.Adj r x) : Live T x :=
        by by_contra hn; exact e ⟨x,hx,hn⟩
      have dead : ¬ Live T r := by
        rintro ⟨x,y,hx,hy,ne⟩
        exact ne (h.1 x y hx hy (live x hx) (live y hy))
      obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial r
      obtain ⟨ht',hc'⟩ := delete_leaf ht hu dead
      let v : Rest r := ⟨u,hu.ne.symm⟩
      have hh := ih (T.induce (Rest r)) v (by omega) ht' (thin_move h v hu)
      exact (rooted_step T v hu hh).1

private lemma final_arith {n m x y : ℕ} (h : 2 * 4^n * x ≤ (m ^ (n+1))^2)
    (h' : 2*y^2 ≤ m^2*x) : 2^(n+1) * y ≤ m ^ (n+1+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = 2 * 4^n * (2*y^2) := by
      rw [mul_pow, ← pow_mul, mul_comm (n+1), pow_mul, pow_succ (2^2)]
      ring
    _ ≤ 2 * 4^n * (m^2*x) := Nat.mul_le_mul_left _ h'
    _ = m^2 * (2 * 4^n * x) := by ring
    _ ≤ m^2 * (m ^ (n+1))^2 := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ m (n+1)]; ring

private lemma close_spine (T : SimpleGraph V) {a : V} (c : Rest a) (ha : T.Adj a c.val)
    {n : ℕ} (h : Rooted (T.induce (Rest a)) c n) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj],
      G.IsTournament → 2^(n+1) * D.homCount G ≤ Fintype.card W ^ (n+1+1) := by
  obtain ⟨B,b,hB,hgood⟩ := h
  obtain ⟨D,hd,harc,hs⟩ := extend T a c.val ha B hB b
  refine ⟨D,hd,?_⟩
  intro W _ _ G _ hg
  have le : D.homCount G ≤ ∑ y, deg G b y * loadAt B G c y := by
    rw [load_sum D G c.val]
    exact sum_le_sum (fun y _ => (leaf_counts c D B G b harc hs).2 y)
  exact final_arith (hgood G hg) ((Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left le 2)).trans (finish_bound G hg b _))

end OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1

open OMA.P_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ T _ ht hsize h
  have nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hsize
  obtain ⟨l,r,hl,dead,th⟩ := choose_leaf T ht h
  obtain ⟨ht',hc⟩ := delete_leaf ht hl dead
  let c : Rest l := ⟨r,hl.ne.symm⟩
  let n := Fintype.card V - 2
  have hn : Fintype.card (Rest l) = n + 1 := by unfold n; omega
  have herr : T.edgeFinset.card = n + 1 := by have := ht.card_edgeFinset; omega
  have hv : Fintype.card V = n + 1 + 1 := by omega
  have hr := rooted n (T.induce (Rest l)) c hn ht' (thin_stay th hl.ne.symm)
  obtain ⟨D,hd,hb⟩ := close_spine T c hl hr
  refine ⟨D,hd,?_⟩
  intro W _ _ _ G _ hg
  rw [herr,hv]
  exact hb G hg
