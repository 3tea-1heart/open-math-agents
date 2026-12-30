import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# Removing repeated rooted branches in tournament density bounds

Attach two copies of the same rooted tree at one vertex of a smaller tree.
Give the copies identical internal orientations and direct the joining edges
oppositely. For each image of the attachment vertex the two allowed classes
of branch maps are disjoint. Their product costs a factor of at most one
quarter, independently of the size or shape of the branch.

A second operation joins two copies by a single edge between their roots.
Exchanging the copies gives the factor of one half. Strong induction removes
both operations before separating the remaining trees by maximum degree.
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R3

open scoped Classical
open Finset Sum

variable {A B V W : Type}

private def forkRel (P : A → A → Prop) (Q : B → B → Prop) (a : A) (b : B) :
    A ⊕ B ⊕ B → A ⊕ B ⊕ B → Prop
  | inl x, inl y => P x y
  | inr (inl x), inr (inl y) => Q x y
  | inr (inr x), inr (inr y) => Q x y
  | inl x, inr (inl y) => x = a ∧ y = b
  | inr (inr x), inl y => x = b ∧ y = a
  | _, _ => False

private def joinRel (Q : B → B → Prop) (b : B) : B ⊕ B → B ⊕ B → Prop
  | inl x, inl y => Q x y
  | inr x, inr y => Q x y
  | inl x, inr y => x = b ∧ y = b
  | _, _ => False

/-- The two branches have identical rooted type. The remaining tree includes
the common attachment vertex. -/
private def HasPair (T : SimpleGraph V) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (K : SimpleGraph A) (L : SimpleGraph B)
    (a : A) (b : B) (e : (A ⊕ B ⊕ B) ≃ V), K.IsTree ∧ L.IsTree ∧
    ∀ x y, T.Adj (e x) (e y) ↔
      forkRel K.Adj L.Adj a b x y ∨ forkRel K.Adj L.Adj a b y x

/-- The edge between the two roots separates identical rooted halves. -/
private def HasHalves (T : SimpleGraph V) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (L : SimpleGraph B) (b : B) (e : (B ⊕ B) ≃ V),
    L.IsTree ∧ ∀ x y, T.Adj (e x) (e y) ↔ joinRel L.Adj b x y ∨ joinRel L.Adj b y x

private lemma hom_ext {D : Digraph V} {G : Digraph W} (f g : D →g G)
    (h : ∀ x, f x = g x) : f = g := by
  have he : f.toFun = g.toFun := funext h
  cases f
  cases g
  congr

private lemma one_way {G : Digraph W} (hg : G.IsTournament) {x y : W}
    (h : G.Adj x y) : ¬ G.Adj y x :=
  (hg.2 x y (fun he => hg.1 y (he ▸ h))).mp h

private lemma quarter [Fintype B] (p q : B → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → ¬ q x) :
    4 * (Fintype.card {x // p x} * Fintype.card {x // q x}) ≤ Fintype.card B ^ 2 := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hd : Disjoint (univ.filter p) (univ.filter q) :=
    disjoint_left.mpr fun x hx hy => h x (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hs := card_le_univ (univ.filter p ∪ univ.filter q)
  rw [card_union_of_disjoint hd] at hs
  refine le_trans ?_ (Nat.pow_le_pow_left hs 2)
  zify
  nlinarith [sq_nonneg (((univ.filter p).card : ℤ) - (univ.filter q).card)]

private lemma count_fork [Fintype A] [Fintype B] [Fintype V] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (X : Digraph A) (Y : Digraph B) (D : Digraph V) (G : Digraph W)
    [DecidableRel X.Adj] [DecidableRel Y.Adj] [DecidableRel D.Adj] [DecidableRel G.Adj]
    (a : A) (b : B) (e : (A ⊕ B ⊕ B) ≃ V)
    (hd : ∀ x y, D.Adj (e x) (e y) ↔ forkRel X.Adj Y.Adj a b x y)
    (hg : G.IsTournament) :
    4 * D.homCount G ≤ X.homCount G * Y.homCount G ^ 2 := by
  let core (f : D →g G) : X →g G :=
    ⟨fun i => f (e (inl i)), fun {i j} h => f.map_adj' ((hd (inl i) (inl j)).mpr h)⟩
  let left (f : D →g G) : Y →g G :=
    ⟨fun i => f (e (inr (inl i))), fun {i j} h =>
      f.map_adj' ((hd (inr (inl i)) (inr (inl j))).mpr h)⟩
  let right (f : D →g G) : Y →g G :=
    ⟨fun i => f (e (inr (inr i))), fun {i j} h =>
      f.map_adj' ((hd (inr (inr i)) (inr (inr j))).mpr h)⟩
  let F (k : X →g G) :=
    {u : Y →g G // G.Adj (k a) (u b)} × {v : Y →g G // G.Adj (v b) (k a)}
  let enc (f : D →g G) : Σ k : X →g G, F k :=
    ⟨core f, ⟨left f, f.map_adj' ((hd (inl a) (inr (inl b))).mpr ⟨rfl, rfl⟩)⟩,
      ⟨right f, f.map_adj' ((hd (inr (inr b)) (inl a)).mpr ⟨rfl, rfl⟩)⟩⟩
  have hi : Function.Injective enc := by
    intro f g h
    refine hom_ext f g fun x => ?_
    obtain ⟨i, rfl⟩ := e.surjective x
    rcases i with i | (i | i)
    · exact congrArg (fun z : Σ k : X →g G, F k => z.1 i) h
    · exact congrArg (fun z : Σ k : X →g G, F k => z.2.1.val i) h
    · exact congrArg (fun z : Σ k : X →g G, F k => z.2.2.val i) h
  calc
    _ ≤ 4 * Fintype.card (Σ k : X →g G, F k) :=
      Nat.mul_le_mul_left 4 (Fintype.card_le_of_injective enc hi)
    _ = ∑ k : X →g G, 4 * Fintype.card (F k) := by rw [Fintype.card_sigma, mul_sum]
    _ ≤ ∑ _k : X →g G, Y.homCount G ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      unfold F
      rw [Fintype.card_prod]
      exact quarter (fun u : Y →g G => G.Adj (k a) (u b))
        (fun v : Y →g G => G.Adj (v b) (k a)) (fun _ => one_way hg)
    _ = _ := by simp [Digraph.homCount]

private lemma count_join [Fintype B] [Fintype V] [Fintype W] [DecidableEq B] [DecidableEq V]
    (Y : Digraph B) (D : Digraph V) (G : Digraph W)
    [DecidableRel Y.Adj] [DecidableRel D.Adj] [DecidableRel G.Adj]
    (b : B) (e : (B ⊕ B) ≃ V)
    (hd : ∀ x y, D.Adj (e x) (e y) ↔ joinRel Y.Adj b x y)
    (hg : G.IsTournament) : 2 * D.homCount G ≤ Y.homCount G ^ 2 := by
  let l (f : D →g G) : Y →g G :=
    ⟨fun i => f (e (inl i)), fun {i j} h => f.map_adj' ((hd (inl i) (inl j)).mpr h)⟩
  let r (f : D →g G) : Y →g G :=
    ⟨fun i => f (e (inr i)), fun {i j} h => f.map_adj' ((hd (inr i) (inr j)).mpr h)⟩
  have arc (f : D →g G) : G.Adj (l f b) (r f b) :=
    f.map_adj' ((hd (inl b) (inr b)).mpr ⟨rfl, rfl⟩)
  have unique (f g : D →g G) (hl : l f = l g) (hr : r f = r g) : f = g := by
    refine hom_ext f g fun x => ?_
    obtain ⟨i, rfl⟩ := e.surjective x
    cases i with
    | inl i => exact congrArg (fun u : Y →g G => u i) hl
    | inr i => exact congrArg (fun u : Y →g G => u i) hr
  have diff (f g : D →g G) (hl : l f = r g) (hr : r f = l g) : False := by
    have h := arc f
    rw [hl, hr] at h
    exact one_way hg (arc g) h
  let enc : Bool × (D →g G) → (Y →g G) × (Y →g G)
    | (false, f) => (l f, r f)
    | (true, f) => (r f, l f)
  have hi : Function.Injective enc := by
    rintro ⟨s, f⟩ ⟨t, g⟩ h
    cases s <;> cases t <;> simp only [enc, Prod.mk.injEq] at h
    · rw [unique f g h.1 h.2]
    · exact (diff f g h.1 h.2).elim
    · exact (diff f g h.2 h.1).elim
    · rw [unique f g h.2 h.1]
  simpa [Fintype.card_prod, Digraph.homCount, sq] using Fintype.card_le_of_injective enc hi

private lemma compatible {K : SimpleGraph A} {X : Digraph A} (hx : X.IsOrientation K)
    (x y : A) : (X.Adj x y → ¬ X.Adj y x) ∧
      (K.Adj x y ∨ K.Adj y x ↔ X.Adj x y ∨ X.Adj y x) := by
  refine ⟨fun h => (hx.2 x y (hx.1 x y h)).mp h, ?_, ?_⟩
  · intro h
    have hxy := h.elim id (fun h => h.symm)
    by_cases hy : X.Adj y x
    · exact Or.inr hy
    · exact Or.inl ((hx.2 x y hxy).mpr hy)
  · exact Or.imp (hx.1 x y) (hx.1 y x)

private lemma realize (T : SimpleGraph V) (e : A ≃ V) (R : A → A → Prop)
    (h : ∀ x y, (R x y → ¬ R y x) ∧ (T.Adj (e x) (e y) ↔ R x y ∨ R y x)) :
    ∃ D : Digraph V, D.IsOrientation T ∧ ∀ x y, D.Adj (e x) (e y) ↔ R x y := by
  let D : Digraph V := ⟨fun x y => R (e.symm x) (e.symm y)⟩
  have he (x y : A) : D.Adj (e x) (e y) ↔ R x y := by simp [D]
  refine ⟨D, ⟨?_, ?_⟩, he⟩
  · intro u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [he, (h x y).2]
    exact Or.inl
  · intro u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [he, he, (h x y).2]
    exact fun hxy => ⟨(h x y).1, fun hn => hxy.resolve_right hn⟩

/-- Integer form of the density inequality for every nonempty tournament. -/
private def Good [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  ∃ D : Digraph V, D.IsOrientation T ∧
    ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
      [DecidableRel G.Adj], G.IsTournament →
      2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V

private lemma fork_good [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    (T : SimpleGraph V) (K : SimpleGraph A) (L : SimpleGraph B)
    [DecidableRel T.Adj] [DecidableRel K.Adj] [DecidableRel L.Adj]
    (ht : T.IsTree) (hk : K.IsTree) (hl : L.IsTree) (a : A) (b : B)
    (e : (A ⊕ B ⊕ B) ≃ V)
    (he : ∀ x y, T.Adj (e x) (e y) ↔
      forkRel K.Adj L.Adj a b x y ∨ forkRel K.Adj L.Adj a b y x)
    (gk : Good K) (gl : Good L) : Good T := by
  obtain ⟨X, hx, bx⟩ := gk
  obtain ⟨Y, hy, by'⟩ := gl
  obtain ⟨D, hd, rel⟩ := realize T e (forkRel X.Adj Y.Adj a b) (by
    rintro (x | (x | x)) (y | (y | y)) <;> rw [he] <;> simp only [forkRel]
    all_goals first | exact compatible hx _ _ | exact compatible hy _ _ | simp)
  have hv := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_sum] at hv
  have hed : T.edgeFinset.card = K.edgeFinset.card + L.edgeFinset.card * 2 + 2 := by
    have := ht.card_edgeFinset
    have := hk.card_edgeFinset
    have := hl.card_edgeFinset
    omega
  refine ⟨D, hd, ?_⟩
  intro W _ _ _ G _ hg
  have hc := count_fork X Y D G a b e rel hg
  calc
    _ = 2 ^ K.edgeFinset.card * (2 ^ L.edgeFinset.card) ^ 2 * (4 * D.homCount G) := by
      rw [hed, pow_add, pow_add, pow_mul]
      ring
    _ ≤ 2 ^ K.edgeFinset.card * (2 ^ L.edgeFinset.card) ^ 2 *
        (X.homCount G * Y.homCount G ^ 2) := Nat.mul_le_mul_left _ hc
    _ = (2 ^ K.edgeFinset.card * X.homCount G) *
        (2 ^ L.edgeFinset.card * Y.homCount G) ^ 2 := by ring
    _ ≤ Fintype.card W ^ Fintype.card A * (Fintype.card W ^ Fintype.card B) ^ 2 :=
      Nat.mul_le_mul (bx G hg) (Nat.pow_le_pow_left (by' G hg) 2)
    _ = _ := by rw [← hv, pow_add, pow_add, sq]

private lemma join_good [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
    (T : SimpleGraph V) (L : SimpleGraph B) [DecidableRel T.Adj] [DecidableRel L.Adj]
    (ht : T.IsTree) (hl : L.IsTree) (b : B) (e : (B ⊕ B) ≃ V)
    (he : ∀ x y, T.Adj (e x) (e y) ↔ joinRel L.Adj b x y ∨ joinRel L.Adj b y x)
    (gl : Good L) : Good T := by
  obtain ⟨Y, hy, by'⟩ := gl
  obtain ⟨D, hd, rel⟩ := realize T e (joinRel Y.Adj b) (by
    rintro (x | x) (y | y) <;> rw [he] <;> simp only [joinRel]
    all_goals first | exact compatible hy _ _ | simp)
  have hv := Fintype.card_congr e
  rw [Fintype.card_sum] at hv
  have hed : T.edgeFinset.card = L.edgeFinset.card * 2 + 1 := by
    have := ht.card_edgeFinset
    have := hl.card_edgeFinset
    omega
  refine ⟨D, hd, ?_⟩
  intro W _ _ _ G _ hg
  have hc := count_join Y D G b e rel hg
  calc
    _ = (2 ^ L.edgeFinset.card) ^ 2 * (2 * D.homCount G) := by
      rw [hed, pow_add, pow_mul]
      ring
    _ ≤ (2 ^ L.edgeFinset.card) ^ 2 * Y.homCount G ^ 2 := Nat.mul_le_mul_left _ hc
    _ = (2 ^ L.edgeFinset.card * Y.homCount G) ^ 2 := by rw [mul_pow]
    _ ≤ (Fintype.card W ^ Fintype.card B) ^ 2 := Nat.pow_le_pow_left (by' G hg) 2
    _ = _ := by rw [← hv, pow_add, sq]

private lemma singleton_good [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (ht : T.IsTree) (hv : Fintype.card V = 1) : Good T := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hv
  have he : T.edgeFinset.card = 0 := by have := ht.card_edgeFinset; omega
  let D : Digraph V := ⟨fun _ _ => False⟩
  refine ⟨D, ⟨fun _ _ h => False.elim h, fun x y h => (h.ne ((ha x).trans (ha y).symm)).elim⟩, ?_⟩
  intro W _ _ _ G _ _
  rw [he, hv, pow_zero, one_mul, pow_one]
  apply Fintype.card_le_of_injective (fun f : D →g G => f a)
  intro f g h
  exact hom_ext f g fun x => by rw [ha x]; exact h


/-- Subcubic trees left after both pruning operations. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 2 ≤ Fintype.card V →
    (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (K : SimpleGraph A) (L : SimpleGraph B)
      (a : A) (b : B) (e : (A ⊕ B ⊕ B) ≃ V), K.IsTree ∧ L.IsTree ∧
      let R : A ⊕ B ⊕ B → A ⊕ B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => K.Adj i j
        | inr (inl i), inr (inl j) => L.Adj i j
        | inr (inr i), inr (inr j) => L.Adj i j
        | inl i, inr (inl j) => i = a ∧ j = b
        | inr (inr i), inl j => i = b ∧ j = a
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (¬ ∃ (B : Type) (_ : Fintype B) (L : SimpleGraph B) (b : B) (e : (B ⊕ B) ≃ V),
      L.IsTree ∧
      let R : B ⊕ B → B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => L.Adj i j
        | inr i, inr j => L.Adj i j
        | inl i, inr j => i = b ∧ j = b
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (∀ v, T.degree v ≤ 3) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V

/-- Trees of maximum degree at least four left after both operations. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 2 ≤ Fintype.card V →
    (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (K : SimpleGraph A) (L : SimpleGraph B)
      (a : A) (b : B) (e : (A ⊕ B ⊕ B) ≃ V), K.IsTree ∧ L.IsTree ∧
      let R : A ⊕ B ⊕ B → A ⊕ B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => K.Adj i j
        | inr (inl i), inr (inl j) => L.Adj i j
        | inr (inr i), inr (inr j) => L.Adj i j
        | inl i, inr (inl j) => i = a ∧ j = b
        | inr (inr i), inl j => i = b ∧ j = a
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (¬ ∃ (B : Type) (_ : Fintype B) (L : SimpleGraph B) (b : B) (e : (B ⊕ B) ≃ V),
      L.IsTree ∧
      let R : B ⊕ B → B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => L.Adj i j
        | inr i, inr j => L.Adj i j
        | inl i, inr j => i = b ∧ j = b
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (∃ v, 4 ≤ T.degree v) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V

/-- Transport the finite counting bound along enumerations of both vertex types. -/
theorem main : H1 → H2 →
    type_of% @SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture := by
  intro h1 h2 V _ _ T _ ht
  have prune (n : ℕ) :
      ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        Fintype.card V = n → T.IsTree → Good T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ T _ hn ht
      have hv := ht.card_edgeFinset
      by_cases hs : Fintype.card V = 1
      · exact singleton_good T ht hs
      by_cases hp : HasPair T
      · obtain ⟨A, B, fa, fb, K, L, a, b, e, hk, hl, he⟩ := hp
        have hc := Fintype.card_congr e
        rw [Fintype.card_sum, Fintype.card_sum] at hc
        have hb := Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b⟩)
        exact fork_good T K L ht hk hl a b e he
          (ih (Fintype.card A) (by omega) K rfl hk)
          (ih (Fintype.card B) (by omega) L rfl hl)
      by_cases hh : HasHalves T
      · obtain ⟨B, fb, L, b, e, hl, he⟩ := hh
        have hc := Fintype.card_congr e
        rw [Fintype.card_sum] at hc
        exact join_good T L ht hl b e he (ih (Fintype.card B) (by omega) L rfl hl)
      by_cases hd : ∀ v, T.degree v ≤ 3
      · exact h1 T ht (by omega) hp hh hd
      · push Not at hd
        obtain ⟨v, h⟩ := hd
        exact h2 T ht (by omega) hp hh ⟨v, h⟩
  let e := Fintype.equivFin V
  let K := T.comap e.symm
  let iso : T ≃g K := { toEquiv := e, map_rel_iff' := by intro x y; simp [K] }
  obtain ⟨X, hx, bound⟩ := prune _ K rfl (iso.isTree_iff.mp ht)
  let D : Digraph V := ⟨fun i j => X.Adj (e i) (e j)⟩
  refine ⟨D, ⟨fun _ _ h => iso.map_rel_iff.mp (hx.1 _ _ h),
    fun _ _ h => hx.2 _ _ (iso.map_rel_iff.mpr h)⟩, ?_⟩
  intro W _ _ _ G _ hg
  let q := Fintype.equivFin W
  let J : Digraph (Fin (Fintype.card W)) := ⟨fun i j => G.Adj (q.symm i) (q.symm j)⟩
  have hj : J.IsTournament :=
    ⟨fun _ => hg.1 _, fun _ _ h => hg.2 _ _ (fun he => h (q.symm.injective he))⟩
  let : Nonempty (Fin (Fintype.card W)) := Nonempty.map q inferInstance
  have hb := bound J hj
  simp only [Fintype.card_fin] at hb
  let liftMap (f : D →g G) : X →g J :=
    ⟨fun i => q (f (e.symm i)), fun {i j} h => by
      change G.Adj (q.symm (q _)) (q.symm (q _))
      simp only [Equiv.symm_apply_apply]
      apply f.map_adj'
      simpa [D] using h⟩
  have hi : Function.Injective liftMap := by
    intro f g h
    have he : f.toFun = g.toFun := by
      funext x
      apply q.injective
      simpa [liftMap] using congrArg (fun k : X →g J => k (e x)) h
    cases f
    cases g
    congr
  have hc : D.homCount G ≤ X.homCount J := Fintype.card_le_of_injective liftMap hi
  have hn : 2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V := by
    rw [iso.card_edgeFinset_eq]
    exact (Nat.mul_le_mul_left _ hc).trans hb
  have hr : (2 : ℝ) ^ T.edgeFinset.card * (D.homCount G : ℝ) ≤
      (Fintype.card W : ℝ) ^ Fintype.card V := by exact_mod_cast hn
  have hw : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [Digraph.homDensity, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact hr

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R3
