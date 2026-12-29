import OMAStatements.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded

/- Adapted from GSProof, by Jędrzej Hodor, Freddie Illingworth,
Piotr Micek and Raphael Steiner, Apache-2.0.
https://github.com/RaphaelSteiner21/gyarfas-sumner
Revision 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
The Mathlib translations use the OMA R4 bridges for this problem,
adapted to the two recurrences without external markings.
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R5

open SimpleGraph Set

/-- 稀疏化与顶点扩张。P 要求满树的叶子列表与其余顶点列表互不相交。
Q 在块的一个固定位置和 X 中寻找满树，要求每个叶子独占足够多的块。 -/
def H1 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ), T.IsTree →
 ((∀ β : ℕ → ℕ, ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬T ⊴ G → G.CliqueFree k →
  (∀ S t,
  (G.induce {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}).Colorable (β t)) →
  G.Colorable n) →
 ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬T ⊴ G → G.CliqueFree k → G.Colorable n) ∧
 ∀ β : ℕ → ℕ,
 let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
 let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
 let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
  ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
 let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
 let P h := ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
  C G → ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, c G b {x | a ∈ L x}) →
  ∃ f : R d h ↪g G, ∀ x y, x.1.length = h → x ≠ y → Disjoint (L (f x)) (L (f y))
 let Q h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
 P 0 ∧ ∀ h, Q h → P (h + 1)

/-- 覆盖扩张。高度至少为二时，只使用当前高度与前两层的顶点及覆盖性质。 -/
def H2 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ), T.IsTree →
 let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
 let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
 let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
  ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
 let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
 let P h := ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
  C G → ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, c G b {x | a ∈ L x}) →
  ∃ f : R d h ↪g G, ∀ x y, x.1.length = h → x ≠ y → Disjoint (L (f x)) (L (f y))
 let Q h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
 Q 0 ∧ (P 1 → Q 0 → Q 1) ∧
 ∀ h, P (h + 2) → P h → Q (h + 1) → Q h → Q (h + 2)

/-- Two walks to the same vertex with the same support start at the same vertex. -/
theorem sameHead {W : Type} {T : SimpleGraph W} {r x y : W} (p : T.Walk x r) (q : T.Walk y r)
    (e : p.support = q.support) : x = y := by
  cases p <;> cases q <;> simp at e <;> simp_all

theorem stepAdj {W : Type} {T : SimpleGraph W} {r x y : W} (p : T.Walk x r) (q : T.Walk y r)
    (a : W) (e : p.support = a :: q.support) : T.Adj x y := by
  cases p with
  | nil => simp at e
  | cons h t =>
    have he := sameHead t q (List.cons.inj e).2
    exact he ▸ h

theorem adjStep {W : Type} {T : SimpleGraph W} {r x y : W} (ht : T.IsTree) (p : T.Walk x r)
    (q : T.Walk y r) (hp : p.IsPath) (hq : q.IsPath) (h : T.Adj x y) :
    p.support = x :: q.support ∨ q.support = y :: p.support := by
  by_cases hy : y ∈ p.support
  · left
    have he := ht.isAcyclic.eq_snd_of_adj_start hp h hy
    cases p with
    | nil => exact (h.ne (by simpa using he.symm)).elim
    | @cons _ z _ hx t =>
      have hz : y = z := by simpa using he
      subst z
      have et := (ht.existsUnique_path _ _).unique ((Walk.cons_isPath_iff _ _).mp hp).1 hq
      rw [Walk.support_cons, et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq, Walk.support_cons]

/-- A finite tree embeds in the full `(d+2)`-ary tree of height `|W|`: send a vertex to the
labels on its path to a fixed root. -/
theorem universal {W : Type} [Fintype W] {T : SimpleGraph W} (ht : T.IsTree) {d : ℕ}
    (f : W ↪ Fin (d + 2)) :
    T ⊴ fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ Fintype.card W} ↦
      x.1.tail = y.1 := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W → {l : List (Fin (d + 2)) // l.length ≤ Fintype.card W} := fun x =>
    ⟨(p x).support.map f, by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  have inj : Function.Injective g := fun x y e =>
    sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e))
  have reflect : ∀ x y, (g x).1.tail = (g y).1 → T.Adj x y := by
    intro u v e
    obtain ⟨b, l, el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
    have e' : ((p u).support.map f).tail = (p v).support.map f := e
    rw [el, List.map_cons, List.tail_cons] at e'
    exact stepAdj _ _ b (by rw [el, List.map_injective_iff.mpr f.injective e'])
  refine ⟨⟨⟨g, inj⟩, ?_⟩⟩
  intro x y
  change (fromRel _).Adj (g x) (g y) ↔ T.Adj x y
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, e | e⟩
    · exact reflect x y e
    · exact (reflect y x e).symm
  · intro h
    refine ⟨fun e => h.ne (inj e), ?_⟩
    rcases adjStep ht _ _ (hp x) (hp y) h with e | e
    · left
      change ((p x).support.map f).tail = (p y).support.map f
      rw [e, List.map_cons, List.tail_cons]
    · right
      change ((p y).support.map f).tail = (p x).support.map f
      rw [e, List.map_cons, List.tail_cons]

/-- A colour bound for every clique threshold gives a χ-binding function. -/
theorem chiBound {W : Type} {T : SimpleGraph W}
    (h : ∀ k, ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬T ⊴ G → G.CliqueFree k → G.Colorable n) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  choose f hf using h
  refine ⟨fun k => f (k + 1), ?_⟩
  intro V _ G hG
  refine (hf (G.cliqueNum + 1) G hG ?_).chromaticNumber_le
  intro s hs
  have := IsClique.card_le_cliqueNum (tc := hs.isClique)
  rw [hs.card_eq] at this
  omega

theorem climb {P Q : ℕ → Prop}
    (pv : P 0 ∧ ∀ h, Q h → P (h + 1))
    (qc : Q 0 ∧ (P 1 → Q 0 → Q 1) ∧
      ∀ h, P (h + 2) → P h → Q (h + 1) → Q h → Q (h + 2)) (h : ℕ) : P h := by
  suffices ∀ j, (P j ∧ Q j) ∧ (P (j+1) ∧ Q (j+1)) from (this h).1.1
  intro j
  induction j with
  | zero =>
    have p1 := pv.2 0 qc.1
    exact ⟨⟨pv.1,qc.1⟩,p1,qc.2.1 p1 qc.1⟩
  | succ j ih =>
    have p := pv.2 (j+1) ih.2.2
    exact ⟨ih.2,p,qc.2.2 j p ih.1.1 ih.2.2 ih.1.2⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded.main := by
  intro h1 h2 W _ T ht
  refine chiBound fun k => ?_
  obtain ⟨sparse, vertex⟩ := h1 T k ht
  refine sparse fun β => ?_
  let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
  let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
  let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
   ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
  let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
  let P h := ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
   C G → ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, c G b {x | a ∈ L x}) →
   ∃ f : R d h ↪g G, ∀ x y, x.1.length = h → x ≠ y → Disjoint (L (f x)) (L (f y))
  let Q h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
   (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
   let e i x := {b | G.Adj x (p (b, i))}
   let N x := ⋃ i, e i x
   C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
   (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
   (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
   (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
   ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
   ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
    f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
  have grow := climb (P := P) (Q := Q) (vertex β) (h2 T k β ht)
  obtain ⟨n, hn⟩ := grow (Fintype.card W) (Fintype.card W) 1
  refine ⟨n, fun {V} _ G free clique sp => by_contra fun big => ?_⟩
  obtain ⟨e, _⟩ := hn G (fun x => ({x} : Finset V)) ⟨free, clique, sp⟩ big (by simp) (fun a => by
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ adj
    have hx : a = x := Finset.mem_singleton.mp hx
    have hy : a = y := Finset.mem_singleton.mp hy
    exact absurd (hx.symm.trans hy) (G.ne_of_adj adj))
  exact free ((universal ht ((Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by omega)))).trans ⟨e⟩)

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R5
