import FormalConjectures.Wikipedia.GracefulLabeling
import Mathlib

/-
# Graceful Tree Conjecture: Rosa's caterpillar theorem and diameter/leaf-count reduction

We prove Rosa's theorem (1967) in the glue: every **caterpillar** — equivalently, every finite
tree containing no subdivided claw $S(K_{1,3})$ (no vertex with three neighbours of degree $\ge 2$)
— admits a graceful labeling. This automatically settles all paths, stars, double stars, and all
trees with at most $6$ vertices (since $S(K_{1,3})$ has $7$ vertices).

The proof proceeds in four modular steps:
1. **Reflection** (`graceful_reflect`): if $f$ is graceful on a graph with $m$ edges, then
   $v \mapsto m - f(v)$ is also graceful.
2. **Zero-rooted leaf-bunch extension** (`graceful_add_leaves`): if $f'$ is graceful on
   $T \setminus B$ with $f'(r) = 0$ and every $b \in B$ is a leaf adjacent only to $r$, then
   assigning $B$ the labels $m' + 1, \dots, m' + |B|$ extends $f'$ to a graceful labeling of $T$
   with $f(r) = 0$.
3. **Spine induction** (`caterpillar_spine_graceful`): for any tree with a spine
   $v_0 - v_1 - \dots - v_k$ covering all internal vertices, induction on the spine using
   reflection and leaf-bunch extension yields a graceful labeling with $f(v_0) = 0$.
4. **Spine extraction** (`exists_spine_of_caterpillar`): in any finite tree with no vertex having
   three internal neighbours, the internal vertices induce a path (or are empty), giving a spine.

After lowering the vertex universe to `Type`, the remaining non-caterpillar trees are split along
the standard dividing lines of the graceful tree literature (Gallian's survey):
- `H1`: non-caterpillar trees of diameter $\le 5$ (proved in the literature by Hrnčiar–Haviar 2001),
- `H2`: non-caterpillar trees of diameter $\ge 6$ with at most $4$ leaves (proved by
  Huang–Kotzig–Rosa 1982),
- `H3`: non-caterpillar trees of diameter $\ge 6$ with at least $5$ leaves (the open core).
-/

open SimpleGraph GracefulLabeling
open scoped Classical

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R4

private def edgeWeight {V : Type*} (f : V → ℕ) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
          fun u v => by
            show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
            rw [← Int.natAbs_neg, neg_sub]⟩

private def IsGraceful {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) : Prop :=
  Function.Injective f ∧
  (∀ v, f v ≤ T.edgeFinset.card) ∧
  T.edgeFinset.image (edgeWeight f) = Finset.Icc 1 T.edgeFinset.card

/-- **Hrnčiar–Haviar (2001) regime:** every finite non-caterpillar tree of diameter at most $5$
admits a graceful labeling.

A tree is non-caterpillar iff some vertex $c$ has three distinct neighbours of degree $\ge 2$
(equivalently, it contains the subdivided claw $S(K_{1,3})$ on $7$ vertices). Trees of diameter
$\le 3$ are caterpillars and are already proved in the glue; trees of diameter $4$ were proved
graceful by Zhao (1989), and trees of diameter $5$ by Hrnčiar and Haviar (2001, *Discrete Math.*
233, 133–150). Thus `H1` is a self-contained theorem known in the literature. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ c a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      T.Adj c a₁ ∧ T.Adj c a₂ ∧ T.Adj c a₃ ∧
      2 ≤ T.degree a₁ ∧ 2 ≤ T.degree a₂ ∧ 2 ≤ T.degree a₃) →
    (∀ u v : V, T.dist u v ≤ 5) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

/-- **Huang–Kotzig–Rosa (1982) regime:** every finite non-caterpillar tree of diameter at least $6$
with at most $4$ leaves admits a graceful labeling.

Huang, Kotzig, and Rosa (1982, *Utilitas Math.* 21C, 31–48) proved that every tree with at most
$4$ leaves is graceful (a tree with $\le 3$ leaves is either a path or a 3-legged spider, and
4-leaf trees decompose into two branch vertices with pendant paths). Thus `H2` is a known
literature theorem, cleanly separated from the open core. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ c a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      T.Adj c a₁ ∧ T.Adj c a₂ ∧ T.Adj c a₃ ∧
      2 ≤ T.degree a₁ ∧ 2 ≤ T.degree a₂ ∧ 2 ≤ T.degree a₃) →
    (∃ u v : V, 6 ≤ T.dist u v) →
    (Finset.univ.filter (fun v : V => T.degree v = 1)).card ≤ 4 →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

/-- **Open core:** every finite non-caterpillar tree of diameter at least $6$ with at least $5$
leaves admits a graceful labeling.

Once caterpillars (proved in the glue), diameter $\le 5$ trees (`H1`), and $\le 4$-leaf trees
(`H2`) are removed, this is the genuinely open remainder of the Ringel–Kotzig graceful tree
conjecture. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ c a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      T.Adj c a₁ ∧ T.Adj c a₂ ∧ T.Adj c a₃ ∧
      2 ≤ T.degree a₁ ∧ 2 ≤ T.degree a₂ ∧ 2 ≤ T.degree a₃) →
    (∃ u v : V, 6 ≤ T.dist u v) →
    5 ≤ (Finset.univ.filter (fun v : V => T.degree v = 1)).card →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

/- ### 1. Basic graceful-labeling lemmas: reflection and isomorphism transport -/

lemma edgeWeight_mk {V : Type*} (f : V → ℕ) (u v : V) :
    edgeWeight f s(u, v) = Int.natAbs ((f u : ℤ) - (f v : ℤ)) := rfl

lemma graceful_reflect {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {f : V → ℕ}
    (hf : IsGraceful T f) :
    IsGraceful T (fun v => T.edgeFinset.card - f v) := by
  rcases hf with ⟨hinj, hle, himg⟩
  refine ⟨?_, fun v => Nat.sub_le _ _, ?_⟩
  · intro u v huv
    dsimp only at huv
    have hu := hle u
    have hv := hle v
    exact hinj (by omega)
  · rw [← himg]
    refine Finset.image_congr fun e _ => ?_
    induction e using Sym2.ind with
    | h u v =>
      simp only [edgeWeight_mk]
      have hu := hle u
      have hv := hle v
      have h1 : (((T.edgeFinset.card - f u : ℕ) : ℤ) - ((T.edgeFinset.card - f v : ℕ) : ℤ)) =
          -((f u : ℤ) - (f v : ℤ)) := by omega
      rw [h1, Int.natAbs_neg]

private lemma graceful_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {T : SimpleGraph V} [DecidableRel T.Adj]
    {T' : SimpleGraph W} [DecidableRel T'.Adj] (e : T ≃g T')
    {f' : W → ℕ} (hf' : IsGraceful T' f') :
    IsGraceful T (f' ∘ e) := by
  rcases hf' with ⟨hinj, hle, himg⟩
  have hcard : T.edgeFinset.card = T'.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      induction x using Sym2.ind with
      | h u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at hx ⊢
        exact (e.map_rel_iff).mpr hx
    · intro x₁ _ x₂ _ h
      exact Sym2.map.injective e.injective h
    · intro y hy
      induction y using Sym2.ind with
      | h u v =>
        simp only [mem_edgeFinset, mem_edgeSet] at hy
        refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
        · simp only [mem_edgeFinset, mem_edgeSet]
          exact (e.symm.map_rel_iff).mpr hy
        · simp
  refine ⟨hinj.comp e.injective, fun v => hcard ▸ hle (e v), ?_⟩
  rw [hcard, ← himg]
  ext k
  simp only [Finset.mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    induction x using Sym2.ind with
    | h u v =>
      refine ⟨s(e u, e v), ?_, rfl⟩
      simp only [mem_edgeSet] at hx ⊢
      exact (e.map_rel_iff).mpr hx
  · rintro ⟨y, hy, rfl⟩
    induction y using Sym2.ind with
    | h u v =>
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · simp only [mem_edgeSet] at hy ⊢
        exact (e.symm.map_rel_iff).mpr hy
      · simp [edgeWeight_mk]

/- ### 2. Zero-rooted leaf-bunch extension -/

/-- Attach a set `B` of leaves (each adjacent exclusively to `r`) to a tree whose induced subgraph
on `V \ B` has a graceful labeling with `f' r = 0`. -/
lemma graceful_add_leaves {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (r : V) (B : Finset V) (hrB : r ∉ B)
    (hB : ∀ b ∈ B, ∀ x : V, T.Adj b x ↔ x = r)
    {f' : {v : V // v ∉ B} → ℕ}
    (hf' : IsGraceful (T.induce {v : V | v ∉ B}) f')
    (hfr : f' ⟨r, hrB⟩ = 0) :
    ∃ f : V → ℕ, IsGraceful T f ∧ f r = 0 ∧
      (∀ (x : V) (hx : x ∉ B), f x = f' ⟨x, hx⟩) ∧
      (∀ b ∈ B, (T.induce {v : V | v ∉ B}).edgeFinset.card < f b ∧
        f b ≤ (T.induce {v : V | v ∉ B}).edgeFinset.card + B.card) := by
  let S : Set V := {v : V | v ∉ B}
  let T' : SimpleGraph {v : V // v ∈ S} := T.induce S
  let m' : ℕ := T'.edgeFinset.card
  -- Bijection between B and Fin B.card
  let eB : {b : V // b ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let f : V → ℕ := fun v =>
    if hv : v ∈ B then m' + 1 + (eB ⟨v, hv⟩).1 else f' ⟨v, hv⟩
  -- Edge count: T.edgeFinset.card = m' + B.card
  let E_old : Finset (Sym2 V) := T'.edgeFinset.image (Sym2.map Subtype.val)
  let E_new : Finset (Sym2 V) := B.image (fun b => s(r, b))
  have hE_old_card : E_old.card = m' :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hE_new_card : E_new.card = B.card := by
    refine Finset.card_image_of_injOn fun b₁ _ b₂ hb₂ h => ?_
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (fun h' => hrB (h' ▸ hb₂))
  have hE_disj : Disjoint E_old E_new := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E_old, E_new, Finset.mem_image] at he1 he2
    obtain ⟨e', _, rfl⟩ := he1
    obtain ⟨b, hb, hbe⟩ := he2
    induction e' using Sym2.ind with
    | h x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hbe
      rcases hbe with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact y.2 (h2 ▸ hb)
      · exact x.2 (h2 ▸ hb)
  have hE_eq : T.edgeFinset = E_old ∪ E_new := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E_old, E_new, Finset.mem_image]
      constructor
      · intro huv
        by_cases hu : u ∈ B
        · right
          have hvr : v = r := (hB u hu v).mp huv
          exact ⟨u, hu, by rw [hvr, Sym2.eq_swap]⟩
        by_cases hv : v ∈ B
        · right
          have hur : u = r := (hB v hv u).mp huv.symm
          exact ⟨v, hv, by rw [hur]⟩
        left
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
      · rintro (⟨e', he', hmap⟩ | ⟨b, hb, hpair⟩)
        · induction e' using Sym2.ind with
          | h x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · simp only [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((hB b hb r).mpr rfl).symm
          · exact (hB b hb r).mpr rfl
  have hm : T.edgeFinset.card = m' + B.card := by
    rw [hE_eq, Finset.card_union_of_disjoint hE_disj, hE_old_card, hE_new_card]
  rcases hf' with ⟨hinj', hle', himg'⟩
  have hle_m' : ∀ v : {v : V // v ∉ B}, f' v ≤ m' := hle'
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Injectivity of f
    intro u v huv
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · simp only [f, dif_pos hu, dif_pos hv] at huv
      have heq : eB ⟨u, hu⟩ = eB ⟨v, hv⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eB.injective heq)
    · simp only [f, dif_pos hu, dif_neg hv] at huv
      have := hle_m' ⟨v, hv⟩
      omega
    · simp only [f, dif_neg hu, dif_pos hv] at huv
      have := hle_m' ⟨u, hu⟩
      omega
    · simp only [f, dif_neg hu, dif_neg hv] at huv
      exact congrArg Subtype.val (hinj' huv)
  · -- f v ≤ T.edgeFinset.card
    intro v
    rw [hm]
    by_cases hv : v ∈ B
    · simp only [f, dif_pos hv]
      have := (eB ⟨v, hv⟩).2
      omega
    · simp only [f, dif_neg hv]
      have := hle_m' ⟨v, hv⟩
      omega
  · -- Edge weights equal Finset.Icc 1 (m' + B.card)
    rw [hm, hE_eq, Finset.image_union]
    have h1 : E_old.image (edgeWeight f) = Finset.Icc 1 m' := by
      rw [← himg']
      ext k
      simp only [E_old, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        refine ⟨e', he', ?_⟩
        induction e' using Sym2.ind with
        | h x y =>
          simp only [Sym2.map_mk, edgeWeight_mk, f, dif_neg x.2, dif_neg y.2, Subtype.coe_eta]
      · rintro ⟨e', he', rfl⟩
        refine ⟨Sym2.map Subtype.val e', ⟨e', he', rfl⟩, ?_⟩
        induction e' using Sym2.ind with
        | h x y =>
          simp only [Sym2.map_mk, edgeWeight_mk, f, dif_neg x.2, dif_neg y.2, Subtype.coe_eta]
    have h2 : E_new.image (edgeWeight f) = Finset.Icc (m' + 1) (m' + B.card) := by
      ext k
      simp only [E_new, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        have hfr' : f r = 0 := by simp only [f, dif_neg hrB]; exact hfr
        have hfb : f b = m' + 1 + (eB ⟨b, hb⟩).1 := by simp only [f, dif_pos hb]
        simp only [edgeWeight_mk, hfr', hfb]
        have hlt := (eB ⟨b, hb⟩).2
        have hnat : Int.natAbs ((0 : ℤ) - ((m' + 1 + (eB ⟨b, hb⟩).1 : ℕ) : ℤ)) =
            m' + 1 + (eB ⟨b, hb⟩).1 := by omega
        omega
      · rintro ⟨hk1, hk2⟩
        let idx : Fin B.card := ⟨k - (m' + 1), by omega⟩
        let b := eB.symm idx
        refine ⟨s(r, b.1), ⟨b.1, b.2, rfl⟩, ?_⟩
        have hfr' : f r = 0 := by simp only [f, dif_neg hrB]; exact hfr
        have hfb : f b.1 = m' + 1 + (eB b).1 := by simp only [f, dif_pos b.2]
        have heb : (eB b).1 = k - (m' + 1) := by simp [b, idx]
        simp only [edgeWeight_mk, hfr', hfb, heb]
        omega
    rw [h1, h2]
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · -- f r = 0
    simp only [f, dif_neg hrB]
    exact hfr
  · -- agrees on V \ B
    intro x hx
    simp only [f, dif_neg hx]
  · -- bounds on B
    intro b hb
    simp only [f, dif_pos hb]
    have := (eB ⟨b, hb⟩).2
    change m' < m' + 1 + (eB ⟨b, hb⟩).1 ∧ m' + 1 + (eB ⟨b, hb⟩).1 ≤ m' + B.card
    omega

/- ### 3. Path helpers and Rosa's theorem (1967): every caterpillar is graceful -/

/-- Every internal vertex of a simple path has two distinct neighbours on the path. -/
private lemma path_internal_neighbors {V : Type*} {T : SimpleGraph V} {a b : V}
    {p : T.Walk a b} (hp : p.IsPath) {z : V} (hz : z ∈ p.support)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ∈ p.support ∧ u₂ ∈ p.support ∧ T.Adj z u₁ ∧ T.Adj z u₂ := by
  cases hr_eq : (p.takeUntil z hz).reverse with
  | nil => exact absurd rfl hza
  | @cons _ w₁ _ hzw₁ p₁ =>
    cases hd_eq : p.dropUntil z hz with
    | nil => exact absurd rfl hzb
    | @cons _ w₂ _ hzw₂ p₂ =>
      have hsupp : p.support = (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail :=
        calc p.support = ((p.takeUntil z hz).append (p.dropUntil z hz)).support :=
              congrArg Walk.support (Walk.take_spec p hz).symm
          _ = (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail :=
              Walk.support_append _ _
      have hw₁_take : w₁ ∈ (p.takeUntil z hz).support := by
        have hmem : w₁ ∈ (p.takeUntil z hz).reverse.support := by
          rw [hr_eq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        rw [Walk.support_reverse] at hmem
        exact List.mem_reverse.mp hmem
      have hw₂_drop : w₂ ∈ (p.dropUntil z hz).support.tail := by
        rw [hd_eq]; exact Walk.start_mem_support _
      refine ⟨w₁, w₂, ?_, ?_, ?_, hzw₁, hzw₂⟩
      · intro hww
        subst hww
        have hnodup_p : p.support.Nodup := hp.support_nodup
        rw [hsupp, List.nodup_append] at hnodup_p
        exact hnodup_p.2.2 w₁ hw₁_take w₁ hw₂_drop rfl
      · rw [hsupp]; exact List.mem_append_left _ hw₁_take
      · rw [hsupp]; exact List.mem_append_right _ hw₂_drop

/-- Lifting a walk whose support stays inside a set `S` into `T.induce S`. -/
private lemma walk_lift_induce {V : Type*} {T : SimpleGraph V} {S : Set V}
    {a b : V} (p : T.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) :
    (T.induce S).Reachable ⟨a, hp a (Walk.start_mem_support p)⟩
      ⟨b, hp b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w huv p ih =>
    have hu : u ∈ S := hp u (Walk.start_mem_support _)
    have hv : v ∈ S := hp v (List.mem_cons_of_mem _ (Walk.start_mem_support p))
    have hp' : ∀ z ∈ p.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    exact (SimpleGraph.Adj.reachable (show (T.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).trans
      (ih hp')

/-- Deleting a set `B` of degree-1 vertices from a tree leaves a tree (provided `V \ B` is nonempty). -/
private lemma induce_delete_leaves_isTree {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (B : Finset V) (hne : ∃ r : V, r ∉ B)
    (hB : ∀ b ∈ B, ∀ x y : V, T.Adj b x → T.Adj b y → x = y) :
    (T.induce {v : V | v ∉ B}).IsTree := by
  constructor
  · have : Nonempty {v : V | v ∉ B} := by obtain ⟨r, hr⟩ := hne; exact ⟨⟨r, hr⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.1 b.1
    have hp_stay : ∀ z ∈ p.support, z ∉ B := by
      intro z hz
      by_cases h1 : z = a.1
      · exact h1 ▸ a.2
      by_cases h2 : z = b.1
      · exact h2 ▸ b.2
      obtain ⟨u₁, u₂, hne_u, _, _, hz1, hz2⟩ := path_internal_neighbors hp hz h1 h2
      intro hzB
      exact hne_u (hB z hzB u₁ u₂ hz1 hz2)
    exact walk_lift_induce p hp_stay
  · intro v c hc
    let emb : T.induce {v : V | v ∉ B} ↪g T := Embedding.induce _
    exact hT.isAcyclic (c.map emb.toHom) (hc.map (f := emb.toHom) emb.injective)

/-- A tree with a spine `L = r :: rest` (a `Nodup` path of vertices such that every vertex outside
`L` is a leaf adjacent to some vertex of `L`) admits a graceful labeling with `f r = 0`. -/
lemma caterpillar_spine_graceful :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj] (L : List V),
      L.length = n →
      T.IsTree →
      L.Nodup →
      L.IsChain T.Adj →
      (∀ v : V, v ∉ L → T.degree v = 1 ∧ ∃ u ∈ L, T.Adj v u) →
      ∀ r rest, L = r :: rest →
      ∃ f : V → ℕ, IsGraceful T f ∧ f r = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ L hlen _ _ _ _ r rest heq
    rw [heq] at hlen; simp at hlen
  | succ k ih =>
    intro V _ _ T _ L hlen hT hnodup hchain hleaves r rest heq
    cases heq
    cases rest with
    | nil =>
      -- Base case: L = [r], so T is a star centered at r
      let B : Finset V := Finset.univ.erase r
      have hrB : r ∉ B := Finset.notMem_erase r _
      have hB : ∀ b ∈ B, ∀ x : V, T.Adj b x ↔ x = r := by
        intro b hb x
        have hbr : b ≠ r := (Finset.mem_erase.mp hb).1
        have hnot : b ∉ [r] := by simp [hbr]
        obtain ⟨hdeg, u, hu, hbu⟩ := hleaves b hnot
        have hur : u = r := List.mem_singleton.mp hu
        subst u
        constructor
        · intro hbx
          have hmem_x : x ∈ T.neighborFinset b := (mem_neighborFinset T b x).mpr hbx
          have hmem_r : r ∈ T.neighborFinset b := (mem_neighborFinset T b r).mpr hbu
          have hcard : (T.neighborFinset b).card = 1 := by
            rw [card_neighborFinset_eq_degree]; exact hdeg
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
          rw [hz, Finset.mem_singleton] at hmem_x hmem_r
          exact hmem_x.trans hmem_r.symm
        · rintro rfl; exact hbu
      have hT0 : IsGraceful (T.induce {v : V | v ∉ B}) (fun _ => 0) := by
        have hempty : (T.induce {v : V | v ∉ B}).edgeFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | h x y =>
            simp only [mem_edgeFinset, mem_edgeSet] at he
            have hx : x.1 = r := by
              by_contra hne
              exact x.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            have hy : y.1 = r := by
              by_contra hne
              exact y.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact T.ne_of_adj he (hx.trans hy.symm)
        refine ⟨?_, fun _ => by simp, by simp [hempty]⟩
        intro x y _
        apply Subtype.ext
        have hx : x.1 = r := by
          by_contra hne; exact x.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        have hy : y.1 = r := by
          by_contra hne; exact y.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact hx.trans hy.symm
      obtain ⟨f, hf, hfr, _, _⟩ := graceful_add_leaves r B hrB hB hT0 rfl
      exact ⟨f, hf, hfr⟩
    | cons s tail =>
      -- Inductive step: L = r :: s :: tail
      have hrs : T.Adj r s := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (s :: tail).IsChain T.Adj := (List.isChain_cons_cons.mp hchain).2
      have hnodup' : (s :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have hr_not_in : r ∉ s :: tail := (List.nodup_cons.mp hnodup).1
      let B : Finset V := Finset.univ.filter (fun b => b ∉ (s :: tail) ∧ T.Adj r b)
      have hrB : r ∉ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _; exact T.loopless.irrefl r
      have hB : ∀ b ∈ B, ∀ x : V, T.Adj b x ↔ x = r := by
        intro b hb x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hbr : b ≠ r := (T.ne_of_adj hb.2).symm
        have hnotL : b ∉ r :: s :: tail := by simp [hbr, hb.1]
        obtain ⟨hdeg, _, _, _⟩ := hleaves b hnotL
        constructor
        · intro hbx
          have hmem_x : x ∈ T.neighborFinset b := (mem_neighborFinset T b x).mpr hbx
          have hmem_r : r ∈ T.neighborFinset b := (mem_neighborFinset T b r).mpr hb.2.symm
          have hcard : (T.neighborFinset b).card = 1 := by
            rw [card_neighborFinset_eq_degree]; exact hdeg
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
          rw [hz, Finset.mem_singleton] at hmem_x hmem_r
          exact hmem_x.trans hmem_r.symm
        · rintro rfl; exact hb.2.symm
      -- Step 1: T₁ = T \ B is a tree
      let V₁ := {v : V // v ∉ B}
      let T₁ : SimpleGraph V₁ := T.induce {v : V | v ∉ B}
      have hT₁_tree : T₁.IsTree :=
        induce_delete_leaves_isTree hT B ⟨r, hrB⟩ fun b hb x y hx hy =>
          ((hB b hb x).mp hx).trans ((hB b hb y).mp hy).symm
      let r₁ : V₁ := ⟨r, hrB⟩
      have hst_notB : ∀ x ∈ s :: tail, x ∉ B := by
        intro x hx hmem
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1 hx
      let s₁ : V₁ := ⟨s, hst_notB s (List.mem_cons_self ..)⟩
      -- Step 2: In T₁, r₁ is a leaf adjacent ONLY to s₁
      have hr₁_leaf : ∀ x : V₁, T₁.Adj r₁ x ↔ x = s₁ := by
        intro x
        constructor
        · intro hrx
          by_cases hxst : x.1 ∈ s :: tail
          · by_contra hxs
            have hx_ne_s : x.1 ≠ s := fun h => hxs (Subtype.ext h)
            have hwalk_tail : ∀ (M : List V) (a b : V), M.Nodup → M.IsChain T.Adj →
                a ∈ M → b ∈ M → r ∉ M → ∃ p : T.Walk a b, r ∉ p.support := by
              intro M
              induction M with
              | nil => intro _ _ _ _ ha; cases ha
              | cons m ms ihM =>
                intro a b hMn hMc ha hb hMr
                have hmr : m ≠ r := fun h => hMr (h ▸ List.mem_cons_self ..)
                have hmsr : r ∉ ms := fun h => hMr (List.mem_cons_of_mem _ h)
                cases ms with
                | nil =>
                  have ham := List.mem_singleton.mp ha
                  have hbm := List.mem_singleton.mp hb
                  subst ham; subst hbm
                  exact ⟨.nil, by simp [hmr.symm]⟩
                | cons m' ms' =>
                  have hmm' : T.Adj m m' := (List.isChain_cons_cons.mp hMc).1
                  have hMc' : (m' :: ms').IsChain T.Adj := (List.isChain_cons_cons.mp hMc).2
                  have hMn' : (m' :: ms').Nodup := (List.nodup_cons.mp hMn).2
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact ⟨.nil, by simp [hmr.symm]⟩
                  · obtain ⟨p, hp⟩ := ihM m' b hMn' hMc' (List.mem_cons_self ..) hb' hmsr
                    exact ⟨.cons hmm' p, by simp [hmr.symm, hp]⟩
                  · obtain ⟨p, hp⟩ := ihM a m' hMn' hMc' ha' (List.mem_cons_self ..) hmsr
                    exact ⟨p.concat hmm'.symm, by rw [Walk.support_concat]; simp [hp, hmr.symm]⟩
                  · exact ihM a b hMn' hMc' ha' hb' hmsr
            obtain ⟨p, hp⟩ := hwalk_tail (s :: tail) s x.1 hnodup' hchain'
              (List.mem_cons_self ..) hxst hr_not_in
            let q := p.toPath
            have hqr : r ∉ q.1.support := fun h => hp (Walk.support_toPath_subset_support p h)
            have hrx' : T.Adj r x.1 := hrx
            have hp1 : (Walk.cons hrs q.1).IsPath := Walk.IsPath.cons q.2 hqr
            have hp2 : (Walk.cons hrx' Walk.nil).IsPath :=
              Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hrx'])
            have heq_p := (hT.existsUnique_path r x.1).unique hp1 hp2
            have hlen_eq := congrArg Walk.length heq_p
            simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
            have hq0 : q.1.length = 0 := by omega
            exact hx_ne_s (Walk.eq_of_length_eq_zero hq0).symm
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxst, hrx⟩) x.2
        · rintro rfl; exact hrs
      -- Step 3: T₂ = T₁ \ {r₁} is a tree with spine L₂ of length k
      let B₁ : Finset V₁ := {r₁}
      let V₂ := {v : V₁ // v ∉ B₁}
      let T₂ : SimpleGraph V₂ := T₁.induce {v : V₁ | v ∉ B₁}
      have hs₁_notB₁ : s₁ ∉ B₁ := fun h =>
        (T.ne_of_adj hrs).symm (congrArg Subtype.val (Finset.mem_singleton.mp h))
      have hT₂_tree : T₂.IsTree :=
        induce_delete_leaves_isTree hT₁_tree B₁ ⟨s₁, hs₁_notB₁⟩ fun b hb x y hx hy => by
          rw [Finset.mem_singleton.mp hb] at hx hy
          exact ((hr₁_leaf x).mp hx).trans ((hr₁_leaf y).mp hy).symm
      have hst_V₂ : ∀ x ∈ s :: tail, ∃ h₁ : x ∉ B, (⟨x, h₁⟩ : V₁) ∉ B₁ := by
        intro x hx
        refine ⟨hst_notB x hx, fun h => ?_⟩
        have hxr : x = r := congrArg Subtype.val (Finset.mem_singleton.mp h)
        exact hr_not_in (hxr ▸ hx)
      let L₂ : List V₂ := (s :: tail).pmap (fun x hx => ⟨⟨x, (hst_V₂ x hx).1⟩, (hst_V₂ x hx).2⟩)
        (fun _ hx => hx)
      have hL₂_len : L₂.length = k := by
        simp only [L₂, List.length_pmap, List.length_cons] at hlen ⊢
        omega
      have hL₂_nodup : L₂.Nodup := by
        refine List.Nodup.pmap (fun a _ b _ h => ?_) hnodup'
        exact congrArg (fun z : V₂ => z.1.1) h
      have hL₂_chain : L₂.IsChain T₂.Adj := by
        rw [List.isChain_iff_getElem] at hchain' ⊢
        intro i hi
        simp only [L₂, List.length_pmap] at hi
        simp only [L₂, List.getElem_pmap]
        exact hchain' i hi
      have hL₂_leaves : ∀ v : V₂, v ∉ L₂ → T₂.degree v = 1 ∧ ∃ u ∈ L₂, T₂.Adj v u := by
        intro v hv
        have hv_ne_r : v.1.1 ≠ r := fun h => v.2 (Finset.mem_singleton.mpr (Subtype.ext h))
        have hv_not_st : v.1.1 ∉ s :: tail := by
          intro hmem
          apply hv
          rw [List.mem_pmap]
          exact ⟨v.1.1, hmem, Subtype.ext (Subtype.ext rfl)⟩
        have hv_notL : v.1.1 ∉ r :: s :: tail := by simp [hv_ne_r, hv_not_st]
        obtain ⟨hdeg, u, huL, hvu⟩ := hleaves v.1.1 hv_notL
        have hu_ne_r : u ≠ r := by
          intro hur
          subst hur
          exact v.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not_st, hvu.symm⟩)
        have hu_st : u ∈ s :: tail := (List.mem_cons.mp huL).resolve_left hu_ne_r
        let u₂ : V₂ := ⟨⟨u, (hst_V₂ u hu_st).1⟩, (hst_V₂ u hu_st).2⟩
        have hu₂_mem : u₂ ∈ L₂ := by
          rw [List.mem_pmap]
          exact ⟨u, hu_st, rfl⟩
        refine ⟨?_, u₂, hu₂_mem, hvu⟩
        rw [← card_neighborFinset_eq_degree]
        have hsub : T₂.neighborFinset v = {u₂} := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hvw
            have hmem_w : w.1.1 ∈ T.neighborFinset v.1.1 := (mem_neighborFinset T _ _).mpr hvw
            have hmem_u : u ∈ T.neighborFinset v.1.1 := (mem_neighborFinset T _ _).mpr hvu
            have hcard : (T.neighborFinset v.1.1).card = 1 := by
              rw [card_neighborFinset_eq_degree]; exact hdeg
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
            rw [hz, Finset.mem_singleton] at hmem_w hmem_u
            exact Subtype.ext (Subtype.ext (hmem_w.trans hmem_u.symm))
          · rintro rfl; exact hvu
        rw [hsub, Finset.card_singleton]
      -- Apply IH to T₂ with spine L₂ = s₂ :: tail₂
      let s₂ : V₂ := ⟨s₁, hs₁_notB₁⟩
      have hL₂_cons : ∃ tail₂, L₂ = s₂ :: tail₂ := ⟨_, rfl⟩
      obtain ⟨tail₂, hL₂_eq⟩ := hL₂_cons
      obtain ⟨f₂, hf₂, hf₂_s⟩ := ih T₂ L₂ hL₂_len hT₂_tree hL₂_nodup hL₂_chain hL₂_leaves
        s₂ tail₂ hL₂_eq
      -- Step 4: Attach {r₁} to s₁ in T₁ (gives f₁ with f₁ r₁ = m₂ + 1 = T₁.edgeFinset.card)
      have hB₁ : ∀ b ∈ B₁, ∀ x : V₁, T₁.Adj b x ↔ x = s₁ := by
        intro b hb x
        rw [Finset.mem_singleton.mp hb]
        exact hr₁_leaf x
      obtain ⟨f₁, hf₁, _, _, hf₁_b⟩ := graceful_add_leaves s₁ B₁ hs₁_notB₁ hB₁ hf₂ hf₂_s
      have hf₁_r : f₁ r₁ = T₁.edgeFinset.card := by
        have hbr : T₂.edgeFinset.card < f₁ r₁ ∧ f₁ r₁ ≤ T₂.edgeFinset.card + B₁.card :=
          hf₁_b r₁ (Finset.mem_singleton_self r₁)
        have hle1 : f₁ r₁ ≤ T₁.edgeFinset.card := hf₁.2.1 r₁
        have hcard_eq : T₁.edgeFinset.card = T₂.edgeFinset.card + 1 := by
          -- From hf₁_b and hle1: T₂.edgeFinset.card < f₁ r₁ ≤ T₁.edgeFinset.card, and
          -- f₁ r₁ ≤ T₂.edgeFinset.card + 1, so f₁ r₁ = T₂.edgeFinset.card + 1;
          -- also by IsTree.card_edgeFinset: |E(T₁)| + 1 = |V₁| = |V₂| + 1 = |E(T₂)| + 2!
          have h1 := hT₁_tree.card_edgeFinset
          have h2 := hT₂_tree.card_edgeFinset
          have hV : Fintype.card V₁ = Fintype.card V₂ + 1 := by
            have hsub : Fintype.card V₂ = (Finset.univ \ B₁).card := by
              rw [Fintype.card_subtype]
              congr 1; ext x; simp
            rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨r₁⟩
            simp only [B₁, Finset.card_singleton]
            omega
          omega
        simp only [B₁, Finset.card_singleton] at hbr
        omega
      -- Step 5: Reflect f₁ so g₁ r₁ = 0
      have hg₁ : IsGraceful T₁ (fun v => T₁.edgeFinset.card - f₁ v) := graceful_reflect hf₁
      have hg₁_r : T₁.edgeFinset.card - f₁ r₁ = 0 := by rw [hf₁_r, Nat.sub_self]
      -- Step 6: Attach B to r in T (gives f with f r = 0!)
      obtain ⟨f, hf, hfr, _, _⟩ := graceful_add_leaves r B hrB hB hg₁ hg₁_r
      exact ⟨f, hf, hfr⟩

/- ### 4. Spine extraction for caterpillar trees -/

/-- Every finite tree has a vertex of degree at most $1$. -/
private lemma exists_degree_le_one {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ v : V, T.degree v ≤ 1 := by
  by_contra h
  push Not at h
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, T.degree v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum fun v _ => h v
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hcard := hT.card_edgeFinset
  omega

/-- Every finite tree with maximum degree at most $2$ is a path (admits a spanning `Nodup` chain). -/
private lemma tree_max_deg_two_is_path :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (P : SimpleGraph V) [DecidableRel P.Adj],
      Fintype.card V = n → P.IsTree → (∀ v : V, P.degree v ≤ 2) →
      ∀ r : V, P.degree r ≤ 1 →
      ∃ L : List V, L.Nodup ∧ L.IsChain P.Adj ∧ (∀ v : V, v ∈ L) ∧ ∃ rest, L = r :: rest := by
  intro n
  induction n with
  | zero =>
    intro V _ _ P _ hcard hP _ r _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  | succ k ih =>
    intro V _ _ P _ hcard hP hdeg2 r hr
    by_cases hr0 : P.degree r = 0
    · -- Only vertex is r
      refine ⟨[r], List.nodup_singleton r, List.isChain_singleton r, fun v => ?_, [], rfl⟩
      rw [List.mem_singleton]
      obtain ⟨p⟩ := hP.connected r v
      cases p with
      | nil => rfl
      | @cons _ w _ hrw _ =>
        have hpos : 0 < (P.neighborFinset r).card :=
          Finset.card_pos.mpr ⟨w, (mem_neighborFinset P r w).mpr hrw⟩
        rw [card_neighborFinset_eq_degree, hr0] at hpos
        omega
    · have hr1 : P.degree r = 1 := by omega
      have hcard_nb : (P.neighborFinset r).card = 1 := by
        rw [card_neighborFinset_eq_degree]; exact hr1
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard_nb
      have hrs : P.Adj r s := (mem_neighborFinset P r s).mp (by rw [hs]; simp)
      have hr_uniq : ∀ x : V, P.Adj r x → x = s := by
        intro x hrx
        have hmem : x ∈ P.neighborFinset r := (mem_neighborFinset P r x).mpr hrx
        rw [hs, Finset.mem_singleton] at hmem
        exact hmem
      -- Delete {r} from P to get P' on V' = {v : V // v ∉ ({r} : Finset V)}
      let B : Finset V := {r}
      let V' := {v : V // v ∉ B}
      let P' : SimpleGraph V' := P.induce {v : V | v ∉ B}
      have hs_notB : s ∉ B := by
        simp only [B, Finset.mem_singleton]
        exact (P.ne_of_adj hrs).symm
      have hP'_tree : P'.IsTree :=
        induce_delete_leaves_isTree hP B ⟨s, hs_notB⟩ fun b hb x y hx hy => by
          rw [Finset.mem_singleton.mp hb] at hx hy
          exact (hr_uniq x hx).trans (hr_uniq y hy).symm
      have hcard' : Fintype.card V' = k := by
        have hsub : Fintype.card V' = (Finset.univ \ B).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        simp only [B, Finset.card_singleton]
        omega
      have hdeg2' : ∀ v : V', P'.degree v ≤ 2 := by
        intro v
        have hle : P'.degree v ≤ P.degree v.1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, mem_neighborFinset] at hw ⊢
            exact hw
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
        exact hle.trans (hdeg2 v.1)
      have hs_deg' : P'.degree ⟨s, hs_notB⟩ ≤ 1 := by
        -- r is a neighbor of s in P but not in V', so P'.degree s + 1 ≤ P.degree s ≤ 2
        have hlt : P'.degree ⟨s, hs_notB⟩ < P.degree s := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have himg_sub : (P'.neighborFinset ⟨s, hs_notB⟩).image Subtype.val ⊂ P.neighborFinset s := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨r, (mem_neighborFinset P s r).mpr hrs.symm, ?_⟩
              simp only [Finset.mem_image, not_exists, not_and]
              intro w _ hwr
              exact w.2 (Finset.mem_singleton.mpr hwr)
            · intro z hz
              simp only [Finset.mem_image, mem_neighborFinset] at hz ⊢
              obtain ⟨w, hw, rfl⟩ := hz
              exact hw
          calc (P'.neighborFinset ⟨s, hs_notB⟩).card
              = ((P'.neighborFinset ⟨s, hs_notB⟩).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ < (P.neighborFinset s).card := Finset.card_lt_card himg_sub
        have hs2 := hdeg2 s
        omega
      obtain ⟨L', hnodup', hchain', hmem', tail', hL'_eq⟩ :=
        ih P' hcard' hP'_tree hdeg2' ⟨s, hs_notB⟩ hs_deg'
      refine ⟨r :: L'.map Subtype.val, ?_, ?_, ?_, L'.map Subtype.val, rfl⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hnodup'.map Subtype.val_injective⟩
        simp only [List.mem_map, not_exists, not_and]
        intro w _ hwr
        exact w.2 (Finset.mem_singleton.mpr hwr)
      · rw [hL'_eq, List.map_cons, List.isChain_cons_cons]
        refine ⟨hrs, ?_⟩
        rw [← List.map_cons, ← hL'_eq]
        rw [List.isChain_iff_getElem] at hchain' ⊢
        intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact hchain' i hi
      · intro v
        by_cases hvr : v = r
        · rw [hvr]; exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by simp [B, hvr]⟩, hmem' _, rfl⟩)

/-- **Rosa's Theorem (1967):** every finite tree containing no vertex with three internal
neighbours (every caterpillar) admits a graceful labeling. -/
theorem caterpillar_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hcat : ¬ ∃ c a₁ a₂ a₃ : V, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      T.Adj c a₁ ∧ T.Adj c a₂ ∧ T.Adj c a₃ ∧
      2 ≤ T.degree a₁ ∧ 2 ≤ T.degree a₂ ∧ 2 ≤ T.degree a₃) :
    IsGraceful T (Classical.choose (show ∃ f, IsGraceful T f from by
      let I : Set V := {v : V | 2 ≤ T.degree v}
      by_cases hI : ∃ v : V, v ∈ I
      · -- Internal vertices induce a tree P of maximum degree ≤ 2
        let P : SimpleGraph {v : V // v ∈ I} := T.induce I
        have hP_tree : P.IsTree := by
          constructor
          · have : Nonempty {v : V // v ∈ I} := by obtain ⟨v, hv⟩ := hI; exact ⟨⟨v, hv⟩⟩
            refine ⟨fun a b => ?_⟩
            obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.1 b.1
            have hp_stay : ∀ z ∈ p.support, z ∈ I := by
              intro z hz
              by_cases h1 : z = a.1
              · exact h1 ▸ a.2
              by_cases h2 : z = b.1
              · exact h2 ▸ b.2
              obtain ⟨u₁, u₂, hne_u, _, _, hz1, hz2⟩ := path_internal_neighbors hp hz h1 h2
              show 2 ≤ T.degree z
              rw [← card_neighborFinset_eq_degree]
              calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne_u).symm
                _ ≤ (T.neighborFinset z).card := Finset.card_le_card fun w hw => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rw [mem_neighborFinset]
                    rcases hw with rfl | rfl <;> assumption
            exact walk_lift_induce p hp_stay
          · intro v c hc
            let emb : P ↪g T := Embedding.induce _
            exact hT.isAcyclic (c.map emb.toHom) (hc.map (f := emb.toHom) emb.injective)
        have hP_deg2 : ∀ v : {v : V // v ∈ I}, P.degree v ≤ 2 := by
          intro v
          by_contra hgt
          push Not at hgt
          have hcard : 3 ≤ (P.neighborFinset v).card := by
            rw [card_neighborFinset_eq_degree]; omega
          obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
          rw [Finset.card_eq_three] at hs_card
          obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := hs_card
          have ha₁ : P.Adj v a₁ := (mem_neighborFinset P v a₁).mp (hs_sub (by simp))
          have ha₂ : P.Adj v a₂ := (mem_neighborFinset P v a₂).mp (hs_sub (by simp))
          have ha₃ : P.Adj v a₃ := (mem_neighborFinset P v a₃).mp (hs_sub (by simp))
          exact hcat ⟨v.1, a₁.1, a₂.1, a₃.1,
            fun h => h12 (Subtype.ext h),
            fun h => h13 (Subtype.ext h),
            fun h => h23 (Subtype.ext h),
            ha₁, ha₂, ha₃, a₁.2, a₂.2, a₃.2⟩
        obtain ⟨r, hr⟩ := exists_degree_le_one hP_tree
        obtain ⟨L', hnodup', hchain', hmem', rest', hL'_eq⟩ :=
          tree_max_deg_two_is_path (Fintype.card {v : V // v ∈ I}) P rfl hP_tree hP_deg2 r hr
        let L : List V := L'.map Subtype.val
        have hL_nodup : L.Nodup := hnodup'.map Subtype.val_injective
        have hL_chain : L.IsChain T.Adj := by
          rw [List.isChain_iff_getElem] at hchain' ⊢
          intro i hi
          simp only [L, List.length_map] at hi
          simp only [L, List.getElem_map]
          exact hchain' i hi
        have hL_leaves : ∀ v : V, v ∉ L → T.degree v = 1 ∧ ∃ u ∈ L, T.Adj v u := by
          intro v hv
          have hv_notI : v ∉ I := fun h => hv (List.mem_map.mpr ⟨⟨v, h⟩, hmem' _, rfl⟩)
          have hv_le1 : T.degree v ≤ 1 := by change ¬ (2 ≤ T.degree v) at hv_notI; omega
          -- Since I is nonempty and v ∉ I, T has ≥ 2 vertices, so v has degree ≥ 1
          obtain ⟨w, hw⟩ := hI
          have hvw_ne : v ≠ w := fun h => hv_notI (h ▸ hw)
          obtain ⟨p⟩ := hT.connected v w
          cases p with
          | nil => exact absurd rfl hvw_ne
          | @cons _ u _ hvu _ =>
            have hv_pos : 1 ≤ T.degree v := by
              rw [← card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
            have hv1 : T.degree v = 1 := by omega
            refine ⟨hv1, u, ?_, hvu⟩
            -- Must have u ∈ I (else u also has degree 1, so {v, u} is a component, contradicting w ∈ I!)
            have huI : u ∈ I := by
              by_contra hu_notI
              have hu_le1 : T.degree u ≤ 1 := by change ¬ (2 ≤ T.degree u) at hu_notI; omega
              have hu_uniq : ∀ z, T.Adj u z → z = v := by
                intro z huz
                have hmem_z : z ∈ T.neighborFinset u := (mem_neighborFinset T u z).mpr huz
                have hmem_v : v ∈ T.neighborFinset u := (mem_neighborFinset T u v).mpr hvu.symm
                have hcard1 : (T.neighborFinset u).card = 1 := by
                  rw [card_neighborFinset_eq_degree]
                  have hpos : 1 ≤ T.degree u := by
                    rw [← card_neighborFinset_eq_degree]
                    exact Finset.card_pos.mpr ⟨v, hmem_v⟩
                  omega
                obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard1
                rw [hz₀, Finset.mem_singleton] at hmem_z hmem_v
                exact hmem_z.trans hmem_v.symm
              -- Walk from u to w must start with u → v → u ..., contradicting w ∈ I (degree ≥ 2)!
              obtain ⟨q, hq⟩ := hT.connected.exists_isPath u w
              have huw_ne : u ≠ w := fun h => hu_notI (h ▸ hw)
              cases q with
              | nil => exact huw_ne rfl
              | @cons _ z _ huz q' =>
                have hzv : z = v := hu_uniq z huz
                subst z
                cases q' with
                | nil => exact hvw_ne rfl
                | @cons _ z' _ hvz' _ =>
                  -- v has degree 1 and neighbors u and z', so z' = u, violating q.IsPath!
                  have hz'u : z' = u := by
                    have hmem1 : z' ∈ T.neighborFinset v := (mem_neighborFinset T v z').mpr hvz'
                    have hmem2 : u ∈ T.neighborFinset v := (mem_neighborFinset T v u).mpr hvu
                    have hcard1 : (T.neighborFinset v).card = 1 := by
                      rw [card_neighborFinset_eq_degree]; exact hv1
                    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard1
                    rw [hz₀, Finset.mem_singleton] at hmem1 hmem2
                    exact hmem1.trans hmem2.symm
                  subst z'
                  have hnd := hq.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.1 (Or.inr (Walk.start_mem_support _))
            exact List.mem_map.mpr ⟨⟨u, huI⟩, hmem' _, rfl⟩
        obtain ⟨f, hf, _⟩ := caterpillar_spine_graceful L.length T L rfl hT hL_nodup hL_chain
          hL_leaves r.1 (rest'.map Subtype.val) (by simp [L, hL'_eq])
        exact ⟨f, hf⟩
      · -- I is empty: every vertex has degree ≤ 1, so L = [r] for any r : V
        obtain ⟨r⟩ := hT.connected.nonempty
        have hL_leaves : ∀ v : V, v ∉ [r] → T.degree v = 1 ∧ ∃ u ∈ [r], T.Adj v u := by
          intro v hv
          have hvr : v ≠ r := by simpa using hv
          obtain ⟨p, hp⟩ := hT.connected.exists_isPath v r
          cases p with
          | nil => exact absurd rfl hvr
          | @cons _ u _ hvu p' =>
            cases p' with
            | nil =>
              have hv_le1 : T.degree v ≤ 1 := by
                by_contra h2; exact hI ⟨v, show 2 ≤ T.degree v by omega⟩
              have hv_pos : 1 ≤ T.degree v := by
                rw [← card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨r, (mem_neighborFinset T v r).mpr hvu⟩
              exact ⟨by omega, r, List.mem_singleton.mpr rfl, hvu⟩
            | @cons _ w _ huw _ =>
              -- u has two distinct neighbors v and w, so u ∈ I!
              have hvw_ne : v ≠ w := by
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro h; subst h; exact hnd.1 (Or.inr (Walk.start_mem_support _))
              exfalso
              apply hI
              refine ⟨u, ?_⟩
              show 2 ≤ T.degree u
              rw [← card_neighborFinset_eq_degree]
              calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw_ne).symm
                _ ≤ (T.neighborFinset u).card := Finset.card_le_card fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [mem_neighborFinset]
                    rcases hz with rfl | rfl
                    · exact hvu.symm
                    · exact huw
        obtain ⟨f, hf, _⟩ := caterpillar_spine_graceful 1 T [r] rfl hT (List.nodup_singleton r)
          (List.isChain_singleton r) hL_leaves r [] rfl
        exact ⟨f, hf⟩)) :=
  Classical.choose_spec _

/- ### 5. Main reduction -/

theorem main : H1 → H2 → H3 → type_of% @GracefulLabeling.graceful_tree_conjecture := by
  intro h1 h2 h3 V _ _ T _ hT
  -- Lower V : Type* to Fin (Fintype.card V) : Type via Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => T.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => T.ne_of_adj h rfl⟩ }
  let iso : T ≃g T' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := by
    constructor
    · have : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.choice hT.connected.nonempty)⟩
      refine ⟨fun i j => ?_⟩
      obtain ⟨p⟩ := hT.connected (e.symm i) (e.symm j)
      have hmap := p.map iso.toHom
      simpa [iso] using hmap.reachable
    · intro i c hc
      exact hT.isAcyclic (c.map iso.symm.toHom) (hc.map (f := iso.symm.toHom) iso.symm.injective)
  have hgraceful' : ∃ f' : Fin (Fintype.card V) → ℕ, IsGraceful T' f' := by
    by_cases hnoncat : ∃ c a₁ a₂ a₃ : Fin (Fintype.card V),
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
        T'.Adj c a₁ ∧ T'.Adj c a₂ ∧ T'.Adj c a₃ ∧
        2 ≤ T'.degree a₁ ∧ 2 ≤ T'.degree a₂ ∧ 2 ≤ T'.degree a₃
    · by_cases hdiam : ∀ u v : Fin (Fintype.card V), T'.dist u v ≤ 5
      · exact h1 T' hT' hnoncat hdiam
      · push Not at hdiam
        obtain ⟨u, v, huv⟩ := hdiam
        have hdiam6 : ∃ u v : Fin (Fintype.card V), 6 ≤ T'.dist u v := ⟨u, v, by omega⟩
        by_cases hleaves : (Finset.univ.filter (fun v : Fin (Fintype.card V) => T'.degree v = 1)).card ≤ 4
        · exact h2 T' hT' hnoncat hdiam6 hleaves
        · exact h3 T' hT' hnoncat hdiam6 (by omega)
    · exact ⟨_, caterpillar_graceful T' hT' hnoncat⟩
  obtain ⟨f', hf'⟩ := hgraceful'
  exact ⟨f' ∘ iso, graceful_of_iso iso hf'⟩

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R4
