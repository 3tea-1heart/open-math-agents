import FormalConjectures.ErdosProblems.«800»

/-!
# A sixfold linear Ramsey bound for graphs without adjacent high-degree vertices

Use the high-degree core and auxiliary graph approach from Noga Alon,
[Subdivided graphs have linear Ramsey numbers](https://web.math.princeton.edu/~nalon/PDFS/rams.pdf),
which proves a bound of 12n. Yusheng Li, C. C. Rousseau, and Ľ. Šoltés
proved a bound of 6n in [Ramsey linear families and generalized
subdivided graphs](https://doi.org/10.1016/S0012-365X(96)00311-1), Discrete Mathematics 170 (1997), 269–275.
Here we prove the explicit bound 6n−2 by a two-pool argument.

Outside a maximal independent core there are isolated vertices and pairs.
Only isolated vertices need the common-neighbour condition on the core.
For a pair, try to find an edge across the two separate sets of at least
2n unused neighbours. Failure makes every genuine cross edge blue. Embed
the core on one side and all outside vertices on the other, using either
an available blue edge or a red clique on n vertices.

The sparse embedding, independent core, triple estimate, and final transfer
are adapted from the previous formalization by @BetAdmin237, credited below.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a17f7792f170d5775e6ffc9ea53dc3a0b49373c1/proofs/Erdos800.erdos_800.lean (via LTS Wiki)
/-
The core of this file (namespace E800P) is adapted from the formalization of Erdős Problem 800
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos800.lean), credited there
to its formal authors. Informal result: Noga Alon (graphs with no edge joining two vertices of
degree at least three have linear diagonal Ramsey number; previously with constant 12).
The bridge to the formal-conjectures statement is adapted here.
-/

open Finset

namespace E800P

noncomputable section

universe u v

/-- The host graph contains an ordinary (not necessarily induced) copy of the target. -/
abbrev HasCopy {α : Type u} {β : Type v}
    (H : SimpleGraph α) (G : SimpleGraph β) : Prop := SimpleGraph.IsContained H G

/-- Every red/blue colouring of `K_N` has a monochromatic copy of `H`. -/
def RamseyFor {α : Type u} (H : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasCopy H G ∨ HasCopy H Gᶜ

/-- The hypothesis in Problem 800: no edge has two endpoints of degree at least three. -/
def NoAdjacentHighDegree {α : Type u} [Fintype α]
    (H : SimpleGraph α) : Prop := by
  classical
  exact ∀ ⦃x y : α⦄, H.Adj x y → H.degree x < 3 ∨ H.degree y < 3

/-- A convenient pointwise formulation of “there is no independent triple”. -/
def NoIndependentTriple {α : Type u} (G : SimpleGraph α) : Prop :=
  ∀ ⦃a b c : α⦄, a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- The number of edges of a finite graph, packaged without exposing
decidability instances in theorem statements. -/
def edgeCount {α : Type u} [Fintype α] (G : SimpleGraph α) : ℕ :=
  Nat.card G.edgeSet

/-- A clique containing at least as many vertices as the target contains a copy
of the target. -/
lemma hasCopy_of_clique {α : Type u} {β : Type v}
    [Fintype α] (H : SimpleGraph α) (G : SimpleGraph β)
    {Q : Finset β} (hQ : G.IsClique Q) (hcard : Fintype.card α ≤ Q.card) :
    HasCopy H G := by
  classical
  let e : α ↪ Q := (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  refine ⟨{
    toHom := {
      toFun := fun x ↦ (e x : β)
      map_rel' := ?_
    }
    injective' := fun x y hxy ↦ e.injective (Subtype.ext hxy)
  }⟩
  exact fun {x y} hxy ↦ hQ (e x).property (e y).property
    (fun h ↦ H.ne_of_adj hxy (e.injective (Subtype.ext h)))

/-- The finite set of vertices other than `z` which are not adjacent to `z`. -/
def nonneighbors {β : Type v} [Fintype β] (G : SimpleGraph β) (z : β) : Finset β := by
  classical
  exact (univ.erase z).filter fun x ↦ ¬ G.Adj z x

/-- The non-neighbours of one vertex form a clique when there is no independent
triple.  The centre itself is erased so that the three vertices really are
distinct. -/
lemma nonneighbors_clique {β : Type v} [Fintype β]
    (G : SimpleGraph β) (hG : NoIndependentTriple G) (z : β) :
    G.IsClique (nonneighbors G z) := by
  classical
  intro x hx y hy hxy
  have hx' : x ∈ nonneighbors G z := hx
  have hy' : y ∈ nonneighbors G z := hy
  simp only [nonneighbors, mem_filter, mem_erase, mem_univ, and_true] at hx' hy'
  rcases hx' with ⟨hxz, hzx⟩
  rcases hy' with ⟨hyz, hzy⟩
  rcases hG hxz.symm hyz.symm hxy with hzx' | hzy' | hxy'
  · exact (hzx hzx').elim
  · exact (hzy hzy').elim
  · exact hxy'

/-- In a host with no independent triple, if the target is absent then every
non-neighbourhood has fewer vertices than the target. -/
lemma card_nonneighbors_lt {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (H : SimpleGraph α) (G : SimpleGraph β)
    (hG : NoIndependentTriple G) (hno : ¬ HasCopy H G) (z : β) :
    (nonneighbors G z).card < Fintype.card α := by
  by_contra h
  have hle : Fintype.card α ≤
      (nonneighbors G z).card := Nat.le_of_not_gt h
  exact hno (hasCopy_of_clique H G (nonneighbors_clique G hG z) hle)

/-- A coarse form of the Sidorenko--Goddard--Kleitman size Ramsey lemma,
sufficient for Alon's argument.  A graph with no independent triple and at
least `2 * e(H) + v(H)` vertices contains `H`. -/
theorem sparse_target_embedding {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (H : SimpleGraph α) (G : SimpleGraph β)
    (hG : NoIndependentTriple G)
    (hcard : 2 * edgeCount H + Fintype.card α ≤ Fintype.card β) :
    HasCopy H G := by
  classical
  induction p : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h p ih =>
      cases isEmpty_or_nonempty α with
      | inl hα => exact SimpleGraph.IsContained.of_isEmpty
      | inr hα =>
          let _ := hα
          by_contra hno
          obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
          let A : Type u := {x : α // x ≠ v}
          let H' : SimpleGraph A := H.induce {v}ᶜ
          have hpos : 0 < Fintype.card α := Fintype.card_pos
          have hAcard : Fintype.card A < Fintype.card α := by
            simpa [A] using hpos
          have hedges : edgeCount H' ≤ edgeCount H := by
            exact Finite.card_le_of_embedding (SimpleGraph.Copy.induce H {v}ᶜ).mapEdgeSet
          have hsmall :
              2 * edgeCount H' + Fintype.card A ≤ Fintype.card β := by
            have hAc : Fintype.card A ≤ Fintype.card α := Nat.le_of_lt hAcard
            omega
          obtain ⟨f⟩ := ih (Fintype.card A) (by rw [← p]; exact hAcard)
            H' hsmall rfl
          let used : Finset β := univ.image fun x : A ↦ f x
          let unused : Finset β := univ \ used
          have hused : used.card = Fintype.card A := by
            simp only [used]
            rw [card_image_of_injective]
            · simp
            · exact f.injective
          have hunused : 2 * edgeCount H < unused.card := by
            have hu : unused.card = Fintype.card β - Fintype.card A := by
              rw [show unused = univ \ used by rfl, card_sdiff]
              simp [hused]
            rw [hu]
            have hAc : Fintype.card A + 1 = Fintype.card α := by
              simp [A]
              omega
            omega
          have hdegree : H.degree v * Fintype.card α ≤ 2 * edgeCount H := by
            calc
              H.degree v * Fintype.card α = ∑ x : α, H.degree v := by
                simp [Nat.mul_comm]
              _ ≤ ∑ x : α, H.degree x := by
                exact sum_le_sum fun x _ ↦ by
                  rw [← hv]
                  exact H.minDegree_le_degree x
              _ = 2 * edgeCount H := by
                rw [H.sum_degrees_eq_twice_card_edges, edgeCount,
                  Nat.card_eq_fintype_card]
                congr 1
                exact H.edgeFinset_card
          let bad : Finset β := H.neighborFinset v |>.biUnion fun x ↦
            if hx : x ≠ v then nonneighbors G (f ⟨x, hx⟩) else ∅
          have hbad : bad.card ≤ 2 * edgeCount H := by
            calc
              bad.card ≤ ∑ x ∈ H.neighborFinset v,
                  (if hx : x ≠ v then nonneighbors G (f ⟨x, hx⟩) else ∅).card := by
                exact card_biUnion_le
              _ ≤ ∑ _x ∈ H.neighborFinset v, (Fintype.card α - 1) := by
                apply sum_le_sum
                intro x hx
                have hxv : x ≠ v := (H.ne_of_adj (by simpa using hx)).symm
                simp only [dif_pos hxv]
                have hlt := card_nonneighbors_lt H G hG hno (f ⟨x, hxv⟩)
                omega
              _ = H.degree v * (Fintype.card α - 1) := by
                simp only [sum_const, SimpleGraph.card_neighborFinset_eq_degree,
                  Nat.nsmul_eq_mul]
              _ ≤ H.degree v * Fintype.card α :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              _ ≤ 2 * edgeCount H := hdegree
          have hcandidate : ∃ z ∈ unused, ∀ x : A, H.Adj v x → G.Adj z (f x) := by
            by_contra hn
            push Not at hn
            have hsub : unused ⊆ bad := by
              intro z hz
              obtain ⟨x, hvx, hzx⟩ := hn z hz
              have hxv : (x : α) ≠ v := x.property
              have hzused : z ∉ used := (mem_sdiff.mp hz).2
              have hzne : z ≠ f x := by
                intro heq
                apply hzused
                exact mem_image.mpr ⟨x, mem_univ _, heq.symm⟩
              apply mem_biUnion.mpr
              refine ⟨(x : α), ?_, ?_⟩
              · simpa using hvx
              · simp only [dif_pos hxv, nonneighbors, mem_filter, mem_erase, mem_univ,
                  and_true]
                exact ⟨hzne, fun h ↦ hzx h.symm⟩
            have := card_le_card hsub
            omega
          obtain ⟨z, hzunused, hz⟩ := hcandidate
          let g : α → β := fun x ↦ if hx : x = v then z else f ⟨x, hx⟩
          have hginj : Function.Injective g := by
            intro x y hxy
            by_cases hx : x = v <;> by_cases hy : y = v
            · exact hx.trans hy.symm
            · subst x
              simp only [g, dite_true, hy, dite_false] at hxy
              exfalso
              exact (mem_sdiff.mp hzunused).2
                (mem_image.mpr ⟨⟨y, hy⟩, mem_univ _, hxy.symm⟩)
            · subst y
              simp only [g, hx, dite_false, dite_true] at hxy
              exfalso
              exact (mem_sdiff.mp hzunused).2
                (mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, hxy⟩)
            · simp only [g, hx, dite_false, hy] at hxy
              have he : (⟨x, hx⟩ : A) = ⟨y, hy⟩ := f.injective hxy
              exact congrArg Subtype.val he
          apply hno
          refine ⟨{
            toHom := {
              toFun := g
              map_rel' := ?_
            }
            injective' := hginj
          }⟩
          intro x y hxy
          by_cases hx : x = v <;> by_cases hy : y = v
          · subst x
            subst y
            exact (H.irrefl hxy).elim
          · subst x
            simp only [g, dite_true, hy, dite_false]
            exact hz ⟨y, hy⟩ hxy
          · subst y
            simp only [g, hx, dite_false, dite_true]
            exact (hz ⟨x, hx⟩ hxy.symm).symm
          · simp only [g, hx, dite_false, hy]
            apply f.toHom.map_rel
            exact hxy

/- The target decomposition. -/

/-- Vertices of degree at least three. -/
def highVertices {α : Type u} [Fintype α] (H : SimpleGraph α) : Finset α := by
  classical
  exact univ.filter fun x ↦ 3 ≤ H.degree x

lemma highVertices_independent {α : Type u} [Fintype α] (H : SimpleGraph α)
    (hH : NoAdjacentHighDegree H) : H.IsIndepSet (highVertices H) := by
  classical
  intro x hx y hy hxy hxy'
  have hxdeg : 3 ≤ H.degree x := by simpa [highVertices] using hx
  have hydeg : 3 ≤ H.degree y := by simpa [highVertices] using hy
  rcases hH hxy' with hxlt | hylt <;> omega

/-- Extend the high-degree vertices to a maximal independent set.  Maximality
implies that every outside vertex has a neighbour in it. -/
lemma exists_independent_core {α : Type u} [Fintype α] (H : SimpleGraph α)
    (hH : NoAdjacentHighDegree H) :
    ∃ W : Finset α,
      highVertices H ⊆ W ∧ H.IsIndepSet W ∧
        ∀ x ∉ W, ∃ w ∈ W, H.Adj x w := by
  classical
  let C : Finset (Finset α) := univ.powerset.filter fun W ↦
    highVertices H ⊆ W ∧ H.IsIndepSet W
  have hC : C.Nonempty := by
    refine ⟨highVertices H, ?_⟩
    simp only [C, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨Subset.rfl, highVertices_independent H hH⟩
  obtain ⟨W, hWmax⟩ := C.exists_maximalFor card hC
  have hWmem : W ∈ C := hWmax.1
  have hWprops : highVertices H ⊆ W ∧ H.IsIndepSet W := by
    simpa only [C, mem_filter, mem_powerset, mem_univ, subset_univ, true_and]
      using hWmem
  refine ⟨W, hWprops.1, hWprops.2, ?_⟩
  intro x hx
  by_contra hn
  push Not at hn
  have hind : H.IsIndepSet (↑(insert x W) : Set α) := by
    intro a ha b hb hab hab'
    simp only [coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hn b hb hab'
    · exact hn a ha hab'.symm
    · exact hWprops.2 ha hb hab hab'
  have hin : insert x W ∈ C := by
    simp only [C, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨hWprops.1.trans (subset_insert _ _), hind⟩
  have hle : W.card ≤ (insert x W).card := by
    rw [card_insert_of_notMem hx]
    omega
  have hback := hWmax.2 hin hle
  rw [card_insert_of_notMem hx] at hback
  omega

/-- Neighbours of `x` which lie outside the core set. -/
def outsideNeighbors {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) (x : α) : Finset α := by
  classical
  exact H.neighborFinset x \ W

/-- Every outside vertex has at most one outside neighbour. -/
lemma outsideNeighbors_card_le_one {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α)
    (hhigh : highVertices H ⊆ W)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    {x : α} (hx : x ∉ W) : (outsideNeighbors H W x).card ≤ 1 := by
  classical
  have hxlow : H.degree x < 3 := by
    have hxnh : x ∉ highVertices H := fun h ↦ hx (hhigh h)
    simpa [highVertices] using hxnh
  obtain ⟨w, hwW, hxw⟩ := hdom x hx
  have hinter : 1 ≤ (H.neighborFinset x ∩ W).card := by
    apply card_pos.mpr
    exact ⟨w, mem_inter.mpr ⟨by simpa, hwW⟩⟩
  have hsplit := card_sdiff_add_card_inter (H.neighborFinset x) W
  change (H.neighborFinset x \ W).card ≤ 1
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
  omega

/-- The type of vertices outside a chosen core set. -/
abbrev Outside {α : Type u} (W : Finset α) := {x : α // x ∉ W}

lemma outside_degree_le_two {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) (hhigh : highVertices H ⊆ W)
    (x : Outside W) : (by classical exact H.degree x ≤ 2) := by
  classical
  have hxnh : (x : α) ∉ highVertices H := fun hx ↦ x.property (hhigh hx)
  have hxlt : H.degree x < 3 := by simpa [highVertices] using hxnh
  omega

/-- A fixed neighbour in `W` for each outside vertex. -/
def coreAnchor {α : Type u} [Fintype α] (H : SimpleGraph α) (W : Finset α)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (x : Outside W) : W :=
  ⟨(hdom x x.property).choose, (hdom x x.property).choose_spec.1⟩

lemma coreAnchor_adj {α : Type u} [Fintype α] (H : SimpleGraph α) (W : Finset α)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (x : Outside W) :
    H.Adj x (coreAnchor H W hdom x) :=
  (hdom x x.property).choose_spec.2

/-- Other core neighbours of `x`, after removing its fixed anchor. -/
def otherCoreNeighbors {α : Type u} [Fintype α] (H : SimpleGraph α)
    (W : Finset α) (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (x : Outside W) : Finset W := by
  classical
  exact univ.filter fun w ↦ w ≠ coreAnchor H W hdom x ∧ H.Adj x w

lemma otherCoreNeighbors_card_le_one {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) (hhigh : highVertices H ⊆ W)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (x : Outside W) :
    (otherCoreNeighbors H W hdom x).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro a ha b hb
  simp only [otherCoreNeighbors, mem_filter, mem_univ, true_and] at ha hb
  by_contra hab
  have ha0 : (a : α) ≠ coreAnchor H W hdom x := by
    exact fun he ↦ ha.1 (Subtype.ext he)
  have hb0 : (b : α) ≠ coreAnchor H W hdom x := by
    exact fun he ↦ hb.1 (Subtype.ext he)
  have habv : (a : α) ≠ b := fun he ↦ hab (Subtype.ext he)
  let T : Finset α :=
    {(a : α), (b : α), (coreAnchor H W hdom x : α)}
  have hTcard : T.card = 3 := by simp [T, ha0, hb0, habv]
  have hTsub : T ⊆ H.neighborFinset x := by
    intro y hy
    simp only [T, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simpa using ha.2
    · simpa using hb.2
    · simpa using coreAnchor_adj H W hdom x
  have hle := card_le_card hTsub
  rw [hTcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact (not_lt_of_ge (outside_degree_le_two H W hhigh x)) hle

/-- The possible second core neighbour, or the anchor again when none exists. -/
def secondAnchor {α : Type u} [Fintype α] (H : SimpleGraph α)
    (W : Finset α) (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (x : Outside W) : W :=
  if h : (otherCoreNeighbors H W hdom x).Nonempty then h.choose
  else coreAnchor H W hdom x

lemma core_neighbour_cases {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) (hhigh : highVertices H ⊆ W)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (x : Outside W) (w : W) (hxw : H.Adj x w) :
    w = coreAnchor H W hdom x ∨ w = secondAnchor H W hdom x := by
  classical
  by_cases hw : w = coreAnchor H W hdom x
  · exact Or.inl hw
  · right
    have hwmem : w ∈ otherCoreNeighbors H W hdom x := by
      simp [otherCoreNeighbors, hw, hxw]
    have hne : (otherCoreNeighbors H W hdom x).Nonempty := ⟨w, hwmem⟩
    rw [secondAnchor, dif_pos hne]
    exact (card_le_one.mp (otherCoreNeighbors_card_le_one H W hhigh hdom x))
      w hwmem hne.choose hne.choose_spec

/-- Common neighbours of two host vertices. -/
def commonNeighbours {β : Type v} [Fintype β]
    (G : SimpleGraph β) (a b : β) : Finset β := by
  classical
  exact G.neighborFinset a ∩ G.neighborFinset b

lemma mem_commonNeighbors {β : Type v} [Fintype β]
    (G : SimpleGraph β) (a b z : β) :
    z ∈ commonNeighbours G a b ↔ G.Adj a z ∧ G.Adj b z := by
  classical
  simp [commonNeighbours]

/-- Two vertices of `U` are adjacent when they have at least `n` common
neighbours in the chosen colour. -/
def auxiliaryGraph {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ)
    (U : Finset (Fin N)) : SimpleGraph U :=
  SimpleGraph.fromRel fun a b ↦ n ≤ (commonNeighbours G a b).card

lemma auxiliary_adj {N n : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (a b : U) :
    (auxiliaryGraph G n U).Adj a b ↔
      a ≠ b ∧ n ≤ (commonNeighbours G a b).card := by
  classical
  rw [auxiliaryGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hab | hba⟩
    · exact ⟨hne, hab⟩
    · exact ⟨hne, by simpa [commonNeighbours, inter_comm] using hba⟩
  · rintro ⟨hne, hab⟩
    exact ⟨hne, Or.inl hab⟩

/-- Vertices of degree at least `3n−1` produce an auxiliary graph
with no independent triple. -/
lemma auxiliary_noIndependentTriple {n : ℕ} (G : SimpleGraph (Fin (6 * n - 2)))
    (U : Finset (Fin (6 * n - 2)))
    (hdense : by classical exact ∀ u ∈ U, 3 * n - 1 ≤ G.degree u) :
    NoIndependentTriple (auxiliaryGraph G n U) := by
  classical
  let _ : DecidableEq (Fin (6 * n - 2)) := Classical.decEq _
  let _ : DecidableRel G.Adj := Classical.decRel _
  intro a b c hab hac hbc
  by_contra hn
  push Not at hn
  rcases hn with ⟨hnab, hnac, hnbc⟩
  have hiab : (commonNeighbours G a b).card < n := by
    exact Nat.lt_of_not_ge fun h ↦
      hnab ((auxiliary_adj G U a b).2 ⟨hab, h⟩)
  have hiac : (commonNeighbours G a c).card < n := by
    exact Nat.lt_of_not_ge fun h ↦
      hnac ((auxiliary_adj G U a c).2 ⟨hac, h⟩)
  have hibc : (commonNeighbours G b c).card < n := by
    exact Nat.lt_of_not_ge fun h ↦
      hnbc ((auxiliary_adj G U b c).2 ⟨hbc, h⟩)
  let A := G.neighborFinset (a : Fin (6 * n - 2))
  let B := G.neighborFinset (b : Fin (6 * n - 2))
  let C := G.neighborFinset (c : Fin (6 * n - 2))
  have hA : 3 * n - 1 ≤ A.card := by
    simpa [A, SimpleGraph.card_neighborFinset_eq_degree] using hdense a a.property
  have hB : 3 * n - 1 ≤ B.card := by
    simpa [B, SimpleGraph.card_neighborFinset_eq_degree] using hdense b b.property
  have hC : 3 * n - 1 ≤ C.card := by
    simpa [C, SimpleGraph.card_neighborFinset_eq_degree] using hdense c c.property
  have hiAB : (A ∩ B).card < n := by simpa [A, B, commonNeighbours] using hiab
  have hiAC : (A ∩ C).card < n := by simpa [A, C, commonNeighbours] using hiac
  have hiBC : (B ∩ C).card < n := by simpa [B, C, commonNeighbours] using hibc
  have hABeq := card_union_add_card_inter A B
  have hABClimit : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have hABCeq := card_union_add_card_inter (A ∪ B) C
  have hABCupper : ((A ∪ B) ∪ C).card ≤ 6 * n - 2 := by
    calc
      ((A ∪ B) ∪ C).card ≤ (univ : Finset (Fin (6 * n - 2))).card :=
        card_le_card (subset_univ _)
      _ = 6 * n - 2 := by simp
  omega

lemma paired_unique_anchor {α : Type u} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) (hhigh : highVertices H ⊆ W)
    (hdom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (x y : Outside W) (hxy : H.Adj x y) (w : W) (hxw : H.Adj x w) :
    w = coreAnchor H W hdom x := by
  classical
  by_contra hw
  have haw : (coreAnchor H W hdom x : α) ≠ w :=
    fun h ↦ hw (Subtype.ext h.symm)
  have hay : (coreAnchor H W hdom x : α) ≠ y := by
    intro h
    exact y.property (h ▸ (coreAnchor H W hdom x).property)
  have hwy : (w : α) ≠ y := by
    intro h
    exact y.property (h ▸ w.property)
  let T : Finset α :=
    {(coreAnchor H W hdom x : α), (w : α), (y : α)}
  have hTcard : T.card = 3 := by simp [T, haw, hay, hwy]
  have hTsub : T ⊆ H.neighborFinset x := by
    intro z hz
    simp only [T, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simpa using coreAnchor_adj H W hdom x
    · simpa using hxw
    · simpa using hxy
  have hc := card_le_card hTsub
  rw [hTcard, SimpleGraph.card_neighborFinset_eq_degree] at hc
  exact (not_lt_of_ge (outside_degree_le_two H W hhigh x)) hc

/-- If the complementary colour contains no target copy, every set of at
least target order contains an edge in the present colour. -/
lemma exists_edge_of_no_compl_copy {n N : ℕ} (H : SimpleGraph (Fin n))
    (G : SimpleGraph (Fin N)) (hno : ¬ HasCopy H Gᶜ)
    (P : Finset (Fin N)) (hP : n ≤ P.card) :
    ∃ a ∈ P, ∃ b ∈ P, G.Adj a b := by
  classical
  by_contra hn
  push Not at hn
  apply hno
  apply hasCopy_of_clique H Gᶜ
  · intro a ha b hb hab
    simp only [SimpleGraph.compl_adj]
    exact ⟨hab, hn a ha b hb⟩
  · simpa using hP

section
open scoped Classical
variable {n N : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
  {W : Finset (Fin n)} {φ : W → Fin N}

private structure Partial (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (W : Finset (Fin n)) (φ : W → Fin N) (S : Finset (Fin n)) where
  f : Fin n → Fin N
  inj : Set.InjOn f S
  adj : ∀ ⦃x y⦄, x ∈ S → y ∈ S → H.Adj x y → G.Adj (f x) (f y)
  core : ∀ w : W, f w = φ w

private lemma put {S : Finset (Fin n)} (p : Partial H G W φ S)
    {x : Fin n} (hx : x ∉ W) {z : Fin N} (hz : z ∉ S.image p.f)
    (good : ∀ u ∈ S, H.Adj x u → G.Adj z (p.f u)) :
    ∃ q : Partial H G W φ (insert x S), q.f x = z ∧ ∀ u, u ≠ x → q.f u = p.f u := by
  let f (i : Fin n) := if i = x then z else p.f i
  have inj : Set.InjOn f (insert x S : Finset (Fin n)) := by
    intro i hi j hj he
    simp only [mem_coe,mem_insert] at hi hj
    by_cases ei : i = x <;> by_cases ej : j = x <;> simp [f,ei,ej] at he
    · exact ei.trans ej.symm
    · exact (hz (mem_image.mpr ⟨j,hj.resolve_left ej,he.symm⟩)).elim
    · exact (hz (mem_image.mpr ⟨i,hi.resolve_left ei,he⟩)).elim
    · exact p.inj (hi.resolve_left ei) (hj.resolve_left ej) he
  have adj : ∀ ⦃i j⦄, i ∈ insert x S → j ∈ insert x S → H.Adj i j → G.Adj (f i) (f j) := by
    intro i j hi hj e
    simp only [mem_insert] at hi hj
    by_cases ei : i = x
    · subst i
      simpa [f,e.ne.symm] using good j (hj.resolve_left e.ne.symm) e
    by_cases ej : j = x
    · subst j
      simpa [f,ei] using (good i (hi.resolve_left ei) e.symm).symm
    simpa [f,ei,ej] using p.adj (hi.resolve_left ei) (hj.resolve_left ej) e
  have core (w : W) : f w = φ w := by
    have hn : w.val ≠ x := fun he => hx (he ▸ w.property)
    simp [f,hn,p.core]
  exact ⟨⟨f,inj,adj,core⟩,by simp [f],fun i h => by simp [f,h]⟩

private def Fits (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (W : Finset (Fin n)) (φ : W → Fin N) (x : Outside W) (z : Fin N) : Prop :=
  ∀ w : W, H.Adj x w → G.Adj z (φ w)

/-- Complete a placement when each individual or pair has an available image
after deletion of any fewer than n host vertices. -/
private theorem complete [Nonempty (Fin N)]
    (hW : H.IsIndepSet W) (high : highVertices H ⊆ W)
    (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (inj : Function.Injective φ)
    (one : ∀ x : Outside W, ∀ used : Finset (Fin N), used.card < n →
      ∃ z ∉ used, Fits H G W φ x z)
    (two : ∀ x y : Outside W, H.Adj x y → ∀ used : Finset (Fin N), used.card < n →
      ∃ z ∉ used, ∃ t ∉ used, G.Adj z t ∧ Fits H G W φ x z ∧ Fits H G W φ y t) :
    HasCopy H G := by
  have uniqueMate (x : Outside W) {y z : Fin n} (hy : y ∉ W) (hz : z ∉ W)
      (ey : H.Adj x y) (ez : H.Adj x z) : y = z := by
    exact card_le_one.mp (outsideNeighbors_card_le_one H W high dom x.property)
      y (by simp [outsideNeighbors,hy,ey]) z (by simp [outsideNeighbors,hz,ez])
  have fill (S : Finset (Fin n)) : Nonempty (Partial H G W φ S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases sub : S ⊆ W
      · let f (i : Fin n) := if hi : i ∈ W then φ ⟨i,hi⟩ else Classical.choice inferInstance
        refine ⟨⟨f,?_,?_,fun w => by simp [f,w.property]⟩⟩
        · intro i hi j hj he
          simp only [f,dif_pos (sub hi),dif_pos (sub hj)] at he
          exact congrArg Subtype.val (inj he)
        · exact fun _ _ hi hj e => (hW (sub hi) (sub hj) e.ne e).elim
      obtain ⟨i,hi,hw⟩ := not_subset.mp sub
      let x : Outside W := ⟨i,hw⟩
      let T := S.erase i
      have ht : T ⊂ S := erase_ssubset hi
      have fresh {R : Finset (Fin n)} (p : Partial H G W φ R) (h : R ⊂ S) :
          (R.image p.f).card < n := by
        have hs : S.card ≤ n := by simpa using card_le_univ S
        exact lt_of_le_of_lt card_image_le ((card_lt_card h).trans_le hs)
      by_cases mate : ∃ j ∈ T, j ∉ W ∧ H.Adj i j
      · obtain ⟨j,hj,hw',e⟩ := mate
        let y : Outside W := ⟨j,hw'⟩
        let R := T.erase j
        have hr : R ⊂ S := (erase_ssubset hj).trans ht
        obtain ⟨p⟩ := ih R hr
        obtain ⟨z,hz,t,ht',hzt,fx,fy⟩ := two x y e _ (fresh p hr)
        have gy (u) (hu : u ∈ R) (ey : H.Adj j u) : G.Adj t (p.f u) := by
          by_cases uw : u ∈ W
          · have g := fy ⟨u,uw⟩ ey
            rwa [← p.core] at g
          exact ((mem_erase.mp (mem_erase.mp hu).2).1 (uniqueMate y uw hw ey e.symm)).elim
        have hq' : ∃ q : Partial H G W φ T, q.f j = t ∧ ∀ u, u ≠ j → q.f u = p.f u := by
          have put' := put p hw' ht' gy
          rw [show insert j R = T from insert_erase hj] at put'
          exact put'
        obtain ⟨q,hq,same⟩ := hq' 
        have zfree : z ∉ T.image q.f := by
          intro hz'
          obtain ⟨u,hu,he⟩ := mem_image.mp hz'
          by_cases h : u = j
          · subst u
            exact hzt.ne (he.symm.trans hq)
          exact hz (mem_image.mpr ⟨u,mem_erase.mpr ⟨h,hu⟩,(same u h).symm.trans he⟩)
        have gx (u) (hu : u ∈ T) (ex : H.Adj i u) : G.Adj z (q.f u) := by
          by_cases uw : u ∈ W
          · have g := fx ⟨u,uw⟩ ex
            rwa [← q.core] at g
          rw [uniqueMate x uw hw' ex e,hq]
          exact hzt
        obtain ⟨q',_⟩ := put q hw zfree gx
        rw [show insert i T = S from insert_erase hi] at q'
        exact ⟨q'⟩
      · obtain ⟨p⟩ := ih T ht
        obtain ⟨z,hz,fx⟩ := one x _ (fresh p ht)
        have gx (u) (hu : u ∈ T) (ex : H.Adj i u) : G.Adj z (p.f u) := by
          have uw : u ∈ W := by_contra fun h => mate ⟨u,hu,h,ex⟩
          have g := fx ⟨u,uw⟩ ex
          rwa [← p.core] at g
        obtain ⟨q,_⟩ := put p hw hz gx
        rw [show insert i T = S from insert_erase hi] at q
        exact ⟨q⟩
  obtain ⟨p⟩ := fill univ
  exact ⟨{ toHom := { toFun := p.f, map_rel' := fun {_ _} => p.adj (mem_univ _) (mem_univ _) },
           injective' := fun {_ _} => p.inj (mem_univ _) (mem_univ _) }⟩

end
open scoped Classical

/-- If neither colour contains H, any two sufficiently large sets have an
edge of the first colour between them. The sets are allowed to overlap. -/
private lemma cross_edge {n N : ℕ} [Nonempty (Fin N)]
    (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N)) (W : Finset (Fin n))
    (hW : H.IsIndepSet W) (high : highVertices H ⊆ W)
    (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (red : ¬ HasCopy H G) (blue : ¬ HasCopy H Gᶜ) (A B : Finset (Fin N))
    (ha : 2*n ≤ A.card) (hb : 2*n ≤ B.card) :
    ∃ z ∈ A, ∃ t ∈ B, G.Adj z t := by
  by_contra! none
  have small : (B ∩ A).card < n := by
    by_contra! le
    obtain ⟨a,h₁,b,h₂,e⟩ := exists_edge_of_no_compl_copy H G blue _ le
    exact none a (mem_inter.mp h₁).2 b (mem_inter.mp h₂).1 e
  have large : W.card ≤ (B \ A).card := by
    have := card_sdiff_add_card_inter B A
    have : W.card ≤ n := by simpa using card_le_univ W
    omega
  let f : W ↪ (B \ A : Finset _) :=
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using large)).some
  let φ (w : W) := (f w).val
  have inj : Function.Injective φ := fun _ _ h => f.injective (Subtype.ext h)
  have fit (x : Outside W) (z) (hz : z ∈ A) : Fits H Gᶜ W φ x z := by
    intro w _
    have hw := mem_sdiff.mp (f w).property
    exact ⟨fun h => hw.2 (show φ w ∈ A by rw [← h];exact hz), none z hz _ hw.1⟩
  have room (used : Finset (Fin N)) (hu : used.card < n) : n < (A \ used).card := by
    have := card_sdiff_add_card_inter A used
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := used))
    omega
  apply blue
  apply complete hW high dom inj
  · intro x used hu
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt (room used hu))
    exact ⟨z,(mem_sdiff.mp hz).2,fit x z (mem_sdiff.mp hz).1⟩
  · intro x y _ used hu
    obtain ⟨z,hz,t,ht,e⟩ := exists_edge_of_no_compl_copy H Gᶜ (by simpa using red)
      _ (room used hu).le
    exact ⟨z,(mem_sdiff.mp hz).2,t,(mem_sdiff.mp ht).2,e,
      fit x z (mem_sdiff.mp hz).1,fit y t (mem_sdiff.mp ht).1⟩

theorem oneColorRamsey {n : ℕ} (H : SimpleGraph (Fin n))
    (hH : NoAdjacentHighDegree H) (G : SimpleGraph (Fin (6 * n - 2)))
    (U : Finset (Fin (6 * n - 2))) (hU : U.card = 3 * n - 1)
    (dense : ∀ u ∈ U, 3 * n - 1 ≤ G.degree u) :
    HasCopy H G ∨ HasCopy H Gᶜ := by
  by_cases hn : n = 0
  · subst n
    exact Or.inl SimpleGraph.IsContained.of_isEmpty
  let _ : Nonempty (Fin (6 * n - 2)) := ⟨⟨0,by omega⟩⟩
  by_contra bad
  obtain ⟨red,blue⟩ := not_or.mp bad
  obtain ⟨W,high,hW,dom⟩ := exists_independent_core H hH
  let a := coreAnchor H W dom
  let b := secondAnchor H W dom
  let edges : Finset (Sym2 W) := univ.image (fun x : Outside W => s(a x,b x))
  let K := SimpleGraph.fromEdgeSet (edges : Set (Sym2 W))
  have bound : edgeCount K ≤ n - W.card := by
    have sub : K.edgeSet ⊆ (edges : Set (Sym2 W)) := by
      rw [show K = _ from rfl, SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have upper : edgeCount K ≤ edges.card := by
      unfold edgeCount
      simpa using Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
    have le : edges.card ≤ Fintype.card (Outside W) := by
      simpa [edges] using (card_image_le (s := (univ : Finset (Outside W))) (f := fun x => s(a x,b x)))
    have eq : Fintype.card (Outside W) = n - W.card := by
      simp [Outside, Fintype.card_subtype_compl]
    omega
  have hs : 2 * edgeCount K + Fintype.card W ≤ Fintype.card U := by
    rw [Fintype.card_coe,Fintype.card_coe,hU]
    have : W.card ≤ n := by simpa using card_le_univ W
    omega
  obtain ⟨e⟩ := sparse_target_embedding K _ (auxiliary_noIndependentTriple G U dense) hs
  let φ (w : W) := (e w).val
  have inj : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  have many (w : W) : 3 * n - 1 ≤ (G.neighborFinset (φ w)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact dense _ (e w).property
  have both (x : Outside W) : n ≤ (commonNeighbours G (φ (a x)) (φ (b x))).card := by
    by_cases same : a x = b x
    · have eq : commonNeighbours G (φ (b x)) (φ (b x)) = G.neighborFinset (φ (b x)) := by
        ext z
        simp [mem_commonNeighbors]
      rw [same,eq]
      exact le_trans (by omega) (many (b x))
    have adj : K.Adj (a x) (b x) :=
      ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,same⟩
    exact ((auxiliary_adj G U _ _).mp (e.toHom.map_rel adj)).2
  apply red
  apply complete hW high dom inj
  · intro x used hu
    obtain ⟨z,hz,hzu⟩ := not_subset.mp
      (show ¬ commonNeighbours G (φ (a x)) (φ (b x)) ⊆ used from
        fun h => (both x).not_gt ((card_le_card h).trans_lt hu))
    have pair := (mem_commonNeighbors _ _ _ _).mp hz
    refine ⟨z,hzu,?_⟩
    intro w hw
    rcases core_neighbour_cases H W high dom x w hw with rfl|rfl
    · exact pair.1.symm
    · exact pair.2.symm
  · intro x y hxy used hu
    let P (u : Outside W) := G.neighborFinset (φ (a u)) \ used
    have many' (u : Outside W) : 2*n ≤ (P u).card := by
      have h := many (a u)
      have := card_sdiff_add_card_inter (G.neighborFinset (φ (a u))) used
      have : (G.neighborFinset (φ (a u)) ∩ used).card ≤ used.card :=
        card_le_card inter_subset_right
      unfold P
      omega
    obtain ⟨z,hz,t,ht,hzt⟩ := cross_edge H G W hW high dom red blue _ _ (many' x) (many' y)
    have fit (u v : Outside W) (uv : H.Adj u v) (z) (hz : z ∈ P u) : Fits H G W φ u z := by
      intro w hw
      rw [paired_unique_anchor H W high dom u v uv w hw]
      exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1).symm
    exact ⟨z,(mem_sdiff.mp hz).2,t,(mem_sdiff.mp ht).2,hzt,
      fit x y hxy z hz,fit y x hxy.symm t ht⟩
/-- Erdős Problem 800, with the smaller explicit constant: every graph on
`n` vertices with no adjacent pair of degree at least three has diagonal
Ramsey number at most `6n−2`. -/
theorem erdos_800 (n : ℕ) (H : SimpleGraph (Fin n))
    (hH : NoAdjacentHighDegree H) : RamseyFor H (6 * n - 2) := by
  classical
  intro G
  by_cases hn : n = 0
  · subst n
    left
    exact SimpleGraph.IsContained.of_isEmpty
  let D : Finset (Fin (6 * n - 2)) := univ.filter fun v ↦ 3 * n - 1 ≤ G.degree v
  by_cases hD : 3 * n - 1 ≤ D.card
  · obtain ⟨U, hUD, hUcard⟩ := exists_subset_card_eq hD
    have hdense : ∀ u ∈ U, 3 * n - 1 ≤ G.degree u := by
      intro u hu
      have huD := hUD hu
      simpa [D] using huD
    exact oneColorRamsey H hH G U hUcard hdense
  · have hDlt : D.card < 3 * n - 1 := Nat.lt_of_not_ge hD
    let B : Finset (Fin (6 * n - 2)) := univ \ D
    have hBcard : 3 * n - 1 ≤ B.card := by
      have heq : B.card = 6 * n - 2 - D.card := by
        rw [show B = univ \ D by rfl, card_sdiff]
        simp
      omega
    obtain ⟨U, hUB, hUcard⟩ := exists_subset_card_eq hBcard
    let _ : DecidableRel Gᶜ.Adj := Classical.decRel _
    have hdense : (by classical exact ∀ u ∈ U, 3 * n - 1 ≤ Gᶜ.degree u) := by
      intro u hu
      have huB := hUB hu
      have huD : u ∉ D := (mem_sdiff.mp huB).2
      have hulow : G.degree u < 3 * n - 1 := by simp [D] at huD; omega
      rw [SimpleGraph.degree_compl]
      simp only [Fintype.card_fin]
      omega
    rcases oneColorRamsey H hH Gᶜ U hUcard hdense with hblue | hred
    · exact Or.inr hblue
    · left
      simpa using hred

end

end E800P

namespace OMA800Bridge

theorem diagonal_bound (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = n)
    (hG : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    SimpleGraph.diagonalGraphRamsey G ≤ 6*n - 2 := by
  classical
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hV)
  let H : SimpleGraph (Fin n) := G.map e.toEmbedding
  let iso : G ≃g H := SimpleGraph.Iso.map e G
  have hdeg : ∀ x : Fin n, H.degree x = G.degree (iso.symm x) := by
    intro x
    convert (SimpleGraph.Iso.degree_eq iso.symm x).symm
  have hH : E800P.NoAdjacentHighDegree H := by
    unfold E800P.NoAdjacentHighDegree
    intro x y hxy
    have hxy' : G.Adj (iso.symm x) (iso.symm y) := iso.symm.map_adj_iff.mpr hxy
    have h := hG _ _ hxy'
    rcases not_and_or.mp h with h1 | h1
    · left
      have h2 : G.degree (iso.symm x) < 3 := by omega
      convert h2 using 1
      convert hdeg x using 2
    · right
      have h2 : G.degree (iso.symm y) < 3 := by omega
      convert h2 using 1
      convert hdeg y using 2
  have hR := E800P.erdos_800 n H hH
  have hle : SimpleGraph.diagonalGraphRamsey G ≤ 6 * n - 2 := by
    apply Nat.sInf_le
    intro C
    rcases hR C with h | h
    · exact Or.inl (iso.isContained.trans h)
    · exact Or.inr (iso.isContained.trans h)
  exact hle

end OMA800Bridge

theorem OMA.solution : type_of% @Erdos800.erdos_800 := by
  refine ⟨6, by norm_num, ?_⟩
  intro n V _ G _ hV hG
  have hle : SimpleGraph.diagonalGraphRamsey G ≤ 6*n :=
    (OMA800Bridge.diagonal_bound n V G hV hG).trans (Nat.sub_le _ _)
  exact_mod_cast hle
