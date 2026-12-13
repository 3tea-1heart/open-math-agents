import OMAStatements.S_opg_pentagon_problem

/-!
# Connected-Component, Bipartite-Discharge, and Bridgeless vs. Bridged Split for Nešetřil's Pentagon Problem

Unconditionally establishes two structural reductions for Nešetřil's Pentagon Problem:
1. **Connected-component reduction**: every cubic graph `G` of girth `≥ g` decomposes into
   connected cubic components `G.induce C.supp` of girth `≥ g`, and homomorphisms on each
   component glue to a global homomorphism `G →g C₅`.
2. **Bipartite discharge**: every bipartite component (`G.Colorable 2`) maps directly to `C₅` via
   `K₂ →g C₅`.

Splits the remaining connected non-bipartite cubic graphs of girth `≥ g` into:
- `H1`: bridgeless connected non-bipartite cubic graphs;
- `H2`: connected non-bipartite cubic graphs containing a bridge.
-/

open SimpleGraph

namespace OMA.R_opg_pentagon_problem_R2

open Classical

private lemma hom_C5_of_colorable2 {V : Type} {G : SimpleGraph V} (hcol : G.Colorable 2) :
    Nonempty (G →g cycleGraph 5) := by
  obtain ⟨c⟩ := hcol
  refine ⟨⟨fun v => if c v = 0 then (0 : Fin 5) else (1 : Fin 5), ?_⟩⟩
  intro u v hadj
  have hne : c u ≠ c v := c.valid hadj
  have hu : c u = 0 ∨ c u = 1 := by
    have hlt := (c u).isLt
    have : (c u).val = 0 ∨ (c u).val = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hv : c v = 0 ∨ c v = 1 := by
    have hlt := (c v).isLt
    have : (c v).val = 0 ∨ (c v).val = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  · exact absurd (hu0.trans hv0.symm) hne
  · rw [if_pos hu0, if_neg (by rw [hv1]; decide)]
    show (cycleGraph 5).Adj 0 1
    decide
  · rw [if_neg (by rw [hu1]; decide), if_pos hv0]
    show (cycleGraph 5).Adj 1 0
    decide
  · exact absurd (hu1.trans hv1.symm) hne

private lemma induce_comp_connected {V : Type} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    obtain ⟨v, hv⟩ := C.exists_rep
    exact ⟨⟨v, hv⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach : G.Reachable a.1 b.1 :=
    SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨p⟩ := hreach
  have hlift : ∀ {x y : V} (w : G.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
      (G.induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx hy; exact Reachable.refl _
    | @cons x z y hadj rest ih =>
      intro hx hy
      have hxz : G.connectedComponentMk z = C := by
        have hEq : G.connectedComponentMk z = G.connectedComponentMk x :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj.symm .nil⟩
        exact hEq.trans hx
      have hadj' : (G.induce C.supp).Adj ⟨x, hx⟩ ⟨z, hxz⟩ := hadj
      exact Reachable.trans ⟨SimpleGraph.Walk.cons hadj' .nil⟩ (ih hxz hy)
  exact hlift p a.2 b.2

private lemma induce_comp_regular {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (C : G.ConnectedComponent) :
    (G.induce C.supp).IsRegularOfDegree 3 := by
  intro u
  have hcard : ((G.induce C.supp).neighborFinset u).card = (G.neighborFinset u.1).card := by
    have himg : ((G.induce C.supp).neighborFinset u).image Subtype.val = G.neighborFinset u.1 := by
      ext w
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, _⟩, hadj, rfl⟩
        exact hadj
      · intro hadj
        have hwC : w ∈ C.supp := by
          have hEq : G.connectedComponentMk w = G.connectedComponentMk u.1 :=
            SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj.symm .nil⟩
          exact hEq.trans u.2
        exact ⟨⟨w, hwC⟩, hadj, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard, SimpleGraph.card_neighborFinset_eq_degree]
  exact hreg u.1

private lemma egirth_le_induce {V : Type} {G : SimpleGraph V} (S : Set V) :
    G.egirth ≤ (G.induce S).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v p hp
  have hq : (p.map (SimpleGraph.Embedding.induce S).toHom).IsCycle :=
    hp.map Subtype.val_injective
  have hle := SimpleGraph.egirth_le_length hq
  rw [SimpleGraph.Walk.length_map] at hle
  exact hle

private lemma glue_component_homs {V : Type} {G : SimpleGraph V}
    (φ : ∀ C : G.ConnectedComponent, G.induce C.supp →g cycleGraph 5) :
    Nonempty (G →g cycleGraph 5) := by
  have htr : ∀ (C₁ C₂ : G.ConnectedComponent) (h : C₁ = C₂) (x : V) (hx : x ∈ C₂.supp),
      φ C₂ ⟨x, hx⟩ = φ C₁ ⟨x, h ▸ hx⟩ := by
    rintro C _ rfl x hx
    rfl
  refine ⟨⟨fun v => φ (G.connectedComponentMk v) ⟨v, rfl⟩, ?_⟩⟩
  intro u v hadj
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj .nil⟩
  rw [htr (G.connectedComponentMk u) (G.connectedComponentMk v) hC v rfl]
  exact (φ (G.connectedComponentMk u)).map_rel hadj

/-- Bridgeless connected non-bipartite cubic graphs of high girth. -/
def H1 : Prop :=
  ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ a b : V, ¬ G.IsBridge s(a, b)) →
    G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5)

/-- Bridged connected non-bipartite cubic graphs of high girth. -/
def H2 : Prop :=
  ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∃ a b : V, G.IsBridge s(a, b)) →
    G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5)

theorem main : H1 → H2 → type_of% @OMA.S_opg_pentagon_problem.main := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
  refine ⟨max g₁ g₂, fun V _ G _ hreg hg => ?_⟩
  have hcomp : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp →g cycleGraph 5) := by
    intro C
    have hconnC : (G.induce C.supp).Connected := induce_comp_connected C
    have hregC : (G.induce C.supp).IsRegularOfDegree 3 := induce_comp_regular hreg C
    have hgC : ((max g₁ g₂ : ℕ) : ℕ∞) ≤ (G.induce C.supp).egirth :=
      le_trans hg (egirth_le_induce C.supp)
    by_cases hbip : (G.induce C.supp).Colorable 2
    · exact hom_C5_of_colorable2 hbip
    · by_cases hbr : ∃ a b : C.supp, (G.induce C.supp).IsBridge s(a, b)
      · exact h₂ C.supp (G.induce C.supp) hconnC hbip hbr hregC
          (le_trans (by exact_mod_cast le_max_right g₁ g₂) hgC)
      · push Not at hbr
        exact h₁ C.supp (G.induce C.supp) hconnC hbip hbr hregC
          (le_trans (by exact_mod_cast le_max_left g₁ g₂) hgC)
  exact glue_component_homs (fun C => Classical.choice (hcomp C))

end OMA.R_opg_pentagon_problem_R2
