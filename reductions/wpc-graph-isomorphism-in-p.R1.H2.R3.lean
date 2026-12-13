import OMAReductions.R_wpc_graph_isomorphism_in_p_R1

/-!
# Reduction of `wpc-graph-isomorphism-in-p.R1.H2`

Proves unconditionally that:
1. Empty graphs `(g.n = 0 ∧ h.n = 0)` are always isomorphic (`isIsomorphic (g, h) = true`), and
   graphs of unequal order (`g.n ≠ h.n`) are never isomorphic (`isIsomorphic (g, h) = false`).
2. Every nonempty half-regular (`2 * (deg + 1) = n`) graph of diameter at most `3` has even order
   `n ≥ 6` (ruling out `n = 2` where degree `0` disconnects the graph, and `n = 4` where degree `1`
   traps every walk from vertex `0` inside a 2-vertex component).

Reduces `wpc-graph-isomorphism-in-p.R1.H2` to:
- `H1`: a polynomial-time order-comparison and empty-graph wrapper around any equal-order GI
  decider, and
- `H2`: a polynomial-time GI decider restricted to equal-order, even-order `n ≥ 6` half-regular
  diameter-≤3 large-clique highly-connected graph pairs.
-/

namespace OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R3

open OMA.S_wpc_graph_isomorphism_in_p

private lemma isIsomorphic_of_zero_zero {g h : FiniteGraph} (hg : g.n = 0) (hh : h.n = 0) :
    isIsomorphic (g, h) = true := by
  classical
  unfold isIsomorphic
  rw [decide_eq_true_iff]
  have : IsEmpty (Fin g.n) := by rw [hg]; infer_instance
  have : IsEmpty (Fin h.n) := by rw [hh]; infer_instance
  exact ⟨{
    toEquiv := Equiv.equivOfIsEmpty (Fin g.n) (Fin h.n)
    map_rel_iff' := fun {a} => isEmptyElim a
  }⟩

private lemma isIsomorphic_of_ne {g h : FiniteGraph} (hne : g.n ≠ h.n) :
    isIsomorphic (g, h) = false := by
  classical
  unfold isIsomorphic
  rw [decide_eq_false_iff_not]
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at hcard
  exact hne hcard

private lemma even_of_half_reg {g : FiniteGraph} (hpos : 0 < g.n)
    (hreg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) : Even g.n := by
  have h0 := hreg ⟨0, hpos⟩
  exact ⟨Nat.card (g.graph.neighborSet ⟨0, hpos⟩) + 1, by omega⟩

private lemma ne_two_of_half_reg_diam {g : FiniteGraph}
    (hreg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (hdiam : ∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) : g.n ≠ 2 := by
  intro hn2
  let u₀ : Fin g.n := ⟨0, by omega⟩
  let u₁ : Fin g.n := ⟨1, by omega⟩
  have hcard0 : Nat.card (g.graph.neighborSet u₀) = 0 := by
    have h0 := hreg u₀
    omega
  have hfin : (g.graph.neighborSet u₀).Finite := Set.toFinite _
  have hempty : IsEmpty (g.graph.neighborSet u₀) := by
    rcases Nat.card_eq_zero.mp hcard0 with h | h
    · exact h
    · exact absurd hfin.to_subtype (not_finite_iff_infinite.mpr h)
  have hno_adj : ∀ v, ¬ g.graph.Adj u₀ v := by
    intro v hadj
    exact hempty.false ⟨v, hadj⟩
  rcases hdiam u₀ u₁ with ⟨p, _⟩
  generalize hu : u₁ = v at p
  cases p with
  | nil =>
    have hval := congrArg Fin.val hu
    simp [u₀, u₁] at hval
  | cons hadj _ =>
    exact hno_adj _ hadj

private lemma walk_mem_pair {V : Type*} {G : SimpleGraph V} {u₀ w : V}
    (h0 : ∀ y, G.Adj u₀ y → y = w) (hw : ∀ y, G.Adj w y → y = u₀) :
    ∀ {x y : V}, G.Walk x y → (x = u₀ ∨ x = w) → (y = u₀ ∨ y = w)
  | _, _, .nil, hx => hx
  | _, _, .cons hadj p, hx => by
      apply walk_mem_pair h0 hw p
      rcases hx with rfl | rfl
      · exact Or.inr (h0 _ hadj)
      · exact Or.inl (hw _ hadj)

private lemma ne_four_of_half_reg_diam {g : FiniteGraph}
    (hreg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (hdiam : ∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) : g.n ≠ 4 := by
  intro hn4
  have hcard1 : ∀ u : Fin g.n, Nat.card (g.graph.neighborSet u) = 1 := by
    intro u
    have hu := hreg u
    omega
  let u₀ : Fin g.n := ⟨0, by omega⟩
  obtain ⟨hsub0, ⟨⟨w, hadj0w⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp (hcard1 u₀)
  have h0 : ∀ y, g.graph.Adj u₀ y → y = w := by
    intro y hy
    have heq : (⟨y, hy⟩ : g.graph.neighborSet u₀) = ⟨w, hadj0w⟩ := hsub0.elim _ _
    exact congrArg Subtype.val heq
  obtain ⟨hsubw, ⟨⟨w', hadjww'⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp (hcard1 w)
  have hw0_eq : w' = u₀ := by
    have heq : (⟨u₀, hadj0w.symm⟩ : g.graph.neighborSet w) = ⟨w', hadjww'⟩ := hsubw.elim _ _
    exact (congrArg Subtype.val heq).symm
  have hw : ∀ y, g.graph.Adj w y → y = u₀ := by
    intro y hy
    have heq : (⟨y, hy⟩ : g.graph.neighborSet w) = ⟨w', hadjww'⟩ := hsubw.elim _ _
    exact (congrArg Subtype.val heq).trans hw0_eq
  let v₁ : Fin g.n := ⟨1, by omega⟩
  let v₂ : Fin g.n := ⟨2, by omega⟩
  have hz : ∃ z : Fin g.n, z ≠ u₀ ∧ z ≠ w := by
    by_cases h : w = v₁
    · refine ⟨v₂, ?_, ?_⟩
      · intro heq; have hv := congrArg Fin.val heq; simp [v₂, u₀] at hv
      · rw [h]; intro heq; have hv := congrArg Fin.val heq; simp [v₂, v₁] at hv
    · refine ⟨v₁, ?_, Ne.symm h⟩
      intro heq; have hv := congrArg Fin.val heq; simp [v₁, u₀] at hv
  rcases hz with ⟨z, hz0, hzw⟩
  rcases hdiam u₀ z with ⟨p, _⟩
  rcases walk_mem_pair h0 hw p (Or.inl rfl) with rfl | rfl
  · exact hz0 rfl
  · exact hzw rfl

/-- Polynomial-time wrapper that directly decides empty-graph pairs `(0, 0)` and unequal-order
pairs `g.n ≠ h.n`, delegating equal positive-order pairs to a given polynomial-time decider `a`. -/
def H1 : Prop :=
  ∀ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
      (fun p =>
        if p.1.n = 0 ∧ p.2.n = 0 then true
        else if p.1.n ≠ p.2.n then false
        else a p))

/-- Decide GI in polynomial time on equal-order, even-order (`6 ≤ n`) half-regular diameter-≤3
graphs with a `(3n / 8)`-clique and `(n / 32)`-vertex-connectivity. -/
def H2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph,
      g.n = h.n → Even g.n → 6 ≤ g.n →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ u, 2 * (Nat.card (h.graph.neighborSet u) + 1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      Nonempty ((⊤ : SimpleGraph (Fin (3 * g.n / 8))) ↪g g.graph) →
      Nonempty ((⊤ : SimpleGraph (Fin (3 * h.n / 8))) ↪g h.graph) →
      (∀ D : Finset (Fin g.n), D.card < g.n / 32 → (g.graph.induce {v | v ∉ D}).Connected) →
      (∀ D : Finset (Fin h.n), D.card < h.n / 32 → (h.graph.induce {v | v ∉ D}).Connected) →
      a (g, h) = isIsomorphic (g, h)

theorem main : H1 → H2 → OMA.R_wpc_graph_isomorphism_in_p_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨a, ha_poly, ha_corr⟩
  refine ⟨fun p =>
      if p.1.n = 0 ∧ p.2.n = 0 then true
      else if p.1.n ≠ p.2.n then false
      else a p,
    h1 a ha_poly, ?_⟩
  intro g h gr hr gw hw gc hc gd hd
  dsimp only
  by_cases h00 : g.n = 0 ∧ h.n = 0
  · rw [if_pos h00]
    exact (isIsomorphic_of_zero_zero h00.1 h00.2).symm
  · rw [if_neg h00]
    by_cases hne : g.n ≠ h.n
    · rw [if_pos hne]
      exact (isIsomorphic_of_ne hne).symm
    · rw [if_neg hne]
      have heq : g.n = h.n := not_ne_iff.mp hne
      have hpos : 0 < g.n := by
        by_contra hle
        have hg0 : g.n = 0 := by omega
        exact h00 ⟨hg0, by omega⟩
      have heven : Even g.n := even_of_half_reg hpos gr
      have hne2 : g.n ≠ 2 := ne_two_of_half_reg_diam gr gw
      have hne4 : g.n ≠ 4 := ne_four_of_half_reg_diam gr gw
      have hge6 : 6 ≤ g.n := by
        rcases heven with ⟨k, hk⟩
        omega
      exact ha_corr g h heq heven hge6 gr hr gw hw gc hc gd hd

end OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R3
