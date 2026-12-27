import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1

-- Reduction opg-arc-disjoint-out-branching-and-in-branching.R2.H1.R1.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1

open scoped Classical

/-- Two height functions with fractional arc capacity. No integral choices,
paths or cut colours are required. The common denominator may depend on the root. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
    k + 1 ≤ Fintype.card V →
    (∀ S : Set V, S.Nonempty → (∃ z, z ∉ S) →
      k ≤ {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}.ncard) →
    ∀ u : V, ∃ (r b : V → ℕ) (L : Bool × {v : V // v ≠ u} → Finset (V × V))
      (q : ℕ) (w : Bool × {v : V // v ≠ u} → V × V → ℕ),
      0 < q ∧
      (∀ v, ∀ p ∈ L (true, v), ∃ x, p = (x, v.val) ∧ D.Adj x v.val ∧ r x < r v.val) ∧
      (∀ v, ∀ p ∈ L (false, v), ∃ x, p = (v.val, x) ∧ D.Adj v.val x ∧ b x < b v.val) ∧
      (∀ i, q ≤ ∑ p ∈ L i, w i p) ∧
      (∀ p, (∑ i, w i p) ≤ q)

/-- Abstract double counting. Weights outside a list are allowed and
only consume column capacity. This has no graph or ordering hypotheses. -/
def H2 : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq A] (L : I → Finset A)
    (q : ℕ) (w : I → A → ℕ), 0 < q →
    (∀ i, q ≤ ∑ p ∈ L i, w i p) → (∀ p, (∑ i, w i p) ≤ q) →
    ∀ s : Finset I, s.card ≤ (s.biUnion L).card

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1.H1 := by
  classical
  rintro ⟨k, hk, layers⟩ count
  refine ⟨k, hk, ?_⟩
  intro V _ D hv hc u
  obtain ⟨r, b, L, q, w, hq, hr, hb, rows, cols⟩ := layers V D hv hc u
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
    (count _ _ L q w hq rows cols)
  refine ⟨Set.range (fun v : {v : V // v ≠ u} => f (true, v)), ?_⟩
  intro S hn hu
  constructor
  · intro _
    obtain ⟨y, hy, low⟩ := Set.exists_min_image S r (Set.toFinite S) hn
    let v : {v : V // v ≠ u} := ⟨y, fun h => hu (h ▸ hy)⟩
    obtain ⟨x, eq, edge, lt⟩ := hr v _ (hf (true, v))
    exact ⟨x, fun hx => (low x hx).not_gt lt, y, hy, edge, v, eq⟩
  · intro _
    obtain ⟨y, hy, low⟩ := Set.exists_min_image S b (Set.toFinite S) hn
    let v : {v : V // v ≠ u} := ⟨y, fun h => hu (h ▸ hy)⟩
    obtain ⟨x, eq, edge, lt⟩ := hb v _ (hf (false, v))
    refine ⟨x, fun hx => (low x hx).not_gt lt, y, hy, edge, ?_⟩
    rintro ⟨z, hz⟩
    have bad : true = false := congrArg Prod.fst (inj (hz.trans eq.symm))
    cases bad

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1

