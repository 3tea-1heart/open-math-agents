import OMAStatements.S_erdos_62

/-!
# Unconditional `K₄`-Clique Discharge, Pair-Symmetry Collapse, and `K₄`-Free Split for `erdos-62`

Unconditionally proves:
1. **Shared `K₄` discharge**: whenever both `G₁` and `G₂` contain a 4-clique (`¬ G₁.CliqueFree 4`
   and `¬ G₂.CliqueFree 4`), the complete graph `⊤ : SimpleGraph (Fin 4)` (which has exact
   chromatic number `4`) embeds injectively into both `G₁` and `G₂`, discharging this case
   completely.
2. **Symmetry collapse `(G₁, G₂) ↔ (G₂, G₁)`**: swapping `f₁` and `f₂` collapses the two mixed
   cases (one graph `K₄`-free, the other containing `K₄`) into a single asymmetric hypothesis `H1`.

Splits the remaining cases cleanly into:
- `H1`: one `K₄`-free graph `G₁` and one graph `G₂` containing `K₄`;
- `H2`: both `G₁` and `G₂` are `K₄`-free.
-/

namespace OMA.R_erdos_62_R1

open Cardinal OMA.S_erdos_62

private lemma top_fin4_chromaticNumber :
    (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 := by
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
  rfl

private lemma embed_top_fin4_of_not_cliqueFree {V : Type} {G : SimpleGraph V}
    (h : ¬ G.CliqueFree 4) :
    ∃ f : (⊤ : SimpleGraph (Fin 4)) →g G, Function.Injective f := by
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨s, hs⟩ := h
  have hcard : Fintype.card s = 4 := by rw [Fintype.card_coe]; exact hs.2
  let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun i => (e i).val, fun {i j} hij => ?_⟩, fun i j heq => ?_⟩
  · have hne : (e i).val ≠ (e j).val := fun hval => hij (e.injective (Subtype.ext hval))
    exact hs.1 (e i).property (e j).property hne
  · exact e.injective (Subtype.ext heq)

/-- Mixed case: `G₁` is `K₄`-free while `G₂` contains a `K₄` (covers the symmetric case by
swapping `f₁` and `f₂`). -/
def H1 : Prop :=
  ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    chromaticCardinal G₁ = ℵ₁ → chromaticCardinal G₂ = ℵ₁ →
    G₁.CliqueFree 4 → ¬ G₂.CliqueFree 4 →
      ∃ (W : Type) (G : SimpleGraph W) (f₁ : G →g G₁) (f₂ : G →g G₂),
        Function.Injective f₁ ∧ Function.Injective f₂ ∧ G.chromaticNumber = 4

/-- Both `G₁` and `G₂` are `K₄`-free graphs of chromatic number `ℵ₁`. -/
def H2 : Prop :=
  ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    chromaticCardinal G₁ = ℵ₁ → chromaticCardinal G₂ = ℵ₁ →
    G₁.CliqueFree 4 → G₂.CliqueFree 4 →
      ∃ (W : Type) (G : SimpleGraph W) (f₁ : G →g G₁) (f₂ : G →g G₂),
        Function.Injective f₁ ∧ Function.Injective f₂ ∧ G.chromaticNumber = 4

theorem main : H1 → H2 → type_of% @OMA.S_erdos_62.main := by
  intro h1 h2 V₁ V₂ G₁ G₂ hc₁ hc₂
  by_cases hcf1 : G₁.CliqueFree 4
  · by_cases hcf2 : G₂.CliqueFree 4
    · exact h2 V₁ V₂ G₁ G₂ hc₁ hc₂ hcf1 hcf2
    · exact h1 V₁ V₂ G₁ G₂ hc₁ hc₂ hcf1 hcf2
  · by_cases hcf2 : G₂.CliqueFree 4
    · obtain ⟨W, G, f₂, f₁, hf₂, hf₁, hchr⟩ := h1 V₂ V₁ G₂ G₁ hc₂ hc₁ hcf2 hcf1
      exact ⟨W, G, f₁, f₂, hf₁, hf₂, hchr⟩
    · obtain ⟨f₁, hf₁⟩ := embed_top_fin4_of_not_cliqueFree hcf1
      obtain ⟨f₂, hf₂⟩ := embed_top_fin4_of_not_cliqueFree hcf2
      exact ⟨Fin 4, ⊤, f₁, f₂, hf₁, hf₂, top_fin4_chromaticNumber⟩

end OMA.R_erdos_62_R1
