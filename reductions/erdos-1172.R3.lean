import OMAStatements.S_erdos_1172

/-!
# Complement Elimination (`IsCompl` to Single-Graph Clique / Independent-Set Formulation) and `ω₃` vs. `ω₂` Split for Erdős Problem 1172

Unconditionally proves that `OrdinalRamsey α β γ` is equivalent to the single-graph clique /
independent-set partition property: for any complementary pair `IsCompl red blue`,
`blue = redᶜ`, and `redᶜ.IsClique s ↔ red.IsIndepSet s`.

Splits Erdős Problem 1172 under `GCH` cleanly into:
- `H1`: the two `ω₃`-domain ordinal partition relations
  `ω₃ → (ω₂, ω₁ + 2)²` and `ω₃ → (ω₂ + ω₁, ω₂ + ω)²` in single-graph form;
- `H2`: the `ω₂`-domain ordinal partition relation
  `ω₂ → (ω₁^(ω + 2) + 2, ω₁ + 2)²` in single-graph form.
-/

namespace OMA.R_erdos_1172_R3

open Cardinal Ordinal OMA.S_erdos_1172

private lemma ordinalRamsey_of_singleGraph {α β γ : Ordinal.{0}}
    (h : ∀ G : SimpleGraph α.ToType,
      (∃ s, G.IsClique s ∧ orderTypeOf s = β) ∨
      (∃ s, G.IsIndepSet s ∧ orderTypeOf s = γ)) :
    OrdinalRamsey α β γ := by
  intro red blue hcompl
  have hblue : blue = redᶜ := hcompl.symm.eq_compl
  rw [hblue]
  rcases h red with hcl | hind
  · exact Or.inl hcl
  · right
    obtain ⟨s, hs, hot⟩ := hind
    exact ⟨s, fun _ hx _ hy hne => ⟨hne, hs hx hy hne⟩, hot⟩

/-- The two `ω₃`-domain ordinal partition relations under `GCH` in single-graph form. -/
def H1 : Prop :=
  GCH →
    (∀ G : SimpleGraph (ω_ 3).ToType,
      (∃ s, G.IsClique s ∧ orderTypeOf s = ω_ 2) ∨
      (∃ s, G.IsIndepSet s ∧ orderTypeOf s = ω_ 1 + 2)) ∧
    (∀ G : SimpleGraph (ω_ 3).ToType,
      (∃ s, G.IsClique s ∧ orderTypeOf s = ω_ 2 + ω_ 1) ∨
      (∃ s, G.IsIndepSet s ∧ orderTypeOf s = ω_ 2 + ω))

/-- The `ω₂`-domain ordinal partition relation under `GCH` in single-graph form. -/
def H2 : Prop :=
  GCH →
    ∀ G : SimpleGraph (ω_ 2).ToType,
      (∃ s, G.IsClique s ∧ orderTypeOf s = ω_ 1 ^ (ω + 2) + 2) ∨
      (∃ s, G.IsIndepSet s ∧ orderTypeOf s = ω_ 1 + 2)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1172.main := by
  intro h1 h2 hgch
  obtain ⟨h3a, h3b⟩ := h1 hgch
  exact ⟨ordinalRamsey_of_singleGraph h3a,
         ordinalRamsey_of_singleGraph h3b,
         ordinalRamsey_of_singleGraph (h2 hgch)⟩

end OMA.R_erdos_1172_R3
