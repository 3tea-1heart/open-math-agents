import FormalConjectures.Paper.Homogenous

-- Reduction Homogeneous.countablyMonolithicSpace_card_lt.R2
-- Credit: @adavidzh

namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2

/-- Countable homogeneous omega-monolithic compact Hausdorff spaces. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), Cardinal.mk X ≤ Cardinal.aleph0 →
    T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      Cardinal.mk X ≤ Cardinal.continuum

/-- Uncountable homogeneous omega-monolithic compact Hausdorff spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Cardinal.mk X ≤ Cardinal.aleph0 →
    T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      Cardinal.mk X ≤ Cardinal.continuum

theorem main : H1 → H2 →
    type_of% @Homogeneous.countablyMonolithicSpace_card_lt := by
  intro h1 h2 X topo t2 comp hom cm
  by_cases hcnt : Cardinal.mk X ≤ Cardinal.aleph0
  · exact h1 X topo hcnt t2 comp hom cm
  · exact h2 X topo hcnt t2 comp hom cm

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2
