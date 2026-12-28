import Mathlib

/-!
# Translation-invariant L¹-isomorphs: complemented?

Source: https://numdam.org/item/CM_1981__43_1_133_0.pdf#page=11
Credit: @SkylerIreland

Let `G` be an uncountable compact Hausdorff abelian group, let `μ` be a Haar measure on `G`, and
let `E` be a complex-linear subspace of `L¹(G; ℂ) = L¹(μ)` that is invariant under every
translation `f ↦ f(g + ·)` (`g ∈ G`). If `E` is isomorphic as a complex topological vector space
to `L¹(G; ℂ)` (with the subspace topology), must `E` be complemented in `L¹(G; ℂ)`?

The translation by `g` acts on `L¹(μ)` by composition with the measure-preserving map `x ↦ g + x`.
Complemented means that some continuous linear map from `L¹(μ)` onto `E` fixes `E` pointwise
(`Submodule.ClosedComplemented`). The group is written additively, with its Borel σ-algebra.
-/

namespace OMA.S_translation_invariant_l1_isomorphs_complemented_p_0100

open MeasureTheory

theorem main : ∀ (G : Type) [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure], Uncountable G →
    ∀ E : Submodule ℂ (Lp ℂ 1 μ),
      (∀ (g : G), ∀ f ∈ E, Lp.compMeasurePreserving (fun x => g + x)
        (measurePreserving_add_left μ g) f ∈ E) →
      Nonempty (E ≃L[ℂ] Lp ℂ 1 μ) → E.ClosedComplemented := by
  sorry

end OMA.S_translation_invariant_l1_isomorphs_complemented_p_0100
