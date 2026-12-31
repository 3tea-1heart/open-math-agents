-- corrects: mo-322136
import Mathlib

/-!
# Does the pushforward of the Haar measure of a semisimple compact Lie group along a character determine the character?

Source: https://mathoverflow.net/questions/322136
Credit: @yhay81

The question. Let `G` be a connected compact semisimple Lie group, let `V` be a faithful
(finite-dimensional, complex, continuous) representation of `G` with character `χ : G → ℂ`, and let
`μ` be the normalized Haar measure of `G`. Does the measure `χ_* μ` on `ℂ` uniquely determine the
character `χ`?

The theorem below states the affirmative answer in full: for every such `G`, if two faithful
representations of the same group `G` have characters with the same pushforward of `μ`, then the two
characters are the same function on `G`.

What was wrong with the former edition: it stated only the first remark of the question, that on the
circle all the characters `z ↦ z ^ n` with `n ≠ 0` give the same measure. The circle is not
semisimple, so that is a case which the question excludes.

Conventions.
* `G` is a real Lie group: a smooth manifold without boundary, modelled on a finite-dimensional real
  vector space `E`, with smooth multiplication and inverse. It is Hausdorff, compact and connected.
* Semisimple is expressed by: the centre of `G` is finite. For a compact connected Lie group this is
  equivalent to semisimplicity (a standard fact: its Lie algebra is the sum of the Lie algebra of
  the centre and a semisimple ideal; see for example Bröcker and tom Dieck, Representations of
  Compact Lie Groups).
* `G` carries its Borel σ-algebra, and `μ` is a Haar measure of total mass `1`. Since `G` is compact,
  there is exactly one such measure, and it is both left and right invariant.
* A representation is a continuous homomorphism into the complex square matrices indexed by a finite
  type (for a group, the values are automatically invertible). It is faithful when it is injective.
  Its character is the trace. The dimensions of the two representations are not assumed equal.

The statement is false. An automorphism of `G` preserves the normalized Haar measure, so `χ` and
`χ ∘ φ` always have the same pushforward, while they can be different functions if the automorphism
`φ` is not inner. The question asks for the character itself and makes no exception for characters
that differ by an automorphism of `G`. The refutation uses `G = SU(2) × SU(2)`, realized as pairs of
unit quaternions, with the exchange of the two factors as `φ` and the faithful six-dimensional
representation `(g, h) ↦ diag(g, g, h)`. (The standard representation of `SU(3)` and its dual behave
in the same way, with an irreducible representation; the product was chosen because it is easier to
formalize.) The argument is our own; the source has no answer, and its comments treat finite groups
and `SU(2)`.
-/

namespace OMA.S_mo_322136_c2

open MeasureTheory Manifold ContDiff

/-- For every compact connected semisimple Lie group `G` with normalized Haar measure `μ`, two
faithful representations `ρ` and `σ` of `G` whose characters push `μ` forward to the same measure
on `ℂ` have the same character. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
      [T2Space G] [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      Finite (Subgroup.center G) →
      ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ),
        Continuous ρ → Continuous σ → Function.Injective ρ → Function.Injective σ →
        Measure.map (fun g => (ρ g).trace) μ = Measure.map (fun g => (σ g).trace) μ →
        ∀ g, (ρ g).trace = (σ g).trace := by
  sorry

end OMA.S_mo_322136_c2
