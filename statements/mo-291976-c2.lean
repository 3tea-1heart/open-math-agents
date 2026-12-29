-- corrects: mo-291976
import Mathlib

/-!
# An operator-valued Egoroff theorem

Source: https://mathoverflow.net/questions/291976
Credit: @yhay81

The source states an Egoroff theorem for functions with values in `B(H)`, `H` a separable Hilbert
space, gives a proof, and says that it will probably also hold when `B(H)` is replaced by a von
Neumann algebra `M` with separable predual. It asks for comments on this claim.

`EgoroffIn M` below is the statement of the source with all operators taken in `M`. The theorem
settles both cases: the statement holds for `B(H)` (all of `H →L[ℂ] H`) for every separable `H`,
and it is not true for every von Neumann algebra on a separable Hilbert space.

The former edition is the classical Egoroff theorem for real functions on `ℝ` and contains no
operator-valued function.

Conventions.
* Measurable means measurable for the Borel sigma-algebra of the weak operator topology. The source
  recalls that for separable `H` the strong operator topology gives the same sigma-algebra.
* A positive trace class operator is a positive `ρ` whose diagonal in a Hilbert basis `b` is
  summable, and `ω(x)` is the trace of `ρ x`, computed in `b`. Both are independent of `b`.
* For a von Neumann algebra `M` the projection `p` is required to lie in `M`, and `ω` is the
  restriction to `M` of such a functional. A von Neumann algebra on a separable Hilbert space has
  separable predual.
* The supremum of the norms is taken in `[0, ∞]`.

The proof for `B(H)` follows the one in the source. For the second part, `M` consists of the operators
on `L²[0,1)` that commute with multiplication by the indicators of a sequence of dyadic intervals.
These intervals sweep over `[0,1)` again and again with lengths tending to `0`. The functions `φ n`
are constant in `t`, equal to these multiplication operators, and `ψ = 0`.

Yemon Choi asks in a comment about dual Banach spaces in place of `B(H)`. This is not treated.
-/

namespace OMA.S_mo_291976_c2

open MeasureTheory Filter Topology

universe u v

/-- The trace of `T`, computed in the Hilbert basis `b`. -/
noncomputable def traceIn {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' i, inner ℂ (b i) (T (b i))

/-- The operator-valued Egoroff statement of the source, for operators in `M`. -/
def EgoroffIn {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Set (H →L[ℂ] H)) : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℕ → Ω → H →L[ℂ] H) (ψ : Ω → H →L[ℂ] H),
    (∀ n t, φ n t ∈ M) → (∀ t, ψ t ∈ M) →
    -- each `φ n` is measurable for the Borel sigma-algebra of the weak operator topology
    (∀ n, @Measurable Ω (H →WOT[ℂ] H) _ (borel (H →WOT[ℂ] H))
      (fun t => ContinuousLinearMapWOT.ofCLM (φ n t))) →
    -- `φ n` converges to `ψ` pointwise in the strong operator topology
    (∀ t x, Tendsto (fun n => φ n t x) atTop (𝓝 (ψ t x))) →
    -- `ρ` is a positive trace class operator
    ∀ (ι : Type) (b : HilbertBasis ι ℂ H) (ρ : H →L[ℂ] H), ρ.IsPositive →
    Summable (fun i => inner ℂ (b i) (ρ (b i))) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ (E : Set Ω) (p : H →L[ℂ] H), MeasurableSet E ∧ p ∈ M ∧ IsStarProjection p ∧
      μ E < ENNReal.ofReal ε ∧ ‖traceIn b (ρ * (1 - p))‖ < δ ∧
      Tendsto (fun n => ⨆ t ∈ Eᶜ, ‖(φ n t - ψ t) * p‖ₑ) atTop (𝓝 0)

/-- The Egoroff statement holds in `B(H)` for every separable Hilbert space `H`, but not in every
von Neumann algebra on a separable Hilbert space. -/
theorem main :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H], EgoroffIn.{u, v} (Set.univ : Set (H →L[ℂ] H))) ∧
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H),
      EgoroffIn.{0, 0} (M : Set (H →L[ℂ] H))) := by
  sorry

end OMA.S_mo_291976_c2
