-- corrects: mo-296905
import Mathlib

/-!
# Disintegration of the convolution of two probability measures

Source: https://mathoverflow.net/questions/296905
Credit: @yhay81

Question. Let `N` be a closed normal subgroup of a topological group `G` and `p : G → G ⧸ N` the
projection. For Borel probabilities `μ`, `ν` on `G` with disintegrations `(μ_h)`, `(ν_h)` along `p`,
is it possible to express `(μ * ν)_h` in terms of the families `(μ_h)` and `(ν_h)`?

The former edition asked only for a rule that receives the families of measures and nothing about the
quotient measures `p_* μ`, `p_* ν`, not even their null sets. Asked in a comment by Iosif Pinelis
whether the expression may involve the quotient measures, the asker replied: I don't think
I want that. This edition answers both readings, for every Polish group `G` and every closed
normal subgroup `N`.

1. With the quotient measures allowed: yes. Let `γ_h` be a disintegration of `p_* μ × p_* ν` along
   the multiplication of `G ⧸ N`. Then, for almost every `h`, `(μ * ν)_h` is the integral of
   `μ_a * ν_b` over `(a, b)` with respect to `γ_h`. The needed disintegrations exist.
2. With the families alone: `(μ * ν)_h` is determined by them (up to null sets) if and only if
   `N` is trivial or the whole group. The quotient measures of the two compared pairs are required
   to have the same null sets, because a family is only determined up to such sets.

Conventions. The source leaves the topological conditions open, up to the disintegration theorem
being applicable; we take `G` Polish, where every Borel probability is regular. The measurable
space on `G ⧸ N` is Mathlib's quotient one, which is the Borel one here. A family is a Markov
kernel, that is, `h ↦ μ_h B` is measurable for Borel `B`.

The answer by R W gives the formula of part 1 when the quotient measures are purely atomic; the
answer by Iosif Pinelis gives an example in the plane for the negative direction of part 2. The
closing question of the source, whether the semigroup property of a convolution semigroup is
transmitted in some way to the fibres, is not treated.
-/

namespace OMA.S_mo_296905_c2

open MeasureTheory ProbabilityTheory

/-- `K` is a disintegration of `μ` along `f`: a measurable family of probabilities, almost all
concentrated on the fibres of `f`, which integrates to `μ` against the image measure. -/
def IsDisintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (μ : Measure X) (K : Kernel Y X) : Prop :=
  IsMarkovKernel K ∧ (∀ᵐ y ∂(μ.map f), K y (f ⁻¹' {y})ᶜ = 0) ∧
    ∀ B, MeasurableSet B → μ B = ∫⁻ y, K y B ∂(μ.map f)

/-- The projection `G → G ⧸ N`. -/
def proj {G : Type*} [Group G] (N : Subgroup G) : G → G ⧸ N := fun g => (g : G ⧸ N)

/-- The fibre families of `μ` and `ν` alone determine the fibre family of `μ * ν`: two pairs of
probabilities with the same families, and quotient measures with the same null sets, have
convolutions with almost everywhere equal families. -/
def FamiliesDetermine {G : Type*} [Group G] [MeasurableSpace G] (N : Subgroup G) : Prop :=
  ∀ (μ μ' ν ν' : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (K L M M' : Kernel (G ⧸ N) G),
    μ.map (proj N) ≪ μ'.map (proj N) → μ'.map (proj N) ≪ μ.map (proj N) →
    ν.map (proj N) ≪ ν'.map (proj N) → ν'.map (proj N) ≪ ν.map (proj N) →
    IsDisintegration (proj N) μ K → IsDisintegration (proj N) μ' K →
    IsDisintegration (proj N) ν L → IsDisintegration (proj N) ν' L →
    IsDisintegration (proj N) (μ.mconv ν) M → IsDisintegration (proj N) (μ'.mconv ν') M' →
    ∀ᵐ h ∂((μ.mconv ν).map (proj N)), M h = M' h

theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
    -- existence of disintegrations along the projection
    (∀ (μ : Measure G) [IsProbabilityMeasure μ], ∃ K, IsDisintegration (proj N) μ K) ∧
    -- the formula with the quotient measures
    (∀ (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∃ γ, IsDisintegration (fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2)
        ((μ.map (proj N)).prod (ν.map (proj N))) γ) ∧
      ∀ (K L M : Kernel (G ⧸ N) G) (γ : Kernel (G ⧸ N) ((G ⧸ N) × (G ⧸ N))),
        IsDisintegration (proj N) μ K → IsDisintegration (proj N) ν L →
        IsDisintegration (proj N) (μ.mconv ν) M →
        IsDisintegration (fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2)
          ((μ.map (proj N)).prod (ν.map (proj N))) γ →
        ∀ᵐ h ∂((μ.mconv ν).map (proj N)), ∀ B, MeasurableSet B →
          M h B = ∫⁻ q, ((K q.1).mconv (L q.2)) B ∂(γ h)) ∧
    -- without the quotient measures
    (FamiliesDetermine N ↔ N = ⊥ ∨ N = ⊤) := by
  sorry

end OMA.S_mo_296905_c2
