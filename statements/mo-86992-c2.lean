-- corrects: mo-86992
import Mathlib

/-!
# Infima of conditional densities after disintegration

Source: https://mathoverflow.net/questions/86992
Credit: @yhay81

The source takes a Borel probability measure `μ` on the open unit square with the disintegration
`μ(B) = ∫ μ_y(B ∩ L_y) dP(y)` over the horizontal intervals `L_y = (0,1) × {y}`, and assumes that `μ_y` has a
density `ρ_y` for each `y`. Question 1: is `ρ(x, y) = ρ_y(x)` Borel measurable? Question 2: is
`f(y) = inf_x ρ_y(x)` Borel measurable? An answer is welcome even when each `ρ_y` is continuous.

The former edition claimed joint measurability for every pointwise choice of the densities, which fails after
a change on a null set of each fibre, and it left out Question 2. A density is determined only up to a null set,
so the answer depends on the choice of `ρ_y`. This edition states it for both questions:
1. the densities can always be chosen so that `ρ` and `f` are both Borel measurable;
2. if each `ρ_y` is continuous, then `ρ` and `f` are Borel measurable;
3. for an arbitrary choice `ρ` need not be Borel measurable;
4. even if `ρ` is Borel measurable, `f` need not be Borel measurable.

Conventions: `I` is the interval `(0,1)` with its Borel sets and Lebesgue measure `leb`. The measure `μ_y` on
`L_y` is written as a measure `κ y` on the `x`-coordinate. As usual for conditional measures, `y ↦ μ_y(B)` is
Borel measurable for each Borel set `B`. Densities are real-valued, nonnegative and Borel in `x`.

The answer by Aventinus on the source page treats Question 1 and the infimum for continuous densities. The answer
by Julian Newman separates the two readings 1 and 4 of Question 2, gives the modified density for 1, and says
that `f` is Lebesgue measurable but not necessarily Borel measurable for 4. That Lebesgue measurability is not
part of this edition.
-/

open MeasureTheory

namespace OMA.S_mo_86992_c2

/-- The open unit interval. -/
abbrev I := Set.Ioo (0 : ℝ) 1

/-- Lebesgue measure on the open unit interval. -/
noncomputable def leb : Measure I := Measure.comap (Subtype.val : I → ℝ) volume

/-- `μ` is a Borel probability measure on the square with factor measure `P` and conditional probability
measures `κ y` on the horizontal intervals: `μ(B) = ∫ κ_y {x | (x, y) ∈ B} dP(y)` for all Borel `B`. -/
structure IsDisintegration (μ : Measure (I × I)) (P : Measure I) (κ : I → Measure I) : Prop where
  prob : IsProbabilityMeasure μ
  prob_factor : IsProbabilityMeasure P
  prob_cond : ∀ y, IsProbabilityMeasure (κ y)
  measurable_cond : ∀ B : Set I, MeasurableSet B → Measurable (fun y => κ y B)
  disintegrate : ∀ B : Set (I × I), MeasurableSet B → μ B = ∫⁻ y, κ y {x | (x, y) ∈ B} ∂P

/-- For each `y`, the function `x ↦ ρ x y` is a density of `κ y` with respect to Lebesgue measure. -/
def IsDensity (κ : I → Measure I) (ρ : I → I → ℝ) : Prop :=
  ∀ y, Measurable (fun x => ρ x y) ∧ (∀ x, 0 ≤ ρ x y) ∧
    κ y = leb.withDensity (fun x => ENNReal.ofReal (ρ x y))

/-- Joint Borel measurability of `ρ`, as in Question 1. -/
def JointlyBorel (ρ : I → I → ℝ) : Prop := Measurable (fun z : I × I => ρ z.1 z.2)

/-- Borel measurability of `f(y) = inf_x ρ(x, y)`, as in Question 2. -/
def InfBorel (ρ : I → I → ℝ) : Prop := Measurable (fun y : I => ⨅ x : I, ρ x y)

/-- The answer to Questions 1 and 2, for a suitable choice of the densities, for continuous densities, and for
an arbitrary choice. -/
theorem main :
    (∀ μ P κ, IsDisintegration μ P κ → (∃ ρ, IsDensity κ ρ) →
      ∃ ρ, IsDensity κ ρ ∧ JointlyBorel ρ ∧ InfBorel ρ) ∧
    (∀ μ P κ ρ, IsDisintegration μ P κ → IsDensity κ ρ → (∀ y, Continuous (fun x => ρ x y)) →
      JointlyBorel ρ ∧ InfBorel ρ) ∧
    (∃ μ P κ ρ, IsDisintegration μ P κ ∧ IsDensity κ ρ ∧ ¬ JointlyBorel ρ) ∧
    (∃ μ P κ ρ, IsDisintegration μ P κ ∧ IsDensity κ ρ ∧ JointlyBorel ρ ∧ ¬ InfBorel ρ) := by
  sorry

end OMA.S_mo_86992_c2
