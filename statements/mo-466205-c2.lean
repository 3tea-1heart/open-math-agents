-- corrects: mo-466205
import Mathlib

/-!
# Uniquely geodesic proper spaces without a 1-separated, (1-ε)-dense set

Source: https://mathoverflow.net/questions/466205
Credit: @yhay81

The source asks when a metric space `M` has the following property: there are `ε > 0` and a set `S ⊆ M`
with `ρ(x,y) ≥ 1` for all distinct `x, y ∈ S`, such that every `x ∈ M` has some `y ∈ S` with
`ρ(x,y) ≤ 1 - ε`. It asks in particular whether locally compact (uniquely) geodesic metric spaces have
this property. This edition answers that particular question: no. There is a locally compact, uniquely
geodesic metric space without the property, and it can even be chosen proper (all closed balls are
compact). A uniquely geodesic space is geodesic, so the example settles both readings of `(uniquely)`.

The general question, which metric spaces do have the property, is not treated.

The former edition only stated that the real line has a 1-separated, 1/2-dense subset.

The example used in the proof is a comb with its path metric: the real line with, for all integers
`n ≥ 2` and `0 ≤ k ≤ n`, a segment of length `k/n` attached at the point `n + k/n²`.

Conventions: `UniquelyGeodesic` is the definition given in the source, with `γ` defined on the interval
`[0, ρ(x,y)]`. The source also calls `S` a maximal 1-separated set; the two listed conditions imply
maximality, so it is not a separate clause.
-/

namespace OMA.S_mo_466205_c2

/-- For all `x, y` there is exactly one isometry `γ : [0, ρ(x,y)] → M` with `γ(0) = x` and
`γ(ρ(x,y)) = y`. -/
def UniquelyGeodesic (M : Type) [MetricSpace M] : Prop :=
  ∀ x y : M, ∃! γ : Set.Icc (0 : ℝ) (dist x y) → M,
    Isometry γ ∧ γ ⟨0, le_refl 0, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_refl _⟩ = y

/-- For some `ε > 0` there is a 1-separated set `S` which is `(1 - ε)`-dense. -/
def HasSeparatedDenseSet (M : Type) [MetricSpace M] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ S : Set M,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) ∧
    (∀ x : M, ∃ y ∈ S, dist x y ≤ 1 - ε)

theorem main : ∃ (M : Type) (_ : MetricSpace M),
    LocallyCompactSpace M ∧ ProperSpace M ∧ UniquelyGeodesic M ∧ ¬ HasSeparatedDenseSet M := by
  sorry

end OMA.S_mo_466205_c2
