-- corrects: mo-294379
import Mathlib

/-!
# Homogeneity of the space of semicontinuous functions

Source: https://mathoverflow.net/questions/294379 (Alexander Osipov)
Credit: @yhay81

For a Tychonoff space `X` the source asks whether `USC(X)`, `USC(X)^+` and `USC(X,[0,1])` are
topologically homogeneous. These are the spaces of upper semicontinuous functions on `X` with
values in the reals, in the non-negative reals and in `[0,1]`. By the asker's comment they carry
the topology of pointwise convergence.

The former edition stated only the third question, as a positive claim for every Tychonoff `X`;
that claim already fails for the one-point space. This edition states an answer to all three
questions, as a theorem to be proved:

* there is one Tychonoff space `X` for which none of the three spaces is homogeneous;
* `USC(X,[0,1])` is not homogeneous for any uncountable separable Tychonoff space `X`. This
  includes the uncountable compact metrizable spaces, about which Taras Banakh asks in a comment.

A finite `X` cannot serve in the first part, since `USC(X)` is then a finite power of the reals.

Not treated: which `X` give homogeneous spaces, and what happens to `USC(X)` and `USC(X)^+` in the
narrower classes named in the comments (perfectly normal spaces of countable injective weight,
metrizable compact spaces).
-/

namespace OMA.S_mo_294379_c2

/-- Upper semicontinuous real functions on `X` with values in `R`, with the topology of pointwise
convergence (the subspace topology from the product `X → ℝ`). -/
abbrev USC (X : Type) [TopologicalSpace X] (R : Set ℝ) : Type :=
  {f : X → ℝ // UpperSemicontinuous f ∧ ∀ x, f x ∈ R}

/-- Topological homogeneity: any point is moved to any other by a self-homeomorphism. -/
def Homogeneous (S : Type) [TopologicalSpace S] : Prop :=
  ∀ a b : S, ∃ h : S ≃ₜ S, h a = b

theorem main :
    (∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ¬ Homogeneous (USC X Set.univ) ∧
      ¬ Homogeneous (USC X (Set.Ici 0)) ∧
      ¬ Homogeneous (USC X (Set.Icc 0 1))) ∧
    (∀ (X : Type) [TopologicalSpace X] [T35Space X] [TopologicalSpace.SeparableSpace X]
      [Uncountable X], ¬ Homogeneous (USC X (Set.Icc 0 1))) := by
  sorry

end OMA.S_mo_294379_c2
