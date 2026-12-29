-- corrects: mo-99685
import Mathlib

/-!
# Ring isomorphisms of `C(X)` and `C_b(X)` do not preserve zero-dimensionality

Source: https://mathoverflow.net/questions/99685
Credit: @yhay81

The question asks, for two `T_{3 1/2}` (Tychonoff) spaces `X` and `Y` with `X` zero-dimensional:

* Q1: if the ring `C(X)` of continuous real-valued functions on `X` is ring isomorphic to `C(Y)`,
  must `Y` be zero-dimensional?
* Q2: the same with the rings `C_b(X)` and `C_b(Y)` of bounded continuous real-valued functions.

The former edition stated only the background theorem quoted in the question (`X` is connected
iff `C(X)` has no idempotents other than `0` and `1`) and neither Q1 nor Q2. This edition states the
answers to both: no, and no.

Conventions. `T35Space` is completely regular and Hausdorff (Mathlib's `T0` and completely regular
is equivalent). Zero-dimensional is the definition recalled in the question: the clopen subsets form
a base of the topology. `≃+*` is an isomorphism of rings; no continuity or norm condition is imposed
on it, as in the question. The spaces range over `Type`.

The negative answer to both questions is asserted in the second answer on the page, which cites
pseudocompact zero-dimensional spaces whose Stone-Čech compactification is not zero-dimensional.
The accompanying proof uses instead a classical example of Dowker type: a zero-dimensional subspace
`M` of `ω₁ × ℝ` and the space `Y` obtained from it by adding the line `{ω₁} × ℝ`; every continuous
real function on `M` extends to `Y`, and `Y` contains a line, so it is not zero-dimensional.
-/

namespace OMA.S_mo_99685_c2

open scoped BoundedContinuousFunction

/-- `X` is zero-dimensional: its clopen subsets form a base of the topology. -/
def ZeroDim (X : Type) [TopologicalSpace X] : Prop :=
  TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}

/-- For Tychonoff spaces `X`, `Y` with `X` zero-dimensional, neither a ring isomorphism
`C(X) ≅ C(Y)` (Q1) nor a ring isomorphism `C_b(X) ≅ C_b(Y)` (Q2) forces `Y` to be
zero-dimensional. -/
theorem main :
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y],
        ZeroDim X → Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) → ZeroDim Y) ∧
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y],
        ZeroDim X → Nonempty ((X →ᵇ ℝ) ≃+* (Y →ᵇ ℝ)) → ZeroDim Y) := by
  sorry

end OMA.S_mo_99685_c2
