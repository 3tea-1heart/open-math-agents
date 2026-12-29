-- corrects: mo-468371
import Mathlib

/-!
# Are the leaves of commuting spanning holomorphic vector fields on `ℂ²` simply connected?

Source: https://mathoverflow.net/questions/468371
Credit: @yhay81

The post takes two holomorphic vector fields `U`, `V` on `ℂ²` with `[U, V] = 0` that span every
tangent space, and asks whether their foliations look like those of `d/dx` and `d/dy`; in
particular, whether the leaves of `U` and `V` are simply connected.

The statement below is the affirmative answer to that last question, in full: for every such pair,
every leaf of `U` and every leaf of `V` is simply connected. The accompanying file refutes it.
There `V` is tangent to the level sets of the entire function `G(x, y) = (e^(xy) - 1)/y` (extended by
`G(x, 0) = x`), and `U = e^(-xy) d/dx`. With `t = xy`, the leaf `G = 1` of `V` is a copy of `ℂ`
without the points `2πin`, `n ≠ 0` an integer, so it is not simply connected.

Conventions. A vector field is a map `ℂ × ℂ → ℂ × ℂ`, holomorphic means complex differentiable
everywhere, and the bracket is Mathlib's `VectorField.lieBracket`. The leaf through `p` is the set
of points that can be reached from `p` along a `C¹` path tangent to the complex line spanned by the
field. It carries the topology induced from `ℂ²`. For the pairs considered here this is also the
leaf topology: the 1-forms dual to `U`, `V` are closed, hence exact on `ℂ²`, so each leaf is a
connected component of a level set of a holomorphic function without critical points.

The former edition stated only that the pair given as an example in the post commutes and spans.
The post also asks for the genus of the leaves in that example; this is not covered here.
-/

namespace OMA.S_mo_468371_c2

/-- The leaf through `p` of the foliation spanned by the vector field `V`: all endpoints of `C¹`
paths starting at `p` whose velocity is everywhere a complex multiple of `V`. -/
def leaf (V : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {q | ∃ (γ : ℝ → ℂ × ℂ) (c : ℝ → ℂ), Continuous c ∧
    (∀ t, HasDerivAt γ (c t • V (γ t)) t) ∧ γ 0 = p ∧ γ 1 = q}

theorem main : ∀ U V : ℂ × ℂ → ℂ × ℂ, Differentiable ℂ U → Differentiable ℂ V →
    (∀ p, VectorField.lieBracket ℂ U V p = 0) →
    (∀ p, LinearIndependent ℂ ![U p, V p]) →
    ∀ p, SimplyConnectedSpace (leaf U p) ∧ SimplyConnectedSpace (leaf V p) := by
  sorry

end OMA.S_mo_468371_c2
