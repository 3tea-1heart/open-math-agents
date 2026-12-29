-- corrects: mo-451450
import Mathlib

/-!
# When is a unitary group over a ring of integers dense?

Source: https://mathoverflow.net/questions/451450
Credit: @yhay81

Let `K_d = ℚ(cos(2π/d))` and let `O_d` be its ring of integers. The question asks for which `d`
the group `SU_n(O_d)` is dense in `SU_n`, and whether for every `d` it is either finite or dense.

The former edition stated only the context remark that `SU_n(ℤ)` is finite. This edition answers
both questions for all `d ≥ 1` and all `n`: the group is always finite, so the dichotomy holds, and
it is dense only in the trivial case `n ≤ 1`, where `SU_n` has one element. So for `n ≥ 2` it is
dense for no `d`.

Conventions. `SUO n F` is the set of matrices of `SU_n` (a subgroup of the complex matrices, with
its usual topology) all of whose entries lie in the field `F` and are integral over `ℤ`. The post
defines the group over the real field `K_d`, but the matrices in its example with `d = 16` are not
real: they have entries in `ℚ(ζ_16)`. The statement therefore covers both readings, `F = K d` and
the cyclotomic field `F = L d = ℚ(exp(2πi/d))`, which contains `K d`. For `d = 1, 2` both fields
are `ℚ`, as in the post.

The post offers `d = 16`, `n = 2` as a dense example. One of its two matrices has the entries
`± i/√2`, which are not algebraic integers (their square is `-1/2`), so that matrix is not in the
group. Aurel points this out in a comment under the question, and says there that the integral
unitary group is always finite.
-/

namespace OMA.S_mo_451450_c2

/-- The real field `K_d = ℚ(cos(2π/d))`, as a subfield of `ℂ`. -/
noncomputable def K (d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {((Real.cos (2 * Real.pi / d) : ℝ) : ℂ)}

/-- The cyclotomic field `ℚ(ζ_d)`, where `ζ_d = exp(2πi/d)`. -/
noncomputable def L (d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / d)}

/-- The matrices of `SU_n` all of whose entries lie in the ring of integers of `F`. -/
def SUO (n : ℕ) (F : IntermediateField ℚ ℂ) : Set (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  {A | ∀ i j, A.1 i j ∈ F ∧ IsIntegral ℤ (A.1 i j)}

/-- `SU_n(O_d)` is always finite, and it is dense in `SU_n` only if `n ≤ 1`. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∀ F : IntermediateField ℚ ℂ, F = K d ∨ F = L d →
    ∀ n : ℕ, (SUO n F).Finite ∧ (Dense (SUO n F) ↔ n ≤ 1) := by
  sorry

end OMA.S_mo_451450_c2
