-- corrects: mo-445970
import Mathlib

/-!
# One unitary for two matrix families with equal products of linear combinations

Source: https://mathoverflow.net/questions/445970
Credit: @yhay81

Let `A₁, …, Aₙ, B₁, …, Bₙ` be complex `d × d` matrices such that
`(∑ xᵢ Aᵢ) (∑ xᵢ Aᵢ)† = (∑ xᵢ Bᵢ) (∑ xᵢ Bᵢ)†` for every `x ∈ ℂⁿ`, where `†` is the conjugate
transpose. Is there one unitary matrix `U`, the same for all `i`, with `Aᵢ = Bᵢ U` for all `i`?

The side of the unitary. The question text writes `Aᵢ = Σ Bᵢ`, with the unitary on the left. In
the comments Joseph Van Name notes that the hypothesis gives `Aᵢ = Bᵢ Uᵢ` with a unitary `Uᵢ` for
each `i`, and the asker replies that he would like to get the same `Σ` (`U` in that notation) for
all `i`. This edition states that version, with the unitary on the right.

The former edition took the left-hand form literally. That form already fails for `n = 1`,
`d = 2`, `A₁ = E₁₂`, `B₁ = E₁₁`, which leaves the question about a common unitary untouched.
-/

namespace OMA.S_mo_445970_c2

open Matrix

theorem main : ∀ (n d : ℕ) (A B : Fin n → Matrix (Fin d) (Fin d) ℂ),
    (∀ x : Fin n → ℂ, (∑ i, x i • A i) * (∑ i, x i • A i)ᴴ =
      (∑ i, x i • B i) * (∑ i, x i • B i)ᴴ) →
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ i, A i = B i * U := by
  sorry

end OMA.S_mo_445970_c2
