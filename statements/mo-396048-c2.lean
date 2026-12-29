-- corrects: mo-396048
import Mathlib

/-!
# Reducible polynomials of the shape `f(t^2)`, where `f` is irreducible

Source: https://mathoverflow.net/questions/396048
Credit: @yhay81

The source asks, for a monic irreducible `f` in `ℤ[x]`, for necessary and sufficient conditions
for `f(t^2)` to be reducible over `ℚ`. It adds a particular interest in degree at least 3.
The former edition only stated the two examples of the source, `x - 1` and `x^2 + 4`.

This edition states, for `f` of every degree `n`, that reducibility of `f(t^2)` over `ℚ` is
equivalent to each of the following conditions.
* `f(t^2) = (-1)^n h(t) h(-t)` for some monic integer polynomial `h`.
* `f = (-1)^n (p^2 - x q^2)` for integer polynomials `p`, `q` with `2 deg p ≤ n` and
  `2 deg q + 1 ≤ n` (the last bound is only required when `q` is not zero).
* `f = (-1)^n (p^2 - x q^2)` for some rational polynomials `p`, `q`, with no degree bound.
* Every complex root `α` of `f` is a square in the field `ℚ(α)`.
* Some complex root `α` of `f` is a square in the field `ℚ(α)`.

These conditions come from the comments under the question: the factorisation into `h(t)` and
`h(-t)` and the form `p^2 - x q^2` with rational `p`, `q` and degree bounds are in comments by
Terry Tao (following a suggestion of Anthony Quas), and the condition on the root is in a comment
by Arno Fehm. The form with integer `p`, `q` is the subject of Problem 3 of the 2014 IMAR test,
which is linked in a comment by MCipu.

Conventions: `not irreducible` means reducible here, since `f(t^2)` is not constant.
-/

namespace OMA.S_mo_396048_c2

open Polynomial IntermediateField

theorem main : ∀ f : ℤ[X], f.Monic → Irreducible f →
    List.TFAE [
      ¬ Irreducible ((f.comp (X ^ 2)).map (Int.castRingHom ℚ)),
      ∃ h : ℤ[X], h.Monic ∧ f.comp (X ^ 2) = (-1) ^ f.natDegree * (h * h.comp (-X)),
      ∃ p q : ℤ[X], 2 * p.natDegree ≤ f.natDegree ∧
        (q ≠ 0 → 2 * q.natDegree + 1 ≤ f.natDegree) ∧
        f = (-1) ^ f.natDegree * (p ^ 2 - X * q ^ 2),
      ∃ p q : ℚ[X], f.map (Int.castRingHom ℚ) = (-1) ^ f.natDegree * (p ^ 2 - X * q ^ 2),
      ∀ α : ℂ, aeval α f = 0 → ∃ β ∈ ℚ⟮α⟯, β ^ 2 = α,
      ∃ α : ℂ, aeval α f = 0 ∧ ∃ β ∈ ℚ⟮α⟯, β ^ 2 = α] := by
  sorry

end OMA.S_mo_396048_c2
