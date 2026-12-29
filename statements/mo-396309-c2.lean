-- corrects: mo-396309
import Mathlib

/-!
# Number of solutions of `B(x, x) = 0` for a perfect pairing on `(ℤ/p^nℤ)^(2k+1)`

Source: https://mathoverflow.net/questions/396309
Credit: @yhay81

The question. Let `p > 2` be a prime and `V = (ℤ/p^nℤ)^(2k+1)`, and let `B` be a bilinear form on `V` that is a perfect
pairing, that is, `x ↦ B(x, -)` is an isomorphism from `V` to its dual. Is it true that the number of solutions of `B(x, x) = 0`
does not depend on `B`?

Answer. As literally asked, no: for every `p > 2`, `n ≥ 1` and `k ≥ 1` there are two perfect pairings with different numbers of
solutions (first part of `main`). The answer becomes yes if `B` is also symmetric (second part), or, more generally, if the symmetrised
form `B(x, y) + B(y, x)` is also a perfect pairing (third part). For `k = 0` every bilinear form is symmetric, so the second part applies.

What is corrected. The former edition asks only the literal question, for all invertible matrices, and was refuted. The value `B(x, x)`
only sees the symmetrised form, and that form can be degenerate although `B` is perfect. The former edition does not contain the
invariance that holds once this is excluded. The hypotheses of the second and third parts are added here; the source does not state them.

The source does not mention symmetry, and the matrix it displays is not symmetric. The symmetrised form of that matrix has determinant
`2k`, so the third part covers that example exactly when `p` does not divide `k`.

Conventions. `V` is `Fin (2 * k + 1) → ZMod (p ^ n)`, `n ≥ 1`, and `k = 0` is allowed. A perfect pairing is a bilinear form for
which `x ↦ B(x, -)`, a linear map from `V` to `Module.Dual`, is bijective, as in the source.

Argument. First part: a form `2xy + Q(w)` with `Q` not identically zero is compared with `2xy` on the same space; for fixed `x` and `w`
the equation `2xy = -Q(w)` has at most as many solutions `y` as `2xy = 0`. Other parts: the form is diagonalised with unit coefficients. A form `u s² + v t²` with units `u`, `v` represents every unit, so after
multiplication by a unit the form takes each value as often as a sum of `2k+1` squares. The role of forms in two variables for
`n = 1` is described in the answer by Ofir Gorodetsky.

Not treated: the intuition behind the invariance, the difference between odd and even rank, and the question about general rings.
The version with `B(x, x) = c`, which the source withdrew in an edit, is not treated either.
-/

namespace OMA.S_mo_396309_c2

/-- The number of `x` in `V` with `B(x, x) = 0`. -/
noncomputable def zeroCount {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) : ℕ :=
  Nat.card {x : V // B x x = 0}

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      (1 ≤ k → ¬ ∀ B₁ B₂ : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)),
        Function.Bijective B₁ → Function.Bijective B₂ → zeroCount B₁ = zeroCount B₂) ∧
      (∀ B₁ B₂ : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)),
        B₁.IsSymm → B₂.IsSymm → Function.Bijective B₁ → Function.Bijective B₂ →
          zeroCount B₁ = zeroCount B₂) ∧
      (∀ B₁ B₂ : LinearMap.BilinForm (ZMod (p ^ n)) (Fin (2 * k + 1) → ZMod (p ^ n)),
        Function.Bijective (B₁ + LinearMap.flip B₁) → Function.Bijective (B₂ + LinearMap.flip B₂) →
          zeroCount B₁ = zeroCount B₂) := by
  sorry

end OMA.S_mo_396309_c2
