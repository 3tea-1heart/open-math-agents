-- corrects: mo-405202
import Mathlib

/-!
# Do cubic unit vector fields on the other odd spheres all come from Wood's construction?

Source: https://mathoverflow.net/questions/405202
Credit: @yhay81

The post asks about 3-homogeneous polynomial unit vector fields `P` on `S³`, and also on the other
odd unit spheres: each coordinate of `P` is a homogeneous cubic polynomial, and `⟨P x, x⟩ = 0` and
`‖P x‖ = 1` for `‖x‖ = 1`. It recalls
a construction due to Wood: from unit vector fields `F` and `G` one gets the unit vector field
`H = -|x|² F + 2 ⟨F, G⟩ G`, which is 3-homogeneous if `F` and `G` are 1-homogeneous. It shows that
the Hopf vector field on `S³` does not arise in this way, and its update says this indicates that `S³`, `S⁷`,
`S¹⁵` could be special, `while in all other cases the vector fields should come from Wood's
construction`.

The statement below is this expectation, for every odd sphere other than those three: every
3-homogeneous polynomial unit vector field on it is Wood's `H` for some 1-homogeneous unit vector
fields `F` and `G`. The sphere is the unit sphere of `ℝⁿ` with `n > 0` even, so `S³`, `S⁷`, `S¹⁵`
are `n = 4, 8, 16`. The fields `F` and `G` are linear maps, as in the post, which takes
`F = J_F x` and `G = J_G x`. (With arbitrary `F` and `G` the claim would be trivial: take
`F = G = P`.)

The accompanying file refutes the statement, with a field on `S¹¹` (`n = 12`).

The former edition stated only that `H` is again a unit vector field. The classification on `S³`,
which the post asks for in its first sentence, is not covered here.
-/

namespace OMA.S_mo_405202_c2

/-- `ℝⁿ` with its Euclidean norm and inner product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- On the unit sphere, `P` is tangent and has norm one. -/
def IsUnitField {n : ℕ} (P : E n → E n) : Prop :=
  ∀ x, ‖x‖ = 1 → ‖P x‖ = 1 ∧ inner ℝ (P x) x = 0

/-- Every coordinate of `P` is a homogeneous polynomial of degree 3. -/
def IsCubic {n : ℕ} (P : E n → E n) : Prop :=
  ∃ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ i, (p i).IsHomogeneous 3) ∧
    ∀ x i, P x i = MvPolynomial.eval (fun j => x j) (p i)

/-- On the unit sphere, `P` is given by Wood's construction from linear unit fields `F`, `G`. -/
def IsWood {n : ℕ} (P : E n → E n) : Prop :=
  ∃ F G : E n →ₗ[ℝ] E n, IsUnitField F ∧ IsUnitField G ∧
    ∀ x, ‖x‖ = 1 → P x = -(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x

theorem main : ∀ n : ℕ, 0 < n → Even n → n ≠ 4 → n ≠ 8 → n ≠ 16 →
    ∀ P : E n → E n, IsCubic P → IsUnitField P → IsWood P := by
  sorry

end OMA.S_mo_405202_c2
