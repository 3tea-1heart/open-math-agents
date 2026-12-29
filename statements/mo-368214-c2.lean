-- corrects: mo-368214
import Mathlib

/-!
# The canonical commutation relations [Q, P] = iI and the Weyl relations: which one implies the other?

Source: https://mathoverflow.net/questions/368214
Credit: @yhay81

The post compares two forms of the canonical commutation relations. `U` and `V` are strongly
continuous one-parameter groups of unitaries on a complex Hilbert space `H`, with self-adjoint
generators `Q` and `P`, so `U(t) = e^{itQ}` and `V(s) = e^{isP}`. The two forms are

(1) `[Q, P] = iI`, and (2) `V(s) U(t) = e^{its} U(t) V(s)` for all real `s`, `t`.

The post asks: is it true that (1) holds if and only if (2) holds? Its EDIT makes this precise and asks
for the two implications separately, where (1) is considered in the presence of a dense linear subspace
`D` contained in the intersection of the domains of all `Q^m P^n`.

The theorem `main` below answers both questions: (2) always implies (1), but (1) does not always imply
(2). So the equivalence asked for in the post fails.

Conventions.
* `IsGroup U` says that `U` is a strongly continuous one-parameter group of unitaries.
* By Stone's theorem such a group is `e^{itA}` for a unique self-adjoint operator `A`: a vector `x` lies in
  the domain of `A` exactly when `t ↦ U(t) x` is differentiable at `0`, and then the derivative is
  `i A x`. So `Gen U x y` says: `x` is in the domain of `A`, and `A x = y`. Every self-adjoint operator
  arises in this way, so quantifying over the groups is the same as quantifying over `Q` and `P`.
* `Pow G n` is the graph of the `n`-th power of the operator with graph `G`. The vector `x` is in the
  domain of `Q^m P^n` when `P^n x` and `Q^m (P^n x)` are both defined.
* `CCR U V` is (1): there is a dense linear subspace `D`, contained in the domain of `Q^m P^n` for all
  `m`, `n`, such that for `x` in `D` both `Q P x` and `P Q x` are defined and `Q P x - P Q x = i x`.
  Since `Q` and `P` are symmetric and `D` is dense, the relation then also holds for all other vectors
  for which `Q P x` and `P Q x` are defined.
* `Weyl U V` is (2).

The arguments are standard, and the write-up is our own. For (2) => (1), `D` is a Gårding space, spanned
by the vectors `∫ f(t) U(t) (∫ g(s) V(s) x ds) dt` with smooth compactly supported `f`, `g`. For the
failure of (1) => (2), take a particle on a circle: `H = L^2(R/Z)`, `V(s)` is translation by `s`, and `Q`
is multiplication by the coordinate in `[0, 1)`; `D` consists of the smooth functions that vanish near
the point `0`. Then `V(1)` is the identity, which is impossible under (2) on a nonzero space.

What was wrong with the former edition: it only stated the introductory remark that bounded operators
cannot satisfy (1), and said nothing about the relation between (1) and (2).
-/

namespace OMA.S_mo_368214_c2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `U` is a strongly continuous one-parameter group of unitaries. -/
structure IsGroup (U : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop where
  add : ∀ s t x, U (s + t) x = U s (U t x)
  cont : ∀ x, Continuous fun t => U t x

/-- The vector `x` is in the domain of the self-adjoint generator `A` of `U(t) = e^{itA}`,
and `A x = y`. -/
def Gen (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (x y : H) : Prop :=
  HasDerivAt (fun t => U t x) (Complex.I • y) 0

/-- The graph of the `n`-th power of the operator with graph `G`. -/
def Pow (G : H → H → Prop) : ℕ → H → H → Prop
  | 0 => fun x z => x = z
  | n + 1 => fun x z => ∃ y, G x y ∧ Pow G n y z

/-- Relation (1), `[Q, P] = iI`, for the generators `Q` of `U` and `P` of `V`: there is a dense
subspace `D` inside the domain of every `Q^m P^n` with `Q P x - P Q x = i x` for all `x` in `D`. -/
def CCR (U V : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∃ D : Submodule ℂ H, Dense (D : Set H) ∧
    (∀ m n : ℕ, ∀ x ∈ D, ∃ y z, Pow (Gen V) n x y ∧ Pow (Gen U) m y z) ∧
    (∀ x ∈ D, ∃ p qp q pq, Gen V x p ∧ Gen U p qp ∧ Gen U x q ∧ Gen V q pq ∧
      qp - pq = Complex.I • x)

/-- Relation (2), the Weyl form: `V(s) U(t) = e^{its} U(t) V(s)`. -/
def Weyl (U V : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ (s t : ℝ) (x : H), V s (U t x) = Complex.exp (Complex.I * t * s) • U t (V s x)

/-- (2) implies (1) for all pairs of strongly continuous one-parameter unitary groups, but (1) does
not imply (2) for all such pairs. -/
theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U V : ℝ → (H ≃ₗᵢ[ℂ] H)), IsGroup U → IsGroup V → Weyl U V → CCR U V) ∧
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U V : ℝ → (H ≃ₗᵢ[ℂ] H)), IsGroup U → IsGroup V → CCR U V → Weyl U V) := by
  sorry

end OMA.S_mo_368214_c2
