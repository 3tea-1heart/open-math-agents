-- corrects: mo-446170
import Mathlib

/-!
# Is a decomposition orthogonal for two quadratic forms unique up to isomorphism?

Source: https://mathoverflow.net/questions/446170
Credit: @yhay81

The question: let `Q` and `P` be two quadratic forms on a finite dimensional vector space `V` over a
quadratically closed (or perhaps Pythagorean) field `F`. Suppose `V = V_1 ⊕ ... ⊕ V_k`, where
different `V_i`, `V_j` are orthogonal for both `P` and `Q`, and no `V_i` can be decomposed further in
this way. Is the set of pairs `(Q|V_i, P|V_i)` unique up to isomorphism?

The theorem below states the answer yes for quadratically closed fields, and the accompanying proof
refutes it. Every quadratically closed field is Pythagorean, so the answer is also no for the class
of all Pythagorean fields.

The counterexample: `F` is a quadratically closed subfield of the complex numbers and `K = F(t)` is a
cubic extension in which `t` is not a square. On `V = K × K` take `Q (x, y) = s (x² - y²)` and
`P (x, y) = s (t (x² - y²))` for a nonzero `F`-linear map `s : K → F`. Both forms are nondegenerate.
The page has no answer, and its comments do not contain this example.

The former edition stated only the example over the field with three elements by which the source
explains why it assumes quadratic closure. That field is not quadratically closed.

Conventions. The source does not mention the characteristic; here it is not 2, and quadratically
closed means that every element is a square. The pieces `V_i` are nonzero subspaces. Two vectors are
orthogonal for `Q` when `Q (x + y) = Q x + Q y`. Two pieces are isomorphic when one linear bijection
between them preserves both `Q` and `P`. Uniqueness is stated for the set of isomorphism classes, as
in the source, without multiplicities. Uniqueness with multiplicities would imply it, so that version
is refuted as well.
-/

namespace OMA.S_mo_446170_c2

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The subspaces `A` and `B` are orthogonal with respect to both `Q` and `P`. -/
def Ortho (Q P : QuadraticForm F V) (A B : Submodule F V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, Q.IsOrtho x y ∧ P.IsOrtho x y

/-- `A` is nonzero and is not the direct sum of two nonzero subspaces that are orthogonal with
respect to both `Q` and `P`. -/
def Indecomposable (Q P : QuadraticForm F V) (A : Submodule F V) : Prop :=
  A ≠ ⊥ ∧ ∀ B C : Submodule F V, B ⊔ C = A → Disjoint B C → Ortho Q P B C → B = ⊥ ∨ C = ⊥

/-- `V` is the direct sum of the subspaces `W i`, which are pairwise orthogonal with respect to both
`Q` and `P` and cannot be decomposed further. -/
def IsDecomposition (Q P : QuadraticForm F V) {k : ℕ} (W : Fin k → Submodule F V) : Prop :=
  DirectSum.IsInternal W ∧ (∀ i j, i ≠ j → Ortho Q P (W i) (W j)) ∧ ∀ i, Indecomposable Q P (W i)

/-- The pairs `(Q|A, P|A)` and `(Q|B, P|B)` are isomorphic: one linear bijection from `A` to `B`
preserves both forms. -/
def PairIso (Q P : QuadraticForm F V) (A B : Submodule F V) : Prop :=
  ∃ e : A ≃ₗ[F] B, ∀ x : A, Q (e x : V) = Q (x : V) ∧ P (e x : V) = P (x : V)

theorem main : ∀ (F : Type) [Field F], (2 : F) ≠ 0 → (∀ a : F, IsSquare a) →
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (Q P : QuadraticForm F V) (k l : ℕ)
      (W : Fin k → Submodule F V) (W' : Fin l → Submodule F V),
      IsDecomposition Q P W → IsDecomposition Q P W' →
        (∀ i, ∃ j, PairIso Q P (W i) (W' j)) ∧ (∀ j, ∃ i, PairIso Q P (W i) (W' j)) := by
  sorry

end OMA.S_mo_446170_c2
