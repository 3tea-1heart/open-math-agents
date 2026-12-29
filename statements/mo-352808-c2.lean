-- corrects: mo-352808
import Mathlib

/-!
# Magnitude of ADR algebras: Question 1

Source: https://mathoverflow.net/questions/352808
Credit: @yhay81

Question 1 of the source: let A be a connected quiver algebra with n simple modules, Jacobson radical J
and J^(N+1) = 0 with N minimal, and let B_A = End_A(A ⊕ A/J ⊕ ... ⊕ A/J^N) be its ADR algebra. Is the
magnitude of B_A, the sum of all entries of the inverse of its Cartan matrix, equal to n?
The statement below says yes, for every field K.

What was wrong with the former edition: it treated only Question 2, and it replaced the algebra by an
arbitrary sequence of layer dimensions put into a tentative formula for the Cartan matrix. Here A, B_A and
the Cartan matrix of B_A are the actual objects.

Conventions.
* The source writes n both for the number of simple modules and for the Loewy length minus one. In its
  example K[x,y]/(x^2,y^2) these are 1 and 2, so they are separate numbers n and N here. The case N = n is
  included.
* A quiver algebra KQ/I (I admissible) enters through the property A/J ≅ K^n as K-algebras, where n is the
  number of vertices, which is the number of simple modules. Connectedness is not needed and not assumed.
* The Cartan matrix of a finite-dimensional algebra B has the entries dim_K e_x B e_y, where e_x runs through
  representatives of the isomorphism classes of primitive idempotents. For B = B_A this entry is
  dim_K Hom_A(M_y, M_x) for the indecomposable summands M_x of A ⊕ A/J ⊕ ... ⊕ A/J^N, each taken once up to
  isomorphism. The transposed convention gives the same magnitude.
* The source defines the magnitude for algebras of finite global dimension. Here the invertibility of the
  Cartan matrix is part of the claim, so the inverse is never a default value; the finiteness of the global
  dimension is not claimed.

Question 2 (is the magnitude one when A is a commutative Frobenius algebra?) is not stated separately; the
source calls it a special case of Question 1, and it is the case n = 1.
-/

namespace OMA.S_mo_352808_c2

open Module

/-- `e` is a primitive idempotent: a nonzero idempotent that is not the sum of two nonzero
orthogonal idempotents. -/
def IsPrimitive {B : Type*} [Ring B] (e : B) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : B, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 →
      e = f + g → f = 0 ∨ g = 0

/-- Isomorphic idempotents: for idempotents `e`, `f` this says that the projective modules
`B e` and `B f` are isomorphic. -/
def Isomorphic {B : Type*} [Ring B] (e f : B) : Prop :=
  ∃ a b : B, a * b = e ∧ b * a = f

/-- The family `e` contains exactly one primitive idempotent from each isomorphism class, so that
for a finite-dimensional algebra `B` the modules `B (e x)` are the indecomposable projective
`B`-modules, each listed once up to isomorphism. -/
def IsBasicSet {B : Type*} [Ring B] {r : ℕ} (e : Fin r → B) : Prop :=
  (∀ x, IsPrimitive (e x)) ∧ (∀ x y, Isomorphic (e x) (e y) → x = y) ∧
    ∀ f : B, IsPrimitive f → ∃ x, Isomorphic f (e x)

/-- The Cartan matrix, with entries `dim_K (e x) B (e y)`. -/
noncomputable def cartan (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B] {r : ℕ}
    (e : Fin r → B) : Matrix (Fin r) (Fin r) ℚ :=
  fun x y => (finrank K (LinearMap.range (LinearMap.mulLeftRight K (e x, e y))) : ℚ)

/-- `B` has magnitude `q`: a finite set of representatives of the primitive idempotents exists,
and for every such set the Cartan matrix is invertible and the entries of its inverse sum to `q`. -/
def HasMagnitude (K B : Type*) [Field K] [Ring B] [Algebra K B] (q : ℚ) : Prop :=
  (∃ (r : ℕ) (e : Fin r → B), IsBasicSet e) ∧
    ∀ (r : ℕ) (e : Fin r → B), IsBasicSet e →
      IsUnit (cartan K e) ∧ ∑ x, ∑ y, (cartan K e)⁻¹ x y = q

/-- The ADR algebra `End_A (A ⊕ A/J ⊕ A/J^2 ⊕ ... ⊕ A/J^N)`, `J` the Jacobson radical. -/
abbrev ADR (A : Type*) [Ring A] (N : ℕ) : Type _ :=
  Module.End A (A × ((k : Fin N) → A ⧸ (Ring.jacobson A ^ (k.val + 1))))

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (n N : ℕ),
    Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[K] (Fin n → K)) →
    IsLeast {m : ℕ | Ring.jacobson A ^ (m + 1) = ⊥} N →
    HasMagnitude K (ADR A N) (n : ℚ) := by
  sorry

end OMA.S_mo_352808_c2
