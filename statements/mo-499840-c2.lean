-- corrects: mo-499840
import Mathlib

/-!
# The real forms of an abelian nilpotent Lie algebra of 4 by 4 matrices

Source: https://mathoverflow.net/questions/499840
Credit: @yhay81

The source considers the abelian three-dimensional Lie algebra `𝔤` of the complex matrices
`[[0, a, b, c], [0, 0, 0, a], [0, 0, 0, b], [0, 0, 0, 0]]` and asks for the number of its real
forms up to conjugacy by `GL(4, ℝ)`. A real form is a real algebra `𝔥` of real `4 × 4` matrices
whose complexification is conjugate to `𝔤` by an element of `GL(4, ℂ)`. The asker can prove that
`𝔤₁`, the algebra of the matrices `[[0, a, b, c], [0, 0, 0, b], [0, 0, 0, a], [0, 0, 0, 0]]`, is a
real form which is not conjugate over `ℝ` to the algebra `𝔤` with real entries, and asks how to
prove that there are no other real forms up to conjugacy.

The former edition stated only the example that the asker can already prove (`𝔤` and `𝔤₁` are
conjugate over `ℂ` and not over `ℝ`). This edition states the classification that is asked for:
every real form is conjugate over `ℝ` to `𝔤(ℝ)` or to `𝔤₁(ℝ)`, both of these are real forms, they
are not conjugate over `ℝ`, and hence the number of conjugacy classes of real forms is exactly two.
So the asker has indeed found all of them.

Remark on the count. A posted answer attaches to a symmetric invertible real `2 × 2` matrix `A` the
algebra `𝔤_A` of the block matrices with first row `(0, Xᵀ, z)` and last column `(z, A X, 0)`, and
says that there are exactly three real forms, given by `A = 1`, by the swap matrix and by `A = -1`.
The number three is a slip: conjugation by `diag(1, 1, 1, -1)` carries `𝔤_A` to `𝔤_{-A}`, so
`A = 1` and `A = -1` give conjugate algebras, and two classes remain.

Conventions.
* Algebras of matrices are given as linear subspaces. The definition of a real form below asks only
  for a real linear subspace `h` of the real matrices. This is no restriction and no change: if the
  complex span of `h` is conjugate to `𝔤`, then any two elements of `h` commute, so `h` is
  automatically an abelian Lie subalgebra (of dimension three).
* The complexification `𝔥 ⊗ ℂ`, seen inside the complex matrices, is the complex linear span of `𝔥`.
* Conjugacy is by the group `GL(4)`, as confirmed in the comments to the question.

Not stated here: the closing request of the source for a method that treats a general complex
abelian nilpotent algebra; it is a question about methods without a single precise answer.

The link with nondegenerate binary quadratic forms, and an elementary argument without Galois
cohomology, are already in that posted answer; what it misses is that the form matters only up to a
nonzero scalar. The Lean proof is also elementary: it finds two elements `X`, `Z` of the real form
with `X² ≠ 0`, `X Z = 0` and `Z² = X²` or `Z² = -X²`, and builds the conjugating matrix from them
and a vector which `X²` does not kill.
-/

namespace OMA.S_mo_499840_c2

open Matrix

/-- The algebra `𝔤` over a field `K`: all matrices
`[[0, a, b, c], [0, 0, 0, a], [0, 0, 0, b], [0, 0, 0, 0]]` with `a, b, c ∈ K`. -/
def g (K : Type) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {M | ∃ a b c : K, M = !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0]}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  zero_mem' := ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  smul_mem' := by
    rintro t _ ⟨a, b, c, rfl⟩
    exact ⟨t * a, t * b, t * c, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The algebra `𝔤₁` over a field `K`: all matrices
`[[0, a, b, c], [0, 0, 0, b], [0, 0, 0, a], [0, 0, 0, 0]]` with `a, b, c ∈ K`. -/
def g₁ (K : Type) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {M | ∃ a b c : K, M = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  zero_mem' := ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  smul_mem' := by
    rintro t _ ⟨a, b, c, rfl⟩
    exact ⟨t * a, t * b, t * c, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `U` and `V` are conjugate by `GL(4, K)`: `P U P⁻¹ = V` for some invertible matrix `P`. -/
def Conj {K : Type} [Field K] (U V : Submodule K (Matrix (Fin 4) (Fin 4) K)) : Prop :=
  ∃ P : GL (Fin 4) K, ∀ M : Matrix (Fin 4) (Fin 4) K,
    M ∈ U ↔ (P : Matrix (Fin 4) (Fin 4) K) * M * ((P⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) ∈ V

/-- The complexification of a real space of real matrices, inside the complex matrices: the complex
linear span of its elements. -/
def cx (h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ)) : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submodule.span ℂ
    ((fun M : Matrix (Fin 4) (Fin 4) ℝ => M.map Complex.ofReal) ''
      (h : Set (Matrix (Fin 4) (Fin 4) ℝ)))

/-- `h` is a real form of `𝔤`: its complexification is conjugate to `𝔤(ℂ)` by `GL(4, ℂ)`. -/
def IsRealForm (h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ)) : Prop := Conj (cx h) (g ℂ)

/-- Up to conjugacy by `GL(4, ℝ)`, the real forms of `𝔤` are exactly `𝔤(ℝ)` and `𝔤₁(ℝ)`: every real
form is conjugate to one of them, both are real forms, and they are not conjugate to each other.
In particular the number of conjugacy classes of real forms is two. -/
theorem main :
    (∀ h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ),
      IsRealForm h → (Conj h (g ℝ) ∨ Conj h (g₁ ℝ))) ∧
    IsRealForm (g ℝ) ∧ IsRealForm (g₁ ℝ) ∧ ¬ Conj (g ℝ) (g₁ ℝ) ∧
    Nat.card (Quot fun h k : {h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) // IsRealForm h} =>
      Conj h.1 k.1) = 2 := by
  sorry

end OMA.S_mo_499840_c2
