-- corrects: mo-438543
import Mathlib

/-!
# An eigenbasis of a symmetric involution from the diagonalisations of its blocks

Source: https://mathoverflow.net/questions/438543
Credit: @yhay81

The source takes a real symmetric matrix `E = [[G, X], [Xᵗ, H]]` with `m × m` blocks and `E² = I`,
together with decompositions `G = Λ₁ᵗ D₁ Λ₁`, `H = Λ₂ᵗ D₂ Λ₂`, `X = Γ⁻¹ D₃ Γ`, where the `D`s are
diagonal and `Λ₁`, `Λ₂` are orthogonal. It asks whether a basis consisting of eigenvectors of `E`
can be extracted from these data.

The theorem answers yes, with an explicit basis. Let `vᵢ` and `wⱼ` be the rows of `Λ₁` and `Λ₂`
(eigenvectors of `G` and `H`), with eigenvalues `λᵢ` and `μⱼ` read off from `D₁` and `D₂`. The basis
consists of
* `((1 + λᵢ) vᵢ, Xᵗ vᵢ)` for `λᵢ ≠ -1`, with eigenvalue `1`,
* `((1 - λᵢ) vᵢ, -Xᵗ vᵢ)` for `λᵢ ≠ 1`, with eigenvalue `-1`,
* `(0, wⱼ)` for `μⱼ² = 1`, with eigenvalue `μⱼ`.
These vectors are also pairwise orthogonal.

The former edition took the vectors from the columns of `I + E` and `I - E`. This works for every
involution `E` and does not use the decompositions of the blocks.

Conventions. `Γ` and `D₃` may be complex, which includes the real case. The decomposition of `X` is
kept as a hypothesis because the source has it; the basis uses only `X` itself. Symmetry of `E`
follows from the form of the blocks, so it is not a separate hypothesis.
-/

namespace OMA.S_mo_438543_c2

open Matrix

/-- The index set of the basis: the `i` with `λᵢ ≠ -1`, the `i` with `λᵢ ≠ 1`, and the `j` with
`μⱼ² = 1`. -/
abbrev Index {m : ℕ} (d₁ d₂ : Fin m → ℝ) : Type :=
  {i : Fin m // d₁ i ≠ -1} ⊕ {i : Fin m // d₁ i ≠ 1} ⊕ {j : Fin m // d₂ j ^ 2 = 1}

/-- The vectors `((1 + λᵢ) vᵢ, Xᵗ vᵢ)`, `((1 - λᵢ) vᵢ, -Xᵗ vᵢ)` and `(0, wⱼ)`, where `vᵢ` and `wⱼ`
are the rows of `Λ₁` and `Λ₂`. -/
def blockVec {m : ℕ} (X Λ₁ Λ₂ : Matrix (Fin m) (Fin m) ℝ) (d₁ d₂ : Fin m → ℝ) :
    Index d₁ d₂ → (Fin m ⊕ Fin m → ℝ)
  | .inl i => Sum.elim ((1 + d₁ i) • Λ₁.row i) (Xᵀ *ᵥ Λ₁.row i)
  | .inr (.inl i) => Sum.elim ((1 - d₁ i) • Λ₁.row i) (-(Xᵀ *ᵥ Λ₁.row i))
  | .inr (.inr j) => Sum.elim 0 (Λ₂.row j)

/-- The eigenvalues belonging to the three kinds of vectors: `1`, `-1` and `μⱼ`. -/
def eigenvalue {m : ℕ} (d₁ d₂ : Fin m → ℝ) : Index d₁ d₂ → ℝ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr j) => d₂ j

theorem main :
    ∀ (m : ℕ) (G H X Λ₁ Λ₂ : Matrix (Fin m) (Fin m) ℝ) (d₁ d₂ : Fin m → ℝ)
      (Γ : Matrix (Fin m) (Fin m) ℂ) (d₃ : Fin m → ℂ),
      Λ₁ ∈ orthogonalGroup (Fin m) ℝ → Λ₂ ∈ orthogonalGroup (Fin m) ℝ → IsUnit Γ →
      G = Λ₁ᵀ * diagonal d₁ * Λ₁ →
      H = Λ₂ᵀ * diagonal d₂ * Λ₂ →
      X.map (fun x : ℝ => (x : ℂ)) = Γ⁻¹ * diagonal d₃ * Γ →
      fromBlocks G X Xᵀ H * fromBlocks G X Xᵀ H = 1 →
      ∃ b : Module.Basis (Index d₁ d₂) ℝ (Fin m ⊕ Fin m → ℝ),
        (∀ k, b k = blockVec X Λ₁ Λ₂ d₁ d₂ k) ∧
        (∀ k, fromBlocks G X Xᵀ H *ᵥ b k = eigenvalue d₁ d₂ k • b k) ∧
        (∀ k l, k ≠ l → b k ⬝ᵥ b l = 0) := by
  sorry

end OMA.S_mo_438543_c2
