-- corrects: mo-231678
import Mathlib

/-!
# Spectral radius of a right stochastic matrix times a block diagonal matrix

Source: https://mathoverflow.net/questions/231678
Credit: @yhay81

The source takes `C = A B`, where `B` is block diagonal with `N` blocks `B_k = I_M - μ R_k` of size
`M × M`, `μ` is a positive constant, and `A = blkdiag{A_g ⊗ I_{M-1}, I_N}` with `A_g` a right
stochastic `N × N` matrix with non-negative entries. The `R_k` are Hermitian and, as the asker says
in a comment, positive definite. The source asks whether the spectral radius of `C` is smaller than
one for some values of `μ`, whether the range of these `μ` can be determined, and whether there is a
result independent of the dimensions.

The former edition let `A` be any right stochastic matrix and did not ask that `R_k` be positive
definite, so that `R_k = 0` satisfied it.

Here `M = m + 1`. Coordinates are pairs `(k, i)`: entry `i` of the `k`-th block of `B`.
The answer depends on how the coordinates of `A` and of `B` are matched, so both cases are stated.

* First part, the formula read literally: both matrices are written in their printed order, so
  that the `M × M` blocks of `B` are not aligned with the blocks of `A`. The answer is no: for all
  `N ≥ 2` and `M ≥ 2` there are such `A_g`, even with positive entries, and positive definite `R_k`
  such that the spectral radius of `C` exceeds one for every `μ > 0`. (For `N = 1` or `M = 1` the
  matrix `A` is the identity.)
* Second part, the coordinates matched by nodes: `A_g` combines the first `M - 1` entries of the `N`
  blocks, and `I_N` acts on their last entries. This is the same `A` after a simultaneous
  permutation of rows and columns, which the source does not mention. The answer is yes, for all `N ≥ 1` and `M ≥ 1`: for given
  positive definite `R_k`, the real numbers `μ` for which the spectral radius of `C` is smaller than
  one for every right stochastic `A_g` are exactly those with `0 < μ` and `μ λ < 2` for all
  eigenvalues `λ` of all `R_k`. This range does not involve `A_g`, `N` or `M`.

The page has no answer. The proof of the first part exhibits an eigenvector; that of the second part
bounds `C` in a norm that weights the `N` blocks.

Not treated: the range of `μ` for one individual `A_g`, which in the second part can be larger than
the common range, and in the first part need not be empty.
-/

namespace OMA.S_mo_231678_c2

open Matrix
open scoped Kronecker ComplexOrder

/-- Right stochastic: non-negative entries, and every row sums to one. -/
def IsRightStochastic {N : ℕ} (Ag : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ k l, 0 ≤ Ag k l) ∧ ∀ k, ∑ l, Ag k l = 1

/-- `A = blkdiag{A_g ⊗ I_m, I_N}`, with `m = M - 1`. -/
def matA {N : ℕ} (m : ℕ) (Ag : Matrix (Fin N) (Fin N) ℝ) :
    Matrix ((Fin N × Fin m) ⊕ Fin N) ((Fin N × Fin m) ⊕ Fin N) ℂ :=
  fromBlocks (Ag.map Complex.ofReal ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0 0 1

/-- `B = blkdiag{B_1, ..., B_N}` with `B_k = I_M - μ R_k`, where `M = m + 1`. -/
def matB {N m : ℕ} (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (μ : ℝ) :
    Matrix (Fin N × Fin (m + 1)) (Fin N × Fin (m + 1)) ℂ :=
  fun p q => if p.1 = q.1 then (1 - (μ : ℂ) • R p.1) p.2 q.2 else 0

/-- The printed order. The row of `A_g ⊗ I_m` with number `(k, j)` is row `k m + j` of `A`, the
rows of `I_N` come after these `N m` rows, and entry `i` of block `k` of `B` is row
`k (m + 1) + i` of `B` (everything counted from zero). -/
def printedOrder (N m : ℕ) : (Fin N × Fin m) ⊕ Fin N ≃ Fin N × Fin (m + 1) :=
  ((finProdFinEquiv.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv).trans
    ((finCongr (Nat.mul_succ N m).symm).trans finProdFinEquiv.symm)

/-- The order by nodes. Row `(k, j)` of `A_g ⊗ I_m` belongs to entry `j` of block `k`, and row `k`
of `I_N` belongs to the last entry of block `k`. -/
def nodeOrder (N m : ℕ) : (Fin N × Fin m) ⊕ Fin N ≃ Fin N × Fin (m + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun k => (k, Fin.last m))
  invFun := fun q => Fin.lastCases (Sum.inr q.1) (fun j => Sum.inl (q.1, j)) q.2
  left_inv := by rintro (⟨k, j⟩ | k) <;> simp
  right_inv := by
    rintro ⟨k, i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- `C = A B`, with the coordinates of `A` and `B` matched by `e`. -/
noncomputable def matC {N m : ℕ} (e : (Fin N × Fin m) ⊕ Fin N ≃ Fin N × Fin (m + 1))
    (Ag : Matrix (Fin N) (Fin N) ℝ) (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (μ : ℝ) :
    Matrix (Fin N × Fin (m + 1)) (Fin N × Fin (m + 1)) ℂ :=
  reindex e e (matA m Ag) * matB R μ

theorem main :
    (∀ N m : ℕ, 2 ≤ N → 1 ≤ m →
      ∃ Ag : Matrix (Fin N) (Fin N) ℝ, IsRightStochastic Ag ∧ (∀ k l, 0 < Ag k l) ∧
        ∃ R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ k, (R k).PosDef) ∧
          ∀ μ : ℝ, 0 < μ → 1 < spectralRadius ℂ (matC (printedOrder N m) Ag R μ)) ∧
    (∀ N m : ℕ, 1 ≤ N →
      ∀ (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hR : ∀ k, (R k).PosDef) (μ : ℝ),
        (∀ Ag : Matrix (Fin N) (Fin N) ℝ, IsRightStochastic Ag →
          spectralRadius ℂ (matC (nodeOrder N m) Ag R μ) < 1) ↔
        0 < μ ∧ ∀ k i, μ * (hR k).isHermitian.eigenvalues i < 2) := by
  sorry

end OMA.S_mo_231678_c2
