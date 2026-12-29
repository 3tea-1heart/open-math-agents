-- corrects: mo-425670
import Mathlib

/-!
# Transition maps between coordinate charts on the Grassmann manifold

Source: https://mathoverflow.net/questions/425670
Credit: @yhay81

The post considers the Grassmannian of `k`-dimensional subspaces of `ℝ^n` and, for integers
`1 ≤ i_1 < … < i_k ≤ n`, the chart
`φ_{i_1,…,i_k} : ℝ^{(n-k) × k} → Gr_{n,k}`, `A ↦ col (P_{i_1,…,i_k} (I_k over A))`,
where the permutation matrix `P_{i_1,…,i_k}` moves row `j ≤ k` to row `i_j` and moves the
remaining rows, in order, to the rows outside `{i_1,…,i_k}`. The question: let `L` lie in the
images of both `φ_{1,…,k}` and `φ_{2,…,k+1}`, and let `A = φ_{1,…,k}⁻¹(L)`. How can one compute
the coordinates of `L` in the chart `φ_{2,…,k+1}` in terms of `A`? (The last sentence of the post
writes `φ_{2,…,k+1}` where the coordinate matrix `φ_{2,…,k+1}⁻¹(L)` is meant.)

The former edition stated only the introductory remark that `A ↦ col (I_k over A)` is injective
with values of dimension `k`. It had neither the second chart nor the transition map.

This edition states the full answer, for all `n > k ≥ 1`. With `L = φ_{1,…,k}(A)`:
* `L` lies in the image of `φ_{2,…,k+1}` if and only if `A_{11} ≠ 0`;
* if `A_{11} ≠ 0`, then the one and only matrix `B` with `φ_{2,…,k+1}(B) = L` is given by
  `B_{1,j} = -A_{1,j+1} / A_{11}` for `j < k`, and `B_{1,k} = 1 / A_{11}`,
  `B_{i,j} = A_{i,j+1} - A_{i,1} A_{1,j+1} / A_{11}` for `i ≥ 2`, `j < k`, and
  `B_{i,k} = A_{i,1} / A_{11}` for `i ≥ 2`.

Conventions: rows and columns are counted from `0` in Lean. In `main` the numbers `k` and `m`
stand for `k - 1` and `n - k - 1` of the post, so that `n = (k + 1) + (m + 1)`; this is exactly
the range `1 ≤ k < n`, in which both charts exist. Divisions by `A_{11}` are used only
when `A_{11} ≠ 0`. The post has no answer; the formula and the argument (elimination of the
first coordinate) are our own and elementary.
-/

namespace OMA.S_mo_425670_c2

/-- The permutation `P_{i_1,…,i_k}` of the post, for `i_1 < … < i_k` in `{1,…,k+m}`: the row `j`
of the upper block goes to the row `i_j`, and the row `j` of the lower block goes to the `j`-th
smallest row outside `{i_1,…,i_k}`. -/
noncomputable def placement {k m : ℕ} (i : Fin k ↪o Fin (k + m)) :
    Fin k ⊕ Fin m ≃ Fin (k + m) :=
  finSumEquivOfFinset (s := Finset.univ.map i.toEmbedding)
    (by simp) (by simp [Finset.card_compl])

/-- The chart `φ_{i_1,…,i_k}`, `A ↦ col (P_{i_1,…,i_k} (I_k over A))`. -/
noncomputable def chart {k m : ℕ} (i : Fin k ↪o Fin (k + m)) (A : Matrix (Fin m) (Fin k) ℝ) :
    Submodule ℝ (Fin (k + m) → ℝ) :=
  LinearMap.range (((Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).submatrix
    (placement i).symm id).mulVecLin)

/-- The index sequence `1, 2, …, k` of the post (with `k + 1` in place of `k`), from `0`. -/
def firstIdx (k m : ℕ) : Fin (k + 1) ↪o Fin (k + 1 + (m + 1)) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨j.val, by omega⟩) (fun _ _ h => h)

/-- The index sequence `2, 3, …, k + 1` of the post (with `k + 1` in place of `k`), from `0`. -/
def secondIdx (k m : ℕ) : Fin (k + 1) ↪o Fin (k + 1 + (m + 1)) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨j.val + 1, by omega⟩) (fun _ _ h => Nat.succ_lt_succ h)

/-- The explicit coordinate change from the chart `1, …, k` to the chart `2, …, k + 1`.
`Fin.cons` separates the first row from the others, `Fin.snoc` the last column from the others. -/
noncomputable def transition {k m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of (Fin.cons
    (Fin.snoc (fun j : Fin k => -A 0 j.succ / A 0 0) (1 / A 0 0))
    (fun i : Fin m => Fin.snoc
      (fun j : Fin k => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)
      (A i.succ 0 / A 0 0)))

/-- The subspace with coordinate matrix `A` in the chart `1, …, k` lies in the image of the chart
`2, …, k + 1` exactly when `A_{11} ≠ 0`, and then its coordinate matrix there is
`transition A` and no other matrix. -/
theorem main :
    ∀ (k m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ),
      (chart (firstIdx k m) A ∈ Set.range (chart (secondIdx k m)) ↔ A 0 0 ≠ 0) ∧
      (A 0 0 ≠ 0 → ∀ B : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ,
        chart (secondIdx k m) B = chart (firstIdx k m) A ↔ B = transition A) := by
  sorry

end OMA.S_mo_425670_c2
