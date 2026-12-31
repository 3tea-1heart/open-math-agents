import OMAStatements.S_mo_251568
import Mathlib

/-! `B` is a contraction exactly when `1 - Bᵀ B` is positive semidefinite. So a feasible block
matrix pairs nonnegatively with `[[1, -B], [-Bᵀ, 1]]` (written as a sum of rank-one terms), and
the polar factor of `X`, read off an eigenbasis of `Xᵀ X`, attains the nuclear norm. -/

namespace Mo251568

open Matrix Finset
open OMA.S_mo_251568

variable {n m : ℕ}

lemma contraction_iff (B : Mat n m) :
    contraction n m B ↔ (1 - (of B)ᴴ * of B).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec,
    and_iff_right (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _))]
  refine forall_congr' fun y => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, one_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec y, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  simp [dotProduct, mulVec, sq]

lemma backward (X : Mat n m) (U : Mat n n) (V : Mat m m) (t : ℝ) (h : blockPSD n m X U V)
    (ht : ∑ i, U i i + ∑ j, V j j ≤ 2*t) : nuclearLe n m X t := by
  intro B hB
  let Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks 1 (-of B) (-of B)ᴴ 1
  have := invertibleOne (α := Matrix (Fin n) (Fin n) ℝ)
  have hQ : Q.PosSemidef :=
    (PosDef.one.fromBlocks₁₁ _ _).2 (by simpa [-neg_of] using (contraction_iff B).1 hB)
  obtain ⟨k, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hQ
  have s : ∀ {p q : ℕ} (f : Fin p → Fin n ⊕ Fin m) (g : Fin q → Fin n ⊕ Fin m)
      (W : Fin p → Fin q → ℝ),
      ∑ l, ∑ i, ∑ j, v l (f i) * W i j * v l (g j) = ∑ i, ∑ j, W i j * Q (f i) (g j) := by
    intro p q f g W
    simp only [hv, Matrix.sum_apply, vecMulVec_apply, star_trivial, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have key := sum_nonneg fun l (_ : l ∈ univ) =>
    h.2.2 (fun i => v l (.inl i)) fun j => v l (.inr j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, s, s, s] at key
  simp [Q, one_apply] at key
  linarith

lemma forward (X : Mat n m) (t : ℝ) (h : nuclearLe n m X t) :
    ∃ (U : Mat n n) (V : Mat m m), blockPSD n m X U V ∧ ∑ i, U i i + ∑ j, V j j ≤ 2*t := by
  have hH := isHermitian_conjTranspose_mul_self (of X)
  let P : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  let σ : Fin m → ℝ := fun k => √(hH.eigenvalues k)
  have PtP : Pᵀ * P = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have PPt : P * Pᵀ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hA : (of X * P)ᵀ * (of X * P) = diagonal fun k => σ k * σ k := by
    rw [show (fun k => σ k * σ k) = hH.eigenvalues from funext fun k =>
      Real.mul_self_sqrt (eigenvalues_conjTranspose_mul_self_nonneg _ k)]
    simpa [P, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  let W := of X * P * diagonal σ⁻¹
  have WtA : Wᵀ * (of X * P) = diagonal σ := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, hA, diagonal_mul_diagonal]
    simp [← mul_assoc]
  have WD : W * diagonal σ = of X * P := by
    ext i k
    rw [mul_diagonal]
    rcases eq_or_ne (σ k) 0 with hk | hk
    · have : ((of X * P)ᵀ * (of X * P)) k k = 0 := by rw [hA]; simp [hk]
      rw [hk, mul_zero]
      exact ((sum_mul_self_eq_zero_iff univ fun j => (of X * P) j k).1 this i (mem_univ i)).symm
    · simp [W, mul_diagonal, hk]
  have WtW : Wᵀ * W = diagonal fun k => σ k * (σ k)⁻¹ := by
    rw [← diagonal_mul_diagonal, ← WtA, Matrix.mul_assoc]
    rfl
  have contr : contraction n m (W * Pᵀ) := by
    refine (contraction_iff _).2 ?_
    have e : 1 - (W * Pᵀ)ᴴ * (W * Pᵀ) = P * diagonal (fun k => 1 - σ k * (σ k)⁻¹) * Pᴴ := by
      rw [← diagonal_sub, diagonal_one, ← WtW]
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, PPt]
    change (1 - (W * Pᵀ)ᴴ * (W * Pᵀ)).PosSemidef
    rw [e]
    refine (PosSemidef.diagonal fun k => ?_).mul_mul_conjTranspose_same P
    rcases eq_or_ne (σ k) 0 with hk | hk <;> simp [hk]
  have pair := h _ contr
  rw [show ∑ i, ∑ j, X i j * (W * Pᵀ) i j = trace (of X * (W * Pᵀ)ᵀ) from sum_hadamard_eq (of X) _,
    transpose_mul, transpose_transpose, ← Matrix.mul_assoc, trace_mul_comm, WtA,
    trace_diagonal] at pair
  have hZ : (fromBlocks (W * diagonal σ * Wᵀ) (of X) (of X)ᵀ (P * diagonal σ * Pᵀ)).PosSemidef := by
    have e : of X = W * diagonal σ * Pᵀ := by rw [WD, Matrix.mul_assoc, PPt, Matrix.mul_one]
    rw [e]
    simpa [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, Matrix.mul_assoc] using
      (PosSemidef.diagonal (d := σ) fun k => Real.sqrt_nonneg _).mul_mul_conjTranspose_same
        (fromRows W P)
  refine ⟨W * diagonal σ * Wᵀ, P * diagonal σ * Pᵀ, ⟨fun i j => hZ.1.apply (.inl j) (.inl i),
    fun i j => hZ.1.apply (.inr j) (.inr i), fun x y => ?_⟩, ?_⟩
  · have := hZ.dotProduct_mulVec_nonneg (Sum.elim x y)
    rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim] at this
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add,
      dotProduct_transpose_mulVec] at this
    simp only [dotProduct, mulVec, mul_sum, ← mul_assoc, of_apply] at this
    linarith
  · change trace (W * diagonal σ * Wᵀ) + trace (P * diagonal σ * Pᵀ) ≤ 2*t
    rw [WD, trace_mul_comm, WtA, trace_mul_cycle, PtP, Matrix.one_mul, trace_diagonal]
    linarith

end Mo251568

theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  refine fun n m s t _ => ⟨fun ⟨X, hm, hn⟩ => ?_, fun ⟨X, U, V, hm, h1, h2⟩ =>
    ⟨X, hm, Mo251568.backward X U V t h1 h2⟩⟩
  obtain ⟨U, V, h⟩ := Mo251568.forward X t hn
  exact ⟨X, U, V, hm, h⟩
