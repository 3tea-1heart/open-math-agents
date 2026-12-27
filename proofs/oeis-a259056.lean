import OMAStatements.S_oeis_a259056
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
This proof retains the determinant decomposition and kernel-factorization argument
by @AShahver, from
https://github.com/lefttosolve2/open-math-agents/blob/610b2cd2bb755c568d06a9f5c1929bb8a893a8c5/proofs/oeis-a259056.lean.
The change-of-basis determinant is now evaluated exactly by the Schur complement,
in place of the original Gram-matrix nonvanishing argument.
-/

open OMA.S_oeis_a259056
open Matrix Finset

namespace OMA.S_oeis_a259056.Proof

def delta (f : ℕ → ℤ) (i : ℕ) : ℤ := if i = 0 then f 0 else f i - f (i - 1)
def kernel (n : ℕ) (f : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ := fun i j => f (min i.val j.val)
def lower (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if j ≤ i then 1 else 0

theorem telescope (f : ℕ → ℤ) (j : ℕ) : ∑ i ∈ range (j + 1), delta f i = f j := by
  induction j with
  | zero => simp [delta]
  | succ j ih => rw [sum_range_succ, ih]; simp [delta]

theorem kernel_det (n : ℕ) (f : ℕ → ℤ) : (kernel n f).det = ∏ i : Fin n, delta f i.val := by
  have hfac : lower n * diagonal (fun i : Fin n => delta f i.val) * (lower n)ᵀ = kernel n f := by
    ext i j
    rw [mul_apply]
    simp only [mul_diagonal, transpose_apply, lower, kernel]
    have hs (k : Fin n) : (if k ≤ i then 1 else 0 : ℤ) * delta f k.val *
        (if k ≤ j then 1 else 0) = if k.val ≤ min i.val j.val then delta f k.val else 0 := by
      by_cases hi : k ≤ i <;> by_cases hj : k ≤ j <;> simp [hi, hj]
    simp_rw [hs]
    rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ min i.val j.val then delta f a else 0),
      ← telescope f (min i.val j.val),
      ← sum_subset (range_mono (Nat.succ_le_of_lt ((min_le_left _ _).trans_lt i.isLt)))
        (fun a _ h => if_neg (by simpa [mem_range, Nat.lt_succ_iff] using h))]
    exact sum_congr rfl fun a ha => if_pos (Nat.lt_succ_iff.mp (mem_range.mp ha))
  have hl : (lower n).det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [lower]
    · intro i j hij; change i < j at hij; simp [lower, not_le_of_gt hij]
  rw [← hfac, det_mul, det_mul, det_transpose, hl, one_mul, mul_one, det_diagonal]

def u (p i : ℕ) : ℤ := (i : ℤ) * (2 * p + 1 - i) + p + 1
def near (p i j : ℕ) : ℤ := u p (min i j) + (max i j : ℤ) - p
def far (p i j : ℕ) : ℤ := u p (min i j) + p - (max i j : ℤ)

theorem near_entry (p i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
    entry (2 * (p : ℤ) + 1) i j = near p i j := by
  have hr : radius (2 * (p : ℤ) + 1) i j = min (i : ℤ) j := by unfold radius; omega
  unfold entry near; rw [hr]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right (by omega : (i : ℤ) ≤ j), min_eq_left (by omega),
      abs_of_nonpos (by omega)]; unfold u; ring
  · rw [min_eq_right h, max_eq_left (by omega : (j : ℤ) ≤ i), min_eq_right (by omega),
      abs_of_nonneg (by omega)]; unfold u; ring

theorem far_entry (p i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
    entry (2 * (p : ℤ) + 1) i (2 * (p : ℤ) - j) = far p i j := by
  have hr : radius (2 * (p : ℤ) + 1) i (2 * (p : ℤ) - j) = min (i : ℤ) j := by
    unfold radius; omega
  unfold entry far; rw [hr, abs_of_nonpos (by omega)]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right (by omega : (i : ℤ) ≤ j), min_eq_left (by omega)]; unfold u; ring
  · rw [min_eq_right h, max_eq_left (by omega : (j : ℤ) ≤ i), min_eq_right (by omega)]; unfold u; ring

theorem entry_transpose (n i j : ℤ) : entry n i j = entry n j i := by
  unfold entry radius; grind

theorem entry_rev (n i j : ℤ) : entry n (n - 1 - i) (n - 1 - j) = entry n i j := by
  unfold entry radius; grind

def index (p : ℕ) : Fin p ⊕ Fin (p + 1) ≃ Fin (2 * (p + 1) - 1) :=
  ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv).trans (finCongr (by omega))

theorem index_right (p : ℕ) (i : Fin (p + 1)) :
    ((index p (Sum.inr i)).val : ℤ) = 2 * (p : ℤ) - i.val := by
  change ((finSumFinEquiv (Sum.inr i.rev : Fin p ⊕ Fin (p + 1))).val : ℤ) = _
  rw [finSumFinEquiv_apply_right]; simp only [Fin.val_natAdd, Fin.val_rev]; have := i.isLt; omega

def reordered (p : ℕ) : Matrix (Fin p ⊕ Fin (p + 1)) (Fin p ⊕ Fin (p + 1)) ℤ :=
  fromBlocks (Matrix.of fun i j => near p i.val j.val) (Matrix.of fun i j => far p i.val j.val)
    (Matrix.of fun i j => far p i.val j.val) (Matrix.of fun i j => near p i.val j.val)

theorem reordered_eq (p : ℕ) :
    (B (2 * (p + 1) - 1)).submatrix (index p) (index p) = reordered p := by
  have hn : ((2 * (p + 1) - 1 : ℕ) : ℤ) = 2 * (p : ℤ) + 1 := by omega
  ext i j; change entry _ _ _ = _; rw [hn]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [reordered, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply]
  · exact near_entry p i.val j.val (by omega) (by omega)
  · rw [index_right]; exact far_entry p i.val j.val (by omega) (by omega)
  · rw [index_right, entry_transpose]
    change entry (2 * (p : ℤ) + 1) j.val (2 * (p : ℤ) - i.val) = far p i.val j.val
    simpa only [far, min_comm j.val i.val, max_comm (j.val : ℤ) i.val] using
      far_entry p j.val i.val (by omega) (by omega)
  · rw [index_right, index_right,
      show 2 * (p : ℤ) - i.val = 2 * (p : ℤ) + 1 - 1 - i.val by ring,
      show 2 * (p : ℤ) - j.val = 2 * (p : ℤ) + 1 - 1 - j.val by ring, entry_rev]
    exact near_entry p i.val j.val (by omega) (by omega)

def E (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) ℤ := fun i j => if i.castSucc = j then 1 else 0

theorem mul_ET {p : ℕ} {I : Type*} (M : Matrix I (Fin (p + 1)) ℤ) :
    M * (E p)ᵀ = Matrix.of fun i j => M i j.castSucc := by
  ext i j; simp [mul_apply, E]

theorem E_mul {p : ℕ} {I : Type*} (M : Matrix (Fin (p + 1)) I ℤ) :
    E p * M = Matrix.of fun i j => M i.castSucc j := by
  ext i j; simp [mul_apply, E, eq_comm]

theorem mul_E {p : ℕ} {I : Type*} (M : Matrix I (Fin p) ℤ) :
    M * E p = Matrix.of fun i j => if h : j.val < p then M i ⟨j.val, h⟩ else 0 := by
  ext i j; simp only [mul_apply, E, mul_ite, mul_one, mul_zero, Matrix.of_apply]
  split
  · rename_i h
    have he (k : Fin p) : k.castSucc = j ↔ k = ⟨j.val, h⟩ := by grind
    simp_rw [he]; simp
  · exact sum_eq_zero fun k _ => if_neg (by grind)

theorem ET_mul {p : ℕ} {I : Type*} (M : Matrix (Fin p) I ℤ) :
    (E p)ᵀ * M = Matrix.of fun i j => if h : i.val < p then M ⟨i.val, h⟩ j else 0 := by
  calc (E p)ᵀ * M = (Mᵀ * E p)ᵀ := by rw [transpose_mul, transpose_transpose]
    _ = _ := by rw [mul_E]; rfl

def changeBasis (p : ℕ) : Matrix (Fin p ⊕ Fin (p + 1)) (Fin p ⊕ Fin (p + 1)) ℤ :=
  fromBlocks 1 (E p) (-(E p)ᵀ) 1

def antisymmetricPart (p : ℕ) : Matrix (Fin p) (Fin p) ℤ :=
  fun i j => 2 * (max i.val j.val : ℤ) - 2 * p

def columnScale (p : ℕ) (j : Fin (p + 1)) : ℤ := if j.val < p then 2 else 1

def symmetricPart (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
  kernel (p + 1) (u p) * diagonal (columnScale p)

theorem basis_change (p : ℕ) :
    reordered p * changeBasis p =
      changeBasis p * fromBlocks (antisymmetricPart p) 0 0 (symmetricPart p) := by
  unfold reordered changeBasis
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_zero,
    Matrix.neg_mul, add_zero, zero_add, mul_ET, ET_mul, mul_E, E_mul]
  congr 1
  · ext i j; simp [near, far, antisymmetricPart]; ring
  · ext i j; simp only [Matrix.of_apply, symmetricPart, kernel, mul_diagonal]
    by_cases h : j.val < p
    · simp [h, near, far, columnScale]; ring
    · simp [show j.val = p by omega, near, far, columnScale]
  · ext i j; simp only [Matrix.of_apply]
    by_cases h : i.val < p
    · simp [h, near, far, antisymmetricPart]; ring
    · simp [show i.val = p by omega, near, far, show j.val ≤ p by omega]
  · ext i j; simp only [Matrix.of_apply, symmetricPart, kernel, mul_diagonal]
    by_cases h : j.val < p
    · simp [h, near, far, columnScale]; ring
    · have hj : j.val = p := by omega
      simp [hj, near, far, columnScale, max_eq_right (by omega : (i.val : ℤ) ≤ p)]

theorem det_split (p : ℕ) :
    (B (2 * (p + 1) - 1)).det = (antisymmetricPart p).det * (symmetricPart p).det := by
  have hcb : (changeBasis p).det = 2 ^ p := by
    have hE : E p * (E p)ᵀ = (1 : Matrix (Fin p) (Fin p) ℤ) := by
      rw [mul_ET]; ext i j; simp [E, Matrix.one_apply]
    have h2 : (1 : Matrix (Fin p) (Fin p) ℤ) + 1 = diagonal (fun _ => (2 : ℤ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    simp [changeBasis, det_fromBlocks_one₂₂, hE, h2]
  have h := congrArg Matrix.det (basis_change p)
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, mul_comm (changeBasis p).det] at h
  have h' := mul_right_cancel₀ (by rw [hcb]; positivity) h
  rwa [← reordered_eq, det_submatrix_equiv_self] at h'

theorem det_anti (p : ℕ) : (antisymmetricPart p).det = (-2 : ℤ) ^ p := by
  have hrev : (antisymmetricPart p).submatrix Fin.revPerm Fin.revPerm =
      kernel p (fun i => -2 * ((i : ℤ) + 1)) := by
    ext i j; simp only [submatrix_apply, antisymmetricPart, Fin.revPerm_apply, kernel, Fin.val_rev]
    have := i.isLt; have := j.isLt; omega
  rw [← det_submatrix_equiv_self Fin.revPerm, hrev, kernel_det]
  have hd (i : Fin p) : delta (fun t => -2 * ((t : ℤ) + 1)) i.val = -2 := by
    unfold delta; split
    · rfl
    · dsimp; omega
  simp_rw [hd]; simp

theorem det_sym (p : ℕ) :
    (symmetricPart p).det = (4 : ℤ) ^ p * ((p + 1).factorial : ℤ) := by
  have hmin : (kernel (p + 1) (u p)).det = (2 : ℤ) ^ p * ((p + 1).factorial : ℤ) := by
    rw [kernel_det, Fin.prod_univ_succ]
    have hd (i : Fin p) : delta (u p) i.succ.val = 2 * ((p : ℤ) - i.val) := by
      simp [delta, u]; ring
    simp_rw [hd]; rw [prod_mul_distrib]
    have hprod : (∏ i : Fin p, ((p : ℤ) - i.val)) = (p.factorial : ℤ) := by
      calc
        _ = ∏ i : Fin p, ((i.rev.val : ℤ) + 1) := by grind
        _ = ∏ i : Fin p, ((i.val : ℤ) + 1) := by
          simpa only [Fin.revPerm_apply] using Equiv.prod_comp Fin.revPerm (fun i : Fin p => (i.val : ℤ) + 1)
        _ = _ := by
          rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => (i : ℤ) + 1)]
          exact_mod_cast (Nat.factorial_eq_prod_range_add_one p).symm
    rw [hprod, Nat.factorial_succ]; simp [delta, u]; ring
  rw [symmetricPart, det_mul, det_diagonal, hmin, Fin.prod_univ_castSucc]
  simp only [columnScale, Fin.val_castSucc, Fin.isLt, if_true, Fin.val_last, lt_self_iff_false,
    if_false, mul_one, prod_const, card_univ, Fintype.card_fin]
  rw [show (4 : ℤ) = 2 * 2 by decide, mul_pow]; ring

end OMA.S_oeis_a259056.Proof

open OMA.S_oeis_a259056.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a259056.main := fun m hm => by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  rw [det_split, det_anti, det_sym, Nat.add_sub_cancel, ← mul_assoc, ← mul_pow, ← mul_pow]
  norm_num
