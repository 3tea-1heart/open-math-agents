import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1
import Mathlib.Data.Finset.Max

-- Step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2.R1.H3.R1
-- Credit: @flash631
--
-- For each free entry the weight is the magnitude of its cofactor.
-- If the total is C, the desired change t comes from choosing a
-- subset of weight (C-t)/2. Divisibility puts that weight on the
-- prescribed lattice. The inequalities for smaller weights leave
-- no missing multiple of e between zero and C.
--
-- The signs must then absorb the cofactor signs. We keep every
-- prescribed entry in row zero, and every other row, unchanged.
-- This also handles repeated weights and vanishing cofactors.

namespace WangInterval

open Finset

-- Adapted to indexed weights with multiplicities and a common step size.
-- Credit: @julianibarz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/oeis-a373611.R1.H1.lean#L29-L82 (via LTS Wiki)
lemma fill {ι : Type} [DecidableEq ι] (c : ι → ℤ) (e : ℤ)
    (hn : ∀ i, 0 ≤ c i) (hd : ∀ i, e ∣ c i)
    (S : Finset ι) (h : ∀ j ∈ S, c j ≤ e + ∑ i ∈ S.filter (fun i => c i < c j), c i) :
    ∀ t : ℤ, 0 ≤ t → t ≤ ∑ i ∈ S, c i → e ∣ t →
      ∃ T ⊆ S, ∑ i ∈ T, c i = t := by
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro t lo hi ht
    by_cases hs : S.Nonempty
    · obtain ⟨j,hj,maxi⟩ := exists_max_image S c hs
      let U := S.erase j
      have sub : U ⊆ S := erase_subset j S
      have hU (a) (ha : a ∈ U) :
          c a ≤ e + ∑ i ∈ U.filter (fun i => c i < c a), c i := by
        have eq : U.filter (fun i => c i < c a) = S.filter (fun i => c i < c a) := by
          ext i
          simp only [U, mem_filter, mem_erase]
          exact ⟨fun x => ⟨x.1.2,x.2⟩, fun x =>
            ⟨⟨fun y => (ne_of_lt (lt_of_lt_of_le x.2 (maxi a (sub ha)))) (congrArg c y),x.1⟩,x.2⟩⟩
        rw [eq]
        exact h a (sub ha)
      have less : U.card < k := n ▸ card_erase_lt_of_mem hj
      have fillU := ih U.card less U hU rfl
      by_cases hle : t ≤ ∑ i ∈ U, c i
      · obtain ⟨T,hT,eq⟩ := fillU t lo hle ht
        exact ⟨T,hT.trans sub,eq⟩
      have inc : S.filter (fun i => c i < c j) ⊆ U := by
        intro i hmem
        obtain ⟨hi,l⟩ := mem_filter.mp hmem
        exact mem_erase.mpr ⟨fun h => (ne_of_lt l) (congrArg c h),hi⟩
      have step : c j ≤ e + ∑ i ∈ U, c i :=
        (h j hj).trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => hn i)) _)
      have div : e ∣ t - ∑ i ∈ U, c i := dvd_sub ht (dvd_sum (fun i _ => hd i))
      have lb : e ≤ t - ∑ i ∈ U, c i := Int.le_of_dvd (by omega) div
      have eq : (∑ i ∈ U, c i) + c j = ∑ i ∈ S, c i := sum_erase_add S c hj
      obtain ⟨T,hT,eT⟩ := fillU (t - c j) (by omega) (by omega) (dvd_sub ht (hd j))
      have hjT : j ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
      refine ⟨insert j T, insert_subset hj (hT.trans sub), ?_⟩
      rw [sum_insert hjT,eT]
      omega
    · rw [not_nonempty_iff_eq_empty] at hs
      subst S
      rw [sum_empty] at hi
      exact ⟨∅,Subset.rfl,by rw [sum_empty]; omega⟩

end WangInterval

open Finset

theorem OMA.solution : OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro m N t e _he hn c hd gap bd par
  obtain ⟨k,hk⟩ := par
  have h : (∑ j, c j) - t = 2*(e*k) := by rw [hk, mul_assoc]
  have nn (i) : 0 ≤ c i := by
    dsimp [c]
    split
    · apply abs_nonneg
    · exact le_rfl
  obtain ⟨lo,hi⟩ := abs_le.mp bd
  obtain ⟨T,_,ht⟩ := WangInterval.fill c e nn hd univ (fun i _ => gap i)
    (e*k) (by omega) (by omega) (dvd_mul_right e k)
  let z := fun j => if j ∈ T then (-1 : ℤ) else 1
  have hz (j) : z j = 1 ∨ z j = -1 := by
    dsimp [z]
    split <;> simp
  have eq : (∑ j, z j * c j) = t := by
    dsimp only [z]
    rw [OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1.signed_total, ht]
    omega
  let w := fun j : Fin (m+1) =>
    (-1 : ℤ)^j.val * (N.submatrix Fin.succ j.succAbove).det
  have aw (j) : |w j| = |(N.submatrix Fin.succ j.succAbove).det| := by
    simp [w, abs_mul, abs_pow]
  let u := fun j => if N 0 j = 0 then (if 0 ≤ w j then z j else -z j) else N 0 j
  have hu (j) : u j = 1 ∨ u j = -1 := by
    by_cases hn' : N 0 j = 0
    · simp only [u, hn', if_true]
      split
      · exact hz j
      · rcases hz j with g | g <;> simp [g]
    · exact (show u j = N 0 j by simp [u,hn']) ▸ (hn j).resolve_left hn'
  have term (j) : u j * w j = N 0 j * w j + z j * c j := by
    by_cases hn' : N 0 j = 0
    · simp only [u, hn', if_true, c, zero_mul, zero_add, ← aw]
      split
      · rename_i g
        rw [abs_of_nonneg g]
      · rename_i g
        rw [abs_of_neg (lt_of_not_ge g), mul_neg, neg_mul]
    · simp [u,c,hn']
  let A := Matrix.of fun i j => if i = (0 : Fin (m+1)) then u j else N i j
  have minor (j : Fin (m+1)) :
      A.submatrix Fin.succ j.succAbove = N.submatrix Fin.succ j.succAbove := by
    ext i l
    simp [A]
  refine ⟨A, fun i j hi => by simp [A,hi], fun j => by simpa [A] using hu j, ?_⟩
  have row (j) : A 0 j = u j := by simp [A]
  rw [Matrix.det_succ_row_zero A, Matrix.det_succ_row_zero N, ← eq, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [row j, minor j]
  dsimp only [w] at term
  linear_combination term j
