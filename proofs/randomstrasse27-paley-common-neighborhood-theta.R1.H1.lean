import OMAReductions.R_randomstrasse27_paley_common_neighborhood_theta_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon

/-!
Proof of `OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1`:
for any feasible `X` of `ϑ(Gᶜ)`, any positive semidefinite `D`, and `s, t : ℝ` with
`s + D i i + ∑ j, (if G.Adj i j then |s + D i j| else 0) ≤ t` for all `i`,
we have `s * ∑ i, ∑ j, X i j ≤ t`.

Construct the symmetric diagonally dominant matrix `M` with `M i i = t - s - D i i`,
`M i j = -(s + D i j)` on edges `G.Adj i j`, and `M i j = 0` on non-edges `i ≠ j`.
Diagonal dominance implies `M.PosSemidef`, hence `(M + D).PosSemidef`, so
`0 ≤ (X * (M + D)).trace = t * X.trace - s * ∑ i, ∑ j, X i j = t - s * ∑ i, ∑ j, X i j`.
-/

namespace OMA.P_randomstrasse27_paley_common_neighborhood_theta_R1_H1

open OMA.S_randomstrasse27_paley_common_neighborhood_theta Matrix Finset
open scoped Classical

private lemma abs_quad_nonneg (a x y : ℝ) :
    0 ≤ |a| * (x ^ 2 + y ^ 2) + 2 * a * x * y := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [sq_nonneg (x + y)]
  · rw [abs_of_nonpos ha]
    nlinarith [sq_nonneg (x - y)]

private lemma finsupp_quad_eq_dot {V : Type} [Fintype V] (M : Matrix V V ℝ) (v : V →₀ ℝ) :
    (v.sum fun i xi => v.sum fun j xj => star xi * M i j * xj) =
      star (v : V → ℝ) ⬝ᵥ M.mulVec (v : V → ℝ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma trace_mul_nonneg_of_posSemidef {V : Type} [Fintype V]
    {A B : Matrix V V ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U : Matrix V V ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  let lam : V → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * Matrix.diagonal lam * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using h
  rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U,
    Matrix.mul_assoc, Matrix.mul_assoc]
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun k _ => ?_
  have hdiag : (Matrix.diagonal lam * (Uᴴ * (B * U))) k k =
      lam k * (∑ i : V, ∑ j : V, U i k * B i j * U j k) := by
    rw [Matrix.diagonal_mul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change 0 ≤ (Matrix.diagonal lam * (Uᴴ * (B * U))) k k
  rw [hdiag]
  refine mul_nonneg (hA.eigenvalues_nonneg k) ?_
  let v : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i => U i k)
  have hv_apply : ∀ i : V, (v : V → ℝ) i = U i k := fun i =>
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => U i k)) i
  have hv := hB.2 v
  rw [finsupp_quad_eq_dot] at hv
  have hv_eq : star (v : V → ℝ) ⬝ᵥ B.mulVec (v : V → ℝ) =
      ∑ i : V, ∑ j : V, U i k * B i j * U j k := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, hv_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem h1_proof : OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1 := by
  intro V _ G X D hX hD s t hrow
  obtain ⟨hXpsd, hXtr, hXzero⟩ := hX
  let M : Matrix V V ℝ := Matrix.of fun i j =>
    if i = j then t - s - D i i
    else if G.Adj i j then -(s + D i j)
    else 0
  have hDsym : ∀ i j, D j i = D i j := fun i j => by
    have := congrFun (congrFun hD.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hMsym : ∀ i j, M j i = M i j := by
    intro i j
    dsimp only [M, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      rw [if_neg hji, if_neg hij]
      by_cases hadj : G.Adj i j
      · rw [if_pos hadj.symm, if_pos hadj, hDsym]
      · have hnot : ¬ G.Adj j i := fun h => hadj h.symm
        rw [if_neg hnot, if_neg hadj]
  have hM_herm : M.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using hMsym i j
  have hM_psd : M.PosSemidef := by
    refine ⟨hM_herm, fun v => ?_⟩
    have h2 : 0 ≤ 2 * (star v ⬝ᵥ M.mulVec v) := by
      have hquad : 2 * (star v ⬝ᵥ M.mulVec v) =
          2 * (∑ i : V, (M i i - ∑ j : V, if G.Adj i j then |M i j| else 0) * (v i) ^ 2) +
          ∑ i : V, ∑ j : V, if G.Adj i j then
            |M i j| * ((v i) ^ 2 + (v j) ^ 2) + 2 * M i j * v i * v j
          else 0 := by
        have hdot : star v ⬝ᵥ M.mulVec v = ∑ i : V, ∑ j : V, v i * M i j * v j := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hsplit : ∑ i : V, ∑ j : V, v i * M i j * v j =
            (∑ i : V, M i i * (v i) ^ 2) +
            ∑ i : V, ∑ j : V, if G.Adj i j then M i j * v i * v j else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdiag : M i i * (v i) ^ 2 =
              ∑ j : V, if i = j then v i * M i j * v j else 0 := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          rw [hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp
          · rw [if_neg hij, zero_add]
            by_cases hadj : G.Adj i j
            · rw [if_pos hadj]; ring
            · rw [if_neg hadj]
              have hM0 : M i j = 0 := by simp [M, hij, hadj]
              rw [hM0]; ring
        have hswap : (∑ i : V, ∑ j : V, if G.Adj i j then |M i j| * (v j) ^ 2 else 0) =
            ∑ i : V, (∑ j : V, if G.Adj i j then |M i j| else 0) * (v i) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hadj : G.Adj i j
          · rw [if_pos hadj, if_pos hadj.symm, hMsym]
          · have hnot : ¬ G.Adj j i := fun h => hadj h.symm
            rw [if_neg hadj, if_neg hnot, zero_mul]
        have hleft : (∑ i : V, ∑ j : V, if G.Adj i j then |M i j| * (v i) ^ 2 else 0) =
            ∑ i : V, (∑ j : V, if G.Adj i j then |M i j| else 0) * (v i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hrhs : (∑ i : V, ∑ j : V, if G.Adj i j then
              |M i j| * ((v i) ^ 2 + (v j) ^ 2) + 2 * M i j * v i * v j
            else 0) =
            (∑ i : V, ∑ j : V, if G.Adj i j then |M i j| * (v i) ^ 2 else 0) +
            (∑ i : V, ∑ j : V, if G.Adj i j then |M i j| * (v j) ^ 2 else 0) +
            2 * (∑ i : V, ∑ j : V, if G.Adj i j then M i j * v i * v j else 0) := by
          rw [Finset.mul_sum]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [hdot, hsplit, hrhs, hleft, hswap]
        have hsub : (∑ i : V, (M i i - ∑ j : V, if G.Adj i j then |M i j| else 0) * (v i) ^ 2) =
            (∑ i : V, M i i * (v i) ^ 2) -
            (∑ i : V, (∑ j : V, if G.Adj i j then |M i j| else 0) * (v i) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsub]
        ring
      rw [hquad]
      refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      · refine mul_nonneg ?_ (sq_nonneg _)
        have hsum_eq : (∑ j : V, if G.Adj i j then |M i j| else 0) =
            ∑ j : V, if G.Adj i j then |s + D i j| else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hadj : G.Adj i j
          · have hij : i ≠ j := G.ne_of_adj hadj
            simp only [M, Matrix.of_apply, if_neg hij, if_pos hadj, abs_neg]
          · simp [hadj]
        rw [hsum_eq]
        have hMii : M i i = t - s - D i i := by simp [M]
        rw [hMii]
        linarith [hrow i]
      · split_ifs
        · exact abs_quad_nonneg (M i j) (v i) (v j)
        · exact le_rfl
    rw [finsupp_quad_eq_dot]
    linarith
  have hMD_psd : (M + D).PosSemidef := hM_psd.add hD
  have htr_nonneg : 0 ≤ (X * (M + D)).trace := trace_mul_nonneg_of_posSemidef hXpsd hMD_psd
  have htr_eval : (X * (M + D)).trace = t - s * (∑ i : V, ∑ j : V, X i j) := by
    have htr_sum : (X * (M + D)).trace = ∑ i : V, ∑ j : V, X i j * (M i j + D i j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hMsym, hDsym]
    have hterm : ∀ i j : V, X i j * (M i j + D i j) =
        (if i = j then t * X i j else 0) - s * X i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hMii : M i i = t - s - D i i := by simp [M]
        rw [if_pos rfl, hMii]
        ring
      · rw [if_neg hij, zero_sub]
        by_cases hadj : G.Adj i j
        · have hMij : M i j = -(s + D i j) := by simp [M, hij, hadj]
          rw [hMij]
          ring
        · have hcomp : Gᶜ.Adj i j := ⟨hij, hadj⟩
          rw [hXzero i j hcomp]
          ring
    rw [htr_sum]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiag_sum : (∑ i : V, ∑ j : V, if i = j then t * X i j else 0) = t := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      change t * X.trace = t
      rw [hXtr, mul_one]
    rw [hdiag_sum]
    simp_rw [← Finset.mul_sum]
  linarith

end OMA.P_randomstrasse27_paley_common_neighborhood_theta_R1_H1

theorem OMA.solution : OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1 :=
  OMA.P_randomstrasse27_paley_common_neighborhood_theta_R1_H1.h1_proof
