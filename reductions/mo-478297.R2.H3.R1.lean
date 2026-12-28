import OMAReductions.R_mo_478297_R2
import Mathlib

/- 
本文件改编自 lefttosolve2/open-math-agents 的 mo-478297.R1 系列（@bigdegenenergy，
Apache-2.0），合并依赖并重组归约。下列部分沿用原证明中的数学构造。
https://github.com/lefttosolve2/open-math-agents/tree/2ba9582
-/
/-
本文件改编自 OpenAI Math，Apache-2.0，版本 0364b3e06d1c3b91010358658966a9ae79491f15。
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis
已按定理依赖精简、整合源码，并适配 Lean 4.33.1。
-/
/- 综合小角上的估计、迹表示和自由积中的转移，得到弥散有限因子的放大估计。 -/

namespace DiffuseTransfer

open OMA.R_mo_478297_R2
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

private def Claim1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    (∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
      (∀ m, FiniteDimensional ℂ (F m)) ∧
      (∀ m, F m ≤ F (m + 1)) ∧
      (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
      Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
        Set.centralizer (M : Set (K →L[ℂ] K))) →
    ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
      sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
        sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private def Claim2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private def Claim3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private def Claim4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (¬ ∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
        (∀ m, FiniteDimensional ℂ (F m)) ∧
        (∀ m, F m ≤ F (m + 1)) ∧
        (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
        Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
          Set.centralizer (M : Set (K →L[ℂ] K))) →
      (¬ ∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)) →
      (¬ ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

section Helpers

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def diagOp (n : ℕ) (T : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => K) i))

private lemma diagOp_apply (n : ℕ) (T : K →L[ℂ] K) (w : PiLp 2 (fun _ : Fin n => K)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_norm_le (n : ℕ) (T : K →L[ℂ] K) : ‖diagOp n T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro w
  have hsq : ‖diagOp n T w‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [diagOp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (w i)) 2
  nlinarith [norm_nonneg (diagOp n T w), mul_nonneg (norm_nonneg T) (norm_nonneg w)]

private def distToComm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sInf ((fun Z => ‖T - Z‖) '' Set.centralizer M)

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, _, hYn, rfl⟩
  have h1 : ‖T * Y‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le T Y).trans (by nlinarith [norm_nonneg T])
  have h2 : ‖Y * T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le Y T).trans (by nlinarith [norm_nonneg T])
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖T‖ := add_le_add h1 h2
    _ = 2 * ‖T‖ := by ring

private lemma zero_mem_centralizer (M : Set (K →L[ℂ] K)) :
    (0 : K →L[ℂ] K) ∈ Set.centralizer M := by
  intro Y _
  simp

private lemma distToComm_nonempty (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    ((fun Z => ‖T - Z‖) '' Set.centralizer M).Nonempty :=
  ⟨‖T - 0‖, 0, zero_mem_centralizer M, rfl⟩

private lemma distToComm_bddBelow (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddBelow ((fun Z => ‖T - Z‖) '' Set.centralizer M) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Z, _, rfl⟩
  exact norm_nonneg _

private lemma distToComm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ distToComm M T := by
  apply Real.sInf_nonneg
  rintro _ ⟨Z, _, rfl⟩
  exact norm_nonneg _

private lemma distToComm_le (M : Set (K →L[ℂ] K)) (T Z : K →L[ℂ] K)
    (hZ : Z ∈ Set.centralizer M) : distToComm M T ≤ ‖T - Z‖ :=
  csInf_le (distToComm_bddBelow M T) ⟨Z, hZ, rfl⟩

private lemma norm_amp_comm_le_two_mul_distToComm
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤ 2 * distToComm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  by_cases hQ0 : ‖Q‖ = 0
  · rw [hQ0, mul_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
    intro w
    have hQw : Q w = 0 := norm_eq_zero.mp
      (le_antisymm ((Q.le_opNorm w).trans (by rw [hQ0, zero_mul])) (norm_nonneg _))
    have hQDw : Q (D w) = 0 := norm_eq_zero.mp
      (le_antisymm ((Q.le_opNorm (D w)).trans (by rw [hQ0, zero_mul])) (norm_nonneg _))
    change ‖D (Q w) - Q (D w)‖ ≤ 0 * ‖w‖
    simp [hQw, hQDw]
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ0)
  have h2Q_pos : 0 < 2 * ‖Q‖ := by positivity
  suffices hdiv : ‖D * Q - Q * D‖ / (2 * ‖Q‖) ≤ distToComm (M : Set (K →L[ℂ] K)) T by
    have hmul := (div_le_iff₀ h2Q_pos).mp hdiv
    linarith
  apply le_csInf (distToComm_nonempty (M : Set (K →L[ℂ] K)) T)
  rintro _ ⟨Z, hZ, rfl⟩
  rw [div_le_iff₀ h2Q_pos]
  have hD_eq : D = diagOp n T := by
    ext w i; exact hD w i
  have hDZ_comm : diagOp n Z * Q = Q * diagOp n Z := by
    ext w i
    change Z (Q w i) = Q (diagOp n Z w) i
    rw [hQ w i, hQ (diagOp n Z w) i, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : X i j * Z = Z * X i j := hZ (X i j) (hX i j)
    have hpt := congrArg (fun f : K →L[ℂ] K => f (w j)) hcomm.symm
    exact hpt
  have hdiff_eq : D - diagOp n Z = diagOp n (T - Z) := by
    ext w i
    simp [hD_eq, diagOp_apply]
  have hcomm_shift : D * Q - Q * D = diagOp n (T - Z) * Q - Q * diagOp n (T - Z) := by
    rw [← hdiff_eq, sub_mul, mul_sub, hDZ_comm]
    abel
  have hnorm_diag : ‖diagOp n (T - Z)‖ ≤ ‖T - Z‖ := diagOp_norm_le n (T - Z)
  rw [hcomm_shift]
  have h1 : ‖diagOp n (T - Z) * Q‖ ≤ ‖T - Z‖ * ‖Q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hnorm_diag (norm_nonneg Q))
  have h2 : ‖Q * diagOp n (T - Z)‖ ≤ ‖Q‖ * ‖T - Z‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm_diag (norm_nonneg Q))
  have hsub_le : ‖diagOp n (T - Z) * Q - Q * diagOp n (T - Z)‖ ≤
      ‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro w
    change ‖(diagOp n (T - Z) * Q) w - (Q * diagOp n (T - Z)) w‖ ≤ _
    calc ‖(diagOp n (T - Z) * Q) w - (Q * diagOp n (T - Z)) w‖
        ≤ ‖(diagOp n (T - Z) * Q) w‖ + ‖(Q * diagOp n (T - Z)) w‖ := norm_sub_le _ _
      _ ≤ ‖diagOp n (T - Z) * Q‖ * ‖w‖ + ‖Q * diagOp n (T - Z)‖ * ‖w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ w) (ContinuousLinearMap.le_opNorm _ w)
      _ = (‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖) * ‖w‖ := by ring
  calc ‖diagOp n (T - Z) * Q - Q * diagOp n (T - Z)‖
      ≤ ‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖ := hsub_le
    _ ≤ ‖T - Z‖ * ‖Q‖ + ‖Q‖ * ‖T - Z‖ := add_le_add h1 h2
    _ = ‖T - Z‖ * (2 * ‖Q‖) := by ring

private lemma distToComm_add_smul_I_le (M : Set (K →L[ℂ] K)) (A B : K →L[ℂ] K) :
    distToComm M (A + Complex.I • B) ≤ distToComm M A + distToComm M B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨_, ⟨Z₁, hZ₁, rfl⟩, hA⟩ :=
    exists_lt_of_csInf_lt (distToComm_nonempty M A) (lt_add_of_pos_right (distToComm M A) hε2)
  obtain ⟨_, ⟨Z₂, hZ₂, rfl⟩, hB⟩ :=
    exists_lt_of_csInf_lt (distToComm_nonempty M B) (lt_add_of_pos_right (distToComm M B) hε2)
  have hZ : Z₁ + Complex.I • Z₂ ∈ Set.centralizer M := by
    intro Y hY
    have h1 : Y * Z₁ = Z₁ * Y := hZ₁ Y hY
    have h2 : Y * Z₂ = Z₂ * Y := hZ₂ Y hY
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  have hle : distToComm M (A + Complex.I • B) ≤ ‖(A + Complex.I • B) - (Z₁ + Complex.I • Z₂)‖ :=
    distToComm_le M _ _ hZ
  have hrew : (A + Complex.I • B) - (Z₁ + Complex.I • Z₂) = (A - Z₁) + Complex.I • (B - Z₂) := by
    rw [smul_sub]; abel
  have htri : ‖(A - Z₁) + Complex.I • (B - Z₂)‖ ≤ ‖A - Z₁‖ + ‖B - Z₂‖ := by
    calc ‖(A - Z₁) + Complex.I • (B - Z₂)‖
        ≤ ‖A - Z₁‖ + ‖Complex.I • (B - Z₂)‖ := norm_add_le _ _
      _ = ‖A - Z₁‖ + ‖B - Z₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  rw [hrew] at hle
  linarith

section Complete

private lemma commSeminorm_star_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (star T) ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hYsM : star Y ∈ M := star_mem hYM
  have hYsn : ‖star Y‖ ≤ 1 := by simpa [norm_star] using hYn
  have hstar_comm : star (T * star Y - star Y * T) = -(star T * Y - Y * star T) := by
    simp only [star_sub, star_mul, star_star]
    abel
  have hnorm_eq : ‖star T * Y - Y * star T‖ = ‖T * star Y - star Y * T‖ := by
    calc ‖star T * Y - Y * star T‖
        = ‖-(star T * Y - Y * star T)‖ := (norm_neg _).symm
      _ = ‖star (T * star Y - star Y * T)‖ := by rw [← hstar_comm]
      _ = ‖T * star Y - star Y * T‖ := norm_star _
  rw [hnorm_eq]
  exact le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨star Y, hYsM, hYsn, rfl⟩

private lemma commSeminorm_realPart_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (((2 : ℂ)⁻¹) • (T + star T)) ≤
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hrew : ((2 : ℂ)⁻¹ • (T + star T)) * Y - Y * ((2 : ℂ)⁻¹ • (T + star T)) =
      (2 : ℂ)⁻¹ • ((T * Y - Y * T) + (star T * Y - Y * star T)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add]
    congr 1
    abel
  have h1 : ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨Y, hYM, hYn, rfl⟩
  have h2 : ‖star T * Y - Y * star T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (star T)) ⟨Y, hYM, hYn, rfl⟩).trans
      (commSeminorm_star_le M T)
  rw [hrew, norm_smul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  have htri := norm_add_le (T * Y - Y * T) (star T * Y - Y * star T)
  linarith

private lemma commSeminorm_imagPart_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) ≤
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hrew : ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) * Y -
        Y * ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) =
      (-Complex.I * (2 : ℂ)⁻¹) • ((T * Y - Y * T) - (star T * Y - Y * star T)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub]
    congr 1
    abel
  have h1 : ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨Y, hYM, hYn, rfl⟩
  have h2 : ‖star T * Y - Y * star T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (star T)) ⟨Y, hYM, hYn, rfl⟩).trans
      (commSeminorm_star_le M T)
  rw [hrew, norm_smul]
  have hhalf : ‖-Complex.I * (2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    norm_num
  rw [hhalf]
  have htri := norm_sub_le (T * Y - Y * T) (star T * Y - Y * star T)
  linarith

private lemma isSelfAdjoint_realPart (T : K →L[ℂ] K) :
    IsSelfAdjoint (((2 : ℂ)⁻¹) • (T + star T)) := by
  change star (((2 : ℂ)⁻¹) • (T + star T)) = ((2 : ℂ)⁻¹) • (T + star T)
  rw [star_smul, star_add, star_star]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2, add_comm]

private lemma isSelfAdjoint_imagPart (T : K →L[ℂ] K) :
    IsSelfAdjoint ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) := by
  change star ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) = (-Complex.I * (2 : ℂ)⁻¹) • (T - star T)
  rw [star_smul, star_sub, star_star]
  have hcoeff : star (-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by
    simp
  rw [hcoeff]
  have hneg : star T - T = -(T - star T) := by abel
  rw [hneg, smul_neg, ← neg_smul, neg_mul]

private lemma realPart_add_I_smul_imagPart (T : K →L[ℂ] K) :
    ((2 : ℂ)⁻¹) • (T + star T) + Complex.I • ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) = T := by
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    calc Complex.I * (-Complex.I * (2 : ℂ)⁻¹)
        = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
      _ = -(-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
      _ = (2 : ℂ)⁻¹ := by ring
  rw [hI, ← smul_add]
  have hsum : (T + star T) + (T - star T) = (2 : ℂ) • T := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

end Complete

end

end Helpers

theorem combine : Claim1 → Claim2 → Claim3 → Claim4 → OMA.R_mo_478297_R2.H3 := by
  intro h1 h2 h3 h4
  rcases h2 with ⟨C2, hC2_pos, h2⟩
  rcases h3 with ⟨C3, hC3_pos, h3⟩
  rcases h4 with ⟨C4, hC4_pos, h4⟩
  set C_dist : ℝ := max 1 (max C2 (max C3 C4))
  have hC_dist_pos : 0 < C_dist := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1_le : (1 : ℝ) ≤ C_dist := le_max_left _ _
  have h2_le : C2 ≤ C_dist := (le_max_left _ _).trans (le_max_right _ _)
  have h3_le : C3 ≤ C_dist := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4_le : C4 ≤ C_dist := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨4 * C_dist, by positivity, ?_⟩
  intro K _ _ _ _ M hVNA hFac hDiffuse hFin T n X D Q hX hD hQ
  have hdist_sa : ∀ (S : K →L[ℂ] K), IsSelfAdjoint S →
      distToComm (M : Set (K →L[ℂ] K)) S ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S := by
    intro S hS
    have hcs_nn : 0 ≤ commSeminorm (M : Set (K →L[ℂ] K)) S := commSeminorm_nonneg _ _
    by_cases hAFD : ∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
        (∀ m, FiniteDimensional ℂ (F m)) ∧
        (∀ m, F m ≤ F (m + 1)) ∧
        (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
        Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
          Set.centralizer (M : Set (K →L[ℂ] K))
    · calc distToComm (M : Set (K →L[ℂ] K)) S
          ≤ commSeminorm (M : Set (K →L[ℂ] K)) S :=
            h1 K M hVNA hFac hDiffuse hFin hAFD S hS
        _ = 1 * commSeminorm (M : Set (K →L[ℂ] K)) S := (one_mul _).symm
        _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
            mul_le_mul_of_nonneg_right h1_le hcs_nn
    · by_cases hCyc : ∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)
      · calc distToComm (M : Set (K →L[ℂ] K)) S
            ≤ C2 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
              h2 K M hVNA hFac hDiffuse hFin hCyc S hS
          _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
              mul_le_mul_of_nonneg_right h2_le hcs_nn
      · by_cases hGamma : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) →
            ∀ (V : Finset K) (ε : ℝ), 0 < ε →
              ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
                star v * v = p ∧ v * star v = 1 - p ∧
                ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε
        · calc distToComm (M : Set (K →L[ℂ] K)) S
              ≤ C3 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                h3 K M hVNA hFac hDiffuse hFin hGamma S hS
            _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                mul_le_mul_of_nonneg_right h3_le hcs_nn
        · calc distToComm (M : Set (K →L[ℂ] K)) S
              ≤ C4 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                h4 K M hVNA hFac hDiffuse hFin hAFD hCyc hGamma S hS
            _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                mul_le_mul_of_nonneg_right h4_le hcs_nn
  set A : K →L[ℂ] K := ((2 : ℂ)⁻¹) • (T + star T)
  set B : K →L[ℂ] K := (-Complex.I * (2 : ℂ)⁻¹) • (T - star T)
  have hT_eq : A + Complex.I • B = T := realPart_add_I_smul_imagPart T
  have hdistA : distToComm (M : Set (K →L[ℂ] K)) A ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (hdist_sa A (isSelfAdjoint_realPart T)).trans
      (mul_le_mul_of_nonneg_left (commSeminorm_realPart_le M T) hC_dist_pos.le)
  have hdistB : distToComm (M : Set (K →L[ℂ] K)) B ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (hdist_sa B (isSelfAdjoint_imagPart T)).trans
      (mul_le_mul_of_nonneg_left (commSeminorm_imagPart_le M T) hC_dist_pos.le)
  have hdistT : distToComm (M : Set (K →L[ℂ] K)) T ≤
      2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := by
    conv_lhs => rw [← hT_eq]
    calc distToComm (M : Set (K →L[ℂ] K)) (A + Complex.I • B)
        ≤ distToComm (M : Set (K →L[ℂ] K)) A + distToComm (M : Set (K →L[ℂ] K)) B :=
          distToComm_add_smul_I_le (M : Set (K →L[ℂ] K)) A B
      _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T +
          C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := add_le_add hdistA hdistB
      _ = 2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := by ring
  calc ‖D * Q - Q * D‖
      ≤ 2 * distToComm (M : Set (K →L[ℂ] K)) T * ‖Q‖ :=
        norm_amp_comm_le_two_mul_distToComm M T n X D Q hX hD hQ
    _ ≤ 2 * (2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T) * ‖Q‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg Q)
        exact mul_le_mul_of_nonneg_left hdistT (by norm_num)
    _ = 4 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by ring

end DiffuseTransfer

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H1

open DiffuseTransfer
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap MeasureTheory

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, _, hYn, rfl⟩
  have h1 : ‖T * Y‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le T Y).trans (by nlinarith [norm_nonneg T])
  have h2 : ‖Y * T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le Y T).trans (by nlinarith [norm_nonneg T])
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖T‖ := add_le_add h1 h2
    _ = 2 * ‖T‖ := by ring

omit [CompleteSpace K] in
private lemma norm_one_le_one : ‖(1 : K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

private lemma norm_le_one_of_star_mul_eq_one {u : K →L[ℂ] K} (hu : star u * u = 1) :
    ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u * u‖ := (CStarRing.norm_star_mul_self (x := u)).symm
      _ = ‖(1 : K →L[ℂ] K)‖ := by rw [hu]
      _ ≤ 1 := norm_one_le_one
  nlinarith [norm_nonneg u]

private lemma isClosed_centralizer_wot (S : Set (K →L[ℂ] K)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) =
      ⋂ Y ∈ S, ⋂ a : K, ⋂ b : K,
        {A : K →WOT[ℂ] K |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : K →L[ℂ] K => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : K →L[ℂ] K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) =
      (fun A : K →WOT[ℂ] K => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K0 : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) K K
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := K) (F := K)).isCompact_iff]
  set B : Set ((K × StrongDual ℂ K) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K0 ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K0) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((K × StrongDual ℂ K) → ℂ) → ℂ), Continuous F →
        (∀ A : K →L[ℂ] K, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : K → StrongDual ℂ K := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : K → K := fun x => (InnerProductSpace.toDual ℂ K).symm (lfun x)
    have hAf_inner : ∀ x z : K, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : K →L[ℂ] K := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ K).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : K := (InnerProductSpace.toDual ℂ K).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma cayley_commutes_sa (F : StarSubalgebra ℂ (K →L[ℂ] K)) [FiniteDimensional ℂ F]
    (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X)
    {a : F} (ha : star a = a) :
    (a : K →L[ℂ] K) * X = X * (a : K →L[ℂ] K) := by
  let e1 : F := 1 - Complex.I • a
  let e2 : F := 1 + Complex.I • a
  have ha_sa : ContinuousLinearMap.adjoint (a : K →L[ℂ] K) = (a : K →L[ℂ] K) := by
    exact congrArg Subtype.val ha
  have hinj : Function.Injective (LinearMap.mulLeft ℂ e1) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    ext ξ
    have hpt : (e1 : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) = 0 :=
      congrArg (fun f : F => (f : K →L[ℂ] K) ξ) hb
    have heq : (b : K →L[ℂ] K) ξ = Complex.I • (a : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) := by
      have : (b : K →L[ℂ] K) ξ - Complex.I • (a : K →L[ℂ] K) ((b : K →L[ℂ] K) ξ) = 0 := by
        simpa [e1] using hpt
      exact sub_eq_zero.mp this
    set y : K := (b : K →L[ℂ] K) ξ
    have hreal : (⟪y, (a : K →L[ℂ] K) y⟫_ℂ).im = 0 := by
      have hconj : star ⟪y, (a : K →L[ℂ] K) y⟫_ℂ = ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by
        calc star ⟪y, (a : K →L[ℂ] K) y⟫_ℂ = ⟪(a : K →L[ℂ] K) y, y⟫_ℂ := inner_conj_symm _ _
          _ = ⟪y, ContinuousLinearMap.adjoint (a : K →L[ℂ] K) y⟫_ℂ :=
              (adjoint_inner_right (a : K →L[ℂ] K) y y).symm
          _ = ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by rw [ha_sa]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hinner : ⟪y, y⟫_ℂ = Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := by
      calc ⟪y, y⟫_ℂ = ⟪y, Complex.I • (a : K →L[ℂ] K) y⟫_ℂ :=
            congrArg (fun v => ⟪y, v⟫_ℂ) heq
        _ = Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ := inner_smul_right _ _ _
    have hre := congrArg Complex.re hinner
    have hre_lhs : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖y‖ : ℝ) : ℂ) ^ 2).re = ‖y‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hre_rhs : (Complex.I * ⟪y, (a : K →L[ℂ] K) y⟫_ℂ).re = 0 := by
      simp [hreal]
    rw [hre_lhs, hre_rhs] at hre
    have hy0 : ‖y‖ = 0 := sq_eq_zero_iff.mp hre
    exact norm_eq_zero.mp hy0
  have hsurj : Function.Surjective (LinearMap.mulLeft ℂ e1) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨c, hc⟩ := hsurj 1
  have he1c : e1 * c = 1 := hc
  have hce1 : c * e1 = 1 := by
    have hmul : e1 * (c * e1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, he1c, one_mul, sub_self]
    exact sub_eq_zero.mp (hinj (by simpa [LinearMap.mulLeft_apply] using hmul))
  have hstar_e1 : star e1 = e2 := by
    simp [e1, e2, ha, star_smul]
  have hstar_e2 : star e2 = e1 := by
    simp only [e1, e2, star_add, star_one, star_smul, ha, Complex.star_def, Complex.conj_I, neg_smul]
    abel
  have hce2_star : star c * e2 = 1 := by
    have h := congrArg star he1c
    simpa [star_mul, hstar_e1] using h
  have he2_star_c : e2 * star c = 1 := by
    have h := congrArg star hce1
    simpa [star_mul, hstar_e1] using h
  have he12 : e1 * e2 = e2 * e1 := by
    dsimp only [e1, e2]
    simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    abel
  have hce2 : e2 * c = c * e2 := by
    have h1 : e1 * (e2 * c) = e2 := by
      rw [← mul_assoc, he12, mul_assoc, he1c, mul_one]
    have h2 : e1 * (c * e2) = e2 := by
      rw [← mul_assoc, he1c, one_mul]
    exact hinj (by simpa [LinearMap.mulLeft_apply] using h1.trans h2.symm)
  have hc_star_c : c * star c = star c * c := by
    have h1 : e2 * (c * star c) = c := by
      rw [← mul_assoc, hce2, mul_assoc, he2_star_c, mul_one]
    have h2 : e2 * (star c * c) = c := by
      rw [← mul_assoc, he2_star_c, one_mul]
    calc c * star c = (star c * e2) * (c * star c) := by rw [hce2_star, one_mul]
      _ = star c * (e2 * (c * star c)) := by rw [mul_assoc]
      _ = star c * (e2 * (star c * c)) := by rw [h1, h2]
      _ = (star c * e2) * (star c * c) := by rw [mul_assoc]
      _ = star c * c := by rw [hce2_star, one_mul]
  let u : F := e2 * c
  have hu_mem : u ∈ unitary F := by
    rw [Unitary.mem_iff]
    constructor
    · calc star u * u = (star c * star e2) * (e2 * c) := by simp [u, star_mul]
        _ = star c * (e1 * e2) * c := by rw [hstar_e2]; simp only [mul_assoc]
        _ = star c * (e2 * e1) * c := by rw [he12]
        _ = (star c * e2) * (e1 * c) := by simp only [mul_assoc]
        _ = 1 := by rw [hce2_star, he1c, mul_one]
    · calc u * star u = (e2 * c) * (star c * e1) := by simp [u, star_mul, hstar_e2]
        _ = e2 * (c * star c) * e1 := by simp only [mul_assoc]
        _ = e2 * (star c * c) * e1 := by rw [hc_star_c]
        _ = (e2 * star c) * (c * e1) := by simp only [mul_assoc]
        _ = 1 := by rw [he2_star_c, hce1, mul_one]
  have hu_comm : X * (u : K →L[ℂ] K) = (u : K →L[ℂ] K) * X := hX ⟨u, hu_mem⟩
  have hu_add : u + 1 = (2 : ℂ) • c := by
    have hsum : e2 + e1 = (2 : ℂ) • (1 : F) := by
      dsimp only [e1, e2]
      rw [two_smul]
      abel
    calc u + 1 = e2 * c + e1 * c := by rw [he1c]
      _ = (e2 + e1) * c := (add_mul e2 e1 c).symm
      _ = ((2 : ℂ) • (1 : F)) * c := by rw [hsum]
      _ = (2 : ℂ) • c := by rw [smul_mul_assoc, one_mul]
  have hc_comm : X * (c : K →L[ℂ] K) = (c : K →L[ℂ] K) * X := by
    have h2c : (2 : ℂ) • (X * (c : K →L[ℂ] K)) = (2 : ℂ) • ((c : K →L[ℂ] K) * X) := by
      have hu_add_val : (u : K →L[ℂ] K) + 1 = (2 : ℂ) • (c : K →L[ℂ] K) :=
        congrArg Subtype.val hu_add
      calc (2 : ℂ) • (X * (c : K →L[ℂ] K))
          = X * ((2 : ℂ) • (c : K →L[ℂ] K)) := (mul_smul_comm _ _ _).symm
        _ = X * ((u : K →L[ℂ] K) + 1) := by rw [← hu_add_val]
        _ = X * (u : K →L[ℂ] K) + X := by rw [mul_add, mul_one]
        _ = (u : K →L[ℂ] K) * X + X := by rw [hu_comm]
        _ = ((u : K →L[ℂ] K) + 1) * X := by rw [add_mul, one_mul]
        _ = ((2 : ℂ) • (c : K →L[ℂ] K)) * X := by rw [hu_add_val]
        _ = (2 : ℂ) • ((c : K →L[ℂ] K) * X) := smul_mul_assoc _ _ _
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact smul_right_injective (K →L[ℂ] K) h2ne h2c
  have he1_comm : (e1 : K →L[ℂ] K) * X = X * (e1 : K →L[ℂ] K) := by
    have h1 : (e1 : K →L[ℂ] K) * (c : K →L[ℂ] K) = 1 := congrArg Subtype.val he1c
    have h2 : (c : K →L[ℂ] K) * (e1 : K →L[ℂ] K) = 1 := congrArg Subtype.val hce1
    calc (e1 : K →L[ℂ] K) * X
        = (e1 : K →L[ℂ] K) * X * ((c : K →L[ℂ] K) * (e1 : K →L[ℂ] K)) := by rw [h2, mul_one]
      _ = (e1 : K →L[ℂ] K) * (X * (c : K →L[ℂ] K)) * (e1 : K →L[ℂ] K) := by
          simp only [mul_assoc]
      _ = (e1 : K →L[ℂ] K) * ((c : K →L[ℂ] K) * X) * (e1 : K →L[ℂ] K) := by rw [hc_comm]
      _ = ((e1 : K →L[ℂ] K) * (c : K →L[ℂ] K)) * X * (e1 : K →L[ℂ] K) := by
          simp only [mul_assoc]
      _ = X * (e1 : K →L[ℂ] K) := by rw [h1, one_mul]
  have hI_comm : Complex.I • ((a : K →L[ℂ] K) * X) = Complex.I • (X * (a : K →L[ℂ] K)) := by
    have hsub : X - Complex.I • ((a : K →L[ℂ] K) * X) =
        X - Complex.I • (X * (a : K →L[ℂ] K)) := by
      have h := he1_comm
      change (1 - Complex.I • (a : K →L[ℂ] K)) * X = X * (1 - Complex.I • (a : K →L[ℂ] K)) at h
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm] at h
      exact h
    exact neg_injective (add_left_cancel (a := X) (by simpa [sub_eq_add_neg] using hsub))
  exact smul_right_injective (K →L[ℂ] K) Complex.I_ne_zero hI_comm

private lemma cayley_commutes_of_commutes_unitary (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X) :
    X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) := by
  intro y hy
  let yf : F := ⟨y, hy⟩
  let a : F := ((2 : ℂ)⁻¹) • (yf + star yf)
  let b : F := (-Complex.I * (2 : ℂ)⁻¹) • (yf - star yf)
  have ha : star a = a := by
    simp only [a, star_smul, star_add, star_star]
    have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    rw [h2, add_comm]
  have hb : star b = b := by
    simp only [b, star_smul, star_sub, star_star]
    have hcoeff : star (-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by
      simp
    rw [hcoeff]
    have hneg : star yf - yf = -(yf - star yf) := by abel
    rw [hneg, smul_neg, ← neg_smul, neg_mul]
  have hy_eq : yf = a + Complex.I • b := by
    dsimp only [a, b]
    rw [smul_smul]
    have hI : Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      calc Complex.I * (-Complex.I * (2 : ℂ)⁻¹)
          = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
        _ = -(-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
        _ = (2 : ℂ)⁻¹ := by ring
    rw [hI, ← smul_add]
    have hsum : (yf + star yf) + (yf - star yf) = (2 : ℂ) • yf := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have h1 : (a : K →L[ℂ] K) * X = X * (a : K →L[ℂ] K) := cayley_commutes_sa F X hX ha
  have h2 : (b : K →L[ℂ] K) * X = X * (b : K →L[ℂ] K) := cayley_commutes_sa F X hX hb
  have hy_val : y = (a : K →L[ℂ] K) + Complex.I • (b : K →L[ℂ] K) := congrArg Subtype.val hy_eq
  rw [hy_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2]

private def conjCLM (v : K →L[ℂ] K) : (K →L[ℂ] K) →L[ℂ] (K →L[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := fun A => v * A * star v
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
    (‖v‖ * ‖star v‖)
    (fun A => by
      change ‖v * A * star v‖ ≤ ‖v‖ * ‖star v‖ * ‖A‖
      calc ‖v * A * star v‖
          ≤ ‖v * A‖ * ‖star v‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖v‖ * ‖A‖) * ‖star v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖v‖ * ‖star v‖ * ‖A‖ := by ring)

private lemma exists_commutant_approx_fd (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hFM : (F : Set (K →L[ℂ] K)) ⊆ M) (T : K →L[ℂ] K) :
    ∃ X ∈ Set.centralizer (F : Set (K →L[ℂ] K)),
      ‖T - X‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace ℂ
  have hU_closed : IsClosed (unitary F : Set F) := by
    have heq : (unitary F : Set F) =
        {u : F | star u * u = 1} ∩ {u : F | u * star u = 1} := by
      ext u; exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hU_sub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsu : star (u : K →L[ℂ] K) * (u : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp hu).1
    exact norm_le_one_of_star_mul_eq_one hsu
  have hU_compact : IsCompact (unitary F : Set F) :=
    (isCompact_closedBall (0 : F) 1).of_isClosed_subset hU_closed hU_sub
  have : CompactSpace (unitary F) := isCompact_iff_compactSpace.mp hU_compact
  have : IsTopologicalGroup (unitary F) :=
    { continuous_mul := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr
        (continuous_star.comp continuous_subtype_val) }
  let : MeasurableSpace (unitary F) := borel (unitary F)
  have : BorelSpace (unitary F) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (unitary F) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (unitary F) := Measure.haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : unitary F → (K →L[ℂ] K) := fun u => (u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)
  have hval_cont : Continuous (fun u : unitary F => (u.1 : K →L[ℂ] K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf_cont : Continuous f :=
    (hval_cont.mul continuous_const).mul (continuous_star.comp hval_cont)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X : K →L[ℂ] K := ∫ u, f u ∂μ
  have hX_unitary : ∀ v : unitary F, X * (v.1 : K →L[ℂ] K) = (v.1 : K →L[ℂ] K) * X := by
    intro v
    have hconj : (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K) = X := by
      calc (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)
          = conjCLM (v.1 : K →L[ℂ] K) (∫ u, f u ∂μ) := rfl
        _ = ∫ u, conjCLM (v.1 : K →L[ℂ] K) (f u) ∂μ :=
            ((conjCLM (v.1 : K →L[ℂ] K)).integral_comp_comm hf_int).symm
        _ = ∫ u, f (v * u) ∂μ := by
            congr 1
            funext u
            change (v.1 : K →L[ℂ] K) * ((u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)) *
                star (v.1 : K →L[ℂ] K) =
              ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K)) * T *
                star ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K))
            rw [star_mul]
            simp only [mul_assoc]
        _ = ∫ u, f u ∂μ := MeasureTheory.integral_mul_left_eq_self f v
        _ = X := rfl
    have hv_star : star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp v.2).1
    calc X * (v.1 : K →L[ℂ] K)
        = ((v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)) * (v.1 : K →L[ℂ] K) := by rw [hconj]
      _ = (v.1 : K →L[ℂ] K) * X * (star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K)) := by
          simp only [mul_assoc]
      _ = (v.1 : K →L[ℂ] K) * X := by rw [hv_star, mul_one]
  have hX_cent : X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) :=
    cayley_commutes_of_commutes_unitary F X hX_unitary
  refine ⟨X, hX_cent, ?_⟩
  have hT_int : ∫ _ : unitary F, T ∂μ = T := by
    rw [MeasureTheory.integral_const]
    simp
  have hdiff_eq : T - X = ∫ u, (T - f u) ∂μ := by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const T) hf_int, hT_int]
  have hnorm_le : ‖T - X‖ ≤ ∫ u, ‖T - f u‖ ∂μ := by
    rw [hdiff_eq]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hpt_le : ∀ u : unitary F, ‖T - f u‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
    intro u
    have hu_left : (u.1 : K →L[ℂ] K) * star (u.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp u.2).2
    have hu_right : star (u.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp u.2).1
    have hrew : T - f u = (T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T) *
        star (u.1 : K →L[ℂ] K) := by
      dsimp only [f]
      rw [sub_mul, mul_assoc T, hu_left, mul_one]
    have hu_norm : ‖(u.1 : K →L[ℂ] K)‖ ≤ 1 := norm_le_one_of_star_mul_eq_one hu_right
    have hsu_norm : ‖star (u.1 : K →L[ℂ] K)‖ ≤ 1 := by simpa [norm_star] using hu_norm
    have hu_M : (u.1 : K →L[ℂ] K) ∈ (M : Set (K →L[ℂ] K)) := hFM u.1.2
    have hcomm_le : ‖T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T‖ ≤
        commSeminorm (M : Set (K →L[ℂ] K)) T :=
      le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨(u.1 : K →L[ℂ] K), hu_M, hu_norm, rfl⟩
    rw [hrew]
    calc ‖(T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T) * star (u.1 : K →L[ℂ] K)‖
        ≤ ‖T * (u.1 : K →L[ℂ] K) - (u.1 : K →L[ℂ] K) * T‖ * ‖star (u.1 : K →L[ℂ] K)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * 1 :=
          mul_le_mul hcomm_le hsu_norm (norm_nonneg _) (commSeminorm_nonneg _ _)
      _ = commSeminorm (M : Set (K →L[ℂ] K)) T := mul_one _
  have hint_norm : Integrable (fun u : unitary F => ‖T - f u‖) μ :=
    ((continuous_const.sub hf_cont).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ u, ‖T - f u‖ ∂μ ≤ ∫ _ : unitary F, commSeminorm (M : Set (K →L[ℂ] K)) T ∂μ :=
    MeasureTheory.integral_mono hint_norm (MeasureTheory.integrable_const _) hpt_le
  have hconst_int : ∫ _ : unitary F, commSeminorm (M : Set (K →L[ℂ] K)) T ∂μ =
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
    rw [MeasureTheory.integral_const]
    simp
  linarith

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H1

theorem DiffuseTransfer.step1 : DiffuseTransfer.Claim1 := by
  intro K _ _ _ _ M _ _ _ _ hAFD T _
  rcases hAFD with ⟨F, hFD, hMono, hSub, hCent⟩
  set r : ℝ := sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}
  have hr_nn : 0 ≤ r := OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.commSeminorm_nonneg _ _
  have happrox : ∀ m : ℕ, ∃ X ∈ Set.centralizer (F m : Set (K →L[ℂ] K)), ‖T - X‖ ≤ r := fun m => by
    have := hFD m
    exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.exists_commutant_approx_fd (F m) M (hSub m) T
  choose X hX_cent hX_norm using happrox
  let seq : ℕ → (K →WOT[ℂ] K) := fun m => ContinuousLinearMapWOT.ofCLM (X m)
  set Sball : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r
  have hSball_cpct : IsCompact Sball :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.isCompact_closedBall_wot T hr_nn
  have hseq_mem : Filter.map seq Filter.atTop ≤ Filter.principal Sball := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards with m
    refine ⟨X m, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hX_norm m
  obtain ⟨A, hA_mem, hA_clust⟩ := hSball_cpct.exists_mapClusterPt hseq_mem
  rcases hA_mem with ⟨Xlim, hXlim_ball, rfl⟩
  have hF_le : ∀ {k m : ℕ}, k ≤ m → F k ≤ F m := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hMono _)
  have hXlim_cent_k : ∀ k : ℕ, Xlim ∈ Set.centralizer (F k : Set (K →L[ℂ] K)) := by
    intro k
    set Ck : Set (K →WOT[ℂ] K) :=
      ContinuousLinearMapWOT.ofCLM '' Set.centralizer (F k : Set (K →L[ℂ] K))
    have hCk_closed : IsClosed Ck :=
      OMA.P_mo_478297_R1_H2_R1_H4_R1_H1.isClosed_centralizer_wot (F k : Set (K →L[ℂ] K))
    have hmem_cl : ContinuousLinearMapWOT.ofCLM Xlim ∈ closure Ck := by
      rw [mem_closure_iff_clusterPt]
      have hev_Ck : Ck ∈ Filter.map seq Filter.atTop := by
        rw [Filter.mem_map]
        filter_upwards [Filter.eventually_ge_atTop k] with m hm
        refine ⟨X m, ?_, rfl⟩
        intro Y hY
        exact hX_cent m Y (hF_le hm hY)
      exact ClusterPt.mono hA_clust (Filter.le_principal_iff.mpr hev_Ck)
    rw [hCk_closed.closure_eq] at hmem_cl
    rcases hmem_cl with ⟨Z, hZ, hZeq⟩
    have hZX : Z = Xlim := congrArg ContinuousLinearMapWOT.toCLM hZeq
    rwa [← hZX]
  have hXlim_cent_M : Xlim ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    rw [← hCent]
    intro Y hY
    rcases Set.mem_iUnion.mp hY with ⟨k, hYk⟩
    exact hXlim_cent_k k Y hYk
  have hbdd : BddBelow ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Z, _, rfl⟩
    exact norm_nonneg _
  have hdist_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ ‖T - Xlim‖ :=
    csInf_le hbdd ⟨Xlim, hXlim_cent_M, rfl⟩
  have hnorm_lim : ‖T - Xlim‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hXlim_ball
    exact hXlim_ball
  exact hdist_le.trans hnorm_lim

end

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H2

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Groth

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace K] in
private lemma groth_parallelogram (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := parallelogram_law_with_norm ℂ a b
  nlinarith

private lemma groth_fourth (x h : K →L[ℂ] K) (hx : IsSelfAdjoint x) (hh : IsSelfAdjoint h) :
    (x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h)) ≤
      (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) := by
  have hpos : 0 ≤ star (h * x - x * h) * (h * x - x * h) := star_mul_self_nonneg _
  rw [star_sub, star_mul, star_mul, hx.star_eq, hh.star_eq] at hpos
  rw [← sub_nonneg]
  have heq : (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) -
      ((x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h))) =
      (2 : ℕ) • ((x * h - h * x) * (h * x - x * h)) := by
    noncomm_ring
  rw [heq]
  exact nsmul_nonneg hpos 2

private lemma groth_signs (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) :
    ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K →L[ℂ] K), 0 < Fintype.card ι ∧
      (∀ i, x i ∈ M) ∧ (∀ i, IsSelfAdjoint (x i)) ∧
      ∑ i, ‖u (x i)‖ ^ 2 = (Fintype.card ι : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ∧
      (∀ a : K →L[ℂ] K, ∑ i, x i * a * x i = Fintype.card ι • ∑ j, h j * a * h j) ∧
      ∑ i, x i * x i * (x i * x i) ≤ Fintype.card ι •
        ((∑ j, h j * h j) * (∑ j, h j * h j) +
          (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j) := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun _ => M.zero_mem,
      fun _ => IsSelfAdjoint.zero _, by simp, by simp, by simp⟩
  | succ n ih =>
    intro h hM hsa
    obtain ⟨ι, inst, x, hcard, hxM, hxsa, hu, hq, h4⟩ :=
      ih (fun j => h j.castSucc) (fun j => hM _) (fun j => hsa _)
    set g := h (Fin.last n) with hg
    set S := ∑ j : Fin n, h j.castSucc * h j.castSucc with hS
    set N := Fintype.card ι with hN
    have hgsa : IsSelfAdjoint g := hsa _
    have hx2 : ∑ i, x i * x i = N • S := by
      have := hq 1
      simpa using this
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => x i + g) (fun i => x i - g), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum]; omega
    · rintro (i | i)
      · exact add_mem (hxM i) (hM _)
      · exact sub_mem (hxM i) (hM _)
    · rintro (i | i)
      · exact (hxsa i).add hgsa
      · exact (hxsa i).sub hgsa
    · rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sub, groth_parallelogram]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      push_cast
      ring
    · intro a
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have ht : ∀ i, (x i + g) * a * (x i + g) + (x i - g) * a * (x i - g) =
          (2 : ℕ) • (x i * a * x i) + (2 : ℕ) • (g * a * g) := fun i => by noncomm_ring
      simp only [ht]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hq a, Finset.sum_const, Finset.card_univ]
      simp only [← hN, ← hg]
      module
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (Finset.sum_le_sum fun i _ => groth_fourth (x i) g (hxsa i) hgsa).trans ?_
      have hmid : ∑ i, x i * (g * g) * x i = N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc :=
        hq (g * g)
      have hL : ∑ i, (2 : ℕ) • (x i * x i * (x i * x i) + g * g * (g * g) + x i * x i * (g * g) +
            g * g * (x i * x i) + (2 : ℕ) • (x i * (g * g) * x i) +
            (2 : ℕ) • (g * (x i * x i) * g)) =
          (2 : ℕ) • (∑ i, x i * x i * (x i * x i)) + (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) := by
        rw [← Finset.smul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hmid, ← Finset.sum_mul,
          ← Finset.mul_sum, hx2, Finset.sum_const, Finset.card_univ]
        rw [← hN]
        simp only [smul_mul_assoc, mul_smul_comm]
        module
      rw [hL]
      have hR : (N + N) • ((∑ j : Fin (n + 1), h j * h j) * (∑ j : Fin (n + 1), h j * h j) +
            (2 : ℕ) • ∑ j : Fin (n + 1), h j * (∑ k : Fin (n + 1), h k * h k) * h j) =
          (2 : ℕ) • (N • (S * S + (2 : ℕ) • ∑ j : Fin n, h j.castSucc * S * h j.castSucc)) +
          (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) + (4 * N) • (g * g * (g * g)) := by
        simp only [Fin.sum_univ_castSucc, ← hS, ← hg, mul_add, add_mul, Finset.sum_add_distrib]
        have : g * (g * g) * g = g * g * (g * g) := by noncomm_ring
        rw [this]
        module
      rw [hR]
      have hg4 : 0 ≤ g * g * (g * g) := by
        have := star_mul_self_nonneg (g * g)
        rwa [star_mul, hgsa.star_eq] at this
      have h5 := nsmul_le_nsmul_right h4 2
      have h6 := nsmul_nonneg hg4 (4 * N)
      calc _ ≤ _ := add_le_add_left h5 _
        _ ≤ _ := le_add_of_nonneg_right h6

private lemma groth_norm_fourth {n : ℕ} (h : Fin n → K →L[ℂ] K) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ‖(∑ j, h j * h j) * (∑ j, h j * h j) + (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j‖ ≤
      3 * ‖∑ j, h j * h j‖ ^ 2 := by
  set S := ∑ j, h j * h j with hS
  have hsq : ∀ j, 0 ≤ h j * h j := fun j => by
    have := star_mul_self_nonneg (h j)
    rwa [(hsa j).star_eq] at this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hsq j
  have hSle : S ≤ algebraMap ℝ (K →L[ℂ] K) ‖S‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hS0)
  have h1 : 0 ≤ ∑ j, h j * S * h j := Finset.sum_nonneg fun j _ => by
    have := star_left_conjugate_nonneg hS0 (h j)
    rwa [(hsa j).star_eq] at this
  have h2 : ∑ j, h j * S * h j ≤ ‖S‖ • S := by
    rw [hS, Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := star_left_conjugate_le_conjugate hSle (h j)
    rw [(hsa j).star_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have h3 : ‖∑ j, h j * S * h j‖ ≤ ‖S‖ ^ 2 := by
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2).trans ?_
    rw [norm_smul, norm_norm, sq]
  have h4 : ‖S * S‖ ≤ ‖S‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have h5 : ‖(2 : ℕ) • ∑ j, h j * S * h j‖ ≤ 2 * ‖∑ j, h j * S * h j‖ := by
    rw [two_nsmul, two_mul]; exact norm_add_le _ _
  linarith [norm_add_le (S * S) ((2 : ℕ) • ∑ j, h j * S * h j)]

private lemma groth_trunc {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℝ → ℝ, ‖cfc f x‖ ≤ Real.sqrt s ∧
      (x - cfc f x) * (x - cfc f x) ≤ (16 * s)⁻¹ • (x * x * (x * x)) := by
  set l := Real.sqrt s with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr hs
  have hl2 : l ^ 2 = s := Real.sq_sqrt hs.le
  let f : ℝ → ℝ := fun t => max (-l) (min l t)
  have hf : Continuous f := by fun_prop
  refine ⟨f, ?_, ?_⟩
  · apply norm_cfc_le hl0.le
    intro t _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hr : x - cfc f x = cfc (fun t => t - f t) x := by
      rw [cfc_sub (fun t : ℝ => t) f x continuousOn_id hf.continuousOn, cfc_id' ℝ x]
    have hr2 : (x - cfc f x) * (x - cfc f x) = cfc (fun t => (t - f t) * (t - f t)) x := by
      rw [hr]
      exact (cfc_mul (fun t : ℝ => t - f t) (fun t : ℝ => t - f t) x
        (continuous_id.sub hf).continuousOn (continuous_id.sub hf).continuousOn).symm
    have hx2 : x * x = cfc (fun t : ℝ => t * t) x := by
      rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) x continuousOn_id continuousOn_id, cfc_id' ℝ x]
    have hx4 : (16 * s)⁻¹ • (x * x * (x * x)) =
        cfc (fun t : ℝ => (16 * s)⁻¹ • (t * t * (t * t))) x := by
      rw [cfc_smul (16 * s)⁻¹ (fun t : ℝ => t * t * (t * t)) x (by fun_prop),
        cfc_mul (fun t : ℝ => t * t) (fun t : ℝ => t * t) x (by fun_prop) (by fun_prop), ← hx2]
    rw [hr2, hx4]
    apply cfc_mono _ (by fun_prop) (by fun_prop)
    intro t _
    change (t - f t) * (t - f t) ≤ (16 * s)⁻¹ * (t * t * (t * t))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← hl2]
    have hkey : |t - f t| * (4 * l) ≤ t ^ 2 := by
      by_cases h1 : t ≤ -l
      · have hft : f t = -l := by
          simp only [f]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [hft, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (t + 2 * l)]
      · by_cases h2 : t ≤ l
        · have hft : f t = t := by
            simp only [f]; rw [min_eq_right h2, max_eq_right (by linarith)]
          rw [hft, sub_self, abs_zero, zero_mul]; positivity
        · have hft : f t = l := by
            simp only [f]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hft, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (t - 2 * l)]
    have hk2 := mul_self_le_mul_self (by positivity) hkey
    have habs : |t - f t| * |t - f t| = (t - f t) * (t - f t) := abs_mul_abs_self _
    calc (t - f t) * (t - f t) * (16 * l ^ 2)
        = |t - f t| * (4 * l) * (|t - f t| * (4 * l)) := by rw [← habs]; ring
      _ ≤ t ^ 2 * t ^ 2 := hk2
      _ = t * t * (t * t) := by ring

private def GrothAdm (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∑ j, ‖u (h j)‖ ^ 2 ≤ C * ‖∑ j, h j * h j‖

private lemma groth_improve {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) :
    GrothAdm M u (2 * B ^ 2 + 3 / 8 * C) := by
  intro n h hM hsa
  by_cases hS0 : ‖∑ j, h j * h j‖ = 0
  · have := hadm n h hM hsa
    rw [hS0, mul_zero] at this ⊢
    exact this
  obtain ⟨ι, inst, x, hcard, hxM, hxsa, hux, -, h4⟩ := groth_signs M u n h hM hsa
  have hN4 := groth_norm_fourth h hsa
  set s := ‖∑ j, h j * h j‖ with hs
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hcard
  choose f hf1 hf2 using fun i => groth_trunc (hxsa i) hspos
  let y : ι → K →L[ℂ] K := fun i => cfc (f i) (x i)
  let r : ι → K →L[ℂ] K := fun i => x i - y i
  have hyM : ∀ i, y i ∈ M := fun i => hcfc _ (hxM i) _
  have hrM : ∀ i, r i ∈ M := fun i => sub_mem (hxM i) (hyM i)
  have hysa : ∀ i, IsSelfAdjoint (y i) := fun i => IsSelfAdjoint.cfc
  have hrsa : ∀ i, IsSelfAdjoint (r i) := fun i => (hxsa i).sub (hysa i)
  have hy2 : ∀ i, ‖u (y i)‖ ^ 2 ≤ B ^ 2 * s := fun i => by
    have h1 : ‖u (y i)‖ ≤ B * Real.sqrt s :=
      (hu _ (hyM i)).trans (mul_le_mul_of_nonneg_left (hf1 i) hB)
    calc ‖u (y i)‖ ^ 2 ≤ (B * Real.sqrt s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hspos.le]
  have hx2 : ∀ i, ‖u (x i)‖ ^ 2 ≤ 2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2 := fun i => by
    have h1 : u (x i) = u (y i) + u (r i) := by rw [← map_add]; congr 1; simp [r]
    have h2 := groth_parallelogram (u (y i)) (u (r i))
    rw [h1]
    nlinarith [hy2 i, sq_nonneg ‖u (y i) - u (r i)‖]
  have hrr0 : 0 ≤ ∑ i, r i * r i := Finset.sum_nonneg fun i _ => by
    have := star_mul_self_nonneg (r i)
    rwa [(hrsa i).star_eq] at this
  have hrr : ‖∑ i, r i * r i‖ ≤ (16 * s)⁻¹ * (N * (3 * s ^ 2)) := by
    have h1 : ∑ i, r i * r i ≤ (16 * s)⁻¹ • ∑ i, x i * x i * (x i * x i) := by
      rw [Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => hf2 i
    have h2 := h1.trans (smul_le_smul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹))
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le hrr0 h2).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_nsmul_le).trans ?_
    exact mul_le_mul_of_nonneg_left hN4 hNpos.le
  have hur : ∑ i, ‖u (r i)‖ ^ 2 ≤ C * ‖∑ i, r i * r i‖ := by
    let e := Fintype.equivFin ι
    have := hadm N (fun j => r (e.symm j)) (fun j => hrM _) (fun j => hrsa _)
    rw [e.symm.sum_comp (fun i => ‖u (r i)‖ ^ 2), e.symm.sum_comp (fun i => r i * r i)] at this
    exact this
  have hsum : (N : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ≤ N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by
    rw [← hux]
    calc ∑ i, ‖u (x i)‖ ^ 2 ≤ ∑ i, (2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hx2 i
      _ = N * (2 * (B ^ 2 * s)) + 2 * ∑ i, ‖u (r i)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ N * (2 * (B ^ 2 * s)) + 2 * (C * ((16 * s)⁻¹ * (N * (3 * s ^ 2)))) := by
          have := hur.trans (mul_le_mul_of_nonneg_left hrr hC)
          linarith
      _ = N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by field_simp; ring
  exact le_of_mul_le_mul_left hsum hNpos

private lemma groth_four {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) : GrothAdm M u (4 * B ^ 2) := by
  have hiter : ∀ k : ℕ, GrothAdm M u (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) := by
    intro k
    induction k with
    | zero =>
      intro n h hM hsa
      refine (hadm n h hM hsa).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith [sq_nonneg B]
    | succ k ih =>
      intro n h hM hsa
      refine (groth_improve hcfc hB hu (by positivity) ih n h hM hsa).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [pow_succ (3 / 8 : ℝ) k]
      nlinarith [sq_nonneg B]
  intro n h hM hsa
  have hlim : Filter.Tendsto (fun k : ℕ => (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) * ‖∑ j, h j * h j‖)
      Filter.atTop (nhds ((4 * B ^ 2 + 0 * C) * ‖∑ j, h j * h j‖)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).const_add
      _).mul_const _
  have := ge_of_tendsto' hlim (fun k => hiter k n h hM hsa)
  simpa using this

private lemma groth_functional {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (φ : (K →L[ℂ] K) →L[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ x ∈ M, ‖φ x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖φ (h j)‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
  set L := ∑ j, ‖φ (h j)‖ ^ 2 with hL
  set S := ∑ j, h j * h j with hS
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => sq_nonneg _
  let z : K →L[ℂ] K := ∑ j, (starRingEnd ℂ (φ (h j))) • h j
  have hzM : z ∈ M := sum_mem fun j _ => M.smul_mem (hM j) _
  have hφz : φ z = (L : ℂ) := by
    simp only [z, map_sum, map_smul, smul_eq_mul, hL, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrow : ∀ ξ : K, ∑ j, ‖h j ξ‖ ^ 2 ≤ ‖S‖ * ‖ξ‖ ^ 2 := by
    intro ξ
    have h1 : ∑ j, ‖h j ξ‖ ^ 2 = (⟪S ξ, ξ⟫_ℂ).re := by
      rw [hS, _root_.sum_apply, sum_inner, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hadj : ContinuousLinearMap.adjoint (h j) = h j := hsa j
      have h2 : ⟪(h j * h j) ξ, ξ⟫_ℂ = ⟪h j ξ, h j ξ⟫_ℂ := by
        change ⟪h j (h j ξ), ξ⟫_ℂ = _
        conv_lhs => rw [← hadj]
        rw [adjoint_inner_left, hadj]
      rw [h2, inner_self_eq_norm_sq_to_K]
      change _ = (((‖h j ξ‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    calc (⟪S ξ, ξ⟫_ℂ).re ≤ ‖⟪S ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖S ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖S‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (S.le_opNorm ξ) (norm_nonneg _)
      _ = ‖S‖ * ‖ξ‖ ^ 2 := by ring
  have hz : ‖z‖ ≤ Real.sqrt (L * ‖S‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro ξ
    have h1 : ‖z ξ‖ ≤ ∑ j, ‖φ (h j)‖ * ‖h j ξ‖ := by
      simp only [z, _root_.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      change ‖(starRingEnd ℂ (φ (h j))) • (h j ξ)‖ = _
      rw [norm_smul, RCLike.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖φ (h j)‖) (fun j => ‖h j ξ‖)
    have h3 : ‖z ξ‖ ^ 2 ≤ L * ‖S‖ * ‖ξ‖ ^ 2 := by
      calc ‖z ξ‖ ^ 2 ≤ (∑ j, ‖φ (h j)‖ * ‖h j ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ L * ∑ j, ‖h j ξ‖ ^ 2 := h2
        _ ≤ L * (‖S‖ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hrow ξ) hL0
        _ = _ := by ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
    exact h3
  have hfin : L ≤ B * Real.sqrt (L * ‖S‖) := by
    have h1 := (hφ z hzM).trans (mul_le_mul_of_nonneg_left hz hB)
    rwa [hφz, Complex.norm_real, Real.norm_of_nonneg hL0] at h1
  have hsq : L ^ 2 ≤ B ^ 2 * (L * ‖S‖) := by
    calc L ^ 2 ≤ (B * Real.sqrt (L * ‖S‖)) ^ 2 := pow_le_pow_left₀ hL0 hfin 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : L * L ≤ L * (B ^ 2 * ‖S‖) := by nlinarith
    exact le_of_mul_le_mul_left this h0

private lemma groth_finite [FiniteDimensional ℂ E] {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) :
    GrothAdm M u (Module.finrank ℂ E * B ^ 2) := by
  intro n h hM hsa
  let b := stdOrthonormalBasis ℂ E
  have hb : ∀ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
    intro i
    refine groth_functional ((innerSL ℂ (b i)).comp u) hB ?_ n h hM hsa
    intro x hx
    change ‖⟪b i, u x⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    exact hu x hx
  calc ∑ j, ‖u (h j)‖ ^ 2 = ∑ j, ∑ i, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (b.sum_sq_norm_inner_right (u (h j))).symm
    _ = ∑ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), B ^ 2 * ‖∑ j, h j * h j‖ :=
        Finset.sum_le_sum fun i _ => hb i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma groth_main {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖u (h j)‖ ^ 2 ≤ 4 * B ^ 2 * ‖∑ j, h j * h j‖ := by
  have hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M := by
    intro x hx f
    change cfc f x ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := x) (b := Z) (hZ x hx) f).eq.symm
  let V : Submodule ℂ K := Submodule.span ℂ (Set.range fun j => u (h j))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let u' : (K →L[ℂ] K) →L[ℂ] V := V.orthogonalProjectionOnto.comp u
  have hu' : ∀ x ∈ M, ‖u' x‖ ≤ B * ‖x‖ := fun x hx =>
    (V.norm_orthogonalProjectionOnto_apply_le (u x)).trans (hu x hx)
  have heq : ∀ j, ‖u' (h j)‖ = ‖u (h j)‖ := fun j => by
    have hm : u (h j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
    change ‖V.starProjection (u (h j))‖ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hm]
  have := groth_four hcfc hB hu' (by positivity) (groth_finite hB hu') n h hM hsa
  simpa only [heq] using this

end Groth

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl

end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

private lemma norm_le_of_selfAdjoint_abs_re_inner_le {D : K →L[ℂ] K} (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : K, |RCLike.re ⟪D x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) :
    ‖D‖ ≤ c := by
  have hsym : ∀ x y : K, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y => by
    have hsa : ContinuousLinearMap.adjoint D = D := hD
    rw [← adjoint_inner_right, hsa]
  have hre : ∀ x y : K, RCLike.re ⟪D x, y⟫_ℂ ≤ c / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
        RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
      have h1 : ⟪D (x + y), x + y⟫_ℂ = ⟪D x, x⟫_ℂ + ⟪D x, y⟫_ℂ + ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_add, inner_add_left, inner_add_right]; ring
      have h2 : ⟪D (x - y), x - y⟫_ℂ = ⟪D x, x⟫_ℂ - ⟪D x, y⟫_ℂ - ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_sub, inner_sub_left, inner_sub_right]; ring
      have h3 : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
        rw [hsym y x, ← inner_conj_symm]
        exact Complex.conj_re _
      rw [h1, h2]
      simp only [map_add, map_sub, h3]
      ring
    have hb1 := (le_abs_self _).trans (h (x + y))
    have hb2 := (neg_le_abs _).trans (h (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℂ x y
      nlinarith
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hDx : D x = 0
  · simp [hDx, mul_nonneg hc (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : K := ((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, abs_of_nonneg (div_nonneg hx_pos.le hDx_pos.le)]
    field_simp
  have hinner : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((((‖x‖ / ‖D x‖ : ℝ) : ℂ) * ((‖D x‖ : ℂ) ^ 2)).re) = ‖x‖ * ‖D x‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hbound := hre x y
  rw [hinner, hy_norm] at hbound
  nlinarith

private lemma re_inner_self_eq_norm_sq (x : K) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma exists_reg_sqrt {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {A : K →L[ℂ] K} (hAM : A ∈ M) (hA_nonneg : 0 ≤ A) (hA_sa : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h hinv : K →L[ℂ] K,
      h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
      h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
      hinv * h = 1 ∧ h * hinv = 1 := by
  let f : ℝ → ℝ := fun s => Real.sqrt (max 0 s + ε ^ 2)
  let g : ℝ → ℝ := fun s => (Real.sqrt (max 0 s + ε ^ 2))⁻¹
  have hpos : ∀ s : ℝ, 0 < max 0 s + ε ^ 2 := fun s =>
    add_pos_of_nonneg_of_pos (le_max_left 0 s) (sq_pos_of_pos hε)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_const.max continuous_id).add continuous_const)
  have hg_cont : Continuous g :=
    hf_cont.inv₀ (fun s => (Real.sqrt_pos.mpr (hpos s)).ne')
  let h : K →L[ℂ] K := cfc f A
  let hinv : K →L[ℂ] K := cfc g A
  have hhM : h ∈ M := by
    change h ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) f).eq.symm
  have hhinvM : hinv ∈ M := by
    change hinv ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) g).eq.symm
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.cfc (a := A) (f := f)
  have hhinv_sa : IsSelfAdjoint hinv := IsSelfAdjoint.cfc (a := A) (f := g)
  have hhh : h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
    have hmul : h * h = cfc (fun s => f s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := f)
        (hf := hf_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * f s) A = cfc (fun s : ℝ => s + ε ^ 2) A := by
      apply cfc_congr
      intro s hs
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hA_nonneg hs
      simp only [f, max_eq_right hs0]
      exact Real.mul_self_sqrt (add_nonneg hs0 (sq_nonneg ε))
    have hadd : cfc (fun s : ℝ => s + ε ^ 2) A = A + algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) := by
      have h0 := cfc_add_const (R := ℝ) (ε ^ 2) (fun s : ℝ => s) A
      rw [h0, cfc_id' ℝ A]
    have halg : algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) = ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext x
      change (ε ^ 2 : ℝ) • x = ((ε ^ 2 : ℝ) : ℂ) • x
      exact (Complex.coe_smul _ _).symm
    rw [hmul, hcongr, hadd, halg]
  have hhinv_h : hinv * h = 1 := by
    have hmul : hinv * h = cfc (fun s => g s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := g) (g := f)
        (hf := hg_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => g s * f s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  have hh_hinv : h * hinv = 1 := by
    have hmul : h * hinv = cfc (fun s => f s * g s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := g)
        (hf := hf_cont.continuousOn) (hg := hg_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * g s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  exact ⟨h, hinv, hhM, hhinvM, hh_sa, hhinv_sa, hhh, hhinv_h, hh_hinv⟩

private lemma inner_star_mul_self (a : K →L[ℂ] K) (z : K) :
    ⟪(star a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
  change ⟪ContinuousLinearMap.adjoint a (a z), z⟫_ℂ = ⟪a z, a z⟫_ℂ
  rw [adjoint_inner_left]

private lemma column_derivation_bound
    [TopologicalSpace.SeparableSpace K]
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (η : K) (n : ℕ) (c : Fin n → K →L[ℂ] K)
    (hcM : ∀ j, c j ∈ M) (hcol : ∀ z : K, ∑ j : Fin n, ‖c j z‖ ^ 2 ≤ ‖z‖ ^ 2) :
    ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
      2 * (1 + C) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖η‖) ^ 2 := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hB_nn : 0 ≤ δ * ‖η‖ := mul_nonneg hδ_nn (norm_nonneg η)
  let u_map : (K →L[ℂ] K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun Y => (T * Y - Y * T) η
        map_add' := fun X Y => by
          simp [mul_add, add_mul, sub_add_sub_comm]
        map_smul' := fun r X => by
          have : T * (r • X) - (r • X) * T = r • (T * X - X * T) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          change (T * (r • X) - (r • X) * T) η = r • ((T * X - X * T) η)
          rw [this]; rfl }
      (2 * ‖T‖ * ‖η‖)
      (fun Y => by
        change ‖(T * Y - Y * T) η‖ ≤ 2 * ‖T‖ * ‖η‖ * ‖Y‖
        calc ‖(T * Y - Y * T) η‖ ≤ ‖T * Y - Y * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖T * Y‖ + ‖Y * T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg η)
          _ ≤ (‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
                (norm_nonneg η)
          _ = 2 * ‖T‖ * ‖η‖ * ‖Y‖ := by ring)
  have hu_bound : ∀ x ∈ M, ‖u_map x‖ ≤ (δ * ‖η‖) * ‖x‖ := by
    intro x hx
    change ‖(T * x - x * T) η‖ ≤ (δ * ‖η‖) * ‖x‖
    calc ‖(T * x - x * T) η‖ ≤ ‖T * x - x * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm_mul hx) (norm_nonneg η)
      _ = (δ * ‖η‖) * ‖x‖ := by ring
  have heps : ∀ ε : ℝ, 0 < ε →
      ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by
    intro ε hε
    have hex : ∀ j : Fin n, ∃ h hinv : K →L[ℂ] K,
        h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
        h * h = star (c j) * c j + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
        hinv * h = 1 ∧ h * hinv = 1 := fun j =>
      exists_reg_sqrt hVNA (mul_mem (star_mem (hcM j)) (hcM j))
        (star_mul_self_nonneg (c j)) (IsSelfAdjoint.star_mul_self (c j)) hε
    choose h hinv hhM hhinvM hh_sa hhinv_sa hhh hhinv_h hh_hinv using hex
    let v : Fin n → K →L[ℂ] K := fun j => c j * hinv j
    have hvM : ∀ j, v j ∈ M := fun j => M.mul_mem (hcM j) (hhinvM j)
    have hh_norm_sq : ∀ (j : Fin n) (z : K), ‖h j z‖ ^ 2 = ‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2 := by
      intro j z
      have h1_eq : ⟪h j z, h j z⟫_ℂ = ⟪(h j * h j) z, z⟫_ℂ := by
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        calc ⟪h j z, h j z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
              rw [← adjoint_inner_left]
          _ = ⟪(h j * h j) z, z⟫_ℂ := by rw [hsa]; rfl
      have hre := congrArg Complex.re h1_eq
      rw [re_inner_self_eq_norm_sq, hhh j] at hre
      simp only [_root_.add_apply, _root_.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left,
        inner_star_mul_self, Complex.add_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
      exact hre
    have hv_norm : ∀ j, ‖v j‖ ≤ 1 := by
      intro j
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z; rw [one_mul]
      have hsq : ‖v j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1_le : ‖c j (hinv j z)‖ ^ 2 ≤ ‖h j (hinv j z)‖ ^ 2 := by
          rw [hh_norm_sq j (hinv j z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv j z‖)]
        have h2_eq : h j (hinv j z) = z := by
          change (h j * hinv j) z = z
          rw [hh_hinv j]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      nlinarith [norm_nonneg (v j z), norm_nonneg z]
    have hvc : ∀ j, c j = v j * h j := fun j => by
      dsimp only [v]
      rw [mul_assoc, hhinv_h j, mul_one]
    have hterm_le : ∀ j, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2 := by
      intro j
      have hderiv : T * c j - c j * T =
          (T * v j - v j * T) * h j + v j * (T * h j - h j * T) := by
        rw [hvc j]; noncomm_ring
      have htri : ‖(T * c j - c j * T) η‖ ≤
          ‖(T * v j - v j * T) (h j η)‖ + ‖v j ((T * h j - h j * T) η)‖ := by
        rw [hderiv]; exact norm_add_le _ _
      have hb1 : ‖(T * v j - v j * T) (h j η)‖ ≤ δ * ‖h j η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm (hvM j) (hv_norm j)) (norm_nonneg _))
      have hb2 : ‖v j ((T * h j - h j * T) η)‖ ≤ ‖u_map (h j)‖ := by
        calc ‖v j ((T * h j - h j * T) η)‖ ≤ ‖v j‖ * ‖(T * h j - h j * T) η‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖u_map (h j)‖ :=
              mul_le_mul_of_nonneg_right (hv_norm j) (norm_nonneg _)
          _ = ‖u_map (h j)‖ := one_mul _
      have hle : ‖(T * c j - c j * T) η‖ ≤ δ * ‖h j η‖ + ‖u_map (h j)‖ :=
        htri.trans (add_le_add hb1 hb2)
      nlinarith [norm_nonneg ((T * c j - c j * T) η),
        mul_nonneg hδ_nn (norm_nonneg (h j η)), norm_nonneg (u_map (h j)),
        sq_nonneg (δ * ‖h j η‖ - ‖u_map (h j)‖)]
    have hsum_h_eta : ∑ j : Fin n, ‖h j η‖ ^ 2 ≤ (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by
      calc ∑ j : Fin n, ‖h j η‖ ^ 2
          = ∑ j : Fin n, (‖c j η‖ ^ 2 + ε ^ 2 * ‖η‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j η
        _ = (∑ j : Fin n, ‖c j η‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖η‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by linarith [hcol η]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by ring
    have hsum_h2_norm : ‖∑ j : Fin n, h j * h j‖ ≤ 1 + (n : ℝ) * ε ^ 2 := by
      have hsa_sum : IsSelfAdjoint (∑ j : Fin n, h j * h j) := by
        change star (∑ j : Fin n, h j * h j) = ∑ j : Fin n, h j * h j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [star_mul, (hh_sa j).star_eq]
      apply norm_le_of_selfAdjoint_abs_re_inner_le hsa_sum (by positivity)
      intro z
      have hinner_eq : RCLike.re ⟪(∑ j : Fin n, h j * h j) z, z⟫_ℂ =
          ∑ j : Fin n, ‖h j z‖ ^ 2 := by
        rw [_root_.sum_apply, sum_inner, map_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        have h1_eq : ⟪(h j * h j) z, z⟫_ℂ = ⟪h j z, h j z⟫_ℂ := by
          calc ⟪(h j * h j) z, z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
                rw [hsa]; rfl
            _ = ⟪h j z, h j z⟫_ℂ := adjoint_inner_left _ _ _
        rw [h1_eq]
        exact re_inner_self_eq_norm_sq (h j z)
      rw [hinner_eq]
      have hnn : 0 ≤ ∑ j : Fin n, ‖h j z‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [abs_of_nonneg hnn]
      calc ∑ j : Fin n, ‖h j z‖ ^ 2
          = ∑ j : Fin n, (‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j z
        _ = (∑ j : Fin n, ‖c j z‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖z‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by linarith [hcol z]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖z‖ ^ 2 := by ring
    have hnclgi : ∑ j : Fin n, ‖u_map (h j)‖ ^ 2 ≤
        C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) :=
      (h1 K M hVNA u_map (δ * ‖η‖) hB_nn hu_bound n h hhM hh_sa).trans
        (mul_le_mul_of_nonneg_left hsum_h2_norm (mul_nonneg hC.le (sq_nonneg _)))
    calc ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
        ≤ ∑ j : Fin n, (2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm_le j
      _ = 2 * δ ^ 2 * (∑ j : Fin n, ‖h j η‖ ^ 2) + 2 * (∑ j : Fin n, ‖u_map (h j)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * δ ^ 2 * ((1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2) +
            2 * (C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsum_h_eta (mul_nonneg (by norm_num) (sq_nonneg δ)))
              (mul_le_mul_of_nonneg_left hnclgi (by norm_num))
      _ = 2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by ring
  by_contra hlt
  push Not at hlt
  set L := ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
  set R := 2 * (1 + C) * (δ * ‖η‖) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  set d := L - R
  have hd_pos : 0 < d := by linarith
  set denom := 2 * (R * (n : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  set ε := Real.sqrt (d / denom)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hd_pos hdenom_pos)
  have hε_sq : ε ^ 2 = d / denom := Real.sq_sqrt (div_nonneg hd_pos.le hdenom_pos.le)
  have hbd := heps ε hε_pos
  have hR_n : R * ((n : ℝ) * ε ^ 2) ≤ d / 2 := by
    rw [hε_sq]
    have hle : R * (n : ℝ) ≤ R * (n : ℝ) + 1 := by linarith
    have hmul : R * ((n : ℝ) * (d / denom)) = (R * (n : ℝ)) * d / (2 * (R * (n : ℝ) + 1)) := by
      dsimp only [denom]; ring
    rw [hmul, div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

private lemma amplified_comm_bound_of_cyclic
    [TopologicalSpace.SeparableSpace K]
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {ξ : K} (hCyc : DenseRange (fun x : M => (x : K →L[ℂ] K) ξ))
    (T : K →L[ℂ] K) (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤
      2 * Real.sqrt (2 * (1 + C)) * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  set K_col := Real.sqrt (2 * (1 + C))
  set B := 2 * K_col * δ
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hK_nn : 0 ≤ K_col := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by positivity
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hinner_bound : ∀ w v : PiLp 2 (fun _ : Fin n => K),
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v
    have heps : ∀ ε : ℝ, 0 < ε →
        ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤
          B * ‖Q‖ * ‖w‖ * ‖v‖ +
            (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by
      intro ε hε
      have happrox : ∀ j : Fin n, ∃ a : M, ‖w j - (a : K →L[ℂ] K) ξ‖ < ε := by
        intro j
        obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hCyc (w j) ε hε
        exact ⟨a, by simpa [dist_eq_norm, norm_sub_rev] using ha⟩
      choose a_sub ha_dist using happrox
      let a : Fin n → K →L[ℂ] K := fun j => (a_sub j : K →L[ℂ] K)
      have haM : ∀ j, a j ∈ M := fun j => (a_sub j).2
      let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => a j ξ)
      have hw_diff : ‖w - w'‖ ≤ Real.sqrt (n : ℝ) * ε := by
        have hsq : ‖w - w'‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * ε) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc ∑ j : Fin n, ‖(w - w') j‖ ^ 2
              = ∑ j : Fin n, ‖w j - a j ξ‖ ^ 2 := rfl
            _ ≤ ∑ _j : Fin n, ε ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (ha_dist j).le 2
            _ = (n : ℝ) * ε ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [norm_nonneg (w - w'), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hε.le]
      have hw'_le : ‖w'‖ ≤ ‖w‖ + Real.sqrt (n : ℝ) * ε := by
        have h1_tri : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          calc ‖w'‖ = ‖w - (w - w')‖ := by abel_nf
            _ ≤ ‖w‖ + ‖w - w'‖ := norm_sub_le _ _
        linarith
      let A : K →L[ℂ] K := ∑ j : Fin n, star (a j) * a j
      have hAM : A ∈ M := M.sum_mem fun j _ => M.mul_mem (M.star_mem' (haM j)) (haM j)
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => star_mul_self_nonneg (a j)
      have hA_sa : IsSelfAdjoint A := by
        change star (∑ j : Fin n, star (a j) * a j) = ∑ j : Fin n, star (a j) * a j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        exact (IsSelfAdjoint.star_mul_self (a j)).star_eq
      obtain ⟨h, hinv, hhM, hhinvM, hh_sa, _hhinv_sa, hhh, hhinv_h, hh_hinv⟩ :=
        exists_reg_sqrt hVNA hAM hA_nonneg hA_sa hε
      have hh_norm_sq : ∀ z : K, ‖h z‖ ^ 2 = (∑ j : Fin n, ‖a j z‖ ^ 2) + ε ^ 2 * ‖z‖ ^ 2 := by
        intro z
        have h1_eq : ⟪h z, h z⟫_ℂ = ⟪(h * h) z, z⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint h = h := hh_sa
          calc ⟪h z, h z⟫_ℂ = ⟪ContinuousLinearMap.adjoint h (h z), z⟫_ℂ := by
                rw [← adjoint_inner_left]
            _ = ⟪(h * h) z, z⟫_ℂ := by rw [hsa]; rfl
        have hre := congrArg Complex.re h1_eq
        rw [re_inner_self_eq_norm_sq, hhh] at hre
        simp only [A, _root_.add_apply, _root_.sum_apply,
          _root_.smul_apply, one_apply_eq_self,
          inner_add_left, sum_inner, inner_smul_left, inner_star_mul_self,
          Complex.add_re, Complex.re_sum, Complex.conj_ofReal,
          Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
        exact hre
      let ta : Fin n → K →L[ℂ] K := fun j => a j * hinv
      have htaM : ∀ j, ta j ∈ M := fun j => M.mul_mem (haM j) hhinvM
      set η : K := h ξ
      have hta_eta : ∀ j, ta j η = a j ξ := fun j => by
        change (a j * hinv * h) ξ = a j ξ
        rw [mul_assoc, hhinv_h, mul_one]
      have hta_col : ∀ z : K, ∑ j : Fin n, ‖ta j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        have h1_le : ∑ j : Fin n, ‖a j (hinv z)‖ ^ 2 ≤ ‖h (hinv z)‖ ^ 2 := by
          rw [hh_norm_sq (hinv z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv z‖)]
        have h2_eq : h (hinv z) = z := by
          change (h * hinv) z = z; rw [hh_hinv]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      have hη_le : ‖η‖ ≤ ‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε := by
        have hsq : ‖η‖ ^ 2 = ‖w'‖ ^ 2 + ε ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hh_norm_sq ξ, PiLp.norm_sq_eq_of_L2]
        have h1_le : ‖η‖ ≤ ‖w'‖ + ε * ‖ξ‖ := by
          nlinarith [norm_nonneg η, norm_nonneg w', mul_nonneg hε.le (norm_nonneg ξ)]
        linarith
      let y : Fin n → K →L[ℂ] K := fun i => ((‖Q‖⁻¹ : ℝ) : ℂ) • ∑ j : Fin n, X i j * ta j
      have hyM : ∀ i, y i ∈ M := fun i =>
        M.smul_mem (M.sum_mem fun j _ => M.mul_mem (hX i j) (htaM j)) _
      have hy_col : ∀ z : K, ∑ i : Fin n, ‖y i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        let vz : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => ta j z)
        have hQvz : ∀ i, Q vz i = (∑ j : Fin n, X i j * ta j) z := by
          intro i
          rw [hQ vz i, _root_.sum_apply]
          rfl
        have hQvz_sq : ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := by
          calc ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2
              = ∑ i : Fin n, ‖Q vz i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hQvz i]
            _ = ‖Q vz‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
            _ ≤ (‖Q‖ * ‖vz‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Q.le_opNorm vz) 2
            _ = ‖Q‖ ^ 2 * (∑ j : Fin n, ‖ta j z‖ ^ 2) := by
                rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            _ ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hta_col z) (sq_nonneg ‖Q‖)
        calc ∑ i : Fin n, ‖y i z‖ ^ 2
            = ∑ i : Fin n, (‖Q‖⁻¹ ^ 2 * ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2) := by
                apply Finset.sum_congr rfl; intro i _
                dsimp only [y]
                rw [_root_.smul_apply, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le), mul_pow]
          _ = ‖Q‖⁻¹ ^ 2 * ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ ≤ ‖Q‖⁻¹ ^ 2 * (‖Q‖ ^ 2 * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hQvz_sq (sq_nonneg _)
          _ = ‖z‖ ^ 2 := by field_simp [hQ_pos.ne']
      let d_ta_vec : PiLp 2 (fun _ : Fin n => K) :=
        WithLp.toLp 2 (fun j => (T * ta j - ta j * T) η)
      have hdecomp : ⟪(D * Q - Q * D) w', v⟫_ℂ =
          ((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) -
            ⟪Q d_ta_vec, v⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hLHS_i : ((D * Q - Q * D) w') i =
            ∑ j : Fin n, (T * X i j - X i j * T) (ta j η) := by
          change D (Q w') i - Q (D w') i = _
          rw [hD (Q w') i, hQ w' i, hQ (D w') i, map_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [hD w' j]
          change T (X i j (a j ξ)) - X i j (T (a j ξ)) = T (X i j (ta j η)) - X i j (T (ta j η))
          rw [hta_eta j]
        have hRHS1_i : ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) =
            ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) η := by
          have hcomm_y : ((‖Q‖ : ℝ) : ℂ) • (T * y i - y i * T) =
              ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) := by
            dsimp only [y]
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hQ_pos.ne', Complex.ofReal_one, one_smul,
              Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          simpa using congrArg (fun F : K →L[ℂ] K => F η) hcomm_y
        have hRHS2_i : Q d_ta_vec i = ∑ j : Fin n, (X i j * (T * ta j - ta j * T)) η := by
          rw [hQ d_ta_vec i]; rfl
        have hvec_eq : ((D * Q - Q * D) w') i =
            ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) - Q d_ta_vec i := by
          rw [hLHS_i, hRHS1_i, hRHS2_i, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          have hid : (T * X i j - X i j * T) * ta j =
              (T * (X i j * ta j) - (X i j * ta j) * T) - X i j * (T * ta j - ta j * T) := by
            noncomm_ring
          exact congrArg (fun F : K →L[ℂ] K => F η) hid
        rw [hvec_eq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have hcol_y : ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n y hyM hy_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hcol_ta : ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n ta htaM hta_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hterm1 : ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ ≤
          K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le]
        let dy_vec : PiLp 2 (fun _ : Fin n => K) :=
          WithLp.toLp 2 (fun i => (T * y i - y i * T) η)
        have hsum_inner : ∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ = ⟪dy_vec, v⟫_ℂ := by
          rw [PiLp.inner_apply]
        have hdy_le : ‖dy_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖dy_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_y
          nlinarith [norm_nonneg dy_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        rw [hsum_inner]
        calc ‖Q‖ * ‖⟪dy_vec, v⟫_ℂ‖ ≤ ‖Q‖ * (‖dy_vec‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hQ_pos.le
          _ ≤ ‖Q‖ * ((K_col * δ * ‖η‖) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdy_le (norm_nonneg v)) hQ_pos.le
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hterm2 : ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        have hdta_le : ‖d_ta_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖d_ta_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_ta
          nlinarith [norm_nonneg d_ta_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        calc ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ ‖Q d_ta_vec‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖Q‖ * ‖d_ta_vec‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg v)
          _ ≤ (‖Q‖ * (K_col * δ * ‖η‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdta_le hQ_pos.le) (norm_nonneg v)
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hw'_bound : ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [hdecomp]
        calc ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) - ⟪Q d_ta_vec, v⟫_ℂ‖
            ≤ ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ +
                ‖⟪Q d_ta_vec, v⟫_ℂ‖ := norm_sub_le _ _
          _ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ + K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ :=
              add_le_add hterm1 hterm2
          _ = B * ‖Q‖ * ‖η‖ * ‖v‖ := by dsimp only [B]; ring
      have hdiff_bound : ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ ≤
          ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
        calc ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖
            ≤ ‖(D * Q - Q * D) (w - w')‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖D * Q - Q * D‖ * ‖w - w'‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ((D * Q - Q * D).le_opNorm _) (norm_nonneg v)
          _ ≤ (‖D * Q - Q * D‖ * (Real.sqrt (n : ℝ) * ε)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_diff (norm_nonneg _)) (norm_nonneg v)
          _ = ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by ring
      have hsplit : ⟪(D * Q - Q * D) w, v⟫_ℂ =
          ⟪(D * Q - Q * D) w', v⟫_ℂ + ⟪(D * Q - Q * D) (w - w'), v⟫_ℂ := by
        rw [← inner_add_left, ← map_add, add_sub_cancel]
      calc ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
          ≤ ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ + ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ + ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε :=
              add_le_add hw'_bound hdiff_bound
        _ ≤ B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
              have hmul_nn : 0 ≤ B * ‖Q‖ := mul_nonneg hB_nn hQ_pos.le
              have hle1 : B * ‖Q‖ * ‖η‖ * ‖v‖ ≤
                  B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hmul_nn) (norm_nonneg v)
              linarith
        _ = B * ‖Q‖ * ‖w‖ * ‖v‖ +
              (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
                ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by ring
    by_contra hlt
    push Not at hlt
    set L := ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
    set R := B * ‖Q‖ * ‖w‖ * ‖v‖
    set M_const := (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
      ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖
    have hM_nn : 0 ≤ M_const := by positivity
    set ε := (L - R) / (2 * (M_const + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hbd := heps ε hε_pos
    have hMeps : M_const * ε ≤ (L - R) / 2 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn hQ_pos.le)
  intro w
  set y := (D * Q - Q * D) w
  have hb := hinner_bound w y
  have hnorm_inner : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hnorm_inner] at hb
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg (mul_nonneg hB_nn hQ_pos.le) (norm_nonneg w)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  nlinarith

end SecC

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H2

open scoped InnerProductSpace in
private theorem OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ ≤ B := by
    calc ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T) Q_big hQ_M
            (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ := by ring
  linarith

theorem DiffuseTransfer.step2 : DiffuseTransfer.Claim2 := by
  refine ⟨2 * Real.sqrt (2 * (1 + 4)), by positivity, ?_⟩
  intro K _ _ _ _ M hVNA _hFac _hDiffuse _hFin hCyc T _hT_sa
  obtain ⟨ξ, hCyc⟩ := hCyc
  apply OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.dist_of_amp K M hVNA T
    (2 * Real.sqrt (2 * (1 + 4)) * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.commSeminorm (M : Set (K →L[ℂ] K)) T)
    (mul_nonneg (by positivity) (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.commSeminorm_nonneg _ _))
  intro n X D Q hX hD hQ
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.amplified_comm_bound_of_cyclic (by norm_num)
    (fun K _ _ _ _ M hV u B hB hu n h hM hsa =>
      OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.groth_main hV u B hB hu n h hM hsa) hVNA hCyc T n X D Q hX hD hQ

end

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl

end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

end SecC

section Gam

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def QF {ι : Type} [Fintype ι] (x : ι → ι → K →L[ℂ] K) (ξ η : ι → K) : ℂ :=
  ∑ i, ∑ j, ⟪x i j (ξ j), η i⟫_ℂ

private def Nm {ι : Type} [Fintype ι] (ξ : ι → K) : ℝ := ∑ i, ‖ξ i‖ ^ 2

private def BddM (c : ℝ) {ι : Type} [Fintype ι] (x : ι → ι → K →L[ℂ] K) : Prop :=
  ∀ ξ η : ι → K, ‖QF x ξ η‖ ≤ c * (Nm ξ + Nm η) / 2

private def Good (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) (s : ℝ)
    (ι : Type) [Fintype ι] : Prop :=
  ∀ (J : Type) [Fintype J] (c : ℝ) (x : J → ι → ι → K →L[ℂ] K) (ξ η : J → ι → K) (ε : ℝ),
    0 ≤ c → 0 < ε → (∀ a i j, x a i j ∈ M) → (∀ a, BddM c (x a)) →
    ∃ S : K →L[ℂ] K, ‖S‖ ≤ ‖T‖ ∧
      (∀ U ∈ M, star U * U = 1 → U * star U = 1 → ‖star U * T * U - S‖ ≤ s) ∧
      ∀ a, ‖QF (fun i j => S * x a i j - x a i j * S) (ξ a) (η a)‖ ≤
        s * c * (Nm (ξ a) + Nm (η a)) / 2 + ε

omit [CompleteSpace K] in
private lemma op_le_of_amgm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w z : E, ‖⟪A w, z⟫_ℂ‖ ≤ c * (‖w‖ ^ 2 + ‖z‖ ^ 2) / 2) : ‖A‖ ≤ c := by
  refine A.opNorm_le_bound hc fun w => ?_
  by_cases hw : w = 0
  · simp [hw]
  by_cases hA : A w = 0
  · rw [hA, norm_zero]; positivity
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hA' : 0 < ‖A w‖ := norm_pos_iff.mpr hA
  have h1 := h w (((‖w‖ / ‖A w‖ : ℝ) : ℂ) • A w)
  have hn : ‖((‖w‖ / ‖A w‖ : ℝ) : ℂ) • A w‖ = ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [hn, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖((‖A w‖ : ℂ)) ^ 2‖ = ‖A w‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, norm_norm]
  have h3 : ‖w‖ / ‖A w‖ * ‖A w‖ ^ 2 = ‖w‖ * ‖A w‖ := by field_simp
  have h4 : ‖w‖ * ‖A w‖ ≤ ‖w‖ * (c * ‖w‖) := by
    calc ‖w‖ * ‖A w‖ = ‖w‖ / ‖A w‖ * ‖((‖A w‖ : ℂ)) ^ 2‖ := by rw [h2, h3]
      _ ≤ c * (‖w‖ ^ 2 + ‖w‖ ^ 2) / 2 := h1
      _ = ‖w‖ * (c * ‖w‖) := by ring
  exact le_of_mul_le_mul_left h4 hw'

private lemma isometry_of_star_mul {U : K →L[ℂ] K} (h : star U * U = 1) (x : K) :
    ‖U x‖ = ‖x‖ := by
  have h1 : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply, h, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (U x), norm_nonneg x, sq_nonneg (‖U x‖ - ‖x‖)]

private lemma norm_le_one_of_star_mul {U : K →L[ℂ] K} (h : star U * U = 1) : ‖U‖ ≤ 1 :=
  U.opNorm_le_bound zero_le_one fun x => by rw [isometry_of_star_mul h, one_mul]

private lemma inner_star_left (A : K →L[ℂ] K) (x y : K) : ⟪(star A) x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace K] in
private lemma inner_self_c (x : K) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma good_base (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖) : Good M T s (Fin 1) := by
  intro J _ c x ξ η ε hc hε hx hb
  refine ⟨T, le_rfl, ?_, ?_⟩
  · intro U hU h1 h2
    have h3 : star U * T * U - T = star U * (T * U - U * T) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul]
    have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_star_mul h1
    rw [h3]
    calc _ ≤ ‖star U‖ * ‖T * U - U * T‖ := norm_mul_le _ _
      _ ≤ 1 * (s * 1) := by
          apply mul_le_mul (by rwa [norm_star]) _ (norm_nonneg _) zero_le_one
          exact (hs U hU).trans (mul_le_mul_of_nonneg_left hU1 hs0)
      _ = s := by ring
  · intro a
    have hxn : ‖x a 0 0‖ ≤ c := by
      apply op_le_of_amgm _ hc
      intro w z
      have := hb a (fun _ => w) (fun _ => z)
      simpa [QF, Nm] using this
    have h1 := (hs _ (hx a 0 0)).trans (mul_le_mul_of_nonneg_left hxn hs0)
    simp only [QF, Nm, Fin.sum_univ_one, Fin.isValue]
    have h2 : ‖⟪(T * x a 0 0 - x a 0 0 * T) (ξ a 0), η a 0⟫_ℂ‖ ≤ s * c * ‖ξ a 0‖ * ‖η a 0‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (norm_nonneg _))
    have h3 : 0 ≤ s * c := mul_nonneg hs0 hc
    nlinarith [mul_nonneg h3 (sq_nonneg (‖ξ a 0‖ - ‖η a 0‖))]

private lemma good_equiv {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (h : Good M T s ι) : Good M T s κ := by
  have hN : ∀ ξ : κ → K, Nm (fun i => ξ (e i)) = Nm ξ := fun ξ =>
    Equiv.sum_comp e (fun i => ‖ξ i‖ ^ 2)
  have hQ : ∀ (x : κ → κ → K →L[ℂ] K) (ξ η : κ → K),
      QF (fun i j => x (e i) (e j)) (fun i => ξ (e i)) (fun i => η (e i)) = QF x ξ η := by
    intro x ξ η
    unfold QF
    rw [← Equiv.sum_comp e (fun i => ∑ j, ⟪x i j (ξ j), η i⟫_ℂ)]
    exact Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp e (fun j => ⟪x (e i) j (ξ j), η (e i)⟫_ℂ)
  intro J _ c x ξ η ε hc hε hx hb
  obtain ⟨S, h1, h2, h3⟩ := h J c (fun a i j => x a (e i) (e j)) (fun a i => ξ a (e i))
    (fun a i => η a (e i)) ε hc hε (fun a i j => hx a _ _) (by
      intro a ξ' η'
      have := hb a (fun i => ξ' (e.symm i)) (fun i => η' (e.symm i))
      rw [← hQ, ← hN, ← hN (fun i => η' (e.symm i))] at this
      simpa using this)
  refine ⟨S, h1, h2, fun a => ?_⟩
  have := h3 a
  rw [hN, hN] at this
  rw [← hQ]
  exact this

private lemma good_sum {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] (h : Good M T s (ι ⊕ κ)) : Good M T s ι := by
  intro J _ c x ξ η ε hc hε hx hb
  obtain ⟨S, h1, h2, h3⟩ := h J c
    (fun a => Sum.elim (fun i => Sum.elim (x a i) (fun _ => 0)) (fun _ _ => 0))
    (fun a => Sum.elim (ξ a) (fun _ => 0)) (fun a => Sum.elim (η a) (fun _ => 0)) ε hc hε
    (by
      rintro a (i | i) (j | j)
      · exact hx a i j
      all_goals exact M.zero_mem)
    (by
      intro a ξ' η'
      have h4 := hb a (fun i => ξ' (Sum.inl i)) (fun i => η' (Sum.inl i))
      have h5 : ∀ ζ : ι ⊕ κ → K, Nm (fun i => ζ (Sum.inl i)) ≤ Nm ζ := by
        intro ζ
        unfold Nm
        rw [Fintype.sum_sum_type]
        have : 0 ≤ ∑ i : κ, ‖ζ (Sum.inr i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have h6 : QF (Sum.elim (fun i => Sum.elim (x a i) (fun _ : κ => 0)) (fun _ _ => 0)) ξ' η' =
          QF (x a) (fun i => ξ' (Sum.inl i)) (fun i => η' (Sum.inl i)) := by
        simp [QF, Fintype.sum_sum_type]
      rw [h6]
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add (h5 ξ') (h5 η')) hc
      linarith)
  refine ⟨S, h1, h2, fun a => ?_⟩
  have h7 := h3 a
  simpa [QF, Nm, Fintype.sum_sum_type] using h7

private structure MU (e : Fin 2 → Fin 2 → K →L[ℂ] K) : Prop where
  mul_same : ∀ a b d, e a b * e b d = e a d
  mul_ne : ∀ a b c d, b ≠ c → e a b * e c d = 0
  st : ∀ a b, star (e a b) = e b a
  one : e 0 0 + e 1 1 = 1

private lemma MU.app_same {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (a b d : Fin 2) (z : K) :
    e a b (e b d z) = e a d z := by
  rw [← ContinuousLinearMap.mul_apply, h.mul_same]

private lemma MU.app_ne {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) {a b c d : Fin 2} (hbc : b ≠ c)
    (z : K) : e a b (e c d z) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, h.mul_ne a b c d hbc, ContinuousLinearMap.zero_apply]

private lemma MU.inner_left {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (a b : Fin 2) (y z : K) :
    ⟪e a b y, z⟫_ℂ = ⟪y, e b a z⟫_ℂ := by
  rw [← h.st b a, inner_star_left]

private lemma MU.apply_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (A : Fin 2 → Fin 2 → K →L[ℂ] K) (k : Fin 2) (z : Fin 2 → K) :
    (∑ a, ∑ b, e a k * A a b * e k b) (∑ b, e b k (z b)) =
      ∑ a, e a k (∑ b, A a b (e k k (z b))) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.sum_univ_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    map_add, h.app_same, h.app_ne h01, h.app_ne h01.symm, map_zero, add_zero, zero_add]
  abel

private lemma MU.inner_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2)
    (y z : Fin 2 → K) :
    ⟪∑ a, e a k (y a), ∑ a, e a k (z a)⟫_ℂ = ∑ a, ⟪e k k (y a), z a⟫_ℂ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, h.inner_left, h.app_same,
    h.app_ne h01, h.app_ne h01.symm, inner_zero_right, add_zero, zero_add]

private lemma MU.norm_sum {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2) (z : Fin 2 → K) :
    ‖∑ a, e a k (z a)‖ ^ 2 = ∑ a, ‖e k k (z a)‖ ^ 2 := by
  have h1 := h.inner_sum k z z
  have h2 : ∀ a, ⟪e k k (z a), z a⟫_ℂ = ((‖e k k (z a)‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    have : ⟪e k k (z a), e k k (z a)⟫_ℂ = ⟪e k k (z a), z a⟫_ℂ := by
      rw [← h.inner_left, h.app_same]
    rw [← this, inner_self_c]
  simp only [h2] at h1
  rw [inner_self_c, ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective h1

private lemma MU.norm_col {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (k : Fin 2) (z : K) :
    ∑ b, ‖e k b z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h2 : ∀ b, ((‖e k b z‖ ^ 2 : ℝ) : ℂ) = ⟪z, e b b z⟫_ℂ := by
    intro b
    have : ⟪e k b z, e k b z⟫_ℂ = ⟪z, e b b z⟫_ℂ := by rw [h.inner_left, h.app_same]
    rw [← this, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h3 : ((∑ b, ‖e k b z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h2, Fin.sum_univ_two]
    rw [← inner_add_right, ← ContinuousLinearMap.add_apply, h.one, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact_mod_cast h3

private lemma MU.norm_diag {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (z : K) :
    ∑ k, ‖e k k z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← h.norm_col 0 z]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ⟪e k k z, e k k z⟫_ℂ = ⟪e 0 k z, e 0 k z⟫_ℂ := by
    rw [h.inner_left, h.inner_left, h.app_same, h.app_same]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

private def cmp {ι : Type} (e : Fin 2 → Fin 2 → K →L[ℂ] K)
    (x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K) (k : Fin 2) (i j : ι) : K →L[ℂ] K :=
  ∑ a, ∑ b, e a k * x (a, i) (b, j) * e k b

private def cv {ι : Type} (e : Fin 2 → Fin 2 → K →L[ℂ] K) (ξ : Fin 2 × ι → K) (k : Fin 2)
    (j : ι) : K := ∑ b, e b k (ξ (b, j))

private lemma sum4 {ι : Type} [Fintype ι] (f : Fin 2 → ι → Fin 2 → ι → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f a i b j = ∑ p : Fin 2 × ι, ∑ q : Fin 2 × ι, f p.1 p.2 q.1 q.2 := by
  simp only [Fintype.sum_prod_type]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, f a i b j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f a i b j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma cmp_bdd {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) {c : ℝ}
    {x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K} (hx : BddM c x) (k : Fin 2) : BddM c (cmp e x k) := by
  intro ζ θ
  have h1 : QF (cmp e x k) ζ θ = QF x (fun q => e k q.1 (ζ q.2)) (fun q => e k q.1 (θ q.2)) := by
    unfold QF cmp
    rw [← sum4 (fun a i b j => ⟪x (a, i) (b, j) (e k b (ζ j)), e k a (θ i)⟫_ℂ)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, sum_inner,
      h.inner_left]
  have h2 : ∀ ζ : ι → K, Nm (fun q : Fin 2 × ι => e k q.1 (ζ q.2)) = Nm ζ := by
    intro ζ
    unfold Nm
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => h.norm_col k (ζ i)
  rw [h1, ← h2 ζ, ← h2 θ]
  exact hx _ _

private lemma cmp_comm {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (x : Fin 2 × ι → Fin 2 × ι → K →L[ℂ] K) (k : Fin 2) (S : K →L[ℂ] K)
    (hS : ∀ a b, S * e a b = e a b * S) (ξ η : Fin 2 × ι → K) :
    QF (fun i j => S * cmp e x k i j - cmp e x k i j * S) (cv e ξ k) (cv e η k) =
      QF (fun p q => e k k * (S * x p q - x p q * S) * e k k) ξ η := by
  unfold QF
  rw [← sum4 (fun a i b j => ⟪(e k k * (S * x (a, i) (b, j) - x (a, i) (b, j) * S) * e k k)
    (ξ (b, j)), η (a, i)⟫_ℂ)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : S * cmp e x k i j - cmp e x k i j * S =
      ∑ a, ∑ b, e a k * (S * x (a, i) (b, j) - x (a, i) (b, j) * S) * e k b := by
    unfold cmp
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, sub_mul, mul_assoc (e a k * x (a, i) (b, j)), ← hS k b, ← mul_assoc S,
      ← mul_assoc S, hS a k]
    simp only [mul_assoc]
  beta_reduce
  rw [h1]
  unfold cv
  rw [h.apply_sum (fun a b => S * x (a, i) (b, j) - x (a, i) (b, j) * S) k (fun b => ξ (b, j)),
    h.inner_sum k]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, sum_inner]
  rfl

private lemma cv_norm {ι : Type} [Fintype ι] {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e)
    (ξ : Fin 2 × ι → K) : ∑ k, Nm (cv e ξ k) = Nm ξ := by
  unfold Nm cv
  simp only [h.norm_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
    (t := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => h.norm_diag _

private lemma cross_le {e : Fin 2 → Fin 2 → K →L[ℂ] K} (h : MU e) (S x : K →L[ℂ] K)
    (hS : S * e 0 0 = e 0 0 * S) (ξ η : K) :
    ‖⟪(S * x - x * S) ξ, η⟫_ℂ - ∑ k, ⟪(e k k * (S * x - x * S) * e k k) ξ, η⟫_ℂ‖ ≤
      ‖S‖ * (‖(x * e 0 0 - e 0 0 * x) ξ‖ * ‖η‖ + ‖ξ‖ * ‖(star x * e 0 0 - e 0 0 * star x) η‖) := by
  set p := e 0 0
  have hq : e 1 1 = 1 - p := by rw [← h.one]; simp [p]
  have hpp : p * p = p := h.mul_same 0 0 0
  have hps : star p = p := h.st 0 0
  set z : K →L[ℂ] K := 1 - 2 • p
  have hzs : star z = z := by simp only [z, two_smul, star_sub, star_add, star_one, hps]
  have hzz : star z * z = 1 := by
    rw [hzs]; simp only [z, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hpp]
    abel
  have hzn : ∀ w, ‖z w‖ = ‖w‖ := isometry_of_star_mul hzz
  have hid : (S * x - x * S) - (p * (S * x - x * S) * p + (1 - p) * (S * x - x * S) * (1 - p)) =
      S * (z * (x * p - p * x)) + (x * p - p * x) * (z * S) := by
    have e1 : p * (S * x) = S * (p * x) := by rw [← mul_assoc, ← hS, mul_assoc]
    have e2 : ∀ a, p * (S * a) = S * (p * a) := fun a => by rw [← mul_assoc, ← hS, mul_assoc]
    have e3 : ∀ a, p * (p * a) = p * a := fun a => by rw [← mul_assoc, hpp]
    simp only [z, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, e2, e3, hpp, hS, two_smul,
      add_mul, mul_add]
    abel
  have hsum : ⟪(S * x - x * S) ξ, η⟫_ℂ - ∑ k, ⟪(e k k * (S * x - x * S) * e k k) ξ, η⟫_ℂ =
      ⟪(S * (z * (x * p - p * x)) + (x * p - p * x) * (z * S)) ξ, η⟫_ℂ := by
    rw [← hid, Fin.sum_univ_two, hq, ← inner_add_left, ← inner_sub_left]
    rfl
  rw [hsum, ContinuousLinearMap.add_apply, inner_add_left]
  have hst : star (x * p - p * x) = -(star x * p - p * star x) := by
    rw [star_sub, star_mul, star_mul, hps]; abel
  have hB : ⟪((x * p - p * x) * (z * S)) ξ, η⟫_ℂ =
      ⟪z (S ξ), (-(star x * p - p * star x)) η⟫_ℂ := by
    rw [← hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  have hA' : ‖⟪(S * (z * (x * p - p * x))) ξ, η⟫_ℂ‖ ≤ ‖S‖ * ‖(x * p - p * x) ξ‖ * ‖η‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (S.le_opNorm _).trans (le_of_eq ?_)
    change ‖S‖ * ‖z ((x * p - p * x) ξ)‖ = _
    rw [hzn]
  have hB' : ‖⟪((x * p - p * x) * (z * S)) ξ, η⟫_ℂ‖ ≤
      ‖S‖ * ‖ξ‖ * ‖(star x * p - p * star x) η‖ := by
    rw [hB]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hzn, ContinuousLinearMap.neg_apply, norm_neg]
    exact mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add hA' hB').trans (le_of_eq (by ring)))

private lemma avg_comm {R : Type*} [Ring R] (S z f : R) (hz : z * z = 1) (hf : f * f = 1)
    (hfz : f * z = -(z * f)) :
    z * (S + z * S * z + f * S * f + f * z * S * (z * f)) =
      (S + z * S * z + f * S * f + f * z * S * (z * f)) * z ∧
    f * (S + z * S * z + f * S * f + f * z * S * (z * f)) =
      (S + z * S * z + f * S * f + f * z * S * (z * f)) * f := by
  have hz' : ∀ a, z * (z * a) = a := fun a => by rw [← mul_assoc, hz, one_mul]
  have hf' : ∀ a, f * (f * a) = a := fun a => by rw [← mul_assoc, hf, one_mul]
  have hfz' : ∀ a, f * (z * a) = -(z * (f * a)) := fun a => by
    rw [← mul_assoc, hfz, neg_mul, mul_assoc]
  constructor <;>
  · simp only [mul_add, add_mul, mul_assoc, hz, hz', hf, hf', hfz, hfz', mul_neg, neg_mul, neg_neg,
      mul_one]
    abel

private lemma exists_mu (M : StarSubalgebra ℂ (K →L[ℂ] K)) {p v : K →L[ℂ] K} (hp : p ∈ M)
    (hv : v ∈ M) (hP : IsStarProjection p) (h1 : star v * v = p) (h2 : v * star v = 1 - p) :
    ∃ (e : Fin 2 → Fin 2 → K →L[ℂ] K) (U : Fin 4 → K →L[ℂ] K), MU e ∧ e 0 0 = p ∧
      (∀ a b, e a b ∈ M) ∧ (∀ g, U g ∈ M) ∧ (∀ g, star (U g) * U g = 1) ∧
      (∀ g, U g * star (U g) = 1) ∧
      ∀ S a b, (∑ g, star (U g) * S * U g) * e a b = e a b * ∑ g, star (U g) * S * U g := by
  have hpp : p * p = p := hP.isIdempotentElem
  have hps : star p = p := hP.isSelfAdjoint
  have hvp : v * p = v := by
    have : star (v - v * p) * (v - v * p) = 0 := by
      have e1 : star v * (v * p) = p := by rw [← mul_assoc, h1, hpp]
      rw [star_sub, star_mul, hps, sub_mul, mul_sub, mul_sub, mul_assoc, mul_assoc, e1, h1, hpp]
      simp
    have := (CStarRing.star_mul_self_eq_zero_iff _).mp this
    exact (sub_eq_zero.mp this).symm
  have hpv : p * v = 0 := by
    have : star (star v * p) * (star v * p) = 0 := by
      rw [star_mul, star_star, hps, mul_assoc, ← mul_assoc v, h2, sub_mul, hpp, one_mul, sub_self,
        mul_zero]
    have h3 := (CStarRing.star_mul_self_eq_zero_iff _).mp this
    have h4 := congrArg star h3
    simpa [star_mul, hps] using h4
  have hpw : p * star v = star v := by
    have := congrArg star hvp; simpa [star_mul, hps] using this
  have hwp : star v * p = 0 := by
    have := congrArg star hpv; simpa [star_mul, hps] using this
  have hvv : v * v = 0 := by
    calc v * v = v * p * v := by rw [hvp]
      _ = 0 := by rw [mul_assoc, hpv, mul_zero]
  have hww : star v * star v = 0 := by
    have := congrArg star hvv; simpa [star_mul] using this
  set e : Fin 2 → Fin 2 → K →L[ℂ] K := ![![p, star v], ![v, 1 - p]] with he
  set z : K →L[ℂ] K := p - (1 - p) with hzdef
  set f : K →L[ℂ] K := v + star v with hfdef
  have hzs : star z = z := by simp [z, hps]
  have hfs : star f = f := by simp [f, add_comm]
  have hz : z * z = 1 := by
    simp only [z, sub_mul, mul_sub, one_mul, mul_one, hpp]; abel
  have hf : f * f = 1 := by
    simp only [f, add_mul, mul_add, hvv, hww, h1, h2]; abel
  have hfz : f * z = -(z * f) := by
    simp only [f, z, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hvp, hpv, hpw, hwp]
    abel
  have hzf : (f * z) * (z * f) = 1 := by
    rw [mul_assoc, ← mul_assoc z, hz, one_mul, hf]
  have hzf' : (z * f) * (f * z) = 1 := by
    rw [mul_assoc, ← mul_assoc f, hf, one_mul, hz]
  have hszf : star (z * f) = f * z := by rw [star_mul, hzs, hfs]
  have hzM : z ∈ M := sub_mem hp (sub_mem (one_mem M) hp)
  have hfM : f ∈ M := add_mem hv (star_mem hv)
  refine ⟨e, ![1, z, f, z * f], ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b d
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      simp [e, hpp, hvp, hpv, hpw, hwp, h1, h2, sub_mul, mul_sub]
  · intro a b c d hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
        | exact absurd rfl hbc
        | simp [e, hpp, hvp, hpv, hpw, hwp, hvv, hww, sub_mul, mul_sub]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [e, hps]
  · simp [e]
  · intro a b
    fin_cases a <;> fin_cases b
    · exact hp
    · exact star_mem hv
    · exact hv
    · exact sub_mem (one_mem M) hp
  · intro g
    fin_cases g
    · exact (one_mem M)
    · exact hzM
    · exact hfM
    · exact mul_mem hzM hfM
  · intro g
    fin_cases g
    · simp
    · change star z * z = 1; rw [hzs, hz]
    · change star f * f = 1; rw [hfs, hf]
    · change star (z * f) * (z * f) = 1; rw [hszf, hzf]
  · intro g
    fin_cases g
    · simp
    · change z * star z = 1; rw [hzs, hz]
    · change f * star f = 1; rw [hfs, hf]
    · change (z * f) * star (z * f) = 1; rw [hszf, hzf']
  · intro S a b
    have hsum : (∑ g, star ((![1, z, f, z * f] : Fin 4 → K →L[ℂ] K) g) * S *
        (![1, z, f, z * f] : Fin 4 → K →L[ℂ] K) g) =
        S + z * S * z + f * S * f + f * z * S * (z * f) := by
      rw [Fin.sum_univ_four]
      change star 1 * S * 1 + star z * S * z + star f * S * f + star (z * f) * S * (z * f) = _
      rw [hszf, hzs, hfs, star_one, one_mul, mul_one]
    rw [hsum]
    obtain ⟨c1, c2⟩ := avg_comm S z f hz hf hfz
    set A := S + z * S * z + f * S * f + f * z * S * (z * f)
    clear_value A
    have hpA : p * A = A * p := by
      have hzp : p = (2 : ℂ)⁻¹ • (1 + z) := by
        rw [eq_inv_smul_iff₀ two_ne_zero, two_smul]; simp only [z]; abel
      rw [hzp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, c1, one_mul,
        mul_one]
    have hvf : v = f * p := by simp only [f, add_mul, hvp, hwp, add_zero]
    have hwf : star v = p * f := by simp only [f, mul_add, hpv, hpw, zero_add]
    have hvA : v * A = A * v := by
      rw [hvf, mul_assoc, hpA, ← mul_assoc, c2, mul_assoc]
    have hwA : star v * A = A * star v := by
      rw [hwf, mul_assoc, c2, ← mul_assoc, hpA, mul_assoc]
    fin_cases a <;> fin_cases b
    · exact hpA.symm
    · exact hwA.symm
    · exact hvA.symm
    · change A * (1 - p) = (1 - p) * A
      rw [mul_sub, sub_mul, hpA, one_mul, mul_one]

private lemma good_double {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε)
    {ι : Type} [Fintype ι] (h : Good M T s ι) : Good M T s (Fin 2 × ι) := by
  classical
  intro J _ c x ξ η ε hc hε hx hb
  set W : ℝ := ∑ a, ∑ i, ∑ j, ‖T‖ * (‖η a i‖ + ‖ξ a j‖) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  set ε1 : ℝ := ε / (2 * (W + 1)) with hε1
  have hε1pos : 0 < ε1 := by positivity
  have hWε : W * ε1 ≤ ε / 2 := by
    have : W * ε1 = (ε / 2) * (W / (W + 1)) := by rw [hε1]; field_simp
    rw [this]
    have h2 : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  let F : Finset (K →L[ℂ] K) :=
    (Finset.univ.image fun q : J × (Fin 2 × ι) × (Fin 2 × ι) => x q.1 q.2.1 q.2.2) ∪
    (Finset.univ.image fun q : J × (Fin 2 × ι) × (Fin 2 × ι) => star (x q.1 q.2.1 q.2.2))
  let V : Finset K := (Finset.univ.image fun q : J × (Fin 2 × ι) => ξ q.1 q.2) ∪
    (Finset.univ.image fun q : J × (Fin 2 × ι) => η q.1 q.2)
  obtain ⟨p, v, hp, hv, hP, h1, h2, h3⟩ := hG F (by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact hx _ _ _
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact star_mem (hx _ _ _)) V ε1 hε1pos
  obtain ⟨e, U, he, he0, heM, hUM, hU1, hU2, hUc⟩ := exists_mu M hp hv hP h1 h2
  obtain ⟨S, hS1, hS2, hS3⟩ := h (J × Fin 2 × Fin 4) c
    (fun q i j => U q.2.2 * cmp e (x q.1) q.2.1 i j * star (U q.2.2))
    (fun q j => U q.2.2 (cv e (ξ q.1) q.2.1 j)) (fun q j => U q.2.2 (cv e (η q.1) q.2.1 j))
    (ε / 4) hc (by positivity)
    (by
      intro q i j
      refine mul_mem (mul_mem (hUM _) ?_) (star_mem (hUM _))
      exact sum_mem fun a _ => sum_mem fun b _ =>
        mul_mem (mul_mem (heM _ _) (hx _ _ _)) (heM _ _))
    (by
      intro q ζ θ
      have h4 := cmp_bdd he (hb q.1) q.2.1 (fun i => star (U q.2.2) (ζ i))
        (fun i => star (U q.2.2) (θ i))
      have h5 : ∀ w, ‖star (U q.2.2) w‖ = ‖w‖ :=
        isometry_of_star_mul (by rw [star_star]; exact hU2 _)
      have h6 : ∀ ζ : ι → K, Nm (fun i => star (U q.2.2) (ζ i)) = Nm ζ := by
        intro ζ; unfold Nm; simp only [h5]
      rw [h6, h6] at h4
      refine le_trans (le_of_eq ?_) h4
      congr 1
      unfold QF
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rfl)
  set S' : K →L[ℂ] K := (4 : ℂ)⁻¹ • ∑ g, star (U g) * S * U g with hS'
  have hn4 : ‖(4 : ℂ)⁻¹‖ = (4 : ℝ)⁻¹ := by norm_num
  have hUn : ∀ g, ‖U g‖ ≤ 1 := fun g => norm_le_one_of_star_mul (hU1 g)
  have hUn' : ∀ g, ‖star (U g)‖ ≤ 1 := fun g => by rw [norm_star]; exact hUn g
  have hconj : ∀ (A : K →L[ℂ] K) g, ‖star (U g) * A * U g‖ ≤ ‖A‖ := by
    intro A g
    calc _ ≤ ‖star (U g)‖ * ‖A‖ * ‖U g‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := by
          apply mul_le_mul _ (hUn g) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (hUn' g) (norm_nonneg _)
      _ = ‖A‖ := by ring
  have hS'n : ‖S'‖ ≤ ‖T‖ := by
    rw [hS', norm_smul, hn4]
    have : ‖∑ g, star (U g) * S * U g‖ ≤ ∑ _g : Fin 4, ‖T‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hconj S g).trans hS1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hS'c : ∀ a b, S' * e a b = e a b * S' := by
    intro a b
    rw [hS', smul_mul_assoc, mul_smul_comm, hUc]
  refine ⟨S', hS'n, ?_, ?_⟩
  · intro R hR hR1 hR2
    have h4 : star R * T * R - S' = (4 : ℂ)⁻¹ • ∑ g, star (U g) *
        (star (R * star (U g)) * T * (R * star (U g)) - S) * U g := by
      have h5 : ∀ g, star (U g) * (star (R * star (U g)) * T * (R * star (U g)) - S) * U g =
          star R * T * R - star (U g) * S * U g := by
        intro g
        rw [star_mul, star_star, mul_sub, sub_mul]
        congr 1
        have : star (U g) * (U g * star R * T * (R * star (U g))) * U g =
            (star (U g) * U g) * (star R * T * R) * (star (U g) * U g) := by
          simp only [mul_assoc]
        rw [this, hU1, one_mul, mul_one]
      simp only [h5, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [smul_sub, hS', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    rw [h4, norm_smul, hn4]
    have h6 : ‖∑ g, star (U g) * (star (R * star (U g)) * T * (R * star (U g)) - S) * U g‖ ≤
        ∑ _g : Fin 4, s := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hconj _ g).trans ?_)
      apply hS2 _ (mul_mem hR (star_mem (hUM g)))
      · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star R), hR1, one_mul, hU2]
      · rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (U g)), hU1, one_mul, hR2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    linarith
  · intro a
    
    have hk : ∀ k, ‖QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a)‖ ≤
        s * c * (Nm (cv e (ξ a) k) + Nm (cv e (η a) k)) / 2 + ε / 4 := by
      intro k
      rw [← cmp_comm he (x a) k S' hS'c]
      have h4 : QF (fun i j => S' * cmp e (x a) k i j - cmp e (x a) k i j * S')
          (cv e (ξ a) k) (cv e (η a) k) = (4 : ℂ)⁻¹ * ∑ g,
          QF (fun i j => S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j)) := by
        have h44 : (starRingEnd ℂ) (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
        unfold QF
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        generalize cmp e (x a) k i j = X
        have h5 : ∀ g, ⟪(S * (U g * X * star (U g)) - U g * X * star (U g) * S)
            (U g (cv e (ξ a) k j)), U g (cv e (η a) k i)⟫_ℂ =
            ⟪(star (U g) * S * U g * X - X * (star (U g) * S * U g)) (cv e (ξ a) k j),
              cv e (η a) k i⟫_ℂ := by
          intro g
          rw [← inner_star_left, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply]
          congr 2
          have e1 : star (U g) * (S * (U g * X * star (U g)) - U g * X * star (U g) * S) * U g =
              star (U g) * S * U g * X * (star (U g) * U g) -
                (star (U g) * U g) * X * (star (U g) * S * U g) := by
            simp only [sub_mul, mul_sub, mul_assoc]
          rw [e1, hU1, mul_one, one_mul]
        simp only [h5]
        rw [← Finset.mul_sum, ← sum_inner, ← ContinuousLinearMap.sum_apply,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hS', smul_mul_assoc,
          mul_smul_comm, ← smul_sub, ContinuousLinearMap.smul_apply, inner_smul_left, h44]
      rw [h4, norm_mul, hn4]
      have hnU : ∀ g (ζ : ι → K), Nm (fun j => U g (ζ j)) = Nm ζ := by
        intro g ζ; unfold Nm; simp only [isometry_of_star_mul (hU1 g)]
      have h6 : ∀ g, ‖QF (fun i j => S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j))‖ ≤
          s * c * (Nm (cv e (ξ a) k) + Nm (cv e (η a) k)) / 2 + ε / 4 := by
        intro g
        have := hS3 (a, k, g)
        simp only [] at this
        rw [hnU g, hnU g] at this
        exact this
      have h7 := (norm_sum_le Finset.univ (fun g => QF (fun i j =>
            S * (U g * cmp e (x a) k i j * star (U g)) -
            (U g * cmp e (x a) k i j * star (U g)) * S)
            (fun j => U g (cv e (ξ a) k j)) (fun j => U g (cv e (η a) k j)))).trans
              (Finset.sum_le_sum fun g _ => h6 g)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
      push_cast at h7
      linarith
    
    have hcross : ‖QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
        ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a)‖ ≤
        ε / 2 := by
      have h4 : QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
          ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a) =
          ∑ q, ∑ r, (⟪(S' * x a q r - x a q r * S') (ξ a r), η a q⟫_ℂ -
            ∑ k, ⟪(e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a r), η a q⟫_ℂ) := by
        unfold QF
        simp only [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      rw [h4]
      have h5 : ∀ q r, ‖⟪(S' * x a q r - x a q r * S') (ξ a r), η a q⟫_ℂ -
            ∑ k, ⟪(e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a r), η a q⟫_ℂ‖ ≤
          ‖T‖ * (‖η a q‖ + ‖ξ a r‖) * ε1 := by
        intro q r
        refine (cross_le he S' (x a q r) (hS'c 0 0) (ξ a r) (η a q)).trans ?_
        rw [he0]
        have h6 := (h3 (x a q r) (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(a, q, r), Finset.mem_univ _, rfl⟩)) (ξ a r)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, r), Finset.mem_univ _, rfl⟩))).le
        have h7 := (h3 (star (x a q r)) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(a, q, r), Finset.mem_univ _, rfl⟩)) (η a q)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, q), Finset.mem_univ _, rfl⟩))).le
        calc _ ≤ ‖T‖ * (ε1 * ‖η a q‖ + ‖ξ a r‖ * ε1) := by
              apply mul_le_mul hS'n _ (by positivity) (norm_nonneg _)
              exact add_le_add (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left h7 (norm_nonneg _))
          _ = _ := by ring
      calc _ ≤ ∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖) * ε1 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => h5 q r))
        _ = (∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖)) * ε1 := by simp only [Finset.sum_mul]
        _ ≤ W * ε1 := by
            apply mul_le_mul_of_nonneg_right _ hε1pos.le
            exact Finset.single_le_sum (f := fun a => ∑ q, ∑ r, ‖T‖ * (‖η a q‖ + ‖ξ a r‖))
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.mem_univ a)
        _ ≤ ε / 2 := hWε
    have h8 := norm_add_le (QF (fun q r => S' * x a q r - x a q r * S') (ξ a) (η a) -
        ∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))
        (∑ k, QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))
    rw [sub_add_cancel] at h8
    have h9 := (norm_sum_le Finset.univ (fun k =>
      QF (fun q r => e k k * (S' * x a q r - x a q r * S') * e k k) (ξ a) (η a))).trans
        ((Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq (Fin.sum_univ_two _)))
    have hNξ := cv_norm he (ξ a)
    have hNη := cv_norm he (η a)
    rw [Fin.sum_univ_two] at hNξ hNη
    rw [← hNξ, ← hNη]
    refine h8.trans ((add_le_add hcross h9).trans (le_of_eq (by ring)))

private lemma good_fin {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖)
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) (n : ℕ) : Good M T s (Fin n) := by
  have key : ∀ n : ℕ, Good M T s (Fin (n + 1)) := by
    intro n
    induction n with
    | zero => exact good_base M T hs0 hs
    | succ n ih =>
      have h1 := good_double hG ih
      have e : Fin 2 × Fin (n + 1) ≃ Fin (n + 1 + 1) ⊕ Fin n :=
        Fintype.equivOfCardEq (by simp; ring)
      exact good_sum (good_equiv e h1)
  have e : Fin (n + 1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm
  exact good_sum (good_equiv e (key n))

omit [CompleteSpace K] in
private lemma QF_scale {ι : Type} [Fintype ι] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {x : ι → ι → K →L[ℂ] K} (hx : BddM c x) (ξ ξ' η : ι → K) (h : ∀ i, ‖ξ' i‖ ≤ s * ‖ξ i‖) :
    ‖QF x ξ' η‖ ≤ s * c * (Nm ξ + Nm η) / 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ i, ξ' i = 0 := fun i => norm_le_zero_iff.mp (by simpa using h i)
    simp [QF, this]
  · have h1 := hx (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) η
    have h2 : QF x (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) η = ((s⁻¹ : ℝ) : ℂ) * QF x ξ' η := by
      simp only [QF, map_smul, inner_smul_left, Complex.conj_ofReal, Finset.mul_sum]
    have h3 : Nm (fun i => ((s⁻¹ : ℝ) : ℂ) • ξ' i) ≤ Nm ξ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : s⁻¹ * ‖ξ' i‖ ≤ ‖ξ i‖ := by rw [inv_mul_le_iff₀ hpos]; exact h i
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hpos] at h1
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (Nm η)) (mul_nonneg hs hc)
    linarith

omit [CompleteSpace K] in
private lemma QF_scale' {ι : Type} [Fintype ι] {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {x : ι → ι → K →L[ℂ] K} (hx : BddM c x) (ξ η η' : ι → K) (h : ∀ i, ‖η' i‖ ≤ s * ‖η i‖) :
    ‖QF x ξ η'‖ ≤ s * c * (Nm ξ + Nm η) / 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ i, η' i = 0 := fun i => norm_le_zero_iff.mp (by simpa using h i)
    simp [QF, this]
  · have h1 := hx ξ (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i)
    have h2 : QF x ξ (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i) = ((s⁻¹ : ℝ) : ℂ) * QF x ξ η' := by
      simp only [QF, inner_smul_right, Finset.mul_sum]
    have h3 : Nm (fun i => ((s⁻¹ : ℝ) : ℂ) • η' i) ≤ Nm η := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : s⁻¹ * ‖η' i‖ ≤ ‖η i‖ := by rw [inv_mul_le_iff₀ hpos]; exact h i
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hpos] at h1
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h3 (Nm ξ)) (mul_nonneg hs hc)
    linarith

private lemma amp_of_gamma {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ s * ‖Y‖)
    (hG : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε)
    (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤ 3 * s * ‖Q‖ := by
  have hNw : ∀ w : PiLp 2 (fun _ : Fin n => K), Nm (fun i => w i) = ‖w‖ ^ 2 := fun w =>
    (PiLp.norm_sq_eq_of_L2 _ w).symm
  have hQQ : ∀ w z : PiLp 2 (fun _ : Fin n => K),
      QF (fun i j => X i j) (fun i => w i) (fun i => z i) = ⟪Q w, z⟫_ℂ := by
    intro w z
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ, sum_inner]
  have hb : BddM ‖Q‖ (fun i j => X i j) := by
    intro ξ η
    have h1 := hQQ (WithLp.toLp 2 ξ) (WithLp.toLp 2 η)
    have h2 := hNw (WithLp.toLp 2 ξ)
    have h3 := hNw (WithLp.toLp 2 η)
    change QF (fun i j => X i j) ξ η = _ at h1
    change Nm ξ = _ at h2
    change Nm η = _ at h3
    rw [h1, h2, h3]
    have h4 : ‖⟪Q (WithLp.toLp 2 ξ), WithLp.toLp 2 η⟫_ℂ‖ ≤
        ‖Q‖ * ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 η‖ :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _))
    nlinarith [mul_nonneg (norm_nonneg Q)
      (sq_nonneg (‖WithLp.toLp 2 ξ‖ - ‖WithLp.toLp 2 η‖))]
  apply op_le_of_amgm _ (by positivity)
  intro w z
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨S, -, hS2, hS3⟩ := good_fin hs0 hs hG n Unit ‖Q‖ (fun _ i j => X i j)
    (fun _ i => w i) (fun _ i => z i) ε (norm_nonneg _) hε (fun _ i j => hX i j) (fun _ => hb)
  have hR : ‖T - S‖ ≤ s := by
    have := hS2 1 (one_mem M) (by simp) (by simp)
    simpa using this
  have h1 := hS3 ()
  have h2 := QF_scale' (norm_nonneg _) hs0 hb (fun i => w i) (fun i => z i)
    (fun i => star (T - S) (z i)) (fun i => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by rwa [norm_star]) (norm_nonneg _)))
  have h3 := QF_scale (norm_nonneg _) hs0 hb (fun i => w i) (fun i => (T - S) (w i))
    (fun i => z i) (fun i => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
  have h4 : ⟪(D * Q - Q * D) w, z⟫_ℂ =
      QF (fun i j => S * X i j - X i j * S) (fun i => w i) (fun i => z i) +
      (QF (fun i j => X i j) (fun i => w i) (fun i => star (T - S) (z i)) -
       QF (fun i j => X i j) (fun i => (T - S) (w i)) (fun i => z i)) := by
    rw [PiLp.inner_apply]
    unfold QF
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : (D * Q - Q * D) w i = ∑ j, (T * X i j - X i j * T) (w j) := by
      change D (Q w) i - Q (D w) i = _
      rw [hD, hQ, hQ, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hD]; rfl
    rw [h5, sum_inner, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_sub_left, ← inner_add_left]
    congr 1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub]
    abel
  rw [h4]
  rw [hNw, hNw] at h1 h2 h3
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans
    (add_le_add h2 h3))).trans (le_of_eq (by ring)))

end Gam

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H3

open scoped InnerProductSpace in
private theorem OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ ≤ B := by
    calc ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T) Q_big hQ_M
            (OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.diagOp n T‖ := by ring
  linarith

theorem DiffuseTransfer.step3 : DiffuseTransfer.Claim3 := by
  refine ⟨3, by norm_num, ?_⟩
  intro K _ _ _ _ M hVNA _hFac _hDiffuse _hFin hGamma T _hT_sa
  have h0 := OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.commSeminorm_nonneg (M : Set (K →L[ℂ] K)) T
  apply OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.dist_of_amp K M hVNA T (3 * OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.commSeminorm (M : Set (K →L[ℂ] K)) T)
    (mul_nonneg (by norm_num) h0)
  intro n X D Q hX hD hQ
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.amp_of_gamma h0 (fun Y hY => OMA.P_mo_478297_R1_H2_R1_H4_R1_H3.norm_comm_le_commSeminorm_mul hY) hGamma n X D Q hX hD hQ

end
namespace CornerMethod

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

private def Claim1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) →
    e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∀ a ∈ A, ∀ b ∈ A, ‖⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ‖ ≤ c * ε * ‖a Ω‖ * ‖b Ω‖

private def Claim2 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    ∀ (T : K →L[ℂ] K) (δ : ℝ), 0 ≤ δ → (∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (B Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
      (∀ i j, X i j ∈ M) → (∀ w i, B w i = T (w i)) → (∀ w i, Q w i = ∑ j, X i j (w j)) →
    ∀ (w z : PiLp 2 (fun _ : Fin n => K)) (ε : ℝ), 0 < ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (P R : StarSubalgebra ℂ (E →L[ℂ] E))
      (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E) (m : ℕ) (S s : E →L[ℂ] E),
      ‖Ω‖ = 1 ∧ (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧ R ≤ P ∧
      Monotone F ∧ (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
      Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R ∧
      (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
      (∀ x ∈ R, S * x = x * S) ∧ 1 ≤ m ∧
      (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
        ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ 3 * δ * ‖x‖) ∧
      s ∈ P ∧ star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤
        ‖⟪(S * s - s * S) ξ, η⟫_ℂ‖ + 2 * δ * (‖Q‖ * ‖w‖) * ‖z‖ + ε

private def Claim3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] (P R : StarSubalgebra ℂ (E →L[ℂ] E))
  (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (m : ℕ) (δ : ℝ) (S : E →L[ℂ] E),
  ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} →
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P → R ≤ P →
  Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
  Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R →
  (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) →
  (∀ x ∈ R, S * x = x * S) → 1 ≤ m → 0 ≤ δ →
  (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
   ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ δ * ‖x‖) →
  ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : CompleteSpace E')
   (L D A : StarSubalgebra ℂ (E' →L[ℂ] E')) (F' : ℕ → StarSubalgebra ℂ (E' →L[ℂ] E'))
   (G e : E' →L[ℂ] E') (V : E →ₗᵢ[ℂ] E') (π : P →⋆ₐ[ℂ] A),
   (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
   Dense {ξ : E' | ∃ x ∈ L, ξ = x (V Ω)} ∧
   Set.centralizer (Set.centralizer ((D : Set (E' →L[ℂ] E')) ∪ A)) = L ∧
   Monotone F' ∧ (∀ j, ∃ k, j ≤ k ∧ Nonempty (F' j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
   Set.centralizer (Set.centralizer (⋃ j, (F' j : Set (E' →L[ℂ] E')))) = D ∧
   Set.centralizer (Set.centralizer (A : Set (E' →L[ℂ] E'))) = A ∧
   (∀ l : List (Bool × (E' →L[ℂ] E')), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
    (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 (V Ω), V Ω⟫_ℂ = 0) →
    ⟪(l.map Prod.snd).prod (V Ω), V Ω⟫_ℂ = 0) ∧
   (∀ x ∈ D, G * x = x * G) ∧ e ∈ D ∧ IsStarProjection e ∧
   ⟪e (V Ω), V Ω⟫_ℂ = 1 / ((2 * m : ℕ) : ℂ) ∧
   (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
   (∀ x ξ, (π x).1 (V ξ) = V (x.1 ξ)) ∧
   ∀ ξ η, ⟪G (V ξ), V η⟫_ℂ = ⟪S ξ, η⟫_ℂ

section Helpers

noncomputable section

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl

end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

end SecC

end

open scoped InnerProductSpace in
private theorem dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ ≤ B := by
    calc ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (diagOp n T) Q_big hQ_M
            (diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖ := by ring
  linarith

end Helpers

private lemma symmetry_bound (h1 : Claim1) (h3 : Claim3) : ∃ c : ℝ, 0 < c ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (P R : StarSubalgebra ℂ (E →L[ℂ] E))
    (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (m : ℕ) (δ : ℝ) (S s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} →
    Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P → R ≤ P →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R →
    (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) →
    (∀ x ∈ R, S * x = x * S) → 1 ≤ m → 0 ≤ δ →
    (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
      ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ δ * ‖x‖) →
    s ∈ P → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∀ ξ η : E, ‖⟪(S * s - s * S) ξ, η⟫_ℂ‖ ≤ c * δ * ‖ξ‖ * ‖η‖ := by
  unfold Claim3 at h3
  obtain ⟨c, hc, h1⟩ := h1
  refine ⟨c, hc, ?_⟩
  intro E _ _ _ _ P R F Ω m δ S s hΩ htr hcyc hP hRP hF hFm hR hirr hS hm hδ hcor hsP hsa hs2 hs0
  have h4 := h3 E P R F Ω m δ S hΩ htr hcyc hP hRP hF hFm hR hirr hS hm hδ hcor
  obtain ⟨E', i1, i2, i3, L, D, A, F', G, e, V, π, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11,
    k12, k13, k14, k17⟩ := h4
  set t : E' →L[ℂ] E' := (π ⟨s, hsP⟩).1 with ht
  have hVs : ∀ ξ, t (V ξ) = V (s ξ) := fun ξ => k14 ⟨s, hsP⟩ ξ
  have hπsa : star t = t := by
    have h : star (π ⟨s, hsP⟩) = π ⟨s, hsP⟩ := by
      rw [← map_star]; exact congrArg π (Subtype.ext hsa)
    exact congrArg Subtype.val h
  have hπs2 : t * t = 1 := by
    have h : π ⟨s, hsP⟩ * π ⟨s, hsP⟩ = 1 := by
      rw [← map_mul, ← map_one π]; exact congrArg π (Subtype.ext hs2)
    exact congrArg Subtype.val h
  have key : ∀ x ∈ P, ∀ y ∈ P,
      ‖⟪(S * s - s * S) (x Ω), y Ω⟫_ℂ‖ ≤ c * δ * ‖x Ω‖ * ‖y Ω‖ := by
    intro x hx y hy
    have h := h1 E' L D A F' (V Ω) (2 * m) δ G e t (by rw [V.norm_map, hΩ]) k1 k2 k3 k4 k5
      k6 k7 k8 (by omega) hδ k9 k10 k11 k12 k13 (π ⟨s, hsP⟩).2 hπsa hπs2
      (by rw [hVs, V.inner_map_map, hs0]) (π ⟨x, hx⟩).1 (π ⟨x, hx⟩).2 (π ⟨y, hy⟩).1 (π ⟨y, hy⟩).2
    rw [k14 ⟨x, hx⟩, k14 ⟨y, hy⟩, V.norm_map, V.norm_map] at h
    have he : ⟪(G * t - t * G) (V (x Ω)), V (y Ω)⟫_ℂ =
        ⟪(S * s - s * S) (x Ω), y Ω⟫_ℂ := by
      change ⟪G (t (V (x Ω))) - t (G (V (x Ω))), V (y Ω)⟫_ℂ =
        ⟪S (s (x Ω)) - s (S (x Ω)), y Ω⟫_ℂ
      have e1 : ⟪t (G (V (x Ω))), V (y Ω)⟫_ℂ = ⟪G (V (x Ω)), t (V (y Ω))⟫_ℂ := by
        conv_lhs => rw [← hπsa, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have e2 : ⟪s (S (x Ω)), y Ω⟫_ℂ = ⟪S (x Ω), s (y Ω)⟫_ℂ := by
        conv_lhs => rw [← hsa, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      rw [inner_sub_left, inner_sub_left, e1, e2, hVs, hVs, k17, k17]
    rwa [he] at h
  intro ξ η
  have hcl : IsClosed {p : E × E | ‖⟪(S * s - s * S) p.1, p.2⟫_ℂ‖ ≤ c * δ * ‖p.1‖ * ‖p.2‖} := by
    apply isClosed_le
    · exact (((S * s - s * S).continuous.comp continuous_fst).inner continuous_snd).norm
    · fun_prop
  have hd := hcyc.prod hcyc
  have hsub : ({ξ : E | ∃ x ∈ P, ξ = x Ω} ×ˢ {ξ : E | ∃ x ∈ P, ξ = x Ω}) ⊆
      {p : E × E | ‖⟪(S * s - s * S) p.1, p.2⟫_ℂ‖ ≤ c * δ * ‖p.1‖ * ‖p.2‖} := by
    rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact key x hx y hy
  exact (hcl.closure_subset_iff.mpr hsub) (hd (ξ, η))

theorem combine : Claim1 → Claim2 → Claim3 → DiffuseTransfer.Claim4 := by
  intro h1 h2 h3
  obtain ⟨c, hc, hsym⟩ := symmetry_bound h1 h3
  unfold Claim2 at h2
  refine ⟨3 * c + 2, by positivity, ?_⟩
  intro K _ _ _ _ M hVNA hFac hDiff hFin _ hCyc _ T _
  have hnt : Nontrivial K := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hCyc ⟨0, fun x => subset_closure ⟨1, Subsingleton.elim _ _⟩⟩
  have hδ := commSeminorm_nonneg (M : Set (K →L[ℂ] K)) T
  change _ ≤ (3 * c + 2) * commSeminorm (M : Set (K →L[ℂ] K)) T
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T with hδdef
  apply dist_of_amp K M hVNA T ((3 * c + 2) * δ) (by positivity)
  intro n X B Q hX hB hQ
  have hform : ∀ w z, ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤ (3 * c + 2) * δ * ‖Q‖ * ‖w‖ * ‖z‖ := by
    intro w z
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨E, i1, i2, i3, i4, P, R, F, Ω, ξ, η, m, S, s, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10,
      k11, k12, k13, k14, k15, k16, k17, k18, k19⟩ :=
      h2 K M hVNA hFac hDiff hFin T δ hδ (fun Y hY => norm_comm_le_commSeminorm_mul hY)
        n X B Q hX hB hQ w z ε hε
    have hb := hsym E P R F Ω m (3 * δ) S s k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 (by positivity)
      k12 k13 k14 k15 k16 ξ η
    have hb2 : c * (3 * δ) * ‖ξ‖ * ‖η‖ ≤ c * (3 * δ) * (‖Q‖ * ‖w‖) * ‖z‖ := by gcongr
    calc _ ≤ _ := k19
      _ ≤ c * (3 * δ) * (‖Q‖ * ‖w‖) * ‖z‖ + 2 * δ * (‖Q‖ * ‖w‖) * ‖z‖ + ε := by
          gcongr; exact hb.trans hb2
      _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h := hform w ((B * Q - Q * B) w)
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖(B * Q - Q * B) w‖ ^ 2 ≤
      (3 * c + 2) * δ * ‖Q‖ * ‖w‖ * ‖(B * Q - Q * B) w‖ := by
    simpa using h
  rcases (norm_nonneg ((B * Q - Q * B) w)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [sq] at h'
    exact le_of_mul_le_mul_right h' h0

end CornerMethod

namespace OMA.R_mo_478297_R2_H3_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) →
    e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∀ a ∈ A, ∀ b ∈ A, ‖⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ‖ ≤ c * ε * ‖a Ω‖ * ‖b Ω‖

def H2 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    ∀ (T : K →L[ℂ] K) (δ : ℝ), 0 ≤ δ → (∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (B Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
      (∀ i j, X i j ∈ M) → (∀ w i, B w i = T (w i)) → (∀ w i, Q w i = ∑ j, X i j (w j)) →
    ∀ (w z : PiLp 2 (fun _ : Fin n => K)) (ε : ℝ), 0 < ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (P R : StarSubalgebra ℂ (E →L[ℂ] E))
      (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E) (m : ℕ) (S s : E →L[ℂ] E),
      ‖Ω‖ = 1 ∧ (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧ R ≤ P ∧
      Monotone F ∧ (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
      Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R ∧
      (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
      (∀ x ∈ R, S * x = x * S) ∧ 1 ≤ m ∧
      (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
        ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ 3 * δ * ‖x‖) ∧
      s ∈ P ∧ star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤
        ‖⟪(S * s - s * S) ξ, η⟫_ℂ‖ + 2 * δ * (‖Q‖ * ‖w‖) * ‖z‖ + ε

def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] (P R : StarSubalgebra ℂ (E →L[ℂ] E))
  (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (m : ℕ) (δ : ℝ) (S : E →L[ℂ] E),
  ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} →
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P → R ≤ P →
  Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
  Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R →
  (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) →
  (∀ x ∈ R, S * x = x * S) → 1 ≤ m → 0 ≤ δ →
  (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
   ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ δ * ‖x‖) →
  ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : CompleteSpace E')
   (L D A : StarSubalgebra ℂ (E' →L[ℂ] E')) (F' : ℕ → StarSubalgebra ℂ (E' →L[ℂ] E'))
   (G e : E' →L[ℂ] E') (V : E →ₗᵢ[ℂ] E') (π : P →⋆ₐ[ℂ] A),
   (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
   Dense {ξ : E' | ∃ x ∈ L, ξ = x (V Ω)} ∧
   Set.centralizer (Set.centralizer ((D : Set (E' →L[ℂ] E')) ∪ A)) = L ∧
   Monotone F' ∧ (∀ j, ∃ k, j ≤ k ∧ Nonempty (F' j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
   Set.centralizer (Set.centralizer (⋃ j, (F' j : Set (E' →L[ℂ] E')))) = D ∧
   Set.centralizer (Set.centralizer (A : Set (E' →L[ℂ] E'))) = A ∧
   (∀ l : List (Bool × (E' →L[ℂ] E')), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
    (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 (V Ω), V Ω⟫_ℂ = 0) →
    ⟪(l.map Prod.snd).prod (V Ω), V Ω⟫_ℂ = 0) ∧
   (∀ x ∈ D, G * x = x * G) ∧ e ∈ D ∧ IsStarProjection e ∧
   ⟪e (V Ω), V Ω⟫_ℂ = 1 / ((2 * m : ℕ) : ℂ) ∧
   (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
   (∀ x ξ, (π x).1 (V ξ) = V (x.1 ξ)) ∧
   ∀ ξ η, ⟪G (V ξ), V η⟫_ℂ = ⟪S ξ, η⟫_ℂ

theorem main : H1 → H2 → H3 → OMA.R_mo_478297_R2.H3 := by
  intro corner model transfer
  exact DiffuseTransfer.combine DiffuseTransfer.step1 DiffuseTransfer.step2 DiffuseTransfer.step3
    (CornerMethod.combine corner model transfer)

end OMA.R_mo_478297_R2_H3_R1
