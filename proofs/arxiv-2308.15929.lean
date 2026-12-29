import OMAStatements.S_arxiv_2308_15929
import Mathlib

/-! Same plan as the previous proof: Hölder in both variables for one direction, a dual weight for the other, and `opMulR A f = (opMulL A (star f)).adjoint`.
The dual weight (`D`) is no longer built by hand. It is the product `u t * v t x` of the extremal functions given by `NNReal.isGreatest_Lp`, applied first
in `x` for each `t` and then in `t`, so no case analysis on vanishing norms is needed. `S` is the identity for the mixed norm of `‖f‖²`. -/

open OMA.S_arxiv_2308_15929 Finset EuclideanSpace ContinuousLinearMap
open Real in
theorem S {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℂ) : mixedNorm (2 * p) (2 * q) f ^ 2 = mixedNorm p q fun t x ↦ ((‖f t x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mixedNorm, Complex.norm_real, norm_pow, norm_norm]
  simp (disch := positivity) only [← rpow_natCast, ← rpow_mul]
  rw [show 1 / (2 * q) * (2 * p) = 1 / q * p by ring, show 1 / (2 * p) * (2 : ℕ) = 1 / p by push_cast; ring]
  push_cast
  rfl

open NNReal in
theorem D {m n : ℕ} {p q P Q : ℝ} (i : p.HolderConjugate P) (j : q.HolderConjugate Q) (g : Fin m → Fin n → ℂ) : ∃ w : Fin m → Fin n → NNReal, mixedNorm P Q (fun t x ↦ ((w t x : ℝ) : ℂ)) ≤ 1 ∧ mixedNorm p q g = ∑ t, ∑ x, ‖g t x‖ * w t x := by
  choose v V e using fun t ↦ (isGreatest_Lp univ (‖g t ·‖₊) j).1
  obtain ⟨u, U, d⟩ := (isGreatest_Lp univ (fun t ↦ (∑ x, ‖g t x‖₊ ^ q) ^ (1 / q)) i).1
  have I := i.symm.pos
  have J := j.symm.pos
  refine ⟨fun t x ↦ u t * v t x, ?_, ?_⟩
  · trans (((∑ t, ((∑ x, (u t * v t x) ^ Q) ^ (1 / Q)) ^ P) ^ (1 / P) : NNReal) : ℝ)
    · simp [mixedNorm]
    norm_cast
    refine rpow_le_one (U.trans' (sum_le_sum fun t _ ↦ ?_)) (by positivity)
    simp only [mul_rpow, ← mul_sum]
    rw [← rpow_mul (u t), mul_one_div_cancel J.ne', rpow_one]
    exact mul_le_of_le_one_right' (rpow_le_one (rpow_le_one (V t) (by positivity)) I.le)
  · trans (((∑ t, ((∑ x, ‖g t x‖₊ ^ q) ^ (1 / q)) ^ p) ^ (1 / p) : NNReal) : ℝ)
    · simp [mixedNorm]
    · rw [← d]
      simp only [← e]
      simp [sum_mul, mul_assoc]
      congr! 2
      ring

open Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_15929.main := by
  intro m n d p q i j A C c
  have i := HolderConjugate.conjExponent i
  have j := HolderConjugate.conjExponent j
  have N {p q} (g : Fin m → Fin n → ℂ) : 0 ≤ mixedNorm p q g := by unfold mixedNorm; positivity
  have O (u v : HSpace d) t x : density A (rankOne u v) t x = A t u x * star (A t v x) := by
    simp [density, rankOne, adjoint_inner_right, inner_single_right, mul_comm]
  have R (f : Fin m → Fin n → ℂ) : opMulR A f = (opMulL A (star f)).adjoint := by
    ext g : 1
    refine ext_inner_right ℂ fun u ↦ ?_
    simp [adjoint_inner_left, opMulR, opMulL, sum_inner, inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    congr! 2
    ring
  refine ⟨⟨fun h f ↦ (opMulL A f).opNorm_le_bound (mul_nonneg (sqrt_nonneg _) (N _)) fun u ↦ le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (sqrt_nonneg _) (N _)) (norm_nonneg _)), fun h γ ↦ ?_⟩, ?_⟩
  · rw [mul_pow, mul_pow, sq_sqrt c, S, mul_right_comm]
    have k : nucNorm (rankOne u u) ≤ ‖u‖ ^ 2 := csInf_le ⟨0, by rintro _ ⟨k, u, v, _, rfl⟩; positivity⟩ ⟨1, fun _ ↦ u, fun _ ↦ u, by simp, by simp [sq]⟩
    refine .trans ?_ (mul_le_mul_of_nonneg_right ((h _).trans (mul_le_mul_of_nonneg_left k c)) (N _))
    refine .trans (le_of_eq ?_) ((sum_le_sum fun t _ ↦ inner_le_Lp_mul_Lq_of_nonneg _ j (by simp) (by simp)).trans (inner_le_Lp_mul_Lq_of_nonneg _ i (fun _ _ ↦ by positivity) fun _ _ ↦ by positivity))
    rw [norm_sq_eq, Fintype.sum_prod_type]
    congr! 2
    simp [O, opMulL]
    ring
  · obtain ⟨w, W, e⟩ := D i j (density A γ)
    let f t x : ℂ := (√(w t x) : ℝ)
    have K : ‖opMulL A f‖ ≤ √C := (h f).trans (mul_le_of_le_one_right (sqrt_nonneg _) ((sq_le_one_iff₀ (N _)).1 (by rw [S]; simpa [f, conjExponent] using W)))
    have L a b : ∑ t, ∑ x, ‖A t a x‖ * ‖A t b x‖ * w t x ≤ C * (‖a‖ * ‖b‖) := by
      have := mul_le_mul ((opMulL A f).le_of_opNorm_le K a) ((opMulL A f).le_of_opNorm_le K b) (norm_nonneg _) (by positivity)
      rw [mul_mul_mul_comm, mul_self_sqrt c, norm_eq, norm_eq] at this
      refine .trans_eq' ((sum_mul_le_sqrt_mul_sqrt _ _ _).trans this) ?_
      rw [Fintype.sum_prod_type]
      congr! 2 with t _ x
      simp [opMulL, f, abs_of_nonneg]
      grind [mul_self_sqrt (NNReal.coe_nonneg (w t x))]
    rw [e, nucNorm, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg c]
    refine le_csInf (.smul_set ⟨_, d, fun l ↦ γ (single l 1), fun l ↦ single l 1, ?_, rfl⟩) ?_
    · ext x : 1
      nth_rw 1 [← (basisFun _ ℂ).sum_repr' x]
      simp [rankOne]
    rintro _ ⟨_, ⟨k, u, v, rfl, rfl⟩, rfl⟩
    simp only [smul_eq_mul, mul_sum]
    refine .trans ?_ (sum_le_sum fun l _ ↦ L (u l) (v l))
    rw [sum_comm (s := (univ : Finset (Fin k)))]
    gcongr with t
    rw [sum_comm (s := (univ : Finset (Fin k)))]
    gcongr with x
    rw [← sum_mul]
    gcongr
    rw [show density A (∑ l, rankOne (u l) (v l)) t x = ∑ l, density A (rankOne (u l) (v l)) t x by simp [density]]
    exact (norm_sum_le _ _).trans_eq (by simp [O])
  · constructor <;> intro h f <;> simpa [R, mixedNorm] using h (star f)
