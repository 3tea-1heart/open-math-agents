import OMAStatements.S_mo_63073_c2

-- Credit: @leoderuelle

open OMA.S_mo_63073_c2 MeasureTheory Metric
open scoped ContDiff

private lemma entry_le {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) : A i j ≤ ‖A‖ :=
  (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
    (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

private lemma pay_le {n : ℕ} (P Q : Fin n → Fin n → ℝ) (c : ℝ) (h : ∀ i j, P i j ≤ Q i j + c)
    (x y : stdSimplex ℝ (Fin n)) :
    ∑ i, ∑ j, x.1 i * P i j * y.1 j ≤ (∑ i, ∑ j, x.1 i * Q i j * y.1 j) + c := by
  calc ∑ i, ∑ j, x.1 i * P i j * y.1 j
      ≤ ∑ i, ∑ j, x.1 i * (Q i j + c) * y.1 j := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by nlinarith [mul_nonneg (x.2.1 i) (y.2.1 j), h i j]
    _ = (∑ i, ∑ j, x.1 i * Q i j * y.1 j) + c := by
        simp only [mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        calc ∑ i, ∑ j, x.1 i * c * y.1 j = ∑ i, x.1 i * c * ∑ j, y.1 j := by simp [Finset.mul_sum]
          _ = c := by simp [y.2.2, ← Finset.sum_mul, x.2.2]

private lemma val_le {n : ℕ} (hn : 1 ≤ n) (P Q : Fin n → Fin n → ℝ) (c : ℝ)
    (h : ∀ i j, P i j ≤ Q i j + c) : value P ≤ value Q + c := by
  have : Nonempty (stdSimplex ℝ (Fin n)) :=
    ⟨⟨Pi.single ⟨0, by omega⟩ 1, fun j ↦ by by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj], by simp⟩⟩
  have hb (A : Fin n → Fin n → ℝ) (x : stdSimplex ℝ (Fin n)) :
      BddBelow (Set.range fun y : stdSimplex ℝ (Fin n) ↦ ∑ i, ∑ j, x.1 i * A i j * y.1 j) :=
    ⟨-‖A‖, by
      rintro _ ⟨y, rfl⟩
      have h0 := pay_le 0 A ‖A‖ (fun i j ↦ by
        have := entry_le (-A) i j; rw [norm_neg] at this; simp at this ⊢; linarith) x y
      simp at h0; linarith⟩
  have hB : BddAbove (Set.range fun x : stdSimplex ℝ (Fin n) ↦
      ⨅ y : stdSimplex ℝ (Fin n), ∑ i, ∑ j, x.1 i * Q i j * y.1 j) :=
    ⟨‖Q‖, by
      rintro _ ⟨x, rfl⟩
      refine ciInf_le_of_le (hb Q x) (Classical.arbitrary _) ?_
      have h0 := pay_le Q 0 ‖Q‖ (fun i j ↦ by simpa using entry_le Q i j) x (Classical.arbitrary _)
      simp at h0; linarith⟩
  refine ciSup_le fun x ↦ ?_
  have h1 : (⨅ y : stdSimplex ℝ (Fin n), ∑ i, ∑ j, x.1 i * P i j * y.1 j) ≤
      (⨅ y : stdSimplex ℝ (Fin n), ∑ i, ∑ j, x.1 i * Q i j * y.1 j) + c :=
    sub_le_iff_le_add.mp (le_ciInf fun y ↦ by linarith [ciInf_le (hb P x) y, pay_le P Q c h x y])
  have h2 : (⨅ y : stdSimplex ℝ (Fin n), ∑ i, ∑ j, x.1 i * Q i j * y.1 j) ≤ value Q :=
    le_ciSup hB x
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_63073_c2.main := by
  intro n hn ε hε
  have hm : Monotone (value (n := n)) := fun P Q h ↦ by
    linarith [val_le hn P Q 0 fun i j ↦ by simpa using h i j]
  have hl : LipschitzWith 1 (value (n := n)) := LipschitzWith.of_dist_le_mul fun P Q ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    have h1 := val_le hn P Q ‖P - Q‖ fun i j ↦ by have := entry_le (P - Q) i j; simp at this; linarith
    have h2 := val_le hn Q P ‖Q - P‖ fun i j ↦ by have := entry_le (Q - P) i j; simp at this; linarith
    rw [norm_sub_rev] at h2; exact ⟨by linarith, by linarith⟩
  have hloc : LocallyIntegrable (value (n := n)) volume := hl.continuous.locallyIntegrable
  set φ : ContDiffBump (0 : Fin n → Fin n → ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let F := convolution (φ.normed volume) (value (n := n)) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc
  have hFd (P) : dist (F P) (value P) ≤ ε / 2 :=
    φ.dist_normed_convolution_le hloc.aestronglyMeasurable fun Q hQ ↦
      (by simpa using hl.dist_le_mul Q P : dist (value Q) (value P) ≤ dist Q P).trans (mem_ball.mp hQ).le
  have hFm : Monotone F := fun P₁ P₂ hP ↦
    have hi (P) : Integrable (fun Q ↦ φ.normed volume Q * value (P - Q)) volume :=
      (φ.continuous_normed.mul (hl.continuous.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
    integral_mono (hi P₁) (hi P₂) fun Q ↦
      mul_le_mul_of_nonneg_left (hm (sub_le_sub_right hP Q)) (φ.nonneg_normed Q)
  refine ⟨fun P ↦ F P - ε / 2, fun P ↦ F P + ε / 2, hFs.sub contDiff_const, hFs.add contDiff_const,
    fun _ _ h ↦ by linarith [hFm h], fun _ _ h ↦ by linarith [hFm h], fun P ↦ ?_⟩
  have := hFd P; rw [Real.dist_eq, abs_le] at this
  exact ⟨by linarith, by linarith, by linarith⟩
