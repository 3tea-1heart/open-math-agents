import OMAStatements.S_mo_63073_c2

namespace OMA.P_mo_63073_c2
open OMA.S_mo_63073_c2 MeasureTheory
open scoped Convolution

/-- The payoff of a pair of mixed strategies. -/
def pay {n : ℕ} (P : Fin n → Fin n → ℝ) (x y : stdSimplex ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, x.1 i * P i j * y.1 j

lemma sum_weights {n : ℕ} (x y : stdSimplex ℝ (Fin n)) (c : ℝ) :
    ∑ i, ∑ j, x.1 i * c * y.1 j = c := by
  have hx : ∑ i, x.1 i = 1 := x.2.2
  have hy : ∑ j, y.1 j = 1 := y.2.2
  simp_rw [← Finset.mul_sum, hy, mul_one, ← Finset.sum_mul, hx, one_mul]

lemma pay_le {n : ℕ} {P Q : Fin n → Fin n → ℝ} {c : ℝ} (h : ∀ i j, P i j ≤ Q i j + c)
    (x y : stdSimplex ℝ (Fin n)) : pay P x y ≤ pay Q x y + c := by
  have : pay Q x y + c = ∑ i, ∑ j, x.1 i * (Q i j + c) * y.1 j := by
    conv_lhs => rw [← sum_weights x y c]
    unfold pay
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [this]
  unfold pay
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i j) (x.2.1 i)) (y.2.1 j)

lemma abs_pay_le {n : ℕ} (P : Fin n → Fin n → ℝ) (x y : stdSimplex ℝ (Fin n)) :
    -‖P‖ ≤ pay P x y ∧ pay P x y ≤ ‖P‖ := by
  have hP : ∀ i j, |P i j| ≤ ‖P‖ := fun i j =>
    (norm_le_pi_norm (P i) j).trans (norm_le_pi_norm P i)
  have h0 : pay (0 : Fin n → Fin n → ℝ) x y = 0 := by simp [pay]
  constructor
  · have := pay_le (P := 0) (Q := P) (c := ‖P‖)
      (fun i j => by have := (abs_le.1 (hP i j)).1; simp; linarith) x y
    linarith
  · have := pay_le (P := P) (Q := 0) (c := ‖P‖)
      (fun i j => by have := (abs_le.1 (hP i j)).2; simp; linarith) x y
    linarith

lemma value_le {n : ℕ} [Nonempty (stdSimplex ℝ (Fin n))] {P Q : Fin n → Fin n → ℝ} {c : ℝ}
    (h : ∀ i j, P i j ≤ Q i j + c) : value P ≤ value Q + c := by
  have bb : ∀ (R : Fin n → Fin n → ℝ) x, BddBelow (Set.range fun y => pay R x y) :=
    fun R x => ⟨-‖R‖, by rintro _ ⟨y, rfl⟩; exact (abs_pay_le R x y).1⟩
  have ba : BddAbove (Set.range fun x => ⨅ y, pay Q x y) := by
    refine ⟨‖Q‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (ciInf_le (bb Q x) (Classical.arbitrary _)).trans (abs_pay_le Q x _).2
  change (⨆ x, ⨅ y, pay P x y) ≤ (⨆ x, ⨅ y, pay Q x y) + c
  refine ciSup_le fun x => ?_
  have h1 : (⨅ y, pay P x y) - c ≤ ⨅ y, pay Q x y :=
    le_ciInf fun y => by
      have := ciInf_le (bb P x) y
      have := pay_le h x y
      linarith
  have h2 := le_ciSup ba x
  linarith

lemma dist_value_le {n : ℕ} [Nonempty (stdSimplex ℝ (Fin n))] (P Q : Fin n → Fin n → ℝ) :
    dist (value P) (value Q) ≤ dist P Q := by
  have h : ∀ i j, |P i j - Q i j| ≤ dist P Q := fun i j => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (P i) (Q i) j).trans (dist_le_pi_dist P Q i)
  rw [Real.dist_eq, abs_le]
  constructor
  · have := value_le (P := Q) (Q := P) (c := dist P Q)
      (fun i j => by have := (abs_le.1 (h i j)).1; linarith)
    linarith
  · have := value_le (P := P) (Q := Q) (c := dist P Q)
      (fun i j => by have := (abs_le.1 (h i j)).2; linarith)
    linarith

end OMA.P_mo_63073_c2

open OMA.S_mo_63073_c2 OMA.P_mo_63073_c2 MeasureTheory in
open scoped Convolution in
theorem OMA.solution : type_of% @OMA.S_mo_63073_c2.main := by
  intro n hn ε hε
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (stdSimplex ℝ (Fin n)) := inferInstance
  have hcont : Continuous (value (n := n)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun P Q => by simpa using dist_value_le P Q).continuous
  let φ : ContDiffBump (0 : Fin n → Fin n → ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let F : (Fin n → Fin n → ℝ) → ℝ :=
    (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (value (n := n)))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hcont.locallyIntegrable
  have hclose : ∀ P, |F P - value P| ≤ ε / 2 := fun P => by
    rw [← Real.dist_eq]
    exact φ.dist_normed_convolution_le hcont.aestronglyMeasurable
      fun Q hQ => (dist_value_le Q P).trans (Metric.mem_ball.1 hQ).le
  have hex : ∀ P, ConvolutionExistsAt (φ.normed volume) (value (n := n)) P
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun P =>
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed
      hcont.locallyIntegrable P
  have hmono : Monotone F := fun P Q hPQ => by
    refine integral_mono (hex P) (hex Q) fun t => ?_
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have := value_le (P := P - t) (Q := Q - t) (c := 0)
      (fun i j => by have := hPQ i j; simp; linarith)
    simpa using this
  refine ⟨fun P => F P - ε / 2, fun P => F P + ε / 2, hF.sub contDiff_const,
    hF.add contDiff_const, fun P Q h => ?_, fun P Q h => ?_, fun P => ?_⟩
  · have := hmono h
    simp only; linarith
  · have := hmono h
    simp only; linarith
  · have := abs_le.1 (hclose P)
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith [this.1, this.2]
