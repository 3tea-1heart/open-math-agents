import OMAStatements.S_mo_490271

open OMA.S_mo_490271 MeasureTheory Finset Complex

lemma M (n : ℕ) (r : ℝ) : IsKaehlerCurvature (modelCurvature n r) ∧ IsEinstein r (modelCurvature n r) := by
  refine ⟨?_, fun k l => ?_⟩
  · constructor <;> intros <;> simp [modelCurvature, apply_ite (starRingEnd ℂ)] <;> grind
  · have := Nat.cast_add_one_ne_zero (R := ℂ) n
    simp [ricci, modelCurvature, ← mul_sum, sum_add_distrib]
    split <;> simp [*]

-- the inner product with the model curvature is a sum of two traces
lemma P {n : ℕ} {r : ℝ} {R : Fin n → Fin n → Fin n → Fin n → ℂ} (h : IsKaehlerCurvature R) (e : IsEinstein r R) :
    ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * starRingEnd ℂ (modelCurvature n r i j k l) = ((2 * n * r ^ 2 / (n + 1) : ℝ) : ℂ) := by
  have e k l : ∑ i, R i i k l = if k = l then (r : ℂ) else 0 := e k l
  have t : ∑ i, ∑ k, R i i k k = n * r := by
    rw [sum_comm]
    simp [e]
  have u : ∑ i, ∑ k, R i k k i = n * r :=
    (sum_congr rfl fun i _ => (sum_congr rfl fun k _ => h.symm_left i k k i).trans (e i i)).trans (by simp)
  simp [modelCurvature, mul_add, sum_add_distrib, apply_ite (starRingEnd ℂ)]
  simp only [← sum_mul, t, u]
  ring

-- the defect of the inequality is a multiple of the squared distance to the model
lemma K {n : ℕ} {r : ℝ} {R : Fin n → Fin n → Fin n → Fin n → ℂ} (o : 0 < n) (h : IsKaehlerCurvature R) (e : IsEinstein r R) :
    0 ≤ 2 * (n + 1) / n * c2 R - c1Sq R ∧ (2 * (n + 1) / n * c2 R - c1Sq R = 0 ↔ R = modelCurvature n r) := by
  have t i j : ∑ k, R i j k k = if i = j then (r : ℂ) else 0 := by
    rw [← e]
    exact sum_congr rfl fun k _ => by rw [h.symm_left, h.symm_right]
  have a : ∑ i, ∑ j, wedge (R i j) (R j i) = ↑(r ^ 2 * n - ∑ i, ∑ j, ∑ k, ∑ l, normSq (R i j k l)) := by
    simp [wedge, sum_sub_distrib, ← mul_sum, ← sum_mul, t, ← mul_conj, h.conj_symm]
    ring
  have b : wedge (ricci R) (ricci R) = ↑(r ^ 2 * (n ^ 2 - n)) := by
    have e k l : ricci R k l = _ := e k l
    simp [wedge, e, sum_sub_distrib]
    ring
  have c := congr(re $(P h e))
  have d : ∑ i, ∑ j, ∑ k, ∑ l, normSq (modelCurvature n r i j k l) = 2 * n * r ^ 2 / (n + 1) := by
    have := P (M n r).1 (M n r).2
    simp only [mul_conj] at this
    exact_mod_cast this
  simp only [re_sum, ofReal_re] at c
  have : 2 * (n + 1) / n * c2 R - c1Sq R = (n + 1) / n * ∑ i, ∑ j, ∑ k, ∑ l, normSq (R i j k l - modelCurvature n r i j k l) := by
    simp only [normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, c, d]
    rw [c2, c1Sq, a, b]
    norm_cast
    push_cast
    field_simp
    ring
  rw [this]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _), ?_⟩
  have : (n + 1 : ℝ) / n ≠ 0 := by positivity
  simp (maxDischargeDepth := 9) [this, sum_eq_zero_iff_of_nonneg, sum_nonneg, normSq_nonneg, sub_eq_zero, funext_iff]

theorem OMA.solution : type_of% @OMA.S_mo_490271.main := by
  refine ⟨fun n r R o h e => ?_, fun n r X _ _ _ _ v _ _ R o h e c d => ?_, M, fun i j k l => if i = j ∧ j = k ∧ k = l then (-1) ^ i.1 else 0, ?_, ?_⟩
  · have k := K o h e
    exact ⟨sub_nonneg.1 k.1, by rw [← k.2, sub_eq_zero, eq_comm]⟩
  · have i {f : X → ℝ} (h : Continuous f) : Integrable f v := h.integrable_of_hasCompactSupport (.of_compactSpace f)
    have d := d.const_mul (2 * (n + 1) / n : ℝ)
    have j := integral_sub (i d) (i c)
    have k x := K o (h x) (e x)
    rw [integral_const_mul] at j
    exact ⟨sub_nonneg.1 (j ▸ integral_nonneg fun x => (k x).1), by
      rw [eq_comm, ← sub_eq_zero, ← j, integral_eq_zero_iff_of_nonneg (fun x => (k x).1) (i (d.sub c))]
      exact ((d.sub c).ae_eq_iff_eq v continuous_zero).trans (funext_iff.trans (forall_congr' fun x => (k x).2))⟩
  · constructor <;> intros <;> (try simp [apply_ite (starRingEnd ℂ)]) <;> grind
  · simp [c2, c1Sq, wedge, ricci]
    norm_num
