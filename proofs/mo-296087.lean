import OMAStatements.S_mo_296087

-- Problem: mo-296087
-- Upstream: formal-conjectures statements/mo-296087.lean (declaration OMA.S_mo_296087.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Equal expectations summing to 1 force each to be 1/n; integrate the weighted sum term by term (integral_finset_sum).
-/

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hint hsum heq
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hall : ∀ i, ∫ ω, w i ω ∂μ = ∫ ω, w ⟨0, hn⟩ ω ∂μ := fun i => heq i ⟨0, hn⟩
  have h1 : ∫ ω, ∑ i, w i ω ∂μ = 1 := by
    rw [MeasureTheory.integral_congr_ae hsum]; simp
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint i)] at h1
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hm : ∫ ω, w ⟨0, hn⟩ ω ∂μ = 1 / n := by
    field_simp; linarith [h1]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => (hint i).const_mul (p i))]
  simp only [MeasureTheory.integral_const_mul, hall, hm]
  rw [← Finset.sum_mul]
  ring
