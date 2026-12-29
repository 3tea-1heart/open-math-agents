import OMAReductions.R_g_relu_minimal_width_5_3_R1_H2_R1
import Mathlib

-- Step g-relu-minimal-width-5-3.R1.H2.R1.H1: hypothesis H1 of reduction g-relu-minimal-width-5-3.R1.H2.R1
-- Credit: @PythonProgrammer77
open OMA.S_g_relu_minimal_width_5_3 Set Metric
open scoped ContDiff

private lemma soft_inverse (s : ℝ) (hs : 0 < s) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ContDiff ℝ ∞ (fun x : ℝ => ((1+s)*x + Real.sqrt (x^2+s^2))/2) ∧
      Function.LeftInverse f (fun x : ℝ => ((1+s)*x + Real.sqrt (x^2+s^2))/2) := by
  let a := 1+s
  have ha : 1 < a := by dsimp [a]; linarith
  have hd : 0 < a^2-1 := by nlinarith
  refine ⟨fun y => (a*(2*y) - Real.sqrt ((2*y)^2 + (a^2-1)*s^2))/(a^2-1), ?_, ?_, ?_⟩
  · apply ContDiff.div_const
    apply ContDiff.sub (by fun_prop)
    apply ContDiff.sqrt (by fun_prop)
    intro y
    positivity
  · apply ContDiff.div_const
    apply ContDiff.add (by fun_prop)
    apply ContDiff.sqrt (by fun_prop)
    intro y
    positivity
  · intro x
    change (a*(2*((a*x + Real.sqrt (x^2+s^2))/2)) -
      Real.sqrt ((2*((a*x + Real.sqrt (x^2+s^2))/2))^2 + (a^2-1)*s^2))/(a^2-1) = x
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ x^2+s^2)
    have hroot := Real.sqrt_nonneg (x^2+s^2)
    have hx : -x < Real.sqrt (x^2+s^2) := by nlinarith [sq_pos_of_pos hs]
    have hv : 0 ≤ x+a*Real.sqrt (x^2+s^2) := by nlinarith
    have haux : (a*x+Real.sqrt (x^2+s^2))^2+(a^2-1)*s^2 =
        (x+a*Real.sqrt (x^2+s^2))^2 := by
      linear_combination (1-a^2) * hsq
    rw [haux, Real.sqrt_sq hv, div_eq_iff hd.ne']
    ring

private lemma smooth_step (flag : Bool) (s : ℝ) (hs : 0 < s)
    (T : Vec 7 →ₗ[ℝ] Vec 7) (b : Vec 7) (hne : ¬Module.End.HasEigenvalue T s) :
    let r : ℝ → ℝ := fun x =>
      if flag then ((1+s)*x + Real.sqrt (x^2+s^2))/2 else x
    let F : Vec 7 → Vec 7 := fun x j => r (T x j - s*x j + b j)
    ∃ G : Vec 7 → Vec 7, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F := by
  intro r F
  let D := T - s • LinearMap.id
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    apply hne
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx), h⟩
  let B : Vec 7 ≃L[ℝ] Vec 7 :=
    (LinearEquiv.ofBijective D ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hscalar : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ r ∧ Function.LeftInverse f r := by
    cases flag
    · exact ⟨id, contDiff_id, contDiff_id, fun _ => rfl⟩
    · exact soft_inverse s hs
  obtain ⟨f,hf,hr,hfr⟩ := hscalar
  refine ⟨fun y => B.symm ((fun i => f (y i)) - b), ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun x i => r (B x i + b i))
    apply contDiff_pi.mpr
    intro i
    exact hr.comp (ContDiff.add ((contDiff_apply ℝ ℝ i).comp B.contDiff) contDiff_const)
  · apply B.symm.contDiff.comp
    apply ContDiff.sub _ contDiff_const
    exact contDiff_pi.mpr fun i => hf.comp (contDiff_apply ℝ ℝ i)
  · intro x
    have h : (fun i => f (F x i)) = B x + b := by
      funext i
      exact hfr (B x i + b i)
    change B.symm ((fun i => f (F x i)) - b) = x
    rw [h, add_sub_cancel_right, B.symm_apply_apply]

theorem OMA.solution : OMA.R_g_relu_minimal_width_5_3_R1_H2_R1.H1 := by
  intro n k hn hk A b flag K hK ε hε
  let T : Vec 7 →ₗ[ℝ] Vec 7 :=
    { toFun := fun x j => if h : j.val < k then
          ∑ i : Fin n, A ⟨j.val,h⟩ i * x (Fin.castLE hn i)
        else 0
      map_add' := by
        intro x y
        funext j
        by_cases h : j.val < k <;> simp [h, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext j
        by_cases h : j.val < k
        · simp [h, Finset.mul_sum, mul_left_comm]
        · simp [h] }
  let c : Vec 7 := fun j => if h : j.val < k then b ⟨j.val,h⟩ else 0
  let r : ℝ → ℝ → ℝ := fun s x =>
    if flag then ((1+s)*x + Real.sqrt (x^2+s^2))/2 else x
  let Y : ℝ → Vec 7 → Vec k := fun s x j =>
    r s (T x (Fin.castLE hk j) - s*x (Fin.castLE hk j) + c (Fin.castLE hk j))
  have hY : Continuous (fun z : ℝ × Vec 7 => Y z.1 z.2) := by
    have ht : Continuous T := T.continuous_of_finiteDimensional
    cases flag <;> simp only [Y, r, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have h0 : ∀ x, Y 0 x = (fun j =>
      if flag then max 0 (layer A b (fun i => x (Fin.castLE hn i)) j)
      else layer A b (fun i => x (Fin.castLE hn i)) j) := by
    intro x
    funext j
    have hv : ∀ t : ℝ, (t+|t|)/2 = max 0 t := by
      intro t
      rcases le_total t 0 with h | h
      · rw [abs_of_nonpos h, max_eq_left h]; ring
      · rw [abs_of_nonneg h, max_eq_right h]; ring
    simp [Y, r, T, c, Fin.castLE, Real.sqrt_sq_eq_abs, hv, layer, add_comm (b j)]
  let W : Set (ℝ × Vec 7) := {z | dist (Y z.1 z.2) (Y 0 z.2) < ε}
  have hW : IsOpen W := by
    have h0' : Continuous fun z : ℝ × Vec 7 => Y 0 z.2 :=
      hY.comp (continuous_const.prodMk continuous_snd)
    exact isOpen_lt (hY.dist h0') continuous_const
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,x⟩ ⟨(hs : s = 0),hx⟩
    subst s
    exact (dist_self (Y 0 x)).trans_lt hε
  obtain ⟨u,v,hu,_,hu0,hv,hsmall⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hu 0 (hu0 (mem_singleton _))
  obtain ⟨s,⟨hs,hs'⟩,hne⟩ :=
    (Set.Ioo_infinite hδ).exists_notMem_finite (Module.End.finite_hasEigenvalue T)
  have hsu : s ∈ u := hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hs')
  obtain ⟨G,hF,hG,hleft⟩ := smooth_step flag s hs T c hne
  refine ⟨_,G,hF,hG,hleft,?_⟩
  intro x hx
  rw [← h0 x]
  exact hsmall (a := (s,x)) ⟨hsu, hv hx⟩
