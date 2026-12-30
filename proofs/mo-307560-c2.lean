import OMAStatements.S_mo_307560_c2

namespace OMA.P_mo_307560_c2
open OMA.S_mo_307560_c2 MeasureTheory Set

noncomputable def f (p : ℝ) : ℝ := 7 / (9 * p ^ 3) + 2 / 9 - 2 * Real.log p / (3 * p ^ 3)

lemma f_cont : ContinuousOn f (Ioi 0) := by
  intro p hp
  have hp : (0:ℝ) < p := hp
  have h : p ≠ 0 := hp.ne'
  apply ContinuousAt.continuousWithinAt
  unfold f
  have := Real.continuousAt_log h
  fun_prop (disch := positivity)

lemma sub_pos {p : ℝ} (hp : 0 < p) : uIcc p 1 ⊆ Ioi (0:ℝ) := by
  intro x hx
  exact lt_of_lt_of_le (lt_min hp one_pos) hx.1

/-- The explicit function satisfies the equation. -/
lemma f_sol (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (fun u => (u - p) * f u) volume p 1 ∧
    f p = 1 / p ^ 3 + 2 / p ^ 2 * ∫ u in p..1, (u - p) * f u := by
  have hi : IntervalIntegrable (fun u => (u - p) * f u) volume p 1 :=
    ((by fun_prop : ContinuousOn (fun u : ℝ => u - p) _).mul
      (f_cont.mono (sub_pos hp))).intervalIntegrable
  refine ⟨hi, ?_⟩
  have key : ∀ u ∈ uIcc p 1, HasDerivAt (fun u : ℝ =>
      (-7 / 9 * u⁻¹ + u ^ 2 / 9 + 2 / 3 * (Real.log u * u⁻¹ + u⁻¹))
      - p * (-7 / 18 * (u⁻¹) ^ 2 + 2 * u / 9 + Real.log u * (u⁻¹) ^ 2 / 3 + (u⁻¹) ^ 2 / 6))
      ((u - p) * f u) u := by
    intro u hu
    have hu0 : (0:ℝ) < u := sub_pos hp hu
    have hne := hu0.ne'
    have h1 := hasDerivAt_inv hne
    have h2 := Real.hasDerivAt_log hne
    have h3 := hasDerivAt_id' u
    have := ((((h1.const_mul (-7 / 9)).add ((h3.pow 2).div_const 9)).add
      (((h2.mul h1).add h1).const_mul (2 / 3))).sub
      (((((h1.pow 2).const_mul (-7 / 18)).add ((h3.const_mul 2).div_const 9)).add
        ((h2.mul (h1.pow 2)).div_const 3)).add ((h1.pow 2).div_const 6) |>.const_mul p))
    refine this.congr_deriv ?_
    simp only [f, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, inv_pow]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key hi]
  simp only [f, Real.log_one]
  field_simp
  ring

/-- A solution is integrable between any positive point and `1`. -/
lemma sol_int {g : ℝ → ℝ} (h : ∀ p : ℝ, 0 < p →
    IntervalIntegrable (fun u => (u - p) * g u) volume p 1) (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable g volume p 1 := by
  have aux : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → uIcc p 1 ⊆ uIcc a 1 → uIcc p 1 ⊆ uIcc b 1 →
      IntervalIntegrable g volume p 1 := by
    intro a b ha hb hab h1 h2
    have := (((h a ha).mono_set h1).sub ((h b hb).mono_set h2)).const_mul (b - a)⁻¹
    have e : (fun u => (b - a)⁻¹ * ((u - a) * g u - (u - b) * g u)) = g := by
      funext u
      have : b - a ≠ 0 := sub_ne_zero.2 hab.symm
      field_simp
      ring
    rwa [e] at this
  rcases le_total p 1 with h1 | h1
  · apply aux (p / 2) (p / 3) (by positivity) (by positivity) (by intro h; linarith)
    · rw [uIcc_of_le h1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
    · rw [uIcc_of_le h1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
  · apply aux (p + 1) (p + 2) (by positivity) (by positivity) (by intro h; linarith)
    · rw [uIcc_of_ge h1, uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
    · rw [uIcc_of_ge h1, uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)

lemma prim_cont {k : ℝ → ℝ} (h : ∀ p : ℝ, 0 < p → IntervalIntegrable k volume p 1) :
    ContinuousOn (fun p => ∫ u in p..1, k u) (Ioi 0) := by
  intro p hp
  have hp : (0:ℝ) < p := hp
  apply ContinuousAt.continuousWithinAt
  have ha : 0 < min p 1 / 2 := by have := lt_min hp one_pos; positivity
  have hm1 := min_le_left p 1
  have hm2 := min_le_right p 1
  have hle : min p 1 / 2 ≤ p + 2 := by linarith
  have hI : IntervalIntegrable k volume (min p 1 / 2) (p + 2) :=
    (h _ ha).trans (h (p + 2) (by linarith)).symm
  have := intervalIntegral.continuousOn_primitive_interval' hI (a := 1)
    (by rw [uIcc_of_le hle]; constructor <;> linarith)
  rw [uIcc_of_le hle] at this
  have := (this.continuousAt (Icc_mem_nhds (by linarith) (by linarith : p < p + 2))).neg
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_symm (f := k) (μ := volume) 1 x).symm

/-- The homogeneous equation has only the zero solution. -/
lemma homog {d : ℝ → ℝ} (hd : ∀ p : ℝ, 0 < p → IntervalIntegrable d volume p 1)
    (he : ∀ p : ℝ, 0 < p → d p = 2 / p ^ 2 * ∫ u in p..1, (u - p) * d u) :
    ∀ p : ℝ, 0 < p → d p = 0 := by
  have hud : ∀ p : ℝ, 0 < p → IntervalIntegrable (fun u => u * d u) volume p 1 := fun p hp =>
    (hd p hp).continuousOn_mul (by fun_prop)
  set A : ℝ → ℝ := fun p => ∫ u in p..1, u * d u with hA
  set B : ℝ → ℝ := fun p => ∫ u in p..1, d u with hB
  have hAB : ∀ p : ℝ, 0 < p → d p = 2 / p ^ 2 * (A p - p * B p) := by
    intro p hp
    rw [he p hp, hA, hB]
    simp only
    have e : (fun u => (u - p) * d u) = fun u => u * d u - p * d u := by
      funext u; ring
    rw [e, intervalIntegral.integral_sub (hud p hp) ((hd p hp).const_mul p),
      intervalIntegral.integral_const_mul]
  have cA : ContinuousOn A (Ioi 0) := prim_cont hud
  have cB : ContinuousOn B (Ioi 0) := prim_cont hd
  have cd : ContinuousOn d (Ioi 0) := by
    have : ContinuousOn (fun p : ℝ => 2 / p ^ 2 * (A p - p * B p)) (Ioi 0) := by
      refine ContinuousOn.mul ?_ (cA.sub (continuousOn_id.mul cB))
      exact continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (ne_of_gt hx)
    exact this.congr fun p hp => hAB p hp
  have cud : ContinuousOn (fun u => u * d u) (Ioi 0) := continuousOn_id.mul cd
  have dB : ∀ p : ℝ, 0 < p → HasDerivAt B (-d p) p := fun p hp =>
    intervalIntegral.integral_hasDerivAt_left (hd p hp)
      (cd.stronglyMeasurableAtFilter isOpen_Ioi p hp) (cd.continuousAt (Ioi_mem_nhds hp))
  have dA : ∀ p : ℝ, 0 < p → HasDerivAt A (-(p * d p)) p := fun p hp =>
    intervalIntegral.integral_hasDerivAt_left (hud p hp)
      (cud.stronglyMeasurableAtFilter isOpen_Ioi p hp) (cud.continuousAt (Ioi_mem_nhds hp))
  have A1 : A 1 = 0 := by simp [hA]
  have B1 : B 1 = 0 := by simp [hB]
  have const : ∀ K : ℝ → ℝ, (∀ p : ℝ, 0 < p → HasDerivAt K 0 p) → ∀ p : ℝ, 0 < p → K p = K 1 := by
    intro K hK p hp
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hK x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hK x hx).deriv) (mem_Ioi.2 hp) (mem_Ioi.2 one_pos)
  have K1 := const (fun p => p ^ 2 * B p - 2 * p * A p) (by
    intro p hp
    have h3 := hasDerivAt_id' p
    refine (((h3.pow 2).mul (dB p hp)).sub ((h3.const_mul 2).mul (dA p hp))).congr_deriv ?_
    have := hAB p hp
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, inv_pow]
    rw [this]
    field_simp
    ring)
  have K2 := const (fun p => A p * (p⁻¹) ^ 2 - 2 * (B p * p⁻¹)) (by
    intro p hp
    have h1 := hasDerivAt_inv hp.ne'
    refine (((dA p hp).mul (h1.pow 2)).sub (((dB p hp).mul h1).const_mul 2)).congr_deriv ?_
    have := hAB p hp
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, inv_pow]
    rw [this]
    field_simp
    ring)
  intro p hp
  have k1 := K1 p hp
  have k2 := K2 p hp
  simp only [A1, B1] at k1 k2
  field_simp at k1 k2
  have k1' : p * B p = 2 * A p := by
    have : p * (p * B p - 2 * A p) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have k2' : A p = 2 * (p * B p) := by linarith
  rw [hAB p hp, show A p - p * B p = 0 by linarith, mul_zero]

end OMA.P_mo_307560_c2

open OMA.S_mo_307560_c2 OMA.P_mo_307560_c2 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_307560_c2.main := by
  intro g
  constructor
  · intro h p hp
    have ig := sol_int fun p hp => (h p hp).1
    have iff' := sol_int fun p hp => (f_sol p hp).1
    have := homog (d := fun u => g u - f u) (fun p hp => (ig p hp).sub (iff' p hp)) (by
      intro p hp
      have e : (fun u => (u - p) * (g u - f u)) = fun u => (u - p) * g u - (u - p) * f u := by
        funext u; ring
      simp only [e]
      rw [intervalIntegral.integral_sub (h p hp).1 (f_sol p hp).1]
      have h1 := (h p hp).2
      have h2 := (f_sol p hp).2
      linear_combination h1 - h2) p hp
    exact sub_eq_zero.1 this
  · intro h p hp
    have e : EqOn (fun u => (u - p) * f u) (fun u => (u - p) * g u) (uIcc p 1) := by
      intro u hu
      simp only [h u (sub_pos hp hu), f]
    obtain ⟨h1, h2⟩ := f_sol p hp
    refine ⟨h1.congr fun u hu => e (uIoc_subset_uIcc hu), ?_⟩
    rw [← intervalIntegral.integral_congr e, ← h2, h p hp, f]
