import OMAStatements.S_mo_475748

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_475748
open scoped NNReal Matrix.Norms.L2Operator

namespace OMA.S_mo_475748

lemma scalar_weightedGram_lower {n : ℕ} (a : Fin (n+1) → Fin 1 → ℝ) :
    (a 0 0)^4 ≤ ‖weightedGram a‖ := by
  have hdiag : weightedGram a = Matrix.diagonal (fun _ : Fin 1 => ∑ i, (a i 0)^4) := by
    ext x y
    rw [Subsingleton.elim x (0 : Fin 1), Subsingleton.elim y (0 : Fin 1),
      Matrix.diagonal_apply_eq]
    simp only [weightedGram, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, Fin.sum_univ_one]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  exact Finset.single_le_sum (f := fun i => (a i 0)^4)
    (fun i _ => by positivity) (Finset.mem_univ 0)

lemma scalar_event_bound (n : ℕ) (C p : ℝ) (h : boundAt n 0 C p) (m : ℕ) :
    ENNReal.ofReal p ≤ gaussianReal 0 1 {x : ℝ | (m + 1 : ℝ) * x^4 ≤ C * (n+1 : ℝ)} := by
  let q : ℝ≥0 := (m : ℝ≥0) + 1
  have hq : (q : ℝ) = (m : ℝ) + 1 := by simp [q]
  have hpos : 0 < (q : ℝ) := by rw [hq]; positivity
  let B := {x : ℝ | (m + 1 : ℝ) * x^4 ≤ C * (n+1 : ℝ)}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  let j : Fin (n+1) × Fin 1 := (0, 0)
  have hm := measurePreserving_eval (fun _ : Fin (n+1) × Fin 1 => gaussianReal 0 1) j
  change _ ≤ gaussianReal 0 1 B
  rw [← hm.measure_preimage hB.nullMeasurableSet]
  refine (h (fun _ => q) antitone_const).trans (measure_mono ?_)
  intro z hz
  have hz' := (scalar_weightedGram_lower (samples (fun _ : Fin 1 => q) z)).trans hz
  change (Real.sqrt (q : ℝ) * z j)^4 ≤ C * (n+1 : ℝ) * (q : ℝ) at hz'
  have hs : (Real.sqrt (q : ℝ))^4 = (q : ℝ)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpos.le]
  rw [mul_pow, hs] at hz'
  change (m + 1 : ℝ) * (z j)^4 ≤ C * (n+1 : ℝ)
  rw [← hq]
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    (q : ℝ) * ((q : ℝ) * (z j)^4) = (q : ℝ)^2 * (z j)^4 := by ring
    _ ≤ C * (n+1 : ℝ) * (q : ℝ) := hz'
    _ = (q : ℝ) * (C * (n+1 : ℝ)) := mul_comm _ _

lemma scalar_bound_impossible (n : ℕ) (C p : ℝ) (hp : 0 < p) : ¬ boundAt n 0 C p := by
  intro h
  let A := fun m : ℕ => {x : ℝ | (m + 1 : ℝ) * x^4 ≤ C * (n+1 : ℝ)}
  have hm (m : ℕ) : MeasurableSet (A m) := measurableSet_le (by fun_prop) measurable_const
  have hanti : Antitone A := by
    intro a b hab x hx
    change (a + 1 : ℝ) * x^4 ≤ C * (n+1 : ℝ)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hx
    exact add_le_add_left (Nat.cast_le.mpr hab) 1
  have hz : (⋂ m, A m) ⊆ ({0} : Set ℝ) := by
    intro x hx
    change x = 0
    by_contra hne
    have hpow : 0 < x^4 := by positivity
    obtain ⟨m, hgt⟩ := exists_nat_gt (C * (n+1 : ℝ) / x^4)
    have hh := (div_lt_iff₀ hpow).mp hgt
    have hh' : (m+1 : ℝ)*x^4 ≤ C * (n+1 : ℝ) := Set.mem_iInter.mp hx m
    nlinarith
  have hlim := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun m => (hm m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hle := (ge_of_tendsto' hlim (scalar_event_bound n C p h)).trans (measure_mono hz)
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_singleton] at hle
  exact (not_lt_of_ge hle) (ENNReal.ofReal_pos.mpr hp)

end OMA.S_mo_475748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  intro h
  obtain ⟨C, p, _, hp, N, hN⟩ := h.2 1 zero_lt_one
  exact scalar_bound_impossible N C p hp (hN N 0 (by omega) (by norm_num))
