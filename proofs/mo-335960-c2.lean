import OMAStatements.S_mo_335960_c2

/-!
Proof following the score-8 answer on MathOverflow #335960: prove the finite identity by
induction on `n`, take the limit `x → ∞` for fixed `n`, and deduce both outer limits to
`Real.exp 1` from `∑ 1 / k! = e` and the squeeze `0 ≤ err n ≤ 1 / (n + 1)! → 0`.
-/

open OMA.S_mo_335960_c2
open Filter Topology

namespace OMA.P_mo_335960_c2

private lemma fraction_eq (n : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    fraction n x = partialSum (n + 1) +
      1 / ((n + 1).factorial : ℝ) * (x - 1) /
        (((n + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 : ℕ) : ℝ)) := by
  induction n generalizing x with
  | zero =>
    have hx0 : x ≠ 0 := by linarith
    simp [fraction, partialSum, Finset.sum_range_succ]
    field_simp
    ring
  | succ n ih =>
    have hx_pos : 0 < x := by linarith
    have hx0 : x ≠ 0 := hx_pos.ne'
    let y : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x
    have hy : 2 ≤ y := by
      dsimp only [y]
      have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      linarith
    have hstep := ih y hy
    change fraction n y = _
    rw [hstep]
    have hps : partialSum (n + 2) = partialSum (n + 1) + 1 / ((n + 2).factorial : ℝ) := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    rw [hps]
    have hf : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf1_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hd1 : ((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hd2 : ((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hfrac : (y - 1) / (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) =
        (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1))) := by
      have hd3 : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by intro hh; apply hd1; push_cast; linarith only [hh]
      rw [div_eq_div_iff hd2 (mul_ne_zero hn2_pos.ne' hd3)]
      dsimp only [y]; push_cast; field_simp; ring
    rw [mul_div_assoc, hfrac, hf]
    have hd3 : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by intro hh; apply hd1; push_cast; linarith only [hh]
    push_cast
    have hd4 : ((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2) ≠ 0 := by push_cast at hd1; exact hd1
    have hgoal_eq : (1 : ℝ) / ((n + 1).factorial : ℝ) *
        ((((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)))) =
        1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) +
        1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) * (x - 1) / (((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2)) := by
      have hfact : (n + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
      have hfne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfact
      rw [show ((n : ℝ) + 2) * x + 1 - ((n : ℝ) + 2) = ((n : ℝ) + 2) * x - ((n : ℝ) + 1) by ring]
      rw [show (1 : ℝ) / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) + 1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) * (x - 1) / (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) =
          1 / ((n + 1).factorial : ℝ) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1) + (x - 1)) / (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1))) by
          field_simp [hfne, hn2_pos.ne', hd3]]
      rw [mul_div_assoc]; congr 2; ring
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith only [hgoal_eq]

private lemma tendsto_partialSum :
    Tendsto (fun n : ℕ => partialSum (n + 1)) atTop (nhds (Real.exp 1)) := by
  have hsum : HasSum (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ))
  have ht := hsum.tendsto_sum_nat
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  exact ht.comp hshift

private lemma tendsto_inv_fact_succ :
    Tendsto (fun n : ℕ => 1 / ((n + 1).factorial : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero (fun n => by positivity) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1)))
  intro n
  have hle : (n + 1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (n + 1)
  simpa [one_div] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n + 1 : ℝ)) hle

end OMA.P_mo_335960_c2

open OMA.P_mo_335960_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_335960_c2.main := by
  refine ⟨fraction_eq, ?_, ?_, ?_⟩
  · intro n
    have hlim : Tendsto
        (fun x : ℝ => partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) *
            ((1 - x⁻¹) / (((n + 1 : ℕ) : ℝ) + (1 - ((n + 1 : ℕ) : ℝ)) * x⁻¹)))
        atTop
        (nhds (partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) *
            ((1 - 0) / (((n + 1 : ℕ) : ℝ) + (1 - ((n + 1 : ℕ) : ℝ)) * 0)))) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      refine Tendsto.div ?_ ?_ (by simp; positivity)
      · exact tendsto_const_nhds.sub tendsto_inv_atTop_zero
      · exact tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    have hlim' : Tendsto
        (fun x : ℝ => partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) *
            ((1 - x⁻¹) / (((n + 1 : ℕ) : ℝ) + (1 - ((n + 1 : ℕ) : ℝ)) * x⁻¹)))
        atTop
        (nhds (partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))) := by
      simpa using hlim
    refine hlim'.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [fraction_eq n x hx]
    have hx0 : x ≠ 0 := by linarith
    have hd : ((n + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hd2 : ((n + 1 : ℕ) : ℝ) + (1 - ((n + 1 : ℕ) : ℝ)) * x⁻¹ ≠ 0 := by
      field_simp; intro h; apply hd; have h' := (div_eq_zero_iff.mp h).resolve_right hx0; push_cast at h' ⊢; linarith only [h']
    field_simp
    ring
  · have hsum : Tendsto
        (fun n : ℕ => partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))
        atTop (nhds (Real.exp 1 + 0)) := by
      refine tendsto_partialSum.add ?_
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_inv_fact_succ
      have hle : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 1)
      have hnn : (0 : ℝ) ≤ 1 / ((n + 1).factorial : ℝ) := by positivity
      nlinarith
    simpa using hsum
  · have hsum : Tendsto
        (fun n : ℕ => partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (((n : ℝ) + 3) - 1) /
            (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ)))
        atTop (nhds (Real.exp 1 + 0)) := by
      refine tendsto_partialSum.add ?_
      refine squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_inv_fact_succ
      · have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hd.le
      · have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hle : ((n : ℝ) + 3) - 1 ≤
            ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        rw [mul_div_assoc]
        have hq : (((n : ℝ) + 3) - 1) /
            (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
          (div_le_one hd).mpr hle
        have hnn : (0 : ℝ) ≤ 1 / ((n + 1).factorial : ℝ) := by positivity
        nlinarith
    have hsum' : Tendsto
        (fun n : ℕ => partialSum (n + 1) +
          1 / ((n + 1).factorial : ℝ) * (((n : ℝ) + 3) - 1) /
            (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 3) + 1 - ((n + 1 : ℕ) : ℝ)))
        atTop (nhds (Real.exp 1)) := by simpa using hsum
    exact hsum'.congr fun n => (fraction_eq n ((n : ℝ) + 3) (by linarith)).symm
