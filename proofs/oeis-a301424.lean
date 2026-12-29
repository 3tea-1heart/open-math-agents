import OMAStatements.S_oeis_a301424

-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- As in the Omega Institute's trureturing proof of A301420, average
-- the signed and unsigned sums. Expand a finite geometric sum to
-- read both of them from the same logarithmic derivative.

open OMA.S_oeis_a301424 PowerSeries Finset

variable {m : ℕ}
private noncomputable def p (w : Fin m → ℚ) : ℚ⟦X⟧ := ∑ i,C (w i)*X^(i.val+1)
private def term (w : Fin m → ℚ) (n : ℕ) (μ : Fin m → ℕ) :=
  ((n:ℚ)+1) / count μ * (Nat.multinomial univ μ : ℚ) * ∏ i,w i ^ μ i

private lemma bounds {n : ℕ} (μ : Fin m → ℕ) (h : weight μ = n+1) :
    0 < count μ ∧ count μ ≤ n+1 := by
  constructor
  · by_contra! z
    have e := sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z : count μ = 0)
    have hz : weight μ = 0 := sum_eq_zero fun i hi => by rw [e i hi,mul_zero]
    omega
  rw [← h]
  exact sum_le_sum fun _ _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private lemma extract (w : Fin m → ℚ) (G : ℚ⟦X⟧)
    (h : G * (1-p w) = derivative ℚ (p w)) (n : ℕ) :
    coeff n G = ∑ μ ∈ monomials m (n+1),term w n μ := by
  have hp : X ∣ p w := X_dvd_iff.mpr (by simp [p])
  have hz : coeff n (G*p w^(n+1)) = 0 := by
    apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp _) _
  have ev : coeff n G = ∑ r ∈ range (n+1),coeff n (derivative ℚ (p w)*p w^r) := by
    rw [← map_sum,← mul_sum,← h,mul_assoc,mul_neg_geom_sum,mul_sub,mul_one,map_sub,hz,sub_zero]
  have fits : ∀ μ ∈ monomials m (n+1),count μ-1 ∈ range (n+1) := by
    intro μ hμ
    have := bounds μ (mem_filter.mp hμ).2
    rw [mem_range]
    omega
  rw [ev,← sum_fiberwise_of_maps_to fits]
  refine sum_congr rfl fun r _ => ?_
  have fibers : (monomials m (n+1)).filter (fun μ => count μ-1=r) =
      (piAntidiag univ (r+1)).filter (fun μ => weight μ=n+1) := by
    ext μ
    simp only [monomials,mem_filter,Fintype.mem_piFinset,mem_range,mem_piAntidiag,
      mem_univ,implies_true,and_true]
    change ((_ ∧ _) ∧ _) ↔ count μ = r+1 ∧ _
    constructor
    · rintro ⟨⟨_,a⟩,b⟩
      have := bounds μ a
      exact ⟨by omega,a⟩
    rintro ⟨a,b⟩
    refine ⟨⟨fun i => ?_,b⟩,by omega⟩
    have := bounds μ b
    have : μ i ≤ count μ := single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have d : C ((r:ℚ)+1) * (derivative ℚ (p w)*p w^r) = derivative ℚ (p w^(r+1)) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_add,
      map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring
  apply mul_left_cancel₀ (show (r:ℚ)+1 ≠ 0 by positivity)
  rw [← coeff_C_mul,d,coeff_derivative,fibers,p,sum_pow_eq_sum_piAntidiag,
    map_sum,sum_mul,sum_filter,mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  have hr : count μ = r+1 := (mem_piAntidiag.mp hμ).1
  have key : (∏ i,(C (w i)*X^(i.val+1) : ℚ⟦X⟧)^μ i) = C (∏ i,w i^μ i)*X^weight μ := by
    simp only [mul_pow,← pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum,weight,map_prod,map_pow]
  rw [key,← map_natCast (C : ℚ →+* ℚ⟦X⟧),← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  by_cases e : weight μ=n+1
  · simp [e,term,hr]
    field_simp
  simp [e,Ne.symm e]

private def b (m : ℕ) (i : Fin m) : ℚ := m.choose (i.val+1)
private def signed (m : ℕ) (i : Fin m) : ℚ := (-1)^(i.val+2)*b m i

private lemma parts (n : ℕ) (μ : Fin m → ℕ) (h : weight μ = n+1) (hm : 0 < m) :
    (2*m:ℚ)*(if 0 < meanCoeff m (n+1) μ then meanCoeff m (n+1) μ else 0) =
      term (signed m) n μ + term (b m) n μ := by
  have hp := (bounds μ h).1
  have fact : ((count μ-1).factorial:ℚ) / ∏ i,((μ i).factorial:ℚ) =
      (Nat.multinomial univ μ:ℚ)/count μ := by
    have hs := congrArg (Nat.cast : ℕ → ℚ) (Nat.multinomial_spec univ μ)
    change (↑((∏ i,(μ i).factorial) * Nat.multinomial univ μ) : ℚ) = ↑(count μ).factorial at hs
    obtain ⟨c,hc⟩ : ∃ c,count μ=c+1 := ⟨count μ-1,by omega⟩
    rw [hc,Nat.factorial_succ] at hs
    push_cast at hs
    rw [hc,Nat.add_sub_cancel,div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    linear_combination -hs
  have sign : ∏ i,signed m i ^ μ i = (-1:ℚ)^(n+1+count μ) * ∏ i,b m i ^ μ i := by
    have e : ∑ i,(i.val+2)*μ i = n+1+count μ := by
      rw [← h,weight,count,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    simp only [signed,mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum,e]
  have eq : term (signed m) n μ = m * meanCoeff m (n+1) μ := by
    rw [term,sign,meanCoeff,fact]
    unfold b
    push_cast
    field_simp
  have ab : |term (signed m) n μ| = term (b m) n μ := by
    have hn : 0 ≤ term (b m) n μ := by unfold term b; positivity
    have t : term (signed m) n μ = (-1:ℚ)^(n+1+count μ) * term (b m) n μ := by
      rw [term,sign,term]
      ring
    rw [t,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hn]
  rw [← ab,eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  split
  · rw [abs_of_pos ‹_›]
    ring
  rw [abs_of_nonpos (le_of_not_gt ‹_›)]
  ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301424.main := by
  have pos : p (b 7) = (1+X)^7-1 := by
    norm_num [p,b,Fin.sum_univ_succ,Nat.choose]
    ring
  have neg : p (signed 7) = 1-(1-X)^7 := by
    norm_num [p,signed,b,Fin.sum_univ_succ,Nat.choose]
    ring
  let D : ℚ⟦X⟧ := 2-(1+X)^7
  let U := 7*(1+X)^6*D⁻¹
  let V : ℚ⟦X⟧ := 7*(1-X)⁻¹
  have hu : U*D = 7*(1+X)^6 := by
    unfold U
    rw [mul_assoc,PowerSeries.inv_mul_cancel D (by norm_num [D,map_ofNat]),mul_one]
  have hv : V*(1-X) = 7 := by
    unfold V
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]
  have u : U*(1-p (b 7)) = derivative ℚ (p (b 7)) := by
    rw [pos]
    simp [Derivation.leibniz_pow]
    unfold D at hu
    linear_combination hu
  have v : V*(1-p (signed 7)) = derivative ℚ (p (signed 7)) := by
    rw [neg]
    simp [Derivation.leibniz_pow]
    linear_combination (1-X)^6*hv
  let A : ℚ⟦X⟧ := mk fun n => a 7 (n+1)
  have aa : 14*A = V+U := by
    ext n
    rw [← map_ofNat (C : ℚ →+* _),coeff_C_mul,map_add,extract _ _ v,extract _ _ u,
      ← sum_add_distrib]
    unfold A
    rw [coeff_mk,a,sum_filter,mul_sum]
    refine sum_congr rfl fun μ h => ?_
    have hp := parts n μ (mem_filter.mp h).2 (by decide)
    norm_num at hp ⊢
    exact hp
  have nz : (14:ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [map_ofNat] at this
  refine ⟨?_, by ring⟩
  change A*_ = _
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,aa]
  unfold D at hu
  linear_combination (1-X)*hu + (2-(1+X)^7)*hv
