import OMAStatements.S_oeis_a124380

namespace OMA.S_oeis_a124380
open PowerSeries Finset Filter Asymptotics
open scoped PowerSeries PowerSeries.WithPiTopology Topology Asymptotics
noncomputable section

/-- The kth summand in the generating function. The factor indexed by zero is one. -/
def summand (k : ℕ) : ℕ⟦X⟧ := X^k * ∏ i ∈ range k, (1+C (i+1:ℕ)*X)

theorem summable : Summable summand := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro b
  filter_upwards [eventually_gt_atTop b] with k hk
  have h : (b:ℕ∞)<(k:ℕ∞) := by exact_mod_cast hk
  refine lt_of_lt_of_le h ?_
  rw [summand, ← order_X_pow (R := ℕ) k]
  exact le_trans le_self_add (le_order_mul _ _)

def weight (s : Finset ℕ) := ∏ i ∈ s, (i+1)

def contribution (n k : ℕ) := ∑ s ∈ (range k).powerset,
  if n=k+s.card then weight s else 0


lemma expansion (n : ℕ) : coeff n S = ∑ k ∈ range (n+1), contribution n k := by
  have hs : S = ∑' j, summand j := by
    unfold S
    apply tsum_congr
    intro j
    rw [prod_range_succ']
    simp [summand]
  rw [hs,← (summable.hasSum.map (coeff n) (WithPiTopology.continuous_coeff ℕ n)).tsum_eq,
    tsum_eq_sum (s := range (n+1))]
  swap
  · intro k hk
    simp only [mem_range] at hk
    simp [Function.comp_apply,summand,coeff_X_pow_mul',show ¬k ≤ n by omega]
  apply sum_congr rfl
  intro k hk
  rw [Function.comp_apply,summand,prod_one_add,mul_sum,map_sum]
  apply sum_congr rfl
  intro s hs
  simp only [prod_mul_distrib,prod_const,← map_prod]
  change coeff n (X^k*(C (weight s)*X^s.card)) = _
  rw [show X^k*(C (weight s) * X^s.card) = C (weight s)*X^(k+s.card) by rw [pow_add]; ring,
    coeff_C_mul_X_pow]

/-- The middle factorial comes from choosing every one of the first floor(n/2) factors. -/
theorem bounds (n : ℕ) (hn : 1 ≤ n) :
    (n/2).factorial ≤ coeff n S ∧ coeff n S ≤ (n+1)*2^n*n^(n/2) := by
  rw [expansion]
  let k := n/2
  let j := n-k
  have hk : k≤j := by dsimp [j,k]; omega
  have hj : j≤n := Nat.sub_le _ _
  have hmem : range k ∈ (range j).powerset := mem_powerset.mpr (range_mono hk)
  have hjmem : j∈range (n+1) := by simp only [mem_range]; omega
  have hnj : n=j+k := by dsimp [j,k]; omega
  constructor
  · have hinner := single_le_sum (f := fun s : Finset ℕ =>
        if n=j+s.card then weight s else 0) (fun _ _ => Nat.zero_le _) hmem
    have houter := single_le_sum (f := contribution n) (fun _ _ => Nat.zero_le _) hjmem
    apply le_trans ?_ houter
    simpa only [contribution,weight,card_range,if_pos hnj,prod_range_add_one_eq_factorial] using hinner
  · calc
      _ ≤ ∑ _k ∈ range (n+1), 2^n*n^(n/2) := by
        apply sum_le_sum
        intro j hj
        have hjn : j≤n := by simpa using hj
        calc
          contribution n j ≤ ∑ _s ∈ (range j).powerset, n^(n/2) := by
            apply sum_le_sum
            intro s hs
            split_ifs with he
            · have hsub := mem_powerset.mp hs
              have hc : s.card≤j := by simpa using card_le_card hsub
              have hc' : s.card≤n/2 := by omega
              calc
                weight s ≤ ∏ _i ∈ s,n := by
                  apply prod_le_prod'
                  intro i hi
                  have := mem_range.mp (hsub hi)
                  omega
                _ = n^s.card := prod_const _
                _ ≤ _ := Nat.pow_le_pow_right hn hc'
            · exact Nat.zero_le _
          _ = 2^j*n^(n/2) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjn)
      _ = _ := by simp [mul_assoc]


-- n^k/k! is one term in exp n, giving the needed factorial estimate
-- without a separate Stirling bound.
lemma error (n : ℕ) (hn : 1 ≤ n) :
    |Real.log ((coeff n S : ℕ):ℝ) - (n*Real.log n/2-n*(1+Real.log 2)/2)| ≤ 4*n := by
  let k := n/2
  have h₁ : (2:ℝ)*k ≤ n := by exact_mod_cast (show 2*k ≤ n by unfold k;omega)
  have h₂ : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast (show n ≤ 2*k+1 by unfold k;omega)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨hl,hu⟩ := bounds n hn
  have hL : (k.factorial:ℝ) ≤ ((coeff n S : ℕ):ℝ) := by exact_mod_cast hl
  have hU : ((coeff n S:ℕ):ℝ) ≤ ((n:ℝ)+1)*2^n*(n:ℝ)^k := by exact_mod_cast hu
  have l := Real.log_le_log hf hL
  have u := Real.log_le_log (hf.trans_le hL) hU
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at u
  have e := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp n hp.le k)
  rw [Real.log_div (by positivity) hf.ne',Real.log_pow,Real.log_exp] at e
  have hnlog := Real.log_nonneg h
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · linarith only [e,l,h,Real.log_le_sub_one_of_pos hp,mul_nonneg hp.le htwo,
      mul_le_mul_of_nonneg_right h₂ hnlog]
  · linarith only [u,h,Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right h₁ hnlog,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)) hp.le]

end
end OMA.S_oeis_a124380

open OMA.S_oeis_a124380 Asymptotics Real Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a124380.main := by
  apply isLittleO_iff.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (8/ε+(1+log 2)))] with n hn ht
  have h := (div_le_iff₀ he).mp (le_sub_iff_add_le.mpr ht)
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  refine (error n hn).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) he.le))
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
