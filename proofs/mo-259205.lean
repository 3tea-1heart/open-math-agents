import OMAStatements.S_mo_259205

-- B: finite boxes of exponent vectors factor the sum. t: the boxes exhaust all vectors.
-- M: boxes bound the norm sums by exp(-∑ log(1 - ‖a p‖)); the Euler product is the iterated limit of the box identity.
open Filter Finset Real
theorem OMA.solution : type_of% @OMA.S_mo_259205.main := fun P N h χ c s r g ↦ by
  classical
  have B {K} [CommSemiring K] (a : P → K) T (t : P → Finset ℕ) : ∑ f ∈ T.finsupp t, f.prod (fun p e ↦ a p ^ e) = ∏ p ∈ T, ∑ n ∈ t p, a p ^ n := by
    simp [Finset.finsupp, prod_sum]
  have t : Tendsto (fun x : Finset P × ℕ ↦ x.1.finsupp fun _ ↦ range (x.2 + 1)) atTop atTop := by
    refine Monotone.tendsto_atTop_finset (fun x y h f ↦ ?_) fun f ↦ ⟨(f.support, f.support.sup f), ?_⟩ <;> simp only [mem_finsupp_iff, mem_range]
    · refine fun g ↦ ⟨g.1.trans h.1, fun p _ ↦ ?_⟩
      by_cases q : p ∈ x.1
      · exact (g.2 p q).trans_le (by have := h.2; omega)
      · simp [Finsupp.notMem_support_iff.1 (mt (@g.1 p) q)]
    · exact ⟨subset_rfl, fun p h ↦ Nat.lt_succ_of_le (le_sup h)⟩
  have M (a : P → ℂ) (h : ∀ p, ‖a p‖ < 1) (g : Summable (‖a ·‖)) : Summable (fun f : P →₀ ℕ ↦ ‖f.prod fun p e ↦ a p ^ e‖) ∧ HasProd (fun p ↦ (1 - a p)⁻¹) (∑' f : P →₀ ℕ, f.prod fun p e ↦ a p ^ e) := by
    have S : Summable fun f : P →₀ ℕ ↦ ‖f.prod fun p e ↦ a p ^ e‖ := by
      refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := exp (∑' p, -log (1 + -‖a p‖))) fun U ↦ ?_
      have ⟨x, u⟩ := (t.eventually_ge_atTop U).exists
      refine (sum_le_sum_of_subset_of_nonneg u fun _ _ _ ↦ norm_nonneg _).trans ?_
      simp only [Finsupp.prod, norm_prod, norm_pow]
      refine (B (‖a ·‖) _ _).trans_le ((prod_le_prod (fun _ _ ↦ by positivity) fun p _ ↦ ((hasSum_geometric_of_lt_one (norm_nonneg _) (h p)).summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ((tsum_geometric_of_lt_one (norm_nonneg _) (h p)).trans (?_ : _ = exp (-log (1 + -‖a p‖))))).trans ?_)
      · rw [exp_neg, exp_log (by linarith [h p]), sub_eq_add_neg]
      · rw [← exp_sum]
        exact exp_le_exp.2 ((summable_log_one_add_of_summable g.neg).neg.sum_le_tsum _ fun p _ ↦ neg_nonneg.2 (log_nonpos (by linarith [h p]) (by simp)))
    refine ⟨S, (closed_nhds_basis _).tendsto_right_iff.2 fun V ⟨v, c⟩ ↦ ?_⟩
    have := S.of_norm.hasSum.comp t
    rw [← prod_atTop_atTop_eq] at this
    exact (this.eventually_mem v).curry.mono fun T k ↦ c.mem_of_tendsto (tendsto_finsetProd _ fun p _ ↦ (hasSum_geometric_of_norm_lt_one (h p)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) (by simpa [B] using k)
  lift N to P → NNReal using fun p ↦ (one_pos.trans (h p)).le
  let φ : NNReal →* ℂ := ⟨⟨fun x ↦ ((x : ℝ) : ℂ) ^ (-s), by simp⟩, fun x y ↦ by simpa using Complex.mul_cpow_ofReal_nonneg x.2 y.2 _⟩
  have k (f : P →₀ ℕ) : (f.prod fun p e ↦ χ p ^ e) * ((f.prod fun p e ↦ (N p : ℝ) ^ e : ℝ) : ℂ) ^ (-s) = f.prod fun p e ↦ (χ p * φ (N p)) ^ e := by
    simp only [Finsupp.prod, mul_pow, prod_mul_distrib, ← map_pow]
    exact congrArg _ (.trans (by simp [φ, -map_prod, -map_pow]) (map_prod φ _ f.support))
  have l p : ‖χ p * φ (N p)‖ ≤ (N p : ℝ) ^ (-s.re) := by
    rw [norm_mul, show ‖φ (N p)‖ = _ from Complex.norm_cpow_eq_rpow_re_of_pos (one_pos.trans (h p)) _]
    exact mul_le_of_le_one_left (by positivity) (c p)
  have ⟨S, E⟩ := M _ (fun p ↦ (l p).trans_lt (rpow_lt_one_of_one_lt_of_neg (h p) (by linarith))) (g.of_nonneg_of_le (fun _ ↦ norm_nonneg _) l)
  simp only [k]
  exact ⟨S, E.multipliable, E.tprod_eq.symm⟩
