import OMAStatements.S_mo_140702
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Problem: Identification of a curious function
-- Upstream: formal-conjectures statements/mo-140702.lean:0 (declaration OMA.S_mo_140702.main)

open MeasureTheory Set ProbabilityTheory OMA.S_mo_140702
open scoped ENNReal BigOperators

namespace OMA

lemma betaPoly (a b : ℕ) :
    (∫ p : ℝ in (0 : ℝ)..1, p ^ a * (1 - p) ^ b) =
      (↑a.factorial * ↑b.factorial : ℝ) / ↑(a + b + 1).factorial := by
  have ha : 0 < ((a : ℂ) + 1).re := by simp; positivity
  have hb : 0 < ((b : ℂ) + 1).re := by simp; positivity
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  have hab : (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [hab, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  have hc : (∫ p : ℝ in (0 : ℝ)..1, (p : ℂ) ^ a * (1 - (p : ℂ)) ^ b) =
      Complex.ofReal (∫ p : ℝ in (0 : ℝ)..1, p ^ a * (1 - p) ^ b) := by
    rw [← intervalIntegral.integral_ofReal]
    push_cast
    rfl
  have hn : (↑(a + b + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [hc, mul_comm (↑(a + b + 1).factorial : ℂ)] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    (eq_div_iff_mul_eq hn).mpr h.symm

lemma betaPoly_lintegral (N a : ℕ) (ha : a ≤ N) :
    (∫⁻ p in Ioc (0 : ℝ) 1, ENNReal.ofReal (p ^ a * (1 - p) ^ (N - a))) =
      ((↑(N + 1) : ℝ≥0∞) * ↑(N.choose a))⁻¹ := by
  have hc : Continuous (fun p : ℝ => p ^ a * (1 - p) ^ (N - a)) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hc.intervalIntegrable (μ := volume) 0 1)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun p : ℝ => p ^ a * (1 - p) ^ (N - a)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    exact mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,
    ← intervalIntegral.integral_of_le zero_le_one, betaPoly, Nat.add_sub_of_le ha, Nat.factorial_succ]
  have hchoose : (0 : ℝ) < ↑(N.choose a) := by exact_mod_cast Nat.choose_pos ha
  have hm : (↑(N.choose a) : ℝ) * ↑a.factorial * ↑(N-a).factorial = ↑N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have he : (↑a.factorial * ↑(N-a).factorial : ℝ) / ↑((N + 1) * N.factorial) =
      ((↑(N + 1) : ℝ) * ↑(N.choose a))⁻¹ := by
    push_cast
    field_simp
    linear_combination hm
  rw [he, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_natCast]

def firstDown (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

lemma firstDown_union (w : ℕ → Bool) : lexBelow w = ⋃ n, firstDown w n := by
  ext v
  simp only [lexBelow, Set.mem_ofPred_eq, mem_iUnion, firstDown]

lemma firstDown_disjoint (w : ℕ → Bool) : Pairwise (Function.onFun Disjoint (firstDown w)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro v hi hj
  rcases hi with ⟨hvi, hwi, hi⟩
  rcases hj with ⟨hvj, hwj, hj⟩
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [hvi, hwi] using hj i h
  · simpa [hvj, hwj] using hi j h

lemma firstDown_pi (w : ℕ → Bool) (n : ℕ) (h : w n = true) :
    firstDown w n = (↑(Finset.range (n + 1)) : Set ℕ).pi
      (fun j => {if j = n then false else w j}) := by
  ext v
  simp only [firstDown, Set.mem_ofPred_eq, mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff, h, true_and]
  constructor
  · rintro ⟨hn, hw⟩ i hi
    by_cases he : i = n
    · simpa [he] using hn
    · simpa [he] using hw i (by omega)
  · intro hv
    refine ⟨by simpa using hv n (by omega), ?_⟩
    intro j hj
    simpa [show j ≠ n by omega] using hv j (by omega)

lemma firstDown_measurable (w : ℕ → Bool) (n : ℕ) : MeasurableSet (firstDown w n) := by
  by_cases h : w n = true
  · rw [firstDown_pi w n h]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  · have he : firstDown w n = ∅ := by ext; simp [firstDown, h]
    rw [he]
    exact MeasurableSet.empty

def digitTerm (w : ℕ → Bool) (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
    if w n = true then
      ENNReal.ofReal (p ^ earlierOnes w n * (1 - p) ^ (n + 1 - earlierOnes w n)) else 0

lemma firstDown_measure (w : ℕ → Bool) (n : ℕ) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    biasedDigits p (firstDown w n) = digitTerm w n p := by
  unfold digitTerm
  by_cases h : w n = true
  · rw [if_pos h, firstDown_pi w n h, biasedDigits,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_range_succ]
    rw [Set.projIcc_of_mem _ (Ioc_subset_Icc_self hp)]
    have hmass (c : Bool) :
        bernoulliMeasure true false (⟨p, Ioc_subset_Icc_self hp⟩ : unitInterval) {c} =
          if c = true then ENNReal.ofReal p else ENNReal.ofReal (1-p) := by
      cases c <;> simp [unitInterval.toNNReal, unitInterval.symm, ENNReal.ofReal, Real.toNNReal,
        max_eq_left hp.1.le, max_eq_left (sub_nonneg.mpr hp.2)] <;> rfl
    have hlast : (if n = n then false else w n) = false := if_pos rfl
    rw [hlast]
    simp only [hmass, Bool.false_eq_true, if_false]
    have he (i : ℕ) (hi : i ∈ Finset.range n) : i ≠ n := by
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (he i hi)]), Finset.prod_ite]
    simp only [Finset.prod_const]
    have hcount := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => w i = true)
    rw [← earlierOnes] at hcount ⊢
    simp only [Finset.card_range] at hcount
    rw [mul_assoc, ← pow_succ, show ((Finset.range n).filter (fun i => ¬ w i = true)).card + 1 = n + 1 - earlierOnes w n by omega,
      ← ENNReal.ofReal_pow hp.1.le, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2), ← ENNReal.ofReal_mul (pow_nonneg hp.1.le _)]
  · have he : firstDown w n = ∅ := by ext; simp [firstDown, h]
    simp [he, h]

lemma firstDown_tsum (w : ℕ → Bool) (p : ℝ) :
    biasedDigits p (lexBelow w) = ∑' n, biasedDigits p (firstDown w n) := by
  rw [firstDown_union, measure_iUnion (firstDown_disjoint w) (firstDown_measurable w)]

lemma digitTerm_measurable (w : ℕ → Bool) (n : ℕ) : Measurable (digitTerm w n) := by
  change Measurable (fun p => digitTerm w n p)
  by_cases h : w n = true
  · simp only [digitTerm, h, if_true]
    exact (show Continuous (fun p : ℝ => p ^ earlierOnes w n * (1 - p) ^ (n + 1 - earlierOnes w n)) by fun_prop).measurable.ennreal_ofReal
  · simpa only [digitTerm, if_neg h] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ≥0∞)))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro w
  have he : (∫⁻ p in Ioc (0 : ℝ) 1, biasedDigits p (lexBelow w)) =
      ∫⁻ p in Ioc (0 : ℝ) 1, ∑' n, OMA.digitTerm w n p := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    rw [OMA.firstDown_tsum]
    exact tsum_congr (fun n => OMA.firstDown_measure w n hp)
  rw [he, lintegral_tsum (fun n => (OMA.digitTerm_measurable w n).aemeasurable)]
  apply tsum_congr
  intro n
  by_cases h : w n = true
  · simp only [OMA.digitTerm, h, if_true]
    apply (OMA.betaPoly_lintegral (n + 1) (earlierOnes w n) ?_).symm
    have hc := Finset.card_filter_le (s := Finset.range n) (fun i => w i = true)
    rw [← earlierOnes, Finset.card_range] at hc
    omega
  · simp [OMA.digitTerm, h]
