import OMAStatements.S_mo_124111_c2

namespace OMA.P_mo_124111_c2

open MeasureTheory ProbabilityTheory Polynomial Polynomial.Chebyshev Set

/-- Chebyshev nodes: the sum of the reciprocal absolute Lagrange denominators. -/
lemma sum_nodes (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (∏ j ∈ (Finset.range (n + 1)).erase i, |node n i - node n j|)⁻¹ = 2 ^ (n - 1) := by
  have hdeg : (T ℝ (n : ℤ)).degree < ((Finset.range (n + 1)).card : ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [natDegree_T]
    exact_mod_cast Nat.lt_succ_self n
  have hinj : Set.InjOn (node n) (Finset.range (n + 1) : Finset ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (node_lt (by omega) h).ne'
    · exact h
    · exact absurd hab (node_lt (by omega) h).ne
  have h := Lagrange.coeff_eq_sum hinj hdeg
  have hc : (T ℝ (n : ℤ)).coeff n = 2 ^ (n - 1) := by
    have := leadingCoeff_T ℝ (n : ℤ)
    rwa [leadingCoeff, natDegree_T, Int.natAbs_natCast] at this
  rw [Finset.card_range, Nat.add_sub_cancel, hc] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  rw [eval_T_real_node (by simpa using hi'), ← Finset.abs_prod]
  have hp := zero_lt_prod_node_sub_node hi'
  rcases neg_one_pow_eq_or ℝ i with h1 | h1
  · rw [h1] at hp ⊢
    rw [abs_of_pos (by linarith)]; simp
  · rw [h1] at hp ⊢
    rw [abs_of_neg (by linarith)]
    rw [div_eq_mul_inv, inv_neg]; ring

/-- A compact set of measure `L` contains points as spread out as any points of `[0, L]`. -/
lemma spread {S : Set ℝ} (hS : IsCompact S) (hL : 0 < volume.real S) :
    ∃ f : ℝ → ℝ, ∀ t ∈ Icc 0 (volume.real S), f t ∈ S ∧
      ∀ s ∈ Icc 0 (volume.real S), |t - s| ≤ |f t - f s| := by
  have hfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
  have hfin' : ∀ x, volume (S ∩ Iic x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  set F : ℝ → ℝ := fun x => volume.real (S ∩ Iic x) with hF
  have hstep : ∀ x y, x ≤ y → F x ≤ F y ∧ F y ≤ F x + (y - x) := by
    intro x y hxy
    constructor
    · exact measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy)) (hfin' y)
    · have h1 : S ∩ Iic y ⊆ (S ∩ Iic x) ∪ Ioc x y := by
        intro z hz
        by_cases h : z ≤ x
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨not_le.1 h, hz.2⟩
      calc F y ≤ volume.real ((S ∩ Iic x) ∪ Ioc x y) :=
            measureReal_mono h1 (by
              refine (measure_union_lt_top (hfin' x).lt_top ?_).ne
              simp)
        _ ≤ F x + volume.real (Ioc x y) := measureReal_union_le _ _
        _ = F x + (y - x) := by rw [Real.volume_real_Ioc_of_le hxy]
  have hlip : ∀ x y, |F x - F y| ≤ |x - y| := by
    intro x y
    rcases le_total x y with h | h
    · obtain ⟨h1, h2⟩ := hstep x y h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · obtain ⟨h1, h2⟩ := hstep y x h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hcont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    simpa [Real.dist_eq] using hlip x y
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h] at hL
    · exact h
  have hsurj : ∀ t ∈ Icc 0 (volume.real S), ∃ x ∈ S, F x = t := by
    intro t ht
    have hinf : F (sInf S) = 0 := by
      have : S ∩ Iic (sInf S) ⊆ {sInf S} := fun z hz =>
        le_antisymm hz.2 (csInf_le hS.bddBelow hz.1)
      have h2 : volume (S ∩ Iic (sInf S)) = 0 := measure_mono_null this (by simp)
      simp [hF, measureReal_def, h2]
    have hsup : F (sSup S) = volume.real S := by
      have : S ∩ Iic (sSup S) = S := inter_eq_left.2 fun z hz => le_csSup hS.bddAbove hz
      simp [hF, this]
    have hle : sInf S ≤ sSup S := csInf_le_csSup hne hS.bddBelow hS.bddAbove
    obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc hle hcont.continuousOn
      (by rw [hinf, hsup]; exact ht)
    have hcomp : IsCompact (S ∩ Iic y) := hS.inter_right isClosed_Iic
    have hne' : (S ∩ Iic y).Nonempty := ⟨sInf S, hS.sInf_mem hne, hy.1⟩
    have hm := hcomp.sSup_mem hne'
    refine ⟨sSup (S ∩ Iic y), hm.1, ?_⟩
    rw [← hyt]
    have : S ∩ Iic (sSup (S ∩ Iic y)) = S ∩ Iic y := by
      ext z
      exact ⟨fun hz => ⟨hz.1, le_trans (mem_Iic.1 hz.2) (mem_Iic.1 hm.2)⟩, fun hz => ⟨hz.1, le_csSup hcomp.bddAbove hz⟩⟩
    simp only [hF, this]
  choose! f hfS hfF using hsurj
  refine ⟨f, fun t ht => ⟨hfS t ht, fun s hs => ?_⟩⟩
  have := hlip (f t) (f s)
  rwa [hfF t ht, hfF s hs] at this

/-- The measure bound for a compact set on which a monic polynomial is small. -/
lemma measure_bound {S : Set ℝ} (hS : IsCompact S) {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = n) {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ x ∈ S, |p.eval x| ≤ ε) :
    (volume.real S / 2) ^ n ≤ 2 ^ (n - 1) * ε := by
  rcases (measureReal_nonneg (μ := volume) (s := S)).eq_or_lt with hL | hL
  · rw [← hL, zero_div, zero_pow (by omega)]; positivity
  obtain ⟨f, hf⟩ := spread hS hL
  set L := volume.real S
  have hmem : ∀ i, L / 2 * (1 + node n i) ∈ Icc 0 L := by
    intro i
    obtain ⟨h1, h2⟩ := node_mem_Icc (n := n) (i := i)
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith
  set v : ℕ → ℝ := fun i => f (L / 2 * (1 + node n i)) with hv
  have hsp : ∀ i j, L / 2 * |node n i - node n j| ≤ |v i - v j| := by
    intro i j
    have := (hf _ (hmem i)).2 _ (hmem j)
    rwa [show L / 2 * (1 + node n i) - L / 2 * (1 + node n j) = L / 2 * (node n i - node n j) by
      ring, abs_mul, abs_of_pos (by linarith : 0 < L / 2)] at this
  have hnode : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), i ≠ j →
      0 < |node n i - node n j| := by
    intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    rw [abs_pos, sub_ne_zero]
    rcases lt_or_gt_of_ne hab with h | h
    · exact (node_lt (by omega) h).ne'
    · exact (node_lt (by omega) h).ne
  have hinj : Set.InjOn v (Finset.range (n + 1) : Finset ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hnode a (by simpa using ha) b (by simpa using hb) hne
    have h2 := hsp a b
    rw [hab, sub_self, abs_zero] at h2
    have : 0 < L / 2 * |node n a - node n b| := by positivity
    linarith
  have hdeg : p.degree < ((Finset.range (n + 1)).card : ℕ) := by
    rw [Finset.card_range, degree_eq_natDegree hp.ne_zero, hd]
    exact_mod_cast Nat.lt_succ_self n
  have hsum := Lagrange.coeff_eq_sum hinj hdeg
  have hc : p.coeff n = 1 := by rw [← hd]; exact hp
  rw [Finset.card_range, Nat.add_sub_cancel, hc] at hsum
  have hL2 : 0 < (L / 2) ^ n := by positivity
  have key : (1 : ℝ) ≤ ε * ((L / 2) ^ n)⁻¹ * 2 ^ (n - 1) := by
    rw [← sum_nodes n, Finset.mul_sum]
    calc (1 : ℝ) = |∑ i ∈ Finset.range (n + 1), eval (v i) p /
            ∏ j ∈ (Finset.range (n + 1)).erase i, (v i - v j)| := by rw [← hsum, abs_one]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hcard : ((Finset.range (n + 1)).erase i).card = n := by
          rw [Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
        have hprod : (L / 2) ^ n * ∏ j ∈ (Finset.range (n + 1)).erase i, |node n i - node n j|
            ≤ ∏ j ∈ (Finset.range (n + 1)).erase i, |v i - v j| := by
          have hconst : (L / 2) ^ n = ∏ _j ∈ (Finset.range (n + 1)).erase i, L / 2 := by
            rw [Finset.prod_const, hcard]
          rw [hconst, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hsp i j
        have hpos : 0 < ∏ j ∈ (Finset.range (n + 1)).erase i, |node n i - node n j| :=
          Finset.prod_pos fun j hj => hnode i hi j (Finset.mem_of_mem_erase hj)
            (Finset.ne_of_mem_erase hj).symm
        rw [abs_div, Finset.abs_prod, mul_assoc, ← mul_inv, div_eq_mul_inv]
        exact mul_le_mul (h _ (hf _ (hmem i)).1) (inv_anti₀ (by positivity) hprod)
          (by positivity) h0
  have := mul_le_mul_of_nonneg_left key hL2.le
  field_simp at this
  linarith

lemma probSmall_eq (p : ℝ[X]) (ε : ℝ) :
    OMA.S_mo_124111_c2.probSmall p ε = volume.real (Icc (-1 : ℝ) 1 ∩ {x | |p.eval x| ≤ ε}) / 2 := by
  unfold OMA.S_mo_124111_c2.probSmall
  rw [measureReal_def, cond_apply measurableSet_Icc, ENNReal.toReal_mul, Real.volume_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num), measureReal_def]
  norm_num
  ring

end OMA.P_mo_124111_c2

open MeasureTheory ProbabilityTheory Polynomial Polynomial.Chebyshev Set OMA.P_mo_124111_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_124111_c2.main := by
  intro n hn ε h0 h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : n ≠ 0 := by omega
  set r : ℝ := (2 : ℝ) ^ (1 - 1 / (n : ℝ)) * ε ^ (1 / (n : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrn : r ^ n = 2 ^ (n - 1) * ε := by
    rw [hr, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (ε ^ _),
      ← Real.rpow_mul h0, one_div_mul_cancel hn0, Real.rpow_one, ← Real.rpow_natCast 2 (n - 1),
      Nat.cast_sub hn]
    congr 2
    field_simp
    simp
  constructor
  · rcases h0.eq_or_lt with h | hpos
    · refine ⟨X ^ n, monic_X_pow n, natDegree_X_pow n, ?_⟩
      have hr' : r = 0 := by
        rw [← h, mul_zero] at hrn
        exact pow_eq_zero_iff hn1 |>.1 hrn
      rw [hr', probSmall_eq, ← h]
      have : volume (Icc (-1 : ℝ) 1 ∩ {x | |(X ^ n : ℝ[X]).eval x| ≤ 0}) = 0 := by
        refine measure_mono_null (t := {0}) ?_ (by simp)
        rintro x ⟨-, hx⟩
        have hx' : x ^ n = 0 := abs_nonpos_iff.1 (by simpa using hx)
        exact (pow_eq_zero_iff hn1).1 hx'
      simp only [measureReal_def, this, ENNReal.toReal_zero, zero_div]
    · have hrpos : 0 < r := by positivity
      have hr1 : r ≤ 1 := by
        have : r ^ n ≤ 1 := by
          rw [hrn]
          calc (2 : ℝ) ^ (n - 1) * ε ≤ 2 ^ (n - 1) * (2 : ℝ) ^ (1 - (n : ℝ)) := by gcongr
            _ = 1 := by
              rw [← Real.rpow_natCast 2 (n - 1), ← Real.rpow_add (by norm_num), Nat.cast_sub hn]
              simp
        exact (pow_le_one_iff_of_nonneg hr0 hn1).1 this
      have hlin : (C r⁻¹ * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hrpos.ne')
      have hTd : (T ℝ (n : ℤ)).natDegree = n := by rw [natDegree_T, Int.natAbs_natCast]
      refine ⟨C ε * (T ℝ (n : ℤ)).comp (C r⁻¹ * X), ?_, ?_, ?_⟩
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hlin]; norm_num),
          hTd, leadingCoeff_T, Int.natAbs_natCast, leadingCoeff_C_mul_X, inv_pow, hrn]
        field_simp
      · rw [natDegree_C_mul hpos.ne', natDegree_comp, hTd, hlin, mul_one]
      · rw [probSmall_eq]
        have : Icc (-1 : ℝ) 1 ∩ {x | |(C ε * (T ℝ (n : ℤ)).comp (C r⁻¹ * X)).eval x| ≤ ε}
            = Icc (-r) r := by
          ext x
          have h2 : |(C ε * (T ℝ (n : ℤ)).comp (C r⁻¹ * X)).eval x| ≤ ε ↔ |x| ≤ r := by
            rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, abs_mul, abs_of_pos hpos,
              mul_le_iff_le_one_right hpos,
              ← abs_eval_T_real_le_one_iff (by exact_mod_cast hn1), abs_mul, abs_inv,
              abs_of_pos hrpos, inv_mul_le_iff₀ hrpos, mul_one]
          rw [mem_inter_iff, mem_ofPred_eq, h2, abs_le, mem_Icc, mem_Icc]
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
        rw [this, Real.volume_real_Icc_of_le (by linarith)]
        ring
  · rintro q ⟨p, hp, hd, rfl⟩
    rw [probSmall_eq]
    have hcl : IsClosed {x : ℝ | |p.eval x| ≤ ε} :=
      isClosed_le (by fun_prop) continuous_const
    have := measure_bound ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).inter_right hcl) hn hp hd h0 fun x hx => hx.2
    rw [← hrn] at this
    exact (pow_le_pow_iff_left₀ (by positivity) hr0 hn1).1 this
