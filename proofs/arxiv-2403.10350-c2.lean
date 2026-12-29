import OMAStatements.S_arxiv_2403_10350_c2

namespace OMA.P_arxiv_2403_10350_c2

open OMA.S_arxiv_2403_10350_c2
open scoped Pointwise

lemma gap {d : ℕ} {G H : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsClosedCone G) (hH : IsClosedCone H) (h : G ∩ (-H) = ∅) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ G, ∀ y ∈ H, c * ‖y‖ ≤ ‖x + y‖ := by
  have hK : IsCompact ((H ∪ {0}) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (isCompact_sphere _ _).inter_left hH.isClosed
  have hK' := hK.neg
  have hdis : Disjoint (-((H ∪ {0}) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (G ∪ {0}) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, hx2⟩ hx3
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx2
    have h1 : x ∈ G := by simpa [hx0] using hx3
    have h2 : -x ∈ H := by simpa [hx0] using hx1
    have : x ∈ G ∩ (-H) := ⟨h1, h2⟩
    rw [h] at this
    exact this
  obtain ⟨r, hr, hr'⟩ := Metric.exists_pos_forall_lt_edist hK' hG.isClosed hdis
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  have hy0 : y ≠ 0 := fun e => hH.zero_notMem (e ▸ hy)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hyi : 0 < ‖y‖⁻¹ := inv_pos.mpr hyn
  have a1 : -(‖y‖⁻¹ • y) ∈ -((H ∪ {0}) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Set.neg_mem_neg]
    refine ⟨Or.inl (hH.smul_mem y hy _ hyi), ?_⟩
    simp [norm_smul, hyn.ne']
  have a2 := hr' _ a1 _ (Or.inl (hG.smul_mem x hx _ hyi))
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at a2
  have a3 : -(‖y‖⁻¹ • y) - ‖y‖⁻¹ • x = -(‖y‖⁻¹ • (x + y)) := by
    rw [smul_add]; abel
  rw [a3, norm_neg, norm_smul, norm_inv, norm_norm] at a2
  have := mul_le_mul_of_nonneg_right a2.le hyn.le
  calc (r : ℝ) * ‖y‖ ≤ ‖y‖⁻¹ * ‖x + y‖ * ‖y‖ := this
    _ = ‖x + y‖ := by field_simp

lemma toReal_sub {d : ℕ} (n k : Fin d → ℤ) : toReal (n - k) + toReal k = toReal n := by
  ext i
  simp [toReal]

lemma coord_le {d : ℕ} (k : Fin d → ℤ) (i : Fin d) : |(k i : ℝ)| ≤ ‖toReal k‖ := by
  simpa [toReal] using PiLp.norm_apply_le (toReal k) i

lemma one_le {d : ℕ} {n : Fin d → ℤ} (h : n ≠ 0) : 1 ≤ ‖toReal n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (coord_le n i)
  exact_mod_cast Int.one_le_abs hi

lemma count {d : ℕ} {G H : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsClosedCone G) (hH : IsClosedCone H) (h : G ∩ (-H) = ∅) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : Fin d → ℤ,
      {k : Fin d → ℤ | toReal (n - k) ∈ G ∧ toReal k ∈ H}.Finite ∧
      ({k : Fin d → ℤ | toReal (n - k) ∈ G ∧ toReal k ∈ H}.ncard : ℝ) ≤
        C * ‖toReal n‖ ^ d := by
  obtain ⟨c, hc, hgap⟩ := gap hG hH h
  refine ⟨(2 / c + 1) ^ d, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · have he : {k : Fin d → ℤ | toReal (n - k) ∈ G ∧ toReal k ∈ H} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨h1, h2⟩
      have h3 : toReal (n - k) = -toReal k := by
        ext i
        simp [toReal, hn]
      have : -toReal k ∈ G ∩ (-H) := ⟨h3 ▸ h1, by simpa using h2⟩
      rw [h] at this
      exact this
    rw [he]
    refine ⟨Set.finite_empty, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  · have hn1 := one_le hn
    set R : ℝ := ‖toReal n‖ / c with hR
    have hR0 : 0 ≤ R := by positivity
    have hsub : {k : Fin d → ℤ | toReal (n - k) ∈ G ∧ toReal k ∈ H} ⊆
        ↑(Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌊R⌋) ⌊R⌋) := by
      rintro k ⟨h1, h2⟩
      have h3 := hgap _ h1 _ h2
      rw [toReal_sub] at h3
      have h4 : ‖toReal k‖ ≤ R := by
        rw [hR, le_div_iff₀ hc]; linarith
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h5 := abs_le.mp ((coord_le k i).trans h4)
      have h6 : k i ≤ ⌊R⌋ := Int.le_floor.mpr h5.2
      have h7 : -k i ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith [h5.1])
      omega
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Fintype.card_piFinset_const, Int.card_Icc] at h1
    have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR0
    have h2 : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) ≤ (2 / c + 1) * ‖toReal n‖ := by
      have e : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) = 2 * (⌊R⌋ : ℝ) + 1 := by
        have : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℤ) = 2 * ⌊R⌋ + 1 := by omega
        exact_mod_cast this
      rw [e]
      have := Int.floor_le R
      calc 2 * (⌊R⌋ : ℝ) + 1 ≤ 2 * R + ‖toReal n‖ := by linarith
        _ = (2 / c + 1) * ‖toReal n‖ := by rw [hR]; ring
    calc _ ≤ (((⌊R⌋ + 1 - -⌊R⌋).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) ^ d := by push_cast; rfl
      _ ≤ ((2 / c + 1) * ‖toReal n‖) ^ d := by gcongr
      _ = _ := mul_pow _ _ _

end OMA.P_arxiv_2403_10350_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_10350_c2.main := by
  intro d _ G H hG hH h
  exact OMA.P_arxiv_2403_10350_c2.count hG hH h
