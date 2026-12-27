import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1

-- Proof of oeis-a390642.R1.H1.R1.H2.R1.H2
-- Extract simultaneous lower and upper envelopes at scale q = floor(N / (m + 1))
-- along a subsequence of indices N where the cumulative excess is at most delta * N^3.
-- Any overshoot u i > c * ((i + q)^2 + q^2) with i <= m * q persists by monotonicity
-- across the interval [i, i + q) of length q, creating positive excess at least c * q^3,
-- which cannot be cancelled by the negative part of order delta * N^3 + c * N0^3.

open Filter Finset

theorem OMA.solution : OMA.R_oeis_a390642_R1_H1_R1_H2_R1.H2 := by
  intro u c hmono hc hlo havg m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have he1 : 0 < c / (m : ℝ) ^ 2 := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlo (c / (m : ℝ) ^ 2) he1)
  let delta : ℝ := c / (4 * ((m : ℝ) + 2) ^ 3)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlo delta hdelta)
  let Q : ℕ := max (max N1 (m + 1)) (2 * N0 + 2)
  have hfreq := (havg delta hdelta).and_eventually (eventually_ge_atTop ((m + 1) * Q))
  obtain ⟨N, hN_sum, hN_ge⟩ := hfreq.exists
  let q : ℕ := N / (m + 1)
  have hq_ge_Q : Q ≤ q := by
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by simpa [Nat.mul_comm] using hN_ge)
  have hq_N1 : N1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge_Q
  have hq_m : m + 1 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge_Q
  have hq_N0 : 2 * N0 + 2 ≤ q := le_trans (le_max_right _ _) hq_ge_Q
  have hq_pos : 0 < q := by omega
  have hmq_le_N : (m + 1) * q ≤ N := Nat.mul_div_le N (m + 1)
  have hN_le : N ≤ (m + 2) * q := by
    have hrem : N % (m + 1) < m + 1 := Nat.mod_lt N (Nat.succ_pos m)
    have hdiv : (m + 1) * q + N % (m + 1) = N := Nat.div_add_mod N (m + 1)
    nlinarith
  have hN_cast : (N : ℝ) ≤ ((m : ℝ) + 2) * (q : ℝ) := by exact_mod_cast hN_le
  have hdeltaN3 : delta * (N : ℝ) ^ 3 ≤ (c / 4) * (q : ℝ) ^ 3 := by
    have hpow : (N : ℝ) ^ 3 ≤ (((m : ℝ) + 2) * (q : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) hN_cast 3
    have hmul := mul_le_mul_of_nonneg_left hpow hdelta.le
    refine hmul.trans_eq ?_
    dsimp only [delta]
    have hne : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  refine ⟨q, hq_pos, ?_, ?_⟩
  · have hmq_ge : N1 ≤ m * q := le_trans hq_N1 (Nat.le_mul_of_pos_left q hm)
    have hlow := hN1 (m * q) hmq_ge
    refine le_trans ?_ hlow
    have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  · intro i hi
    by_contra! hgt
    let f : ℕ → ℝ := fun j => (u j : ℝ) - c * (j : ℝ) ^ 2
    let S : Finset ℕ := Finset.Ico i (i + q)
    have hS_sub : S ⊆ range N := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      nlinarith
    have hS_card : S.card = q := by
      simp [S]
    have hS_lb : c * (q : ℝ) ^ 3 ≤ ∑ j ∈ S, f j := by
      have hterm : ∀ j ∈ S, c * (q : ℝ) ^ 2 ≤ f j := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have huj : (u i : ℝ) ≤ (u j : ℝ) := by exact_mod_cast hmono hj.1
        have hj_le : (j : ℝ) ≤ (i : ℝ) + (q : ℝ) := by
          exact_mod_cast hj.2.le
        have hjsq : (j : ℝ) ^ 2 ≤ ((i : ℝ) + (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
        dsimp only [f]
        nlinarith
      calc
        c * (q : ℝ) ^ 3 = (q : ℝ) * (c * (q : ℝ) ^ 2) := by ring
        _ = (S.card : ℝ) * (c * (q : ℝ) ^ 2) := by rw [hS_card]
        _ = ∑ _j ∈ S, c * (q : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, f j := Finset.sum_le_sum hterm
    let T : Finset ℕ := range N \ S
    have hT_lb : -(c * (N0 : ℝ) ^ 3) - delta * (N : ℝ) ^ 3 ≤ ∑ j ∈ T, f j := by
      let g1 : ℕ → ℝ := fun j => if j < N0 then -(c * (N0 : ℝ) ^ 2) else 0
      let g2 : ℕ → ℝ := fun _ => -(delta * (N : ℝ) ^ 2)
      have hterm : ∀ j ∈ T, g1 j + g2 j ≤ f j := by
        intro j hj
        have hjN : j < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
        have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN.le
        have hjsq_N : (j : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
        by_cases hlt : j < N0
        · have hj_le0 : (j : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hlt.le
          have hjsq_0 : (j : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le0 2
          have hu_nn : (0 : ℝ) ≤ (u j : ℝ) := Nat.cast_nonneg _
          dsimp only [g1, g2, f]
          rw [if_pos hlt]
          nlinarith
        · have hge0 : N0 ≤ j := Nat.le_of_not_lt hlt
          have hlow := hN0 j hge0
          dsimp only [g1, g2, f]
          rw [if_neg hlt]
          nlinarith
      have hg1_lb : -(c * (N0 : ℝ) ^ 3) ≤ ∑ j ∈ T, g1 j := by
        calc
          -(c * (N0 : ℝ) ^ 3) = (N0 : ℝ) * -(c * (N0 : ℝ) ^ 2) := by ring
          _ = ((range N0).card : ℝ) * -(c * (N0 : ℝ) ^ 2) := by rw [Finset.card_range]
          _ = ∑ _j ∈ range N0, -(c * (N0 : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j ∈ range N0, g1 j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [g1, Finset.mem_range.mp hj]
          _ ≤ ∑ j ∈ T, g1 j := by
            have h1 : ∑ j ∈ T, g1 j = ∑ j ∈ T ∩ range N0, g1 j := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun j hjT hjnot => ?_
              have hnot : ¬ j < N0 := by
                intro hlt
                exact hjnot (Finset.mem_inter.mpr ⟨hjT, Finset.mem_range.mpr hlt⟩)
              simp [g1, hnot]
            rw [h1]
            have hsub : T ∩ range N0 ⊆ range N0 := Finset.inter_subset_right
            rw [← Finset.sum_sdiff hsub]
            have hnonpos : ∑ j ∈ range N0 \ (T ∩ range N0), g1 j ≤ 0 := by
              refine Finset.sum_nonpos fun j hj => ?_
              have hlt : j < N0 := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
              simp only [g1, if_pos hlt]
              nlinarith
            linarith
      have hg2_lb : -(delta * (N : ℝ) ^ 3) ≤ ∑ j ∈ T, g2 j := by
        have hcard : (T.card : ℝ) ≤ (N : ℝ) := by
          have hcT : T.card ≤ (range N).card := Finset.card_le_card Finset.sdiff_subset
          rw [Finset.card_range] at hcT
          exact_mod_cast hcT
        have hdN2 : 0 ≤ delta * (N : ℝ) ^ 2 := by positivity
        calc
          -(delta * (N : ℝ) ^ 3) = (N : ℝ) * -(delta * (N : ℝ) ^ 2) := by ring
          _ ≤ (T.card : ℝ) * -(delta * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonpos_right hcard (neg_nonpos.mpr hdN2)
          _ = ∑ j ∈ T, g2 j := by simp [g2, Finset.sum_const, nsmul_eq_mul]
      calc
        -(c * (N0 : ℝ) ^ 3) - delta * (N : ℝ) ^ 3
          ≤ (∑ j ∈ T, g1 j) + (∑ j ∈ T, g2 j) := by linarith
        _ = ∑ j ∈ T, (g1 j + g2 j) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ j ∈ T, f j := Finset.sum_le_sum hterm
    have hsplit : (∑ j ∈ T, f j) + (∑ j ∈ S, f j) = ∑ j ∈ range N, f j :=
      Finset.sum_sdiff hS_sub
    have htotal : c * (q : ℝ) ^ 3 - c * (N0 : ℝ) ^ 3 - delta * (N : ℝ) ^ 3 ≤
        delta * (N : ℝ) ^ 3 := by
      change ∑ j ∈ range N, f j ≤ delta * (N : ℝ) ^ 3 at hN_sum
      linarith
    have hq_cube : 2 * (N0 : ℝ) ^ 3 < (q : ℝ) ^ 3 := by
      have hq_real : (2 * (N0 : ℝ) + 2) ≤ (q : ℝ) := by exact_mod_cast hq_N0
      have hN0_nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
      have hpow : (2 * (N0 : ℝ) + 2) ^ 3 ≤ (q : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hq_real 3
      have hexp : 2 * (N0 : ℝ) ^ 3 < (2 * (N0 : ℝ) + 2) ^ 3 := by
        have hpos : 0 < 6 * (N0 : ℝ) ^ 3 + 24 * (N0 : ℝ) ^ 2 + 24 * (N0 : ℝ) + 8 := by positivity
        linarith [show (2 * (N0 : ℝ) + 2) ^ 3 = 8 * (N0 : ℝ) ^ 3 + 24 * (N0 : ℝ) ^ 2 + 24 * (N0 : ℝ) + 8 by ring]
      exact lt_of_lt_of_le hexp hpow
    nlinarith
