import OMAReductions.R_mo_461354_R1_H2_R1

-- Proof of mo-461354.R1.H2.R1.H3 (positive limiting log-weight density rules out gaps)
-- Credit: @andreafulcheri

open Filter Finset Topology

theorem OMA.solution : OMA.R_mo_461354_R1_H2_R1.H3 := by
  classical
  intro S c hc hlim t ht
  let A (n : ℕ) : ℝ := ∑ p ∈ (range n).filter (· ∈ S), Real.log p
  set ε : ℝ := c * (t - 1) / (2 * (t + 1)) with hε_def
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact div_pos (mul_pos hc (sub_pos.mpr ht)) (by linarith)
  have hε_lt_c : ε < c := by
    rw [hε_def, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (t + 1))]
    nlinarith
  have hc_sub_pos : 0 < c - ε := sub_pos.mpr hε_lt_c
  have h1 : ∀ᶠ n : ℕ in atTop, A n / (n : ℝ) < c + ε :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ n : ℕ in atTop, c - ε < A n / (n : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  let m (n : ℕ) : ℕ := ⌈t * (n : ℝ)⌉₊
  have hm_ge : ∀ n : ℕ, n ≤ m n := by
    intro n
    have hle : (n : ℝ) ≤ t * (n : ℝ) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast hle.trans (Nat.le_ceil (t * (n : ℝ)))
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono hm_ge tendsto_id
  have h2m : ∀ᶠ n : ℕ in atTop, c - ε < A (m n) / (m n : ℝ) :=
    hm_top.eventually h2
  filter_upwards [h1, h2m, eventually_ge_atTop 1] with n hn1 hn2 hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hmn_pos : (0 : ℝ) < (m n : ℝ) := by
    have : 1 ≤ m n := hn_ge.trans (hm_ge n)
    exact_mod_cast this
  have hAn_lt : A n < (c + ε) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hn1
  have hAmn_gt : (c - ε) * (m n : ℝ) < A (m n) := (lt_div_iff₀ hmn_pos).mp hn2
  have hceil : t * (n : ℝ) ≤ (m n : ℝ) := Nat.le_ceil (t * (n : ℝ))
  have hgap : (c + ε) * (n : ℝ) ≤ (c - ε) * (t * (n : ℝ)) := by
    have hcoef : c + ε ≤ (c - ε) * t := by
      have : (c - ε) * t - (c + ε) = c * (t - 1) - ε * (t + 1) := by ring
      have hεt : ε * (t + 1) = c * (t - 1) / 2 := by
        rw [hε_def]; field_simp
      linarith [mul_pos hc (sub_pos.mpr ht)]
    nlinarith
  have hAlt : A n < A (m n) := by
    calc A n < (c + ε) * (n : ℝ) := hAn_lt
      _ ≤ (c - ε) * (t * (n : ℝ)) := hgap
      _ ≤ (c - ε) * (m n : ℝ) := mul_le_mul_of_nonneg_left hceil hc_sub_pos.le
      _ < A (m n) := hAmn_gt
  have hsub : (range n).filter (· ∈ S) ⊆ (range (m n)).filter (· ∈ S) :=
    filter_subset_filter _ (range_mono (hm_ge n))
  have hne : (range (m n)).filter (· ∈ S) ≠ (range n).filter (· ∈ S) := by
    intro heq
    have : A (m n) = A n := by dsimp only [A]; rw [heq]
    linarith
  obtain ⟨p, hp_in, hp_out⟩ : ∃ p ∈ (range (m n)).filter (· ∈ S),
      p ∉ (range n).filter (· ∈ S) := by
    by_contra hall
    push Not at hall
    exact hne (Subset.antisymm hall hsub)
  have hp_lt_m : p < m n := mem_range.mp (mem_filter.mp hp_in).1
  have hp_S : p ∈ S := (mem_filter.mp hp_in).2
  have hp_ge_n : n ≤ p := by
    by_contra hlt
    push Not at hlt
    exact hp_out (mem_filter.mpr ⟨mem_range.mpr hlt, hp_S⟩)
  have hp_lt_tn : (p : ℝ) < t * (n : ℝ) := Nat.lt_ceil.mp hp_lt_m
  exact ⟨p, hp_S, hp_ge_n, hp_lt_tn⟩
