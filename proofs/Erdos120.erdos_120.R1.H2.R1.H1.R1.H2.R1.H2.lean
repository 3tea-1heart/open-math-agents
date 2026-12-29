import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

-- Proof Erdos120.erdos_120.R1.H2.R1.H1.R1.H2.R1.H2:
-- Define U as the union of L * S.card open balls of radius (4 + 3 * v 0) / (a l * M)
-- centered at (s - b l) / (a l * M). Since a l ≥ 1, each ball has volume at most
-- 2 * ((4 + 3 * v 0) / M), and the five floor rounding errors sum strictly below
-- 4 + 3 * v 0.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H2

open MeasureTheory Finset

end OMA.P_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H2

open MeasureTheory Finset OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1 in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro v B M L N S a b hv hM ha hhit
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hv0 : 0 ≤ v 0 := (abs_nonneg _).trans (hv 0)
  have hR_pos : 0 < 4 + 3 * v 0 := by linarith
  let U : Set ℝ :=
    ⋃ l : Fin L, ⋃ s ∈ S,
      Metric.ball (((s - b l : ℤ) : ℝ) / (a l * M)) ((4 + 3 * v 0) / (a l * M))
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun l => isOpen_biUnion fun s _ => Metric.isOpen_ball
  · calc volume U
        ≤ ∑' l : Fin L, volume (⋃ s ∈ S,
            Metric.ball (((s - b l : ℤ) : ℝ) / (a l * M)) ((4 + 3 * v 0) / (a l * M))) :=
          measure_iUnion_le _
      _ = ∑ l : Fin L, volume (⋃ s ∈ S,
            Metric.ball (((s - b l : ℤ) : ℝ) / (a l * M)) ((4 + 3 * v 0) / (a l * M))) :=
          tsum_fintype _
      _ ≤ ∑ l : Fin L, ∑ s ∈ S,
            volume (Metric.ball (((s - b l : ℤ) : ℝ) / (a l * M)) ((4 + 3 * v 0) / (a l * M))) :=
          sum_le_sum fun l _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _l : Fin L, ∑ _s ∈ S, ENNReal.ofReal (2 * ((4 + 3 * v 0) / M)) := by
          refine sum_le_sum fun l _ => sum_le_sum fun s _ => ?_
          rw [Real.volume_ball]
          apply ENNReal.ofReal_le_ofReal
          have hal : 1 ≤ a l := (ha l).1
          have hden : (M : ℝ) ≤ a l * M := by nlinarith
          have hle : (4 + 3 * v 0) / (a l * M) ≤ (4 + 3 * v 0) / M :=
            div_le_div_of_nonneg_left hR_pos.le hM' hden
          linarith
      _ = ENNReal.ofReal ((L : ℝ) * S.card * (2 * ((4 + 3 * v 0) / M))) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hnn : 0 ≤ 2 * ((4 + 3 * v 0) / M) := by positivity
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · intro t y ht ht' hy
    let j : ℤ := ⌊t * M⌋
    let x : ℤ := ⌊y * M⌋
    have hjb := floor_band (m := M) (n := B * M) (z := t * M)
      (by rw [abs_mul, abs_of_pos hM']; nlinarith)
      (by rw [abs_mul, abs_of_pos hM']; push_cast; nlinarith)
    have hxb1 : (0 : ℝ) ≤ (x : ℝ) := by
      have : (0 : ℤ) ≤ x := Int.floor_nonneg.mpr (mul_nonneg hy.1 hM'.le)
      exact_mod_cast this
    have hxb2 : (x : ℝ) ≤ (M : ℝ) :=
      (Int.floor_le (y * M)).trans (by nlinarith [hy.2])
    obtain ⟨l, i, hi, hmem⟩ := hhit j x hjb.1 (by have := hjb.2; push_cast at this; linarith) hxb1 hxb2
    let s : ℤ := ⌊a l * x⌋ + b l + ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋
    refine ⟨i, hi, Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨s, hmem, ?_⟩⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have ha1 : 1 ≤ a l := (ha l).1
    have ha2 : a l ≤ 2 := (ha l).2
    have ham_pos : 0 < a l * M := by positivity
    have hsub_eq : y + t * (v i - v 0) - ((s - b l : ℤ) : ℝ) / (a l * M) =
        (a l * (y * M - x) + (a l * x - ⌊a l * x⌋) +
         a l * (t * M - j) * (v i - v 0) + (a l * j - ⌊a l * j⌋) * (v i - v 0) +
         ((⌊a l * j⌋ : ℝ) * (v i - v 0) - ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋)) / (a l * M) := by
      have hs : ((s - b l : ℤ) : ℝ) = (⌊a l * x⌋ : ℝ) + (⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋ : ℝ) := by
        simp only [s]; push_cast; ring
      rw [hs]
      field_simp
      ring
    rw [hsub_eq, abs_div, abs_of_pos ham_pos]
    refine div_lt_div_of_pos_right ?_ ham_pos
    have e1 : |a l * (y * M - x)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      have h1 : 0 ≤ y * M - x := by linarith [Int.floor_le (y * M)]
      have h2 : y * M - x < 1 := by linarith [Int.lt_floor_add_one (y * M)]
      rw [abs_of_nonneg h1]; nlinarith
    have e2 : |a l * x - ⌊a l * x⌋| < 1 := by
      rw [abs_of_nonneg (by linarith [Int.floor_le (a l * x)])]
      linarith [Int.lt_floor_add_one (a l * x)]
    have e3 : |a l * (t * M - j) * (v i - v 0)| ≤ 2 * v 0 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
      have h1 : 0 ≤ t * M - j := by linarith [Int.floor_le (t * M)]
      have h2 : t * M - j < 1 := by linarith [Int.lt_floor_add_one (t * M)]
      rw [abs_of_nonneg h1]
      calc a l * (t * M - j) * |v i - v 0|
          ≤ 2 * 1 * v 0 := by
            apply mul_le_mul (by nlinarith) (hv i) (abs_nonneg _) (by positivity)
        _ = 2 * v 0 := by ring
    have e4 : |(a l * j - ⌊a l * j⌋) * (v i - v 0)| ≤ v 0 := by
      rw [abs_mul]
      have h1 : 0 ≤ a l * j - ⌊a l * j⌋ := by linarith [Int.floor_le (a l * j)]
      have h2 : a l * j - ⌊a l * j⌋ < 1 := by linarith [Int.lt_floor_add_one (a l * j)]
      rw [abs_of_nonneg h1]
      have hvi := hv i
      nlinarith [abs_nonneg (v i - v 0)]
    have e5 : |(⌊a l * j⌋ : ℝ) * (v i - v 0) - ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋| < 1 := by
      rw [abs_of_nonneg (by linarith [Int.floor_le ((⌊a l * j⌋ : ℝ) * (v i - v 0))])]
      linarith [Int.lt_floor_add_one ((⌊a l * j⌋ : ℝ) * (v i - v 0))]
    have htri : |a l * (y * M - x) + (a l * x - ⌊a l * x⌋) +
         a l * (t * M - j) * (v i - v 0) + (a l * j - ⌊a l * j⌋) * (v i - v 0) +
         ((⌊a l * j⌋ : ℝ) * (v i - v 0) - ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋)| ≤
        |a l * (y * M - x)| + |a l * x - ⌊a l * x⌋| +
         |a l * (t * M - j) * (v i - v 0)| + |(a l * j - ⌊a l * j⌋) * (v i - v 0)| +
         |(⌊a l * j⌋ : ℝ) * (v i - v 0) - ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋| := by
      have t1 := abs_add_le (a l * (y * M - x) + (a l * x - ⌊a l * x⌋) +
         a l * (t * M - j) * (v i - v 0) + (a l * j - ⌊a l * j⌋) * (v i - v 0))
         ((⌊a l * j⌋ : ℝ) * (v i - v 0) - ⌊(⌊a l * j⌋ : ℝ) * (v i - v 0)⌋)
      have t2 := abs_add_le (a l * (y * M - x) + (a l * x - ⌊a l * x⌋) +
         a l * (t * M - j) * (v i - v 0)) ((a l * j - ⌊a l * j⌋) * (v i - v 0))
      have t3 := abs_add_le (a l * (y * M - x) + (a l * x - ⌊a l * x⌋))
         (a l * (t * M - j) * (v i - v 0))
      have t4 := abs_add_le (a l * (y * M - x)) (a l * x - ⌊a l * x⌋)
      linarith
    linarith
