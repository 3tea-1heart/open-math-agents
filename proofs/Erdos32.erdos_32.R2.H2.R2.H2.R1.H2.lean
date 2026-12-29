import OMAReductions.R_Erdos32_erdos_32_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H2
open Filter Asymptotics Finset

private def peak (v : ℕ → ℕ) (i : ℕ) := (range (i + 1)).sup v

private theorem peak_mono (v : ℕ → ℕ) : Monotone (peak v) :=
  fun _ _ h => Finset.sup_mono (range_mono (Nat.succ_le_succ h))

private theorem at_peak (v : ℕ → ℕ) (i : ℕ) : v i ≤ peak v i :=
  Finset.le_sup (f := v) (mem_range.mpr (Nat.lt_succ_self i))

/-- A running maximum preserves sublinear growth. The finite initial
segment contributes only a fixed constant. -/
private theorem peak_bound (v : ℕ → ℕ)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (v i : ℝ) ≤ ε * i) :
    (fun i => ((i * peak v i : ℕ) : ℝ)) =o[atTop] (fun i => (i : ℝ) ^ 2) := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hv ε hε)
  obtain ⟨l, hl⟩ := exists_nat_gt ((peak v m : ℝ) / ε)
  filter_upwards [eventually_ge_atTop l] with i hi
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (range (i + 1)) (by simp) v
  have hpi : (peak v i : ℝ) ≤ ε * i := by
    unfold peak
    rw [he]
    by_cases h : m ≤ j
    · have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      exact (hm j h).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hji) hε.le)
    have hjm : v j ≤ peak v m := (at_peak v j).trans (peak_mono v (by omega))
    have hli : (l : ℝ) ≤ i := by exact_mod_cast hi
    calc
      (v j : ℝ) ≤ peak v m := by exact_mod_cast hjm
      _ ≤ l * ε := ((div_lt_iff₀ hε).mp hl).le
      _ ≤ i * ε := mul_le_mul_of_nonneg_right hli hε.le
      _ = _ := mul_comm _ _
  simp only [Real.norm_eq_abs, Nat.cast_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) * peak v i)]
  calc
    _ ≤ (i : ℝ) * (ε * i) := mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = _ := by ring

private theorem rate (M : ℕ) (hM : 0 < M) (c : ℕ → ℕ)
    (hc : (fun i => (c i : ℝ)) =o[atTop] (fun i => (i : ℝ) ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((M * c i / i + 1 : ℕ) : ℝ) ≤ ε * i := by
  intro ε hε
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨l, hl⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop 1,
    hc.bound (show 0 < ε / 2 / M by positivity)] with i hi hi1 h
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi1
  have hli : (l : ℝ) ≤ i := by exact_mod_cast hi
  have htwo := ((div_lt_iff₀ hε).mp hl).trans_le (mul_le_mul_of_nonneg_right hli hε.le)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sq_nonneg (i : ℝ))] at h
  have hd : ((M * c i / i : ℕ) : ℝ) ≤ ε / 2 * i := by
    apply le_of_mul_le_mul_right _ hi'
    calc
      _ ≤ (M : ℝ) * c i := by exact_mod_cast Nat.div_mul_le_self (M * c i) i
      _ ≤ M * (ε / 2 / M * (i : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h hM'.le
      _ = _ := by field_simp
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- Leave between one quarter and one half of i/(r+1) for the last block. -/
private theorem gap (r i : ℕ) (hi : 2 * (r + 1) ≤ i) :
    ∃ j < i, r * i + 1 ≤ (r + 1) * j ∧ i ≤ 4 * (r + 1) * (i - j) := by
  let d := i / (2 * (r + 1))
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (r + 1))).mpr (by simpa using hi)
  have hdi : d ≤ i := Nat.div_le_self _ _
  have h1 : 2 * (r + 1) * d ≤ i := Nat.mul_div_le _ _
  have h2 : i < 2 * (r + 1) * (d + 1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨i - d, by omega, ?_, ?_⟩
  · rw [Nat.mul_sub]
    rw [mul_assoc] at h1
    rw [add_mul, one_mul]
    omega
  · rw [Nat.sub_sub_self hdi]
    calc
      i ≤ 2 * (r + 1) * (d + 1) := h2.le
      _ ≤ 2 * (r + 1) * (2 * d) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem result : OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1.H2 := by
  intro r _ c hc
  let M := 4 * (r + 1) * (r + 1)
  let v := fun i => M * c i / i + 1
  let b := fun i => i * peak v i
  refine ⟨b, fun i j h => Nat.mul_le_mul h (peak_mono v h),
    peak_bound v (rate M (by unfold M; positivity) c hc), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (r + 1))] with i hi
  obtain ⟨j, hj, overlap, scale⟩ := gap r i hi
  refine ⟨j, hj, overlap, ?_⟩
  have pay : (r + 1) * c i ≤ (i - j) * peak v i := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (r + 1))
    calc
      _ = M * c i := by unfold M; ring
      _ ≤ i * v i := (Nat.lt_mul_div_succ _ (by omega : 0 < i)).le
      _ ≤ 4 * (r + 1) * (i - j) * peak v i := Nat.mul_le_mul scale (at_peak v i)
      _ = _ := by ring
  calc
    _ ≤ j * peak v i + (i - j) * peak v i :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (peak_mono v hj.le)) pay
    _ = b i := by rw [← add_mul, Nat.add_sub_of_le hj.le]

end OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1.H2 :=
  OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H2.result
