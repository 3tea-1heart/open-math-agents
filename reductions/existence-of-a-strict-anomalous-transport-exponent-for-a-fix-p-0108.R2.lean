import OMAStatements.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
import Mathlib

-- Reduction existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108.R2
-- Credit: @TheBeems
-- A subadditive defect bound and a single finite-scale upper witness
-- replace the asymptotic upper bound. Sample at ceiling(exp n).

namespace OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Filter Topology

theorem scaleTransfer (f u : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 L))
    (hbd : ∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
      |f T - u ⌊Real.log (T : ℝ)⌋₊| ≤ C) :
    Tendsto (fun T : ℕ => f T / (2 * Real.log (T : ℝ))) atTop (𝓝 (L / 2)) := by
  let ell (T : ℕ) := Real.log (T : ℝ)
  let k (T : ℕ) := Nat.floor (ell T)
  have hell : Tendsto ell atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hell
  have hratio : Tendsto (fun T => (k T : ℝ) / ell T) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hell
  obtain ⟨C, hC⟩ := hbd
  have herr : Tendsto (fun T => (f T - u (k T)) / ell T) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (hC.mono fun _ h => (abs_le.mp h).1)
      (hC.mono fun _ h => (abs_le.mp h).2) hell
  have hcore : Tendsto (fun T => u (k T) / (k T : ℝ) * ((k T : ℝ) / ell T))
      atTop (𝓝 L) := by
    simpa only [mul_one, Function.comp_apply] using (hu.comp hk).mul hratio
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hall := (hcore.add herr).div htwo (by norm_num : (2 : ℝ) ≠ 0)
  simp only [add_zero] at hall
  refine hall.congr' ?_
  filter_upwards [(tendsto_atTop.1 hk) 1, (tendsto_atTop.1 hell) (1 : ℝ)] with T hT hellT
  have hk0 : (k T : ℝ) ≠ 0 := by
    exact_mod_cast (show k T ≠ 0 by omega)
  have hell0 : ell T ≠ 0 := by linarith
  change (u (k T) / (k T : ℝ) * ((k T : ℝ) / ell T) +
    (f T - u (k T)) / ell T) / 2 = f T / (2 * ell T)
  field_simp [hk0, hell0] <;> ring

def H1 : Prop :=
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  ∃ C : ℝ, 0 ≤ C ∧ Subadditive (fun n => g n + C) ∧
    ∃ k : ℕ, 0 < k ∧ g k + C < 2 * (k : ℝ)

def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, a * (n : ℝ) ≤ Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)

def H3 : Prop :=
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  ∃ B : ℝ, ∀ᶠ T : ℕ in atTop,
    |Real.log (moment2 T) - g ⌊Real.log (T : ℝ)⌋₊| ≤ B

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108.main := by
  intro h1 h2 h3
  let g := fun n : ℕ => Real.log (1 + moment2 ⌈Real.exp (n : ℝ)⌉₊)
  obtain ⟨C, hC, hs, k, hk, hw⟩ := h1
  obtain ⟨a, ha, hlow⟩ := h2
  obtain ⟨B, hb⟩ := h3
  let u := fun n => g n + C
  have sub : Subadditive u := hs
  have lower (n : ℕ) : a * (n : ℝ) ≤ u n :=
    (hlow n).trans (le_add_of_nonneg_right hC)
  have bd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg ((mul_nonneg ha.le (Nat.cast_nonneg n)).trans (lower n)) (Nat.cast_nonneg n)
  have ht := sub.tendsto_lim bd
  have hpos : a ≤ sub.lim := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).2 (lower n)
  have hlt : sub.lim < 2 :=
    (sub.lim_le_div bd hk.ne').trans_lt ((div_lt_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).2 hw)
  refine ⟨sub.lim / 2, by linarith, by linarith, ?_⟩
  apply scaleTransfer (fun T => Real.log (moment2 T)) u sub.lim ht
  refine ⟨B + C, ?_⟩
  filter_upwards [hb] with T hT
  change |Real.log (moment2 T) - g ⌊Real.log (T : ℝ)⌋₊| ≤ B at hT
  dsimp only [u]
  rw [← sub_sub]
  exact (abs_sub _ _).trans (add_le_add hT (abs_of_nonneg hC).le)

end OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R2
