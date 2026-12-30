import OMAReductions.R_oeis_a091590_R1_H2_R1
import Mathlib

/-!
# Truncating log increments of continued fraction denominators

Credit: @Zihanbubu. Source: https://oeis.org/A091590 (Benoit Cloitre).

Interpolate between 0 and the log of the reduced denominator using the logs
of the intermediate continuant denominators. Pinning the two endpoints
explicitly avoids needing a representation convention for the last term.
H1 is a deterministic estimate for arbitrary finite paths. H2 asks for
limits of capped costs, H3 for a bounded mean square. Neither requires
an asymptotic for the untruncated length-to-log ratio.
-/

namespace OMA.R_oeis_a091590_R1_H2_R1_H2_R1

open Filter Topology Real Finset OMA.S_oeis_a091590

def H1 : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℝ) (T : ℝ), 0 ≤ T →
    |(f m - f 0) / m - (∑ j ∈ range m, min (f (j+1) - f j) T) / m| * T ≤
      (∑ j ∈ range m, (f (j+1) - f j)^2) / m

def H2 : Prop :=
  let L := fun n : ℕ =>
    sInf {k | (GenContFract.of (H (10 ^ n))).partDens.get? k = none}
  let F := fun n j : ℕ => if j = 0 then (0 : ℝ) else
    if j = L n then log ((H (10 ^ n)).den : ℝ)
    else log (((GenContFract.of (H (10 ^ n))).dens j) : ℝ)
  let X := fun n j : ℕ => F n (j+1) - F n j
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 ((12 * log 2 / π ^ 2)⁻¹)) ∧
    ∀ r : ℕ, Tendsto (fun n : ℕ =>
      (∑ j ∈ range (L n), min (X n j) (r : ℝ)) / (L n : ℝ)) atTop (𝓝 (c r))

def H3 : Prop :=
  let L := fun n : ℕ =>
    sInf {k | (GenContFract.of (H (10 ^ n))).partDens.get? k = none}
  let F := fun n j : ℕ => if j = 0 then (0 : ℝ) else
    if j = L n then log ((H (10 ^ n)).den : ℝ)
    else log (((GenContFract.of (H (10 ^ n))).dens j) : ℝ)
  let X := fun n j : ℕ => F n (j+1) - F n j
  ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
    (∑ j ∈ range (L n), (X n j)^2) / (L n : ℝ) ≤ M

theorem main : H1 → H2 → H3 → OMA.R_oeis_a091590_R1_H2_R1.H2 := by
  intro bound clipped square
  let L := fun n : ℕ =>
    sInf {k | (GenContFract.of (H (10 ^ n))).partDens.get? k = none}
  let F := fun n j : ℕ => if j = 0 then (0 : ℝ) else
    if j = L n then log ((H (10 ^ n)).den : ℝ)
    else log (((GenContFract.of (H (10 ^ n))).dens j) : ℝ)
  let X := fun n j : ℕ => F n (j+1) - F n j
  let C : ℝ := 12 * log 2 / π ^ 2
  let u := fun n : ℕ => log ((H (10 ^ n)).den : ℝ) / (L n : ℝ)
  let v := fun (r n : ℕ) => (∑ j ∈ range (L n), min (X n j) (r : ℝ)) / (L n : ℝ)
  obtain ⟨c, hc, hv⟩ := clipped
  obtain ⟨M, hM⟩ := square
  have hu : Tendsto u atTop (𝓝 C⁻¹) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    have e : 0 < ε / 3 := by positivity
    have hc' : ∀ᶠ r in atTop, dist (c r) C⁻¹ < ε / 3 :=
      Metric.tendsto_nhds.mp hc _ e
    obtain ⟨b, hb⟩ := exists_nat_gt (max 0 (M / (ε / 3)))
    obtain ⟨r, hr, hrb⟩ := (hc'.and (eventually_ge_atTop b)).exists
    have hb' : max 0 (M / (ε / 3)) < (r : ℝ) := hb.trans_le (by exact_mod_cast hrb)
    have rp : 0 < (r : ℝ) := (max_lt_iff.mp hb').1
    have mr : M < ε / 3 * (r : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ e).mp (max_lt_iff.mp hb').2
    have hv' : ∀ᶠ n in atTop, dist (v r n) (c r) < ε / 3 :=
      Metric.tendsto_nhds.mp (hv r) _ e
    filter_upwards [hv', hM] with n hnear hsq
    have h := (bound (L n) (F n) r rp.le).trans hsq
    have endpt : (F n (L n) - F n 0) / (L n : ℝ) = u n := by
      by_cases hz : L n = 0
      · simp [u, hz]
      simp [F, u, hz]
    rw [endpt] at h
    have hdist : dist (u n) (v r n) < ε / 3 := by
      rw [Real.dist_eq]
      exact lt_of_mul_lt_mul_right (h.trans_lt mr) rp.le
    linarith [dist_triangle (u n) (v r n) (c r),
      dist_triangle (u n) (c r) C⁻¹]
  have lc : 0 < log 2 := Real.log_pos (by norm_num)
  have cp : 0 < C := by unfold C; positivity
  have hinv := hu.inv₀ (inv_ne_zero cp.ne')
  rw [inv_inv] at hinv
  change Tendsto (fun n : ℕ => (L n : ℝ) / log ((H (10 ^ n)).den : ℝ)) atTop (𝓝 C)
  simpa only [u, inv_div] using hinv

end OMA.R_oeis_a091590_R1_H2_R1_H2_R1
