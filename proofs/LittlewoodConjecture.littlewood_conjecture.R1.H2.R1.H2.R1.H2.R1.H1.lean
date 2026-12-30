import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
# Simultaneous approximation in the dependent case

If aα + bβ = c with b nonzero, multiplying the denominator by b²
clears the relation. An approximation to Tα then controls both distances
at the same index T b² q. Taking T = N+1 handles the lower cutoff directly.
-/

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α β _ _ _ _ hα _ hdep _ k N _
  obtain ⟨a, b, c, hab, he⟩ := hdep
  have hb : b ≠ 0 := by
    intro h
    have ha := hab.resolve_right (not_not.mpr h)
    exact (hα.intCast_mul ha).ne_int c (by simpa [h] using he)
  let T := N + 1
  let d := b.natAbs ^ 2
  have hd : 0 < d := pow_pos (Int.natAbs_pos.mpr hb) _
  have hcast : (d : ℝ) = (b : ℝ) ^ 2 := by
    simp [d]
  let C : ℝ := k * ((T : ℝ) * d) * d * |(b : ℝ) * a|
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨Q, hQ⟩ := exists_nat_gt C
  have hpos : 0 < Q := by exact_mod_cast hC.trans_lt hQ
  obtain ⟨q, hq, hqQ, heps⟩ :=
    Real.exists_nat_abs_mul_sub_round_le ((T : ℝ) * α) hpos
  let z := round ((q : ℝ) * (T * α))
  let ε := |(q : ℝ) * (T * α) - z|
  have hε : 0 ≤ ε := abs_nonneg _
  have hsmall : ε * (Q + 1 : ℝ) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < Q + 1)).mp heps
  have hqε : (q : ℝ) * ε ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (show (q : ℝ) ≤ Q + 1 by exact_mod_cast Nat.le_succ_of_le hqQ) hε).trans hsmall
  have hCε : C * ε < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ.le) hε]
  let n := T * d * q
  have hn : N ≤ n := le_trans (Nat.le_succ N)
    ((Nat.le_mul_of_pos_right T hd).trans (Nat.le_mul_of_pos_right _ hq))
  have h₁ : distToNearestInt (n * α) ≤ (d : ℝ) * ε := by
    refine (round_le _ ((d : ℤ) * z)).trans ?_
    rw [show (n : ℝ) * α - ↑((d : ℤ) * z) =
        (d : ℝ) * (q * (T * α) - z) by unfold n; push_cast; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  have h₂ : distToNearestInt (n * β) ≤ |(b : ℝ) * a| * ε := by
    refine (round_le _ (b * ((q : ℤ) * T * c - a * z))).trans ?_
    have hid : (n : ℝ) * β - ↑(b * ((q : ℤ) * T * c - a * z)) =
        -((b : ℝ) * a) * (q * (T * α) - z) := by
      unfold n
      push_cast
      rw [hcast, ← he]
      ring
    rw [hid, abs_mul, abs_neg]
  refine ⟨n, hn, ?_⟩
  calc
    _ ≤ (k : ℝ) * (n * ((d : ℝ) * ε) * (|(b : ℝ) * a| * ε)) := by
      have ha : 0 ≤ distToNearestInt (n * α) := abs_nonneg _
      have hb' : 0 ≤ distToNearestInt (n * β) := abs_nonneg _
      gcongr
    _ = C * ε * (q * ε) := by unfold C n; push_cast; ring
    _ ≤ C * ε * 1 := mul_le_mul_of_nonneg_left hqε (mul_nonneg hC hε)
    _ < 1 := by simpa using hCε
