import OMAReductions.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a270559_R1_H2_R1_H2_R1_H2_R1_H1

private lemma euclid_step (a b x y : ℤ) (hm : 0 < a ^ 2 + 2 * b ^ 2) :
    ∃ q1 q2 : ℤ,
      (x - (a * q1 - 2 * b * q2)) ^ 2 + 2 * (y - (a * q2 + b * q1)) ^ 2 <
        a ^ 2 + 2 * b ^ 2 := by
  let m : ℤ := a ^ 2 + 2 * b ^ 2
  let A : ℤ := x * a + 2 * y * b
  let B : ℤ := y * a - x * b
  let q1 : ℤ := (2 * A + m) / (2 * m)
  let q2 : ℤ := (2 * B + m) / (2 * m)
  refine ⟨q1, q2, ?_⟩
  have h2m : 0 < 2 * m := by omega
  have hA_lo : 0 ≤ (2 * A + m) % (2 * m) := Int.emod_nonneg _ (by omega)
  have hA_hi : (2 * A + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ h2m
  have hA_eq : 2 * m * q1 + (2 * A + m) % (2 * m) = 2 * A + m :=
    Int.mul_ediv_add_emod (2 * A + m) (2 * m)
  have hB_lo : 0 ≤ (2 * B + m) % (2 * m) := Int.emod_nonneg _ (by omega)
  have hB_hi : (2 * B + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ h2m
  have hB_eq : 2 * m * q2 + (2 * B + m) % (2 * m) = 2 * B + m :=
    Int.mul_ediv_add_emod (2 * B + m) (2 * m)
  have hA_sq : (2 * (A - m * q1)) ^ 2 ≤ m ^ 2 := by
    have h1 : -m ≤ 2 * (A - m * q1) := by linarith
    have h2 : 2 * (A - m * q1) ≤ m := by linarith
    nlinarith
  have hB_sq : (2 * (B - m * q2)) ^ 2 ≤ m ^ 2 := by
    have h1 : -m ≤ 2 * (B - m * q2) := by linarith
    have h2 : 2 * (B - m * q2) ≤ m := by linarith
    nlinarith
  have hid :
      4 * m * ((x - (a * q1 - 2 * b * q2)) ^ 2 + 2 * (y - (a * q2 + b * q1)) ^ 2) =
        (2 * (A - m * q1)) ^ 2 + 2 * (2 * (B - m * q2)) ^ 2 := by
    dsimp only [m, A, B]
    ring
  have hlt :
      4 * m * ((x - (a * q1 - 2 * b * q2)) ^ 2 + 2 * (y - (a * q2 + b * q1)) ^ 2) <
        4 * m * m := by
    nlinarith
  change (x - (a * q1 - 2 * b * q2)) ^ 2 + 2 * (y - (a * q2 + b * q1)) ^ 2 < m
  nlinarith

private theorem solve_H1 :
    OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k t hk ht
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ a b : ℤ, k ∣ a - t * b ∧ a ^ 2 + 2 * b ^ 2 = (n : ℤ)
  have hex : ∃ n : ℕ, P n := by
    refine ⟨k.natAbs ^ 2, ?_, k, 0, by simp, ?_⟩
    · have hka : 0 < k.natAbs := Int.natAbs_pos.mpr (by omega)
      positivity
    · rw [Nat.cast_pow, Int.natAbs_sq]
      ring
  let m0 : ℕ := Nat.find hex
  have hm0 : P m0 := Nat.find_spec hex
  obtain ⟨hm0_pos, a, b, hab_dvd, hab_eq⟩ := hm0
  have hm0_int_pos : (0 : ℤ) < (m0 : ℤ) := Int.natCast_pos.mpr hm0_pos
  have hdiv_all :
      ∀ x y : ℤ, k ∣ x - t * y →
        ∃ q1 q2 : ℤ, x = a * q1 - 2 * b * q2 ∧ y = a * q2 + b * q1 := by
    intro x y hxy
    obtain ⟨q1, q2, hlt⟩ := euclid_step a b x y (by omega)
    let r1 : ℤ := x - (a * q1 - 2 * b * q2)
    let r2 : ℤ := y - (a * q2 + b * q1)
    have hr_nonneg : 0 ≤ r1 ^ 2 + 2 * r2 ^ 2 := by nlinarith
    have hr_lt : r1 ^ 2 + 2 * r2 ^ 2 < (m0 : ℤ) := by
      dsimp only [r1, r2]
      linarith
    have hr_dvd : k ∣ r1 - t * r2 := by
      have hid :
          r1 - t * r2 =
            (x - t * y) - (q1 - t * q2) * (a - t * b) + q2 * b * (t ^ 2 + 2) := by
        dsimp only [r1, r2]
        ring
      rw [hid]
      exact dvd_add
        (dvd_sub hxy (dvd_mul_of_dvd_right hab_dvd _))
        (dvd_mul_of_dvd_right ht _)
    have hr_zero : r1 ^ 2 + 2 * r2 ^ 2 = 0 := by
      by_contra hne
      have hr_pos : 0 < r1 ^ 2 + 2 * r2 ^ 2 := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
      let n : ℕ := (r1 ^ 2 + 2 * r2 ^ 2).toNat
      have hn_cast : (n : ℤ) = r1 ^ 2 + 2 * r2 ^ 2 := Int.toNat_of_nonneg hr_nonneg
      have hn_lt : n < m0 := by omega
      have hn_P : P n := ⟨by omega, r1, r2, hr_dvd, hn_cast.symm⟩
      exact Nat.find_min hex hn_lt hn_P
    have hr1 : r1 = 0 := by nlinarith
    have hr2 : r2 = 0 := by nlinarith
    exact ⟨q1, q2, by dsimp only [r1] at hr1; omega, by dsimp only [r2] at hr2; omega⟩
  obtain ⟨u, v, _, h1⟩ := hdiv_all t 1 (by simp)
  obtain ⟨c, d, hk_cd, h0_cd⟩ := hdiv_all k 0 (by simp)
  have hm0_dvd_k : (m0 : ℤ) ∣ k := by
    refine ⟨c * v - d * u, ?_⟩
    have hka : k * a = (m0 : ℤ) * c := by
      rw [← hab_eq]
      linear_combination a * hk_cd + 2 * b * h0_cd
    have hkb : k * b = (m0 : ℤ) * (-d) := by
      rw [← hab_eq]
      linear_combination b * hk_cd - a * h0_cd
    linear_combination k * h1 + v * hka + u * hkb
  have hk_dvd_m0 : k ∣ (m0 : ℤ) := by
    rw [← hab_eq]
    have hid : a ^ 2 + 2 * b ^ 2 = (a + t * b) * (a - t * b) + b ^ 2 * (t ^ 2 + 2) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hab_dvd _) (dvd_mul_of_dvd_right ht _)
  have hk_eq_m0 : k = (m0 : ℤ) :=
    le_antisymm (Int.le_of_dvd hm0_int_pos hk_dvd_m0) (Int.le_of_dvd hk hm0_dvd_k)
  have hta : k ∣ t * a + 2 * b := by
    have hid : t * a + 2 * b = t * (a - t * b) + b * (t ^ 2 + 2) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hab_dvd _) (dvd_mul_of_dvd_right ht _)
  exact ⟨a, b, hk_eq_m0.trans hab_eq.symm, Or.inr hta⟩

end OMA.P_oeis_a270559_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a270559_R1_H2_R1_H2_R1_H2_R1_H1.solve_H1
