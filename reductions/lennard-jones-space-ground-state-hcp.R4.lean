import OMAStatements.S_lennard_jones_space_ground_state_hcp

-- Reduction of: Is hexagonal close packing the ground state of Lennard-Jones atoms in space?
-- Credit: @lee-pedri
-- Proves:
--   1. The HCP lattice ratio set {Z_6(γ)^2 / (2 Z_12(γ)) | γ > 0} is bounded above
--      (using the unified scaling factor r = min γ 1 and an elementary ℤ³ comparison).
--   2. Every injective configuration x : Fin N → E3 (N ≥ 2) can be uniformly rescaled
--      to y = c • x satisfying the scale equilibrium condition S_12(y) = S_6(y) with
--      energy x ≥ -S_6(y).
-- Splits the remaining scale-invariant ratio inequality cleanly into:
--   H1: small clusters (2 ≤ N ≤ 12)
--   H2: bulk clusters (13 ≤ N)

namespace OMA.R_lennard_jones_space_ground_state_hcp_R4

open OMA.S_lennard_jones_space_ground_state_hcp

private def hcpCoord (q : (ℤ × ℤ × ℤ) × Bool) : ℤ × ℤ × ℤ :=
  let t : ℤ := if q.2 then 1 else 0
  (2 * q.1.1 + q.1.2.1 + t, 3 * q.1.2.1 + t, 2 * q.1.2.2 + t)

private lemma hcpCoord_injective : Function.Injective hcpCoord := by
  rintro ⟨⟨a₁, b₁, c₁⟩, t₁⟩ ⟨⟨a₂, b₂, c₂⟩, t₂⟩ h
  simp only [hcpCoord, Prod.mk.injEq] at h
  cases t₁ <;> cases t₂ <;> simp_all <;> omega

private lemma hcpCoord_eq_zero_iff (q : (ℤ × ℤ × ℤ) × Bool) :
    hcpCoord q = (0, 0, 0) ↔ q = ((0, 0, 0), false) := by
  rcases q with ⟨⟨a, b, c⟩, t⟩
  cases t <;> simp [hcpCoord] <;> omega

private lemma hcpPoint_norm_sq (γ : ℝ) (q : (ℤ × ℤ × ℤ) × Bool) :
    ‖hcpPoint γ q.1 q.2‖ ^ 2 =
      ((hcpCoord q).1 : ℝ) ^ 2 / 4 + ((hcpCoord q).2.1 : ℝ) ^ 2 / 12 +
      ((hcpCoord q).2.2 : ℝ) ^ 2 * γ ^ 2 / 4 := by
  rcases q with ⟨⟨a, b, c⟩, t⟩
  have hsq : ‖hcpPoint γ (a, b, c) t‖ ^ 2 =
      (hcpPoint γ (a, b, c) t 0) ^ 2 + (hcpPoint γ (a, b, c) t 1) ^ 2 +
      (hcpPoint γ (a, b, c) t 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  rw [hsq]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
  cases t <;> simp only [hcpPoint, hcpCoord, Bool.false_eq_true, ↓reduceIte,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, add_zero] <;>
    field_simp [hs3ne] <;> rw [hs3] <;> ring

private noncomputable def invSqZ (z : ℤ) : ℝ := (((z.natAbs : ℝ) + 1) ^ 2)⁻¹

private lemma invSqZ_nonneg (z : ℤ) : 0 ≤ invSqZ z := by
  unfold invSqZ; positivity

private lemma invSqZ_summable : Summable invSqZ := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      h.comp_injective (fun _ _ hab => Nat.succ.inj hab)
    refine hshift.congr fun n => ?_
    push_cast; rw [one_div]
  refine ⟨?_, ?_⟩ <;> refine hnat.congr fun n => ?_ <;> simp [invSqZ]

private noncomputable def prodInvSq (p : ℤ × ℤ × ℤ) : ℝ :=
  invSqZ p.1 * (invSqZ p.2.1 * invSqZ p.2.2)

private lemma prodInvSq_nonneg (p : ℤ × ℤ × ℤ) : 0 ≤ prodInvSq p := by
  unfold prodInvSq
  exact mul_nonneg (invSqZ_nonneg _) (mul_nonneg (invSqZ_nonneg _) (invSqZ_nonneg _))

private lemma prodInvSq_summable : Summable prodInvSq := by
  unfold prodInvSq
  exact invSqZ_summable.mul_of_nonneg
    (invSqZ_summable.mul_of_nonneg invSqZ_summable
      (fun _ => invSqZ_nonneg _) (fun _ => invSqZ_nonneg _))
    (fun _ => invSqZ_nonneg _)
    (fun _ => mul_nonneg (invSqZ_nonneg _) (invSqZ_nonneg _))

private lemma coord_sq_lower (p : ℤ × ℤ × ℤ) (hp : p ≠ (0, 0, 0)) :
    ((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2 ≤
      64 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 3 := by
  rcases p with ⟨u, v, w⟩
  have hM : 1 ≤ max u.natAbs (max v.natAbs w.natAbs) := by
    by_contra h
    push Not at h
    have h0 : u = 0 ∧ v = 0 ∧ w = 0 := by omega
    exact hp (by simp [h0.1, h0.2.1, h0.2.2])
  set m : ℕ := max u.natAbs (max v.natAbs w.natAbs)
  set M : ℝ := (m : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hu : (u.natAbs : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left _ _)
  have hv : (v.natAbs : ℝ) ≤ M :=
    Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hw : (w.natAbs : ℝ) ≤ M :=
    Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hnat_sq : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    intro z
    have hz : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by exact_mod_cast Int.natAbs_sq z
    have hr : (((z.natAbs ^ 2 : ℕ) : ℤ) : ℝ) = ((z ^ 2 : ℤ) : ℝ) := congrArg Int.cast hz
    simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using hr
  have hsum : M ^ 2 ≤ (u : ℝ) ^ 2 + (v : ℝ) ^ 2 + (w : ℝ) ^ 2 := by
    rw [← hnat_sq u, ← hnat_sq v, ← hnat_sq w]
    have hcase : m = u.natAbs ∨ m = v.natAbs ∨ m = w.natAbs := by omega
    rcases hcase with h | h | h
    · have : M = (u.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (v.natAbs : ℝ), sq_nonneg (w.natAbs : ℝ)]
    · have : M = (v.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (u.natAbs : ℝ), sq_nonneg (w.natAbs : ℝ)]
    · have : M = (w.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (u.natAbs : ℝ), sq_nonneg (v.natAbs : ℝ)]
  have hprod : ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1) ≤ 8 * M ^ 3 := by
    have h1 : (u.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h2 : (v.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h3 : (w.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h12 : ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) ≤ (2 * M) * (2 * M) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1)
        ≤ (2 * M) * (2 * M) * (2 * M) := mul_le_mul h12 h3 (by positivity) (by positivity)
      _ = 8 * M ^ 3 := by ring
  have hsq : (((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1)) ^ 2 ≤
      (8 * M ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
  have hM6 : (M ^ 2) ^ 3 ≤ ((u : ℝ) ^ 2 + (v : ℝ) ^ 2 + (w : ℝ) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsum 3
  nlinarith [hsq, hM6]

private lemma term_le_prodInvSq (γ : ℝ) (hγ : 0 < γ) (q : (ℤ × ℤ × ℤ) × Bool) :
    (if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ)) ≤
      (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) * prodInvSq (hcpCoord q) := by
  set r := min γ 1
  have hr : 0 < r := lt_min hγ one_pos
  have hr1 : r ≤ 1 := min_le_right γ 1
  have hrγ : r ≤ γ := min_le_left γ 1
  split_ifs with hq
  · rw [mul_nonneg_iff_of_pos_left (by positivity)]
    exact prodInvSq_nonneg _
  · set p := hcpCoord q
    have hp : p ≠ (0, 0, 0) := by rwa [ne_eq, hcpCoord_eq_zero_iff]
    have hnorm_sq := hcpPoint_norm_sq γ q
    have hr_sq : r ^ 2 ≤ 1 := by nlinarith
    have hr_γ_sq : r ^ 2 ≤ γ ^ 2 := by nlinarith
    have hlow : r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ≤
        ‖hcpPoint γ q.1 q.2‖ ^ 2 := by
      rw [hnorm_sq]
      have h1 : r ^ 2 * (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p.1 : ℝ)]
      have h2 : r ^ 2 * (p.2.1 : ℝ) ^ 2 ≤ (p.2.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p.2.1 : ℝ)]
      have h3 : r ^ 2 * (p.2.2 : ℝ) ^ 2 ≤ (p.2.2 : ℝ) ^ 2 * γ ^ 2 := by
        nlinarith [sq_nonneg (p.2.2 : ℝ)]
      nlinarith [h1, h2, h3, sq_nonneg (p.1 : ℝ)]
    have hpos_sum : 0 < (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 := by
      by_contra h
      push Not at h
      have h1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have h2 : (p.2.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have h3 : (p.2.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have : p = (0, 0, 0) := by
        rcases p with ⟨u, v, w⟩
        simp only [Prod.mk.injEq]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
      exact hp this
    have hnorm_pos : 0 < ‖hcpPoint γ q.1 q.2‖ := by
      have : 0 < ‖hcpPoint γ q.1 q.2‖ ^ 2 := lt_of_lt_of_le (by positivity) hlow
      nlinarith [norm_nonneg (hcpPoint γ q.1 q.2)]
    have hpow6 : (r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) ^ 3 ≤
        (‖hcpPoint γ q.1 q.2‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have hcoord := coord_sq_lower p hp
    have hlhs : ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) = (‖hcpPoint γ q.1 q.2‖ ^ 6)⁻¹ := by
      rw [Real.rpow_neg hnorm_pos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : r ^ (-6 : ℝ) = (r ^ 6)⁻¹ := by
      rw [Real.rpow_neg hr.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hlhs, hrhs]
    have hprod_eq : prodInvSq p = (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)⁻¹ := by
      unfold prodInvSq invSqZ
      rw [mul_inv, mul_inv, mul_assoc]
    rw [hprod_eq]
    have hkey : r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.2.natAbs : ℝ) + 1) ^ 2) ≤ (12 ^ 3 * 64) * ‖hcpPoint γ q.1 q.2‖ ^ 6 := by
      calc r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 *
            ((p.2.2.natAbs : ℝ) + 1) ^ 2)
          ≤ r ^ 6 * (64 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hcoord (by positivity)
        _ = (12 ^ 3 * 64) * (r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 +
            (p.2.2 : ℝ) ^ 2)) ^ 3 := by ring
        _ ≤ (12 ^ 3 * 64) * (‖hcpPoint γ q.1 q.2‖ ^ 2) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = (12 ^ 3 * 64) * ‖hcpPoint γ q.1 q.2‖ ^ 6 := by ring
    have h6pos : 0 < ‖hcpPoint γ q.1 q.2‖ ^ 6 := by positivity
    rw [show (r ^ 6)⁻¹ * (12 ^ 3 * 64) * (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)⁻¹ =
      (12 ^ 3 * 64) / (r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)) by field_simp]
    rw [inv_eq_one_div, div_le_div_iff₀ h6pos (by positivity)]
    linarith [hkey]

private lemma latticeSum_twelve_lower (γ : ℝ) (hγ : 0 < γ) :
    (min γ 1) ^ (-12 : ℝ) ≤ latticeSum 12 γ := by
  have hsum_comp : Summable (fun q : (ℤ × ℤ × ℤ) × Bool => prodInvSq (hcpCoord q)) :=
    prodInvSq_summable.comp_injective hcpCoord_injective
  have hsum6 : Summable (fun q : (ℤ × ℤ × ℤ) × Bool =>
      if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun q => by split_ifs <;> positivity)
      (term_le_prodInvSq γ hγ)
      (hsum_comp.mul_left _)
  set r := min γ 1
  have hr : 0 < r := lt_min hγ one_pos
  have hsum12 : Summable (fun q : (ℤ × ℤ × ℤ) × Bool =>
      if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-12 : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun q => by split_ifs <;> positivity)
      (fun q => ?_)
      (hsum6.mul_left ((r / Real.sqrt 12) ^ (-6 : ℝ)))
    split_ifs with hq
    · simp
    · have hnorm_sq := hcpPoint_norm_sq γ q
      have hp : hcpCoord q ≠ (0, 0, 0) := by rwa [ne_eq, hcpCoord_eq_zero_iff]
      have h1 : (1 : ℝ) ≤ (hcpCoord q).1 ^ 2 + (hcpCoord q).2.1 ^ 2 + (hcpCoord q).2.2 ^ 2 := by
        rcases hqeq : hcpCoord q with ⟨u, v, w⟩
        rw [hqeq] at hp
        have hor : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
          by_contra h; push Not at h
          rcases h with ⟨hu, hv, hw⟩
          exact hp (Prod.ext hu (Prod.ext hv hw))
        have hnz : (1 : ℤ) ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
          rcases hor with hu | hv | hw
          · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v, sq_nonneg w]
          · nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv, sq_nonneg w]
          · nlinarith [sq_nonneg u, sq_nonneg v, sq_pos_of_ne_zero hw]
        exact_mod_cast hnz
      have hr1 : r ≤ 1 := min_le_right γ 1
      have hrγ : r ≤ γ := min_le_left γ 1
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      have hr_γ_sq : r ^ 2 ≤ γ ^ 2 := by nlinarith
      have hlow : r ^ 2 / 12 ≤ ‖hcpPoint γ q.1 q.2‖ ^ 2 := by
        rw [hnorm_sq]
        have hsq1 : r ^ 2 * ((hcpCoord q).1 : ℝ) ^ 2 ≤ ((hcpCoord q).1 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((hcpCoord q).1 : ℝ)]
        have hsq2 : r ^ 2 * ((hcpCoord q).2.1 : ℝ) ^ 2 ≤ ((hcpCoord q).2.1 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((hcpCoord q).2.1 : ℝ)]
        have hsq3 : r ^ 2 * ((hcpCoord q).2.2 : ℝ) ^ 2 ≤ ((hcpCoord q).2.2 : ℝ) ^ 2 * γ ^ 2 := by
          nlinarith [sq_nonneg ((hcpCoord q).2.2 : ℝ)]
        nlinarith [h1, hsq1, hsq2, hsq3]
      have hle_norm : r / Real.sqrt 12 ≤ ‖hcpPoint γ q.1 q.2‖ := by
        have hsq : (r / Real.sqrt 12) ^ 2 ≤ ‖hcpPoint γ q.1 q.2‖ ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; exact hlow
        nlinarith [norm_nonneg (hcpPoint γ q.1 q.2), show 0 < r / Real.sqrt 12 by positivity]
      have hnorm_pos : 0 < ‖hcpPoint γ q.1 q.2‖ :=
        lt_of_lt_of_le (by positivity) hle_norm
      have h6_le : ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) ≤ (r / Real.sqrt 12) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle_norm (by norm_num)
      calc ‖hcpPoint γ q.1 q.2‖ ^ (-12 : ℝ)
          = ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) * ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) := by
              rw [← Real.rpow_add hnorm_pos]; norm_num
        _ ≤ (r / Real.sqrt 12) ^ (-6 : ℝ) * ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) :=
              mul_le_mul_of_nonneg_right h6_le (by positivity)
  by_cases hγ1 : γ ≤ 1
  · have hmin : r = γ := min_eq_left hγ1
    rw [hmin]
    have hq0 := hsum12.le_tsum ((0, 0, 1), false) (fun q _ => by split_ifs <;> positivity)
    have hnorm : ‖hcpPoint γ (0, 0, 1) false‖ = γ := by
      have hsq : ‖hcpPoint γ (0, 0, 1) false‖ ^ 2 = γ ^ 2 := by
        rw [hcpPoint_norm_sq γ ((0, 0, 1), false)]; simp [hcpCoord]; ring
      nlinarith [norm_nonneg (hcpPoint γ (0, 0, 1) false)]
    simpa [latticeSum, hnorm] using hq0
  · push Not at hγ1
    have hmin : r = 1 := min_eq_right hγ1.le
    rw [hmin]
    have hq0 := hsum12.le_tsum ((1, 0, 0), false) (fun q _ => by split_ifs <;> positivity)
    have hnorm : ‖hcpPoint γ (1, 0, 0) false‖ = 1 := by
      have hsq : ‖hcpPoint γ (1, 0, 0) false‖ ^ 2 = 1 := by
        rw [hcpPoint_norm_sq γ ((1, 0, 0), false)]; simp [hcpCoord]; ring
      nlinarith [norm_nonneg (hcpPoint γ (1, 0, 0) false)]
    simpa [latticeSum, hnorm] using hq0

private lemma hcpEnergy_ratio_bddAbove :
    BddAbove {v : ℝ | ∃ γ : ℝ, 0 < γ ∧ v = latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ)} := by
  let S : ℝ := ∑' p : ℤ × ℤ × ℤ, prodInvSq p
  let C : ℝ := (12 ^ 3 * 64) * S
  use C ^ 2 / 2
  rintro v ⟨γ, hγ, rfl⟩
  have hsum_comp : Summable (fun q : (ℤ × ℤ × ℤ) × Bool => prodInvSq (hcpCoord q)) :=
    prodInvSq_summable.comp_injective hcpCoord_injective
  have hsum6 : Summable (fun q : (ℤ × ℤ × ℤ) × Bool =>
      if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun q => by split_ifs <;> positivity)
      (term_le_prodInvSq γ hγ)
      (hsum_comp.mul_left _)
  have hZ6_nonneg : 0 ≤ latticeSum 6 γ := by
    unfold latticeSum
    exact tsum_nonneg fun q => by split_ifs <;> positivity
  have hZ6_le : latticeSum 6 γ ≤ (min γ 1) ^ (-6 : ℝ) * C := by
    have h1 : latticeSum 6 γ ≤
        ∑' q : (ℤ × ℤ × ℤ) × Bool,
          (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) * prodInvSq (hcpCoord q) :=
      hsum6.tsum_le_tsum (term_le_prodInvSq γ hγ) (hsum_comp.mul_left _)
    have h2 : (∑' q : (ℤ × ℤ × ℤ) × Bool, prodInvSq (hcpCoord q)) ≤ S :=
      hsum_comp.tsum_le_tsum_of_inj hcpCoord hcpCoord_injective
        (fun p _ => prodInvSq_nonneg p) (fun _ => le_rfl) prodInvSq_summable
    have h3 : (∑' q : (ℤ × ℤ × ℤ) × Bool,
        (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) * prodInvSq (hcpCoord q)) =
        (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) *
        (∑' q : (ℤ × ℤ × ℤ) × Bool, prodInvSq (hcpCoord q)) := tsum_mul_left
    calc latticeSum 6 γ
        ≤ (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) *
            (∑' q : (ℤ × ℤ × ℤ) × Bool, prodInvSq (hcpCoord q)) := by rwa [← h3]
      _ ≤ (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) * S :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (min γ 1) ^ (-6 : ℝ) * C := by ring
  have hZ12_ge : (min γ 1) ^ (-12 : ℝ) ≤ latticeSum 12 γ := latticeSum_twelve_lower γ hγ
  have hr : 0 < min γ 1 := lt_min hγ one_pos
  have hr12 : 0 < (min γ 1) ^ (-12 : ℝ) := Real.rpow_pos_of_pos hr _
  have hZ12_pos : 0 < latticeSum 12 γ := lt_of_lt_of_le hr12 hZ12_ge
  have hsq : latticeSum 6 γ ^ 2 ≤ (min γ 1) ^ (-12 : ℝ) * C ^ 2 := by
    calc latticeSum 6 γ ^ 2
        ≤ ((min γ 1) ^ (-6 : ℝ) * C) ^ 2 := pow_le_pow_left₀ hZ6_nonneg hZ6_le 2
      _ = ((min γ 1) ^ (-6 : ℝ)) ^ 2 * C ^ 2 := by ring
      _ = (min γ 1) ^ (-12 : ℝ) * C ^ 2 := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
          norm_num
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc latticeSum 6 γ ^ 2 * 2
      ≤ ((min γ 1) ^ (-12 : ℝ) * C ^ 2) * 2 := by linarith
    _ = C ^ 2 * (2 * (min γ 1) ^ (-12 : ℝ)) := by ring
    _ ≤ C ^ 2 * (2 * latticeSum 12 γ) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        linarith

private noncomputable def sumInv6 {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹

private noncomputable def sumInv12 {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹

private lemma energy_eq_sumInv {N : ℕ} (x : Fin N → E3) :
    energy x = sumInv12 x - 2 * sumInv6 x := by
  unfold energy sumInv12 sumInv6
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma sumInv6_pos {N : ℕ} (hN : 2 ≤ N) (x : Fin N → E3) (hx : Function.Injective x) :
    0 < sumInv6 x := by
  unfold sumInv6
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hmem : i1 ∈ Finset.Ioi i0 := by simp [i0, i1, Fin.lt_def]
  have hd : 0 < dist (x i0) (x i1) := dist_pos.mpr (hx.ne (by simp [i0, i1, Fin.ext_iff]))
  have hnn : ∀ i : Fin N, 0 ≤ ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹ :=
    fun _ => Finset.sum_nonneg fun _ _ => by positivity
  calc (0 : ℝ) < ((dist (x i0) (x i1)) ^ 6)⁻¹ := by positivity
    _ ≤ ∑ j ∈ Finset.Ioi i0, ((dist (x i0) (x j)) ^ 6)⁻¹ :=
        Finset.single_le_sum (f := fun j => ((dist (x i0) (x j)) ^ 6)⁻¹) (fun j _ => by positivity) hmem
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹ :=
        Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)

private lemma sumInv12_pos {N : ℕ} (hN : 2 ≤ N) (x : Fin N → E3) (hx : Function.Injective x) :
    0 < sumInv12 x := by
  unfold sumInv12
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hmem : i1 ∈ Finset.Ioi i0 := by simp [i0, i1, Fin.lt_def]
  have hd : 0 < dist (x i0) (x i1) := dist_pos.mpr (hx.ne (by simp [i0, i1, Fin.ext_iff]))
  have hnn : ∀ i : Fin N, 0 ≤ ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹ :=
    fun _ => Finset.sum_nonneg fun _ _ => by positivity
  calc (0 : ℝ) < ((dist (x i0) (x i1)) ^ 12)⁻¹ := by positivity
    _ ≤ ∑ j ∈ Finset.Ioi i0, ((dist (x i0) (x j)) ^ 12)⁻¹ :=
        Finset.single_le_sum (f := fun j => ((dist (x i0) (x j)) ^ 12)⁻¹) (fun j _ => by positivity) hmem
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹ :=
        Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)

private lemma sumInv6_smul {N : ℕ} (c : ℝ) (hc : 0 < c) (x : Fin N → E3) :
    sumInv6 (fun i => c • x i) = (c ^ 6)⁻¹ * sumInv6 x := by
  unfold sumInv6
  simp_rw [dist_smul₀, Real.norm_of_nonneg hc.le, mul_pow, mul_inv, ← Finset.mul_sum]

private lemma sumInv12_smul {N : ℕ} (c : ℝ) (hc : 0 < c) (x : Fin N → E3) :
    sumInv12 (fun i => c • x i) = (c ^ 12)⁻¹ * sumInv12 x := by
  unfold sumInv12
  simp_rw [dist_smul₀, Real.norm_of_nonneg hc.le, mul_pow, mul_inv, ← Finset.mul_sum]

/-- Scale-equilibrated ratio bound for small clusters (`2 ≤ N ≤ 12`). -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 12 → ∀ x : Fin N → E3, Function.Injective x →
    (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹) =
      (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) →
    ∃ γ : ℝ, 0 < γ ∧
      (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) ≤
        N * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ))

/-- Scale-equilibrated ratio bound for bulk clusters (`13 ≤ N`). -/
def H2 : Prop :=
  ∀ N : ℕ, 13 ≤ N → ∀ x : Fin N → E3, Function.Injective x →
    (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹) =
      (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) →
    ∃ γ : ℝ, 0 < γ ∧
      (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) ≤
        N * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ))

theorem main : H1 → H2 → type_of% @OMA.S_lennard_jones_space_ground_state_hcp.main := by
  intro h1 h2 N hN x hx
  have hS6 : 0 < sumInv6 x := sumInv6_pos hN x hx
  have hS12 : 0 < sumInv12 x := sumInv12_pos hN x hx
  let c : ℝ := (sumInv12 x / sumInv6 x) ^ ((1 : ℝ) / 6)
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hS12 hS6) _
  have hc6 : c ^ 6 = sumInv12 x / sumInv6 x := by
    rw [show c ^ 6 = c ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_mul (div_pos hS12 hS6).le]
    norm_num
  have hc12 : c ^ 12 = (sumInv12 x / sumInv6 x) ^ 2 := by
    calc c ^ 12 = (c ^ 6) ^ 2 := by ring
      _ = (sumInv12 x / sumInv6 x) ^ 2 := by rw [hc6]
  let y : Fin N → E3 := fun i => c • x i
  have hy_inj : Function.Injective y := fun i j hij =>
    hx (smul_right_injective E3 hc.ne' hij)
  have hS6y : sumInv6 y = sumInv6 x ^ 2 / sumInv12 x := by
    rw [sumInv6_smul c hc x, hc6]; field_simp
  have hS12y : sumInv12 y = sumInv6 y := by
    rw [sumInv12_smul c hc x, hc12, hS6y]; field_simp
  have hratio : ∃ γ : ℝ, 0 < γ ∧ sumInv6 y ≤ N * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ)) := by
    by_cases hsmall : N ≤ 12
    · exact h1 N hN hsmall y hy_inj hS12y
    · exact h2 N (by omega) y hy_inj hS12y
  obtain ⟨γ, hγ, hγ_bound⟩ := hratio
  have hle_sup : latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ) ≤ -hcpEnergy := by
    unfold hcpEnergy
    rw [neg_neg]
    exact le_csSup hcpEnergy_ratio_bddAbove ⟨γ, hγ, rfl⟩
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hS6y_le : sumInv6 y ≤ (N : ℝ) * (-hcpEnergy) :=
    hγ_bound.trans (mul_le_mul_of_nonneg_left hle_sup hN_nonneg)
  have hcs : -sumInv6 y ≤ energy x := by
    rw [energy_eq_sumInv, hS6y]
    have hsq : 0 ≤ (sumInv12 x - sumInv6 x) ^ 2 := sq_nonneg _
    rw [neg_le_iff_add_nonneg]
    have : sumInv12 x - 2 * sumInv6 x + sumInv6 x ^ 2 / sumInv12 x =
        (sumInv12 x - sumInv6 x) ^ 2 / sumInv12 x := by field_simp; ring
    rw [this]
    exact div_nonneg hsq hS12.le
  linarith

end OMA.R_lennard_jones_space_ground_state_hcp_R4
