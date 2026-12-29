import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R1

-- Step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1.R1.H1:
-- hypothesis H1 of reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1.R1
-- Credit: @bdolan02 (proof); @jobiweiss (reduction R1.H1.R1, PR #395509);
-- @derek1403 (reduction R1, PR #373960); @GuillaumeBAUD-coder (statement formalization);
-- mathematical background: F. R. Moulton (1910), F. Pacella (1987), R. Moeckel (1990),
-- M. Moczurad & P. Zgliczyński (2019).

open scoped BigOperators
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R1

namespace OMA.P_can_six_bodies_H1

/-! ### Part 1: Fast finite sums and numerical constants -/

private def sum6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private lemma finset_sum_fin6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    (∑ i : Fin 6, f i) = sum6 f := by
  simp [sum6, Fin.sum_univ_succ, add_assoc]

private def sum15 {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14

private lemma finset_sum_fin15 {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) :
    (∑ i : Fin 15, f i) = sum15 f := by
  simp [sum15, Fin.sum_univ_succ, add_assoc]

private def Qx : Nat := 10000000
private def W : Nat := 362529886
private def S : Nat := 100000
private def DB : Int := 10000

private def xhatArr : Array Int :=
  #[-6080034, -3432772, -1117705, 1117705, 3432772, 6080034]

private def xhatI (i : Fin 6) : Int := xhatArr[i.val]!

private noncomputable def xhat (i : Fin 6) : ℝ := (xhatI i : ℝ) / (Qx : ℝ)

private noncomputable def w2hat : ℝ := (W : ℝ) / (Qx : ℝ)

private lemma xhat_strictMono : StrictMono xhat := by
  intro i j hij
  dsimp [xhat]
  apply div_lt_div_of_pos_right _ (by norm_num [Qx] : (0 : ℝ) < (Qx : ℝ))
  exact_mod_cast (show xhatI i < xhatI j by revert i j hij; decide)

/-! ### Part 2: Elementary division bracket helpers -/

private lemma nat_div_mul_le_real (n d : Nat) :
    ((n / d : Nat) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n d

private lemma real_le_nat_ceil_div_mul (n d : Nat) (hd : 0 < d) :
    (n : ℝ) ≤ (((n + d - 1) / d : Nat) : ℝ) * (d : ℝ) := by
  have h : n ≤ (n + d - 1) / d * d := by
    have h1 := Nat.div_add_mod (n + d - 1) d
    rw [Nat.mul_comm] at h1
    have h2 : (n + d - 1) % d < d := Nat.mod_lt _ hd
    omega
  exact_mod_cast h

private lemma nat_div_le_div_real (n d : Nat) (hd : 0 < d) :
    ((n / d : Nat) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact nat_div_mul_le_real n d

private lemma div_real_le_nat_ceil_div (n d : Nat) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (((n + d - 1) / d : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact real_le_nat_ceil_div_mul n d hd

private lemma int_ofNat_natAbs_of_nonneg {z : Int} (hz : 0 ≤ z) :
    (z.natAbs : ℝ) = (z : ℝ) := by
  have h : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hz
  simpa using congrArg (Int.cast : Int → ℝ) h

private lemma int_ofNat_natAbs_of_neg {z : Int} (hz : z < 0) :
    (z.natAbs : ℝ) = -(z : ℝ) := by
  have h : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
  simpa using congrArg (Int.cast : Int → ℝ) h

private lemma real_abs_int_cast (z : Int) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg (by exact_mod_cast hz), int_ofNat_natAbs_of_nonneg hz]
  · have hz' : z < 0 := not_le.mp hz
    rw [abs_of_neg (by exact_mod_cast hz'), int_ofNat_natAbs_of_neg hz']

/-! ### Part 3: Zero-calculus Moulton monotonicity and coordinate enclosure -/

private lemma inv_sq_monotone_prod {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ (1 / v ^ 2 - 1 / u ^ 2) * (u - v) := by
  have h : (1 / v ^ 2 - 1 / u ^ 2) * (u - v) = (u - v) ^ 2 * (u + v) / (u ^ 2 * v ^ 2) := by
    field_simp
    ring
  rw [h]
  positivity

private noncomputable def gradV (w2 : ℝ) (u : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (u j - u i) / |u j - u i| ^ 3) + w2 * u i

private lemma gradV_strictMono_eq (w2 : ℝ) {u : Fin 6 → ℝ} (hu : StrictMono u) (i : Fin 6) :
    gradV w2 u i =
      (∑ j : Fin 6, if i < j then 1 / (u j - u i) ^ 2
        else if j < i then -(1 / (u i - u j) ^ 2) else 0) + w2 * u i := by
  unfold gradV
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h0 : (if i < i then (1 : ℝ) / (u i - u i) ^ 2
      else if i < i then -(1 / (u i - u i) ^ 2) else 0) = 0 := by simp
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (i < j) := not_lt.mpr hlt.le
    have hpos : 0 < u i - u j := sub_pos.mpr (hu hlt)
    rw [if_neg hnot, if_pos hlt]
    have habs : |u j - u i| = u i - u j := by
      rw [abs_sub_comm, abs_of_pos hpos]
    rw [habs]
    have hne' : u i - u j ≠ 0 := hpos.ne'
    have hsub : u j - u i = -(u i - u j) := by ring
    rw [hsub]
    field_simp
  · have hpos : 0 < u j - u i := sub_pos.mpr (hu hgt)
    rw [if_pos hgt, abs_of_pos hpos]
    have hne' : u j - u i ≠ 0 := hpos.ne'
    field_simp

private lemma moulton_enclosure {w2 : ℝ} (hw : 0 < w2) {z u : Fin 6 → ℝ}
    (hz : StrictMono z) (hu : StrictMono u)
    (heq : ∀ i : Fin 6, gradV w2 z i = 0) :
    w2 ^ 2 * (∑ i : Fin 6, (z i - u i) ^ 2) ≤ ∑ i : Fin 6, (gradV w2 u i) ^ 2 := by
  have hpair_nonneg :
      0 ≤ ∑ i : Fin 6, ∑ j : Fin 6,
        (if i < j then (1 / (u j - u i) ^ 2 - 1 / (z j - z i) ^ 2) *
          ((z j - z i) - (u j - u i)) else 0) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs with h
    · exact inv_sq_monotone_prod (sub_pos.mpr (hz h)) (sub_pos.mpr (hu h))
    · exact le_rfl
  have hforce_diff :
      (∑ i : Fin 6, (gradV w2 z i - gradV w2 u i) * (z i - u i)) =
        w2 * (∑ i : Fin 6, (z i - u i) ^ 2) +
        ∑ i : Fin 6, ∑ j : Fin 6,
          (if i < j then (1 / (u j - u i) ^ 2 - 1 / (z j - z i) ^ 2) *
            ((z j - z i) - (u j - u i)) else 0) := by
    simp_rw [gradV_strictMono_eq w2 hz, gradV_strictMono_eq w2 hu]
    let f : Fin 6 → Fin 6 → ℝ := fun i j =>
      if i < j then 1 / (z j - z i) ^ 2 - 1 / (u j - u i) ^ 2
      else if j < i then -(1 / (z i - z j) ^ 2 - 1 / (u i - u j) ^ 2) else 0
    have hsplit : ∀ i : Fin 6,
        ((∑ j : Fin 6, if i < j then 1 / (z j - z i) ^ 2
          else if j < i then -(1 / (z i - z j) ^ 2) else 0) + w2 * z i -
        ((∑ j : Fin 6, if i < j then 1 / (u j - u i) ^ 2
          else if j < i then -(1 / (u i - u j) ^ 2) else 0) + w2 * u i)) * (z i - u i) =
        w2 * (z i - u i) ^ 2 + ∑ j : Fin 6, f i j * (z i - u i) := by
      intro i
      rw [← Finset.sum_mul]
      have hsub : (∑ j : Fin 6, if i < j then 1 / (z j - z i) ^ 2
            else if j < i then -(1 / (z i - z j) ^ 2) else 0) -
          (∑ j : Fin 6, if i < j then 1 / (u j - u i) ^ 2
            else if j < i then -(1 / (u i - u j) ^ 2) else 0) = ∑ j : Fin 6, f i j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        split_ifs <;> ring
      linear_combination hsub * (z i - u i)
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hskew : ∀ i j : Fin 6, f j i = -f i j := by
      intro i j
      dsimp [f]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos h]
      · simp
      · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]; ring
    have hsym :
        (∑ i : Fin 6, ∑ j : Fin 6, f i j * (z i - u i)) =
          (∑ i : Fin 6, ∑ j : Fin 6,
            (if i < j then f i j * (z i - u i) else 0)) +
          (∑ i : Fin 6, ∑ j : Fin 6,
            (if j < i then f i j * (z i - u i) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · simp [f]
      · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    rw [hsym]
    rw [Finset.sum_comm (f := fun i j => if j < i then f i j * (z i - u i) else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rw [hskew i j]
      dsimp [f]
      rw [if_pos h]
      ring
    · simp
  have hmain : w2 * (∑ i : Fin 6, (z i - u i) ^ 2) ≤
      ∑ i : Fin 6, (-gradV w2 u i) * (z i - u i) := by
    have h1 : (∑ i : Fin 6, (gradV w2 z i - gradV w2 u i) * (z i - u i)) =
        ∑ i : Fin 6, (-gradV w2 u i) * (z i - u i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [heq i, zero_sub]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
    (fun i => -gradV w2 u i) (fun i => z i - u i)
  have hsq_nonneg : 0 ≤ w2 * (∑ i : Fin 6, (z i - u i) ^ 2) :=
    mul_nonneg hw.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hsq : (w2 * (∑ i : Fin 6, (z i - u i) ^ 2)) ^ 2 ≤
      (∑ i : Fin 6, (-gradV w2 u i) * (z i - u i)) ^ 2 :=
    pow_le_pow_left₀ hsq_nonneg hmain 2
  have hcomb : (w2 ^ 2 * (∑ i : Fin 6, (z i - u i) ^ 2)) * (∑ i : Fin 6, (z i - u i) ^ 2) ≤
      (∑ i : Fin 6, (gradV w2 u i) ^ 2) * (∑ i : Fin 6, (z i - u i) ^ 2) := by
    have hneg : (∑ i : Fin 6, (-gradV w2 u i) ^ 2) = ∑ i : Fin 6, (gradV w2 u i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hneg] at hcs
    linarith [hsq, hcs]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i - u i)) with
    hzero | hpos
  · rw [← hzero, mul_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · exact le_of_mul_le_mul_right hcomb hpos

/-! ### Part 4: Integer-bracketed Moulton residual at `xhat` -/

private def sLo (i j : Fin 6) : Nat :=
  if i = j then 0
  else
    let den := (xhatI j - xhatI i).natAbs ^ 2
    (Qx * Qx * Qx) / den

private def sHi (i j : Fin 6) : Nat :=
  if i = j then 0
  else
    let den := (xhatI j - xhatI i).natAbs ^ 2
    (Qx * Qx * Qx + den - 1) / den

private def wxLo (i : Fin 6) : Int :=
  let v := (W : Int) * xhatI i
  if 0 ≤ v then ((v.natAbs / Qx : Nat) : Int)
  else -(((v.natAbs + Qx - 1) / Qx : Nat) : Int)

private def wxHi (i : Fin 6) : Int :=
  let v := (W : Int) * xhatI i
  if 0 ≤ v then (((v.natAbs + Qx - 1) / Qx : Nat) : Int)
  else -((v.natAbs / Qx : Nat) : Int)

private def gLo (i : Fin 6) : Int :=
  sum6 (fun j =>
    if i < j then (sLo i j : Int)
    else if j < i then -(sHi i j : Int)
    else 0) + wxLo i

private def gHi (i : Fin 6) : Int :=
  sum6 (fun j =>
    if i < j then (sHi i j : Int)
    else if j < i then -(sLo i j : Int)
    else 0) + wxHi i

private def gBound (i : Fin 6) : Nat :=
  max (gLo i).natAbs (gHi i).natAbs

private lemma sLo_le_inv_sq {i j : Fin 6} (hij : i < j) :
    (sLo i j : ℝ) / (Qx : ℝ) ≤ 1 / (xhat j - xhat i) ^ 2 ∧
    1 / (xhat j - xhat i) ^ 2 ≤ (sHi i j : ℝ) / (Qx : ℝ) := by
  have hne : i ≠ j := ne_of_lt hij
  have hdiff_pos : 0 < xhatI j - xhatI i := by revert i j hij; decide
  have hnat_pos : 0 < (xhatI j - xhatI i).natAbs ^ 2 := by
    have : 0 < (xhatI j - xhatI i).natAbs := Int.natAbs_pos.mpr (ne_of_gt hdiff_pos)
    positivity
  have hcast : xhat j - xhat i = ((xhatI j - xhatI i).natAbs : ℝ) / (Qx : ℝ) := by
    dsimp [xhat]
    rw [← sub_div, int_ofNat_natAbs_of_nonneg (le_of_lt hdiff_pos)]
    push_cast; rfl
  have hQx : (0 : ℝ) < (Qx : ℝ) := by norm_num [Qx]
  have hd_pos : (0 : ℝ) < ((xhatI j - xhatI i).natAbs : ℝ) ^ 2 := by exact_mod_cast hnat_pos
  rw [hcast]
  have heq : 1 / (((xhatI j - xhatI i).natAbs : ℝ) / (Qx : ℝ)) ^ 2 =
      ((Qx : ℝ) ^ 2) / ((xhatI j - xhatI i).natAbs : ℝ) ^ 2 := by
    field_simp
  rw [heq]
  constructor
  · dsimp [sLo]
    rw [if_neg hne, div_le_div_iff₀ hQx hd_pos]
    have h1 := nat_div_mul_le_real (Qx * Qx * Qx) ((xhatI j - xhatI i).natAbs ^ 2)
    push_cast at h1 ⊢
    linarith
  · dsimp [sHi]
    rw [if_neg hne, div_le_div_iff₀ hd_pos hQx]
    have h1 := real_le_nat_ceil_div_mul (Qx * Qx * Qx) ((xhatI j - xhatI i).natAbs ^ 2) hnat_pos
    push_cast at h1 ⊢
    linarith

private lemma wx_bounds (i : Fin 6) :
    (wxLo i : ℝ) / (Qx : ℝ) ≤ w2hat * xhat i ∧
    w2hat * xhat i ≤ (wxHi i : ℝ) / (Qx : ℝ) := by
  have hQx : (0 : ℝ) < (Qx : ℝ) := by norm_num [Qx]
  have hQx_nat : 0 < Qx := by decide
  have heq : w2hat * xhat i = (((W : Int) * xhatI i : Int) : ℝ) / ((Qx : ℝ) * (Qx : ℝ)) := by
    dsimp [w2hat, xhat]
    push_cast; ring
  rw [heq]
  set v : Int := (W : Int) * xhatI i
  by_cases hv : 0 ≤ v
  · constructor
    · dsimp only [wxLo]; rw [if_pos hv]
      rw [div_le_div_iff₀ hQx (mul_pos hQx hQx)]
      have h1 := nat_div_mul_le_real v.natAbs Qx
      rw [int_ofNat_natAbs_of_nonneg hv] at h1
      rw [Int.cast_natCast]; nlinarith
    · dsimp only [wxHi]; rw [if_pos hv]
      rw [div_le_div_iff₀ (mul_pos hQx hQx) hQx]
      have h1 := real_le_nat_ceil_div_mul v.natAbs Qx hQx_nat
      rw [int_ofNat_natAbs_of_nonneg hv] at h1
      rw [Int.cast_natCast]; nlinarith
  · have hv' : v < 0 := not_le.mp hv
    constructor
    · dsimp only [wxLo]; rw [if_neg hv]
      rw [div_le_div_iff₀ hQx (mul_pos hQx hQx)]
      have h1 := real_le_nat_ceil_div_mul v.natAbs Qx hQx_nat
      rw [int_ofNat_natAbs_of_neg hv'] at h1
      rw [Int.cast_neg, Int.cast_natCast]; nlinarith
    · dsimp only [wxHi]; rw [if_neg hv]
      rw [div_le_div_iff₀ (mul_pos hQx hQx) hQx]
      have h1 := nat_div_mul_le_real v.natAbs Qx
      rw [int_ofNat_natAbs_of_neg hv'] at h1
      rw [Int.cast_neg, Int.cast_natCast]; nlinarith

private lemma gradV_xhat_abs_le (i : Fin 6) :
    |gradV w2hat xhat i| ≤ (gBound i : ℝ) / (Qx : ℝ) := by
  have hQx : (0 : ℝ) < (Qx : ℝ) := by norm_num [Qx]
  rw [gradV_strictMono_eq w2hat xhat_strictMono i]
  have hlo : (gLo i : ℝ) / (Qx : ℝ) ≤
      (∑ j : Fin 6, if i < j then 1 / (xhat j - xhat i) ^ 2
        else if j < i then -(1 / (xhat i - xhat j) ^ 2) else 0) + w2hat * xhat i := by
    dsimp [gLo]
    rw [Int.cast_add, add_div]
    apply add_le_add _ (wx_bounds i).1
    rw [← finset_sum_fin6]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h1 h2
    · exact (sLo_le_inv_sq h1).1
    · have h := (sLo_le_inv_sq h2).2
      have hsym : sHi i j = sHi j i := by
        dsimp [sHi]
        have hne1 : i ≠ j := (ne_of_lt h2).symm
        have hne2 : j ≠ i := ne_of_lt h2
        rw [if_neg hne1, if_neg hne2]
        have habs : (xhatI j - xhatI i).natAbs = (xhatI i - xhatI j).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [habs]
      rw [hsym, neg_div]; linarith
    · simp
  have hhi : (∑ j : Fin 6, if i < j then 1 / (xhat j - xhat i) ^ 2
        else if j < i then -(1 / (xhat i - xhat j) ^ 2) else 0) + w2hat * xhat i ≤
      (gHi i : ℝ) / (Qx : ℝ) := by
    dsimp [gHi]
    rw [Int.cast_add, add_div]
    apply add_le_add _ (wx_bounds i).2
    rw [← finset_sum_fin6]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h1 h2
    · exact (sLo_le_inv_sq h1).2
    · have h := (sLo_le_inv_sq h2).1
      have hsym : sLo i j = sLo j i := by
        dsimp [sLo]
        have hne1 : i ≠ j := (ne_of_lt h2).symm
        have hne2 : j ≠ i := ne_of_lt h2
        rw [if_neg hne1, if_neg hne2]
        have habs : (xhatI j - xhatI i).natAbs = (xhatI i - xhatI j).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [habs]
      rw [hsym, neg_div]; linarith
    · simp
  have hb1 : -(gBound i : ℝ) ≤ (gLo i : ℝ) := by
    have : -(max (gLo i).natAbs (gHi i).natAbs : Int) ≤ gLo i := by
      have h1 : (gLo i).natAbs ≤ max (gLo i).natAbs (gHi i).natAbs := le_max_left _ _
      omega
    exact_mod_cast this
  have hb2 : (gHi i : ℝ) ≤ (gBound i : ℝ) := by
    have : gHi i ≤ (max (gLo i).natAbs (gHi i).natAbs : Int) := by
      have h1 : (gHi i).natAbs ≤ max (gLo i).natAbs (gHi i).natAbs := le_max_right _ _
      omega
    exact_mod_cast this
  rw [abs_le]
  constructor
  · exact le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right hb1 hQx.le) hlo
  · exact le_trans hhi (div_le_div_of_nonneg_right hb2 hQx.le)

private lemma gradV_bound_check :
    sum6 (fun i => gBound i ^ 2) * Qx * Qx ≤ 36 * W * W := by decide

private lemma xhat_norm_sq_check :
    (sum6 (fun i => xhatI i ^ 2) - (Qx : Int) ^ 2).natAbs ≤ Qx := by decide

private lemma exists_pos_cube_root {a : ℝ} (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ c ^ 3 = a := by
  let M : ℝ := max 1 a
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMa : a ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : a ≤ M ^ 3 := by
    have h : M ^ 2 ≤ M ^ 3 := by nlinarith
    linarith
  have hmem : a ∈ Set.Icc ((0 : ℝ) ^ 3) (M ^ 3) := ⟨by linarith, hM3⟩
  have hivt := intermediate_value_Icc hM0 (continuous_pow 3).continuousOn hmem
  obtain ⟨c, ⟨hc0, _⟩, hc3⟩ := hivt
  refine ⟨c, ?_, hc3⟩
  rcases eq_or_lt_of_le hc0 with rfl | hpos
  · norm_num at hc3; linarith
  · exact hpos

private lemma y_coord_enclosure {y : Fin 6 → ℝ} {ω : ℝ}
    (hy_mono : StrictMono y) (hω : 0 < ω)
    (hy_norm : ∑ i : Fin 6, y i ^ 2 = 1)
    (hy_force : ∀ i : Fin 6, gradV (ω ^ 2) y i = 0) :
    ∀ i : Fin 6, |y i - xhat i| ≤ 13 / (Qx : ℝ) := by
  have hQx : (0 : ℝ) < (Qx : ℝ) := by norm_num [Qx]
  have hw2hat : 0 < w2hat := by norm_num [w2hat, W, Qx]
  obtain ⟨c, hc_pos, hc3⟩ := exists_pos_cube_root (div_pos (sq_pos_of_pos hω) hw2hat)
  let z : Fin 6 → ℝ := fun i => c * y i
  have hz_mono : StrictMono z := fun i j hij => mul_lt_mul_of_pos_left (hy_mono hij) hc_pos
  have hz_eq : ∀ i : Fin 6, gradV w2hat z i = 0 := by
    intro i
    have hscale : gradV w2hat z i = (1 / c ^ 2) * gradV (ω ^ 2) y i := by
      unfold gradV
      rw [mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        dsimp [z]
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_pow]
        have hcne : c ≠ 0 := hc_pos.ne'
        field_simp
      · dsimp [z]
        have hw : w2hat * c ^ 3 = ω ^ 2 := by
          rw [hc3]; field_simp [hw2hat.ne']
        have hcne : c ≠ 0 := hc_pos.ne'
        field_simp
        linear_combination y i * hw
    rw [hscale, hy_force i, mul_zero]
  have henc := moulton_enclosure hw2hat hz_mono xhat_strictMono hz_eq
  have hgrad_sum : ∑ i : Fin 6, (gradV w2hat xhat i) ^ 2 ≤
      (sum6 (fun i => gBound i ^ 2) : ℝ) / (Qx : ℝ) ^ 2 := by
    calc ∑ i : Fin 6, (gradV w2hat xhat i) ^ 2
        = ∑ i : Fin 6, |gradV w2hat xhat i| ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [sq_abs]
      _ ≤ ∑ i : Fin 6, ((gBound i : ℝ) / (Qx : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          exact pow_le_pow_left₀ (abs_nonneg _) (gradV_xhat_abs_le i) 2
      _ = (sum6 (fun i => gBound i ^ 2) : ℝ) / (Qx : ℝ) ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div, finset_sum_fin6]
  have hz_sq : ∑ i : Fin 6, (z i - xhat i) ^ 2 ≤ (6 / (Qx : ℝ)) ^ 2 := by
    have hchk : (sum6 (fun i => gBound i ^ 2) : ℝ) * (Qx : ℝ) ^ 2 ≤ 36 * (W : ℝ) ^ 2 := by
      have h := gradV_bound_check
      have h' : ((sum6 (fun i => gBound i ^ 2) * Qx * Qx : Nat) : ℝ) ≤
          ((36 * W * W : Nat) : ℝ) := by exact_mod_cast h
      dsimp only [sum6] at h' ⊢
      push_cast at h' ⊢
      ring_nf at h' ⊢
      linarith
    have hW : (0 : ℝ) < (W : ℝ) := by norm_num [W]
    have h1 : ((W : ℝ) / (Qx : ℝ)) ^ 2 * (∑ i : Fin 6, (z i - xhat i) ^ 2) ≤
        (sum6 (fun i => gBound i ^ 2) : ℝ) / (Qx : ℝ) ^ 2 := by
      exact le_trans henc hgrad_sum
    have h2 : (W : ℝ) ^ 2 * (∑ i : Fin 6, (z i - xhat i) ^ 2) ≤
        (sum6 (fun i => gBound i ^ 2) : ℝ) := by
      rw [div_pow] at h1
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Qx : ℝ))
      field_simp [hQx.ne'] at this
      linarith
    have h3 : (W : ℝ) ^ 2 * (Qx : ℝ) ^ 2 * (∑ i : Fin 6, (z i - xhat i) ^ 2) ≤
        36 * (W : ℝ) ^ 2 := by nlinarith
    rw [div_pow]
    have hden : 0 < (W : ℝ) ^ 2 * (Qx : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ (sq_pos_of_pos hQx)]
    nlinarith
  -- Bound |c - 1| ≤ 7 / Qx via EuclideanSpace ℝ (Fin 6) reverse triangle inequality
  let zv : EuclideanSpace ℝ (Fin 6) := (EuclideanSpace.equiv (Fin 6) ℝ).symm z
  let xv : EuclideanSpace ℝ (Fin 6) := (EuclideanSpace.equiv (Fin 6) ℝ).symm xhat
  have hnorm_sq : ∀ (f : Fin 6 → ℝ),
      ‖(EuclideanSpace.equiv (Fin 6) ℝ).symm f‖ ^ 2 = ∑ i : Fin 6, f i ^ 2 := by
    intro f
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    apply Finset.sum_congr rfl; intro i _; simp [Real.norm_eq_abs]
  have hzv_norm : ‖zv‖ = c := by
    have hsq : ‖zv‖ ^ 2 = c ^ 2 := by
      rw [hnorm_sq z]
      calc ∑ i : Fin 6, (c * y i) ^ 2
          = c ^ 2 * ∑ i : Fin 6, y i ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
        _ = c ^ 2 := by rw [hy_norm, mul_one]
    nlinarith [norm_nonneg zv, hc_pos]
  have hdiff_norm : ‖zv - xv‖ ≤ 6 / (Qx : ℝ) := by
    have hsq : ‖zv - xv‖ ^ 2 ≤ (6 / (Qx : ℝ)) ^ 2 := by
      have hsub : zv - xv = (EuclideanSpace.equiv (Fin 6) ℝ).symm (fun i => z i - xhat i) := by
        ext i; simp [zv, xv]
      rw [hsub, hnorm_sq]
      exact hz_sq
    nlinarith [norm_nonneg (zv - xv), div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hQx.le]
  have hcx : |c - ‖xv‖| ≤ 6 / (Qx : ℝ) := by
    rw [← hzv_norm]
    exact le_trans (abs_norm_sub_norm_le zv xv) hdiff_norm
  have hx1 : |‖xv‖ - 1| ≤ 1 / (Qx : ℝ) := by
    have hsq : |‖xv‖ ^ 2 - 1| ≤ 1 / (Qx : ℝ) := by
      rw [hnorm_sq xhat]
      have hsum : (∑ i : Fin 6, xhat i ^ 2) - 1 =
          ((sum6 (fun i => xhatI i ^ 2) - (Qx : Int) ^ 2 : Int) : ℝ) / (Qx : ℝ) ^ 2 := by
        dsimp [xhat]
        simp_rw [div_pow, ← Finset.sum_div]
        rw [div_sub_one (sq_pos_of_pos hQx).ne', finset_sum_fin6]
        simp [sum6]
      rw [hsum, abs_div, abs_of_pos (sq_pos_of_pos hQx)]
      have hchk : |((sum6 (fun i => xhatI i ^ 2) - (Qx : Int) ^ 2 : Int) : ℝ)| ≤ (Qx : ℝ) := by
        rw [real_abs_int_cast]
        exact_mod_cast xhat_norm_sq_check
      rw [div_le_div_iff₀ (sq_pos_of_pos hQx) hQx]
      nlinarith
    have hfac : |‖xv‖ - 1| ≤ |‖xv‖ ^ 2 - 1| := by
      have hpos : (1 : ℝ) ≤ ‖xv‖ + 1 := by linarith [norm_nonneg xv]
      have hid : |‖xv‖ ^ 2 - 1| = |‖xv‖ - 1| * (‖xv‖ + 1) := by
        rw [show ‖xv‖ ^ 2 - 1 = (‖xv‖ - 1) * (‖xv‖ + 1) by ring, abs_mul,
          abs_of_pos (show (0 : ℝ) < ‖xv‖ + 1 by linarith [norm_nonneg xv])]
      rw [hid]
      nlinarith [abs_nonneg (‖xv‖ - 1)]
    exact le_trans hfac hsq
  have hc1 : |c - 1| ≤ 7 / (Qx : ℝ) := by
    calc |c - 1| = |(c - ‖xv‖) + (‖xv‖ - 1)| := by congr 1; ring
      _ ≤ |c - ‖xv‖| + |‖xv‖ - 1| := abs_add_le _ _
      _ ≤ 6 / (Qx : ℝ) + 1 / (Qx : ℝ) := add_le_add hcx hx1
      _ = 7 / (Qx : ℝ) := by ring
  intro i
  have hzi : |z i - xhat i| ≤ 6 / (Qx : ℝ) := by
    have h1 : (z i - xhat i) ^ 2 ≤ ∑ j : Fin 6, (z j - xhat j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (z j - xhat j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : |z i - xhat i| ^ 2 ≤ (6 / (Qx : ℝ)) ^ 2 := by rw [sq_abs]; exact le_trans h1 hz_sq
    nlinarith [abs_nonneg (z i - xhat i), div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hQx.le]
  have hyi : |y i| ≤ 1 := by
    have h1 : y i ^ 2 ≤ ∑ j : Fin 6, y j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hy_norm, ← sq_abs] at h1
    nlinarith [abs_nonneg (y i)]
  calc |y i - xhat i|
      = |(1 - c) * y i + (z i - xhat i)| := by dsimp [z]; ring_nf
    _ ≤ |(1 - c) * y i| + |z i - xhat i| := abs_add_le _ _
    _ = |c - 1| * |y i| + |z i - xhat i| := by rw [abs_mul, abs_sub_comm]
    _ ≤ (7 / (Qx : ℝ)) * 1 + 6 / (Qx : ℝ) :=
        add_le_add (mul_le_mul hc1 hyi (abs_nonneg _) (by positivity)) hzi
    _ = 13 / (Qx : ℝ) := by ring

/-! ### Part 5: 15×15 linear operator `MClosed` and exact equivalence with `H1` -/

private def pairArr : Array (Fin 6 × Fin 6) := #[
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
  (1, 2), (1, 3), (1, 4), (1, 5),
  (2, 3), (2, 4), (2, 5),
  (3, 4), (3, 5),
  (4, 5)
]

private def pairOf (r : Fin 15) : Fin 6 × Fin 6 := pairArr[r.val]!

private lemma pairOf_lt (r : Fin 15) : (pairOf r).1 < (pairOf r).2 := by
  revert r; decide

private noncomputable def eqLin (d : Fin 6 → Fin 6 → ℝ) (i k : Fin 6) (h : Fin 6 → Fin 6 → ℝ) : ℝ :=
  let a := fun p q => 1 / d p q
  let b := fun p q => -a p q ^ 2 * h p q
  let c := fun p q => 3 * a p q ^ 2 * b p q
  let e := fun p q => 2 * d p q * h p q
  (∑ j, ((c i j - c k j) * (d k j ^ 2 - d i j ^ 2) +
    (a i j ^ 3 - a k j ^ 3) * (e k j - e i j))) +
    (((∑ l, ∑ j, b l j) - ∑ j, (c i j + c k j)) * d i k ^ 2 +
    ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * e i k)

private lemma eqLin_zero (d : Fin 6 → Fin 6 → ℝ) (i k : Fin 6) : eqLin d i k 0 = 0 := by
  simp [eqLin]

private lemma eqLin_add (d : Fin 6 → Fin 6 → ℝ) (i k : Fin 6) (h₁ h₂ : Fin 6 → Fin 6 → ℝ) :
    eqLin d i k (h₁ + h₂) = eqLin d i k h₁ + eqLin d i k h₂ := by
  unfold eqLin
  dsimp only [Pi.add_apply]
  have h1 : ∀ j,
      ((3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * (h₁ i j + h₂ i j)) -
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * (h₁ k j + h₂ k j))) * (d k j ^ 2 - d i j ^ 2) +
        ((1 / d i j) ^ 3 - (1 / d k j) ^ 3) * (2 * d k j * (h₁ k j + h₂ k j) - 2 * d i j * (h₁ i j + h₂ i j))) =
      ((3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h₁ i j) -
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h₁ k j)) * (d k j ^ 2 - d i j ^ 2) +
        ((1 / d i j) ^ 3 - (1 / d k j) ^ 3) * (2 * d k j * h₁ k j - 2 * d i j * h₁ i j)) +
      ((3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h₂ i j) -
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h₂ k j)) * (d k j ^ 2 - d i j ^ 2) +
        ((1 / d i j) ^ 3 - (1 / d k j) ^ 3) * (2 * d k j * h₂ k j - 2 * d i j * h₂ i j)) := by
    intro j; ring
  have h2 : ∀ l j, -(1 / d l j) ^ 2 * (h₁ l j + h₂ l j) =
      -(1 / d l j) ^ 2 * h₁ l j + -(1 / d l j) ^ 2 * h₂ l j := by intro l j; ring
  have h3 : ∀ j,
      3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * (h₁ i j + h₂ i j)) +
      3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * (h₁ k j + h₂ k j)) =
      (3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h₁ i j) +
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h₁ k j)) +
      (3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h₂ i j) +
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h₂ k j)) := by intro j; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => h2 l j]
  rw [Finset.sum_congr rfl fun j _ => h3 j]
  simp_rw [Finset.sum_add_distrib]
  ring

private lemma eqLin_smul (d : Fin 6 → Fin 6 → ℝ) (i k : Fin 6) (r : ℝ) (h : Fin 6 → Fin 6 → ℝ) :
    eqLin d i k (r • h) = r * eqLin d i k h := by
  unfold eqLin
  dsimp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ j,
      ((3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * (r * h i j)) -
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * (r * h k j))) * (d k j ^ 2 - d i j ^ 2) +
        ((1 / d i j) ^ 3 - (1 / d k j) ^ 3) * (2 * d k j * (r * h k j) - 2 * d i j * (r * h i j))) =
      r * ((3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h i j) -
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h k j)) * (d k j ^ 2 - d i j ^ 2) +
        ((1 / d i j) ^ 3 - (1 / d k j) ^ 3) * (2 * d k j * h k j - 2 * d i j * h i j)) := by
    intro j; ring
  have h2 : ∀ l j, -(1 / d l j) ^ 2 * (r * h l j) = r * (-(1 / d l j) ^ 2 * h l j) := by
    intro l j; ring
  have h3 : ∀ j,
      3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * (r * h i j)) +
      3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * (r * h k j)) =
      r * (3 * (1 / d i j) ^ 2 * (-(1 / d i j) ^ 2 * h i j) +
        3 * (1 / d k j) ^ 2 * (-(1 / d k j) ^ 2 * h k j)) := by intro j; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => h2 l j]
  rw [Finset.sum_congr rfl fun j _ => h3 j]
  simp_rw [← Finset.mul_sum]
  ring

private def elemMat (p q : Fin 6) : Fin 6 → Fin 6 → ℝ :=
  fun x y => if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then 1 else 0

private lemma symm_zero_diag_decomp (h : Fin 6 → Fin 6 → ℝ)
    (hdiag : ∀ i, h i i = 0) (hsym : ∀ i j, h i j = h j i) :
    h = ∑ col : Fin 15, h (pairOf col).1 (pairOf col).2 • elemMat (pairOf col).1 (pairOf col).2 := by
  funext i j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, finset_sum_fin15, sum15, pairOf, pairArr, elemMat]
  fin_cases i <;> fin_cases j <;> simp [hdiag] <;> try exact hsym _ _

private noncomputable def MClosed (d : Fin 6 → Fin 6 → ℝ) (row col : Fin 15) : ℝ :=
  let a := fun x y => 1 / d x y
  let (i, k) := pairOf row
  let (p, q) := pairOf col
  if p = i ∧ q = k then
    (-2 : ℝ) + 8 * a i k ^ 2 + 2 * d i k * ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3))
  else if p = i ∨ q = i ∨ p = k ∨ q = k then
    let u := if p = i ∨ p = k then p else q
    let j := if p = i ∨ p = k then q else p
    let v := if u = i then k else i;
    (-2 : ℝ) * a u j ^ 2 * d i k ^ 2
      + 3 * a u j ^ 4 * d i k ^ 2
      + a u j ^ 2
      - 3 * a u j ^ 4 * d v j ^ 2
      + 2 * d u j * a v j ^ 3
  else
    (-2 : ℝ) * a p q ^ 2 * d i k ^ 2

private lemma sum_elemMat_row (f : Fin 6 → ℝ) {p q : Fin 6} (hpq : p ≠ q) (u : Fin 6) :
    (∑ j : Fin 6, f j * elemMat p q u j) =
      (if u = p then f q else 0) + (if u = q then f p else 0) := by
  have h1 : ∀ j : Fin 6, f j * elemMat p q u j =
      (if u = p ∧ j = q then f j else 0) + (if u = q ∧ j = p then f j else 0) := by
    intro j
    dsimp [elemMat]
    by_cases hA : u = p ∧ j = q
    · simp [hA, hpq]
    · by_cases hB : u = q ∧ j = p
      · simp [hB, hpq.symm]
      · simp [hA, hB]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · by_cases hu : u = p
    · subst hu; simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hu]
  · by_cases hu : u = q
    · subst hu; simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hu]

private lemma sum_elemMat_double (g : Fin 6 → Fin 6 → ℝ) {p q : Fin 6} (hpq : p ≠ q)
    (hgsym : g q p = g p q) :
    (∑ l : Fin 6, ∑ j : Fin 6, g l j * elemMat p q l j) = 2 * g p q := by
  simp_rw [sum_elemMat_row _ hpq, Finset.sum_add_distrib]
  simp [hgsym]
  ring

private lemma eqLin_elemMat_eq_MClosed_aux {d : Fin 6 → Fin 6 → ℝ}
    (hd_diag : ∀ i, d i i = 0) (hd_sym : ∀ i j, d i j = d j i)
    (hd_ne : ∀ i j, i ≠ j → d i j ≠ 0) {i k p q : Fin 6} (hik : i < k) (hpq : p < q) :
    eqLin d i k (elemMat p q) =
      let a := fun x y => 1 / d x y
      if p = i ∧ q = k then
        (-2 : ℝ) + 8 * a i k ^ 2 + 2 * d i k * ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3))
      else if p = i ∨ q = i ∨ p = k ∨ q = k then
        let u := if p = i ∨ p = k then p else q
        let j := if p = i ∨ p = k then q else p
        let v := if u = i then k else i;
        (-2 : ℝ) * a u j ^ 2 * d i k ^ 2
          + 3 * a u j ^ 4 * d i k ^ 2
          + a u j ^ 2
          - 3 * a u j ^ 4 * d v j ^ 2
          + 2 * d u j * a v j ^ 3
      else
        (-2 : ℝ) * a p q ^ 2 * d i k ^ 2 := by
  have hik_ne : i ≠ k := ne_of_lt hik
  have hpq_ne : p ≠ q := ne_of_lt hpq
  set a : Fin 6 → Fin 6 → ℝ := fun x y => 1 / d x y
  have ha_sym : ∀ x y, a x y = a y x := fun x y => by simp [a, hd_sym]
  have ha_diag : ∀ x, a x x = 0 := fun x => by simp [a, hd_diag]
  have had : ∀ x y, x ≠ y → a x y * d x y = 1 := fun x y hxy => by
    dsimp [a]; exact one_div_mul_cancel (hd_ne x y hxy)
  have heq : eqLin d i k (elemMat p q) =
      (∑ j : Fin 6, ((-3 * a i j ^ 4 * (d k j ^ 2 - d i j ^ 2) - 2 * d i j * (a i j ^ 3 - a k j ^ 3))
          * elemMat p q i j)) +
      (∑ j : Fin 6, ((3 * a k j ^ 4 * (d k j ^ 2 - d i j ^ 2) + 2 * d k j * (a i j ^ 3 - a k j ^ 3))
          * elemMat p q k j)) +
      ((-2 * a p q ^ 2 +
        (∑ j : Fin 6, (3 * a i j ^ 4) * elemMat p q i j) +
        (∑ j : Fin 6, (3 * a k j ^ 4) * elemMat p q k j)) * d i k ^ 2 +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * (2 * d i k * elemMat p q i k)) := by
    unfold eqLin
    dsimp only
    have h1 : ∀ j,
        ((3 * a i j ^ 2 * (-a i j ^ 2 * elemMat p q i j) -
          3 * a k j ^ 2 * (-a k j ^ 2 * elemMat p q k j)) * (d k j ^ 2 - d i j ^ 2) +
          (a i j ^ 3 - a k j ^ 3) * (2 * d k j * elemMat p q k j - 2 * d i j * elemMat p q i j)) =
        (-3 * a i j ^ 4 * (d k j ^ 2 - d i j ^ 2) - 2 * d i j * (a i j ^ 3 - a k j ^ 3)) * elemMat p q i j +
        (3 * a k j ^ 4 * (d k j ^ 2 - d i j ^ 2) + 2 * d k j * (a i j ^ 3 - a k j ^ 3)) * elemMat p q k j := by
      intro j; ring
    have h2 : (∑ l : Fin 6, ∑ j : Fin 6, -a l j ^ 2 * elemMat p q l j) = -2 * a p q ^ 2 := by
      have := sum_elemMat_double (fun l j => -a l j ^ 2) hpq_ne (by rw [ha_sym])
      linarith
    have h3 : (∑ j : Fin 6, (3 * a i j ^ 2 * (-a i j ^ 2 * elemMat p q i j) +
        3 * a k j ^ 2 * (-a k j ^ 2 * elemMat p q k j))) =
        -((∑ j : Fin 6, (3 * a i j ^ 4) * elemMat p q i j) +
          (∑ j : Fin 6, (3 * a k j ^ 4) * elemMat p q k j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    change (∑ j, ((3 * a i j ^ 2 * (-a i j ^ 2 * elemMat p q i j) -
        3 * a k j ^ 2 * (-a k j ^ 2 * elemMat p q k j)) * (d k j ^ 2 - d i j ^ 2) +
        (a i j ^ 3 - a k j ^ 3) * (2 * d k j * elemMat p q k j - 2 * d i j * elemMat p q i j))) +
        (((∑ l, ∑ j, -a l j ^ 2 * elemMat p q l j) -
          ∑ j, (3 * a i j ^ 2 * (-a i j ^ 2 * elemMat p q i j) +
            3 * a k j ^ 2 * (-a k j ^ 2 * elemMat p q k j))) * d i k ^ 2 +
        ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * (2 * d i k * elemMat p q i k)) = _
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, h2, h3]
    ring
  rw [heq]
  simp_rw [sum_elemMat_row _ hpq_ne]
  by_cases h1 : p = i ∧ q = k
  · rw [if_pos h1]
    rcases h1 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, hik_ne, hik_ne.symm, hd_diag, ha_diag, elemMat, and_self, true_or]
    have h_ad : a p q * d p q = 1 := had p q hik_ne
    have h_sym1 : d q p = d p q := hd_sym q p
    have h_sym2 : a q p = a p q := ha_sym q p
    rw [h_sym1, h_sym2]
    linear_combination (12 * a p q ^ 2 * (a p q * d p q + 1) - 4 * a p q ^ 2 - 2 * (a p q * d p q + 1)) * h_ad
  · rw [if_neg h1]
    have helem0 : elemMat p q i k = 0 := by
      dsimp [elemMat]
      rw [if_neg]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h1 ⟨rfl, rfl⟩
      · exact (lt_asymm hik hpq).elim
    rw [helem0, mul_zero, mul_zero, add_zero]
    by_cases h2 : p = i ∨ q = i ∨ p = k ∨ q = k
    · rw [if_pos h2]
      rcases h2 with rfl | rfl | rfl | rfl
      · have hqk : q ≠ k := fun h => h1 ⟨rfl, h⟩
        simp only [↓reduceIte, hik_ne, hik_ne.symm, hpq_ne, hqk.symm, or_false]
        have h_ad := had p q hpq_ne
        linear_combination (3 * a p q ^ 2 * (a p q * d p q + 1) - 2 * a p q ^ 2) * h_ad
      · have hpk : p ≠ k := fun h => by subst h; exact lt_asymm hik hpq
        simp only [↓reduceIte, hik_ne.symm, hpq_ne, hpq_ne.symm, hpk, hpk.symm, or_false]
        have h_ad := had q p hpq_ne.symm
        rw [ha_sym p q]
        linear_combination (3 * a q p ^ 2 * (a q p * d q p + 1) - 2 * a q p ^ 2) * h_ad
      · have hqi : q ≠ i := fun h => by subst h; exact lt_asymm hik hpq
        simp only [↓reduceIte, hik_ne, hik_ne.symm, hpq_ne, hqi.symm, or_true]
        have h_ad := had p q hpq_ne
        linear_combination (3 * a p q ^ 2 * (a p q * d p q + 1) - 2 * a p q ^ 2) * h_ad
      · have hpi : p ≠ i := fun h => h1 ⟨h, rfl⟩
        simp only [↓reduceIte, hik_ne, hik_ne.symm, hpq_ne, hpq_ne.symm, hpi, hpi.symm, or_false]
        have h_ad := had q p hpq_ne.symm
        rw [ha_sym p q]
        linear_combination (3 * a q p ^ 2 * (a q p * d q p + 1) - 2 * a q p ^ 2) * h_ad
    · rw [if_neg h2]
      push Not at h2
      rcases h2 with ⟨hpi, hqi, hpk, hqk⟩
      simp [hpi.symm, hqi.symm, hpk.symm, hqk.symm]

private lemma eqLin_elemMat_eq_MClosed {d : Fin 6 → Fin 6 → ℝ}
    (hd_diag : ∀ i, d i i = 0) (hd_sym : ∀ i j, d i j = d j i)
    (hd_ne : ∀ i j, i ≠ j → d i j ≠ 0) (row col : Fin 15) :
    eqLin d (pairOf row).1 (pairOf row).2 (elemMat (pairOf col).1 (pairOf col).2) =
      MClosed d row col :=
  eqLin_elemMat_eq_MClosed_aux hd_diag hd_sym hd_ne (pairOf_lt row) (pairOf_lt col)

/-! ### Part 6: Nat/Int-scaled interval enclosure for `MClosed d` -/

private def dLo (i j : Fin 6) : Nat :=
  if i = j then 0
  else
    let diff := (xhatI j - xhatI i).natAbs
    ((diff - 26) * S) / Qx

private def dHi (i j : Fin 6) : Nat :=
  if i = j then 0
  else
    let diff := (xhatI j - xhatI i).natAbs
    ((diff + 26) * S + Qx - 1) / Qx

private def aLo (i j : Fin 6) : Nat :=
  if i = j then 0 else (S * S) / dHi i j

private def aHi (i j : Fin 6) : Nat :=
  if i = j then 0 else (S * S + dLo i j - 1) / dLo i j

private def mulLo (u v : Nat) : Nat := (u * v) / S
private def mulHi (u v : Nat) : Nat := (u * v + S - 1) / S

private def smulLo (dl dh : Nat) (xl : Int) : Int :=
  if 0 ≤ xl then Int.ofNat ((dl * xl.natAbs) / S)
  else -Int.ofNat ((dh * xl.natAbs + S - 1) / S)

private def smulHi (dl dh : Nat) (xh : Int) : Int :=
  if 0 ≤ xh then Int.ofNat ((dh * xh.natAbs + S - 1) / S)
  else -Int.ofNat ((dl * xh.natAbs) / S)

private def d2Lo (i j : Fin 6) : Nat := mulLo (dLo i j) (dLo i j)
private def d2Hi (i j : Fin 6) : Nat := mulHi (dHi i j) (dHi i j)
private def a2Lo (i j : Fin 6) : Nat := mulLo (aLo i j) (aLo i j)
private def a2Hi (i j : Fin 6) : Nat := mulHi (aHi i j) (aHi i j)
private def a3Lo (i j : Fin 6) : Nat := mulLo (a2Lo i j) (aLo i j)
private def a3Hi (i j : Fin 6) : Nat := mulHi (a2Hi i j) (aHi i j)
private def a4Lo (i j : Fin 6) : Nat := mulLo (a2Lo i j) (a2Lo i j)
private def a4Hi (i j : Fin 6) : Nat := mulHi (a2Hi i j) (a2Hi i j)

private def sumALo : Nat := sum6 fun l => sum6 fun j => aLo l j
private def sumAHi : Nat := sum6 fun l => sum6 fun j => aHi l j

private def mLo (row col : Fin 15) : Int :=
  let (i, k) := pairOf row
  let (p, q) := pairOf col
  if p = i ∧ q = k then
    let sa3Hi := sum6 fun j => a3Hi i j + a3Hi k j
    let diffLo : Int := Int.ofNat sumALo - Int.ofNat sa3Hi;
    (-2 : Int) * Int.ofNat S + 8 * Int.ofNat (a2Lo i k) + 2 * smulLo (dLo i k) (dHi i k) diffLo
  else if p = i ∨ q = i ∨ p = k ∨ q = k then
    let u := if p = i ∨ p = k then p else q
    let j := if p = i ∨ p = k then q else p
    let v := if u = i then k else i;
    (-2 : Int) * Int.ofNat (mulHi (a2Hi u j) (d2Hi i k))
      + 3 * Int.ofNat (mulLo (a4Lo u j) (d2Lo i k))
      + Int.ofNat (a2Lo u j)
      - 3 * Int.ofNat (mulHi (a4Hi u j) (d2Hi v j))
      + 2 * Int.ofNat (mulLo (dLo u j) (a3Lo v j))
  else
    (-2 : Int) * Int.ofNat (mulHi (a2Hi p q) (d2Hi i k))

private def mHi (row col : Fin 15) : Int :=
  let (i, k) := pairOf row
  let (p, q) := pairOf col
  if p = i ∧ q = k then
    let sa3Lo := sum6 fun j => a3Lo i j + a3Lo k j
    let diffHi : Int := Int.ofNat sumAHi - Int.ofNat sa3Lo;
    (-2 : Int) * Int.ofNat S + 8 * Int.ofNat (a2Hi i k) + 2 * smulHi (dLo i k) (dHi i k) diffHi
  else if p = i ∨ q = i ∨ p = k ∨ q = k then
    let u := if p = i ∨ p = k then p else q
    let j := if p = i ∨ p = k then q else p
    let v := if u = i then k else i;
    (-2 : Int) * Int.ofNat (mulLo (a2Lo u j) (d2Lo i k))
      + 3 * Int.ofNat (mulHi (a4Hi u j) (d2Hi i k))
      + Int.ofNat (a2Hi u j)
      - 3 * Int.ofNat (mulLo (a4Lo u j) (d2Lo v j))
      + 2 * Int.ofNat (mulHi (dHi u j) (a3Hi v j))
  else
    (-2 : Int) * Int.ofNat (mulLo (a2Lo p q) (d2Lo i k))

private lemma mul_interval {u U v V : Nat} {x y : ℝ}
    (hx : (u : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (U : ℝ) / (S : ℝ))
    (hy : (v : ℝ) / (S : ℝ) ≤ y ∧ y ≤ (V : ℝ) / (S : ℝ)) :
    (mulLo u v : ℝ) / (S : ℝ) ≤ x * y ∧ x * y ≤ (mulHi U V : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hS_nat : 0 < S := by decide
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
  constructor
  · calc (mulLo u v : ℝ) / (S : ℝ)
        ≤ ((u * v : Nat) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
          dsimp [mulLo]
          rw [div_le_div_iff₀ hS (mul_pos hS hS)]
          have h1 := nat_div_mul_le_real (u * v) S
          nlinarith
      _ = ((u : ℝ) / (S : ℝ)) * ((v : ℝ) / (S : ℝ)) := by push_cast; ring
      _ ≤ x * y := mul_le_mul hx.1 hy.1 (by positivity) hx0
  · calc x * y
        ≤ ((U : ℝ) / (S : ℝ)) * ((V : ℝ) / (S : ℝ)) :=
          mul_le_mul hx.2 hy.2 hy0 (by positivity)
      _ = ((U * V : Nat) : ℝ) / ((S : ℝ) * (S : ℝ)) := by push_cast; ring
      _ ≤ (mulHi U V : ℝ) / (S : ℝ) := by
          dsimp [mulHi]
          rw [div_le_div_iff₀ (mul_pos hS hS) hS]
          have h1 := real_le_nat_ceil_div_mul (U * V) S hS_nat
          nlinarith

private lemma smul_interval {dl dh : Nat} {xl xh : Int} {d x : ℝ}
    (hd : (dl : ℝ) / (S : ℝ) ≤ d ∧ d ≤ (dh : ℝ) / (S : ℝ))
    (hx : (xl : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (xh : ℝ) / (S : ℝ)) :
    (smulLo dl dh xl : ℝ) / (S : ℝ) ≤ d * x ∧ d * x ≤ (smulHi dl dh xh : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hS_nat : 0 < S := by decide
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.1
  have hcastNat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => Int.cast_natCast n
  constructor
  · dsimp only [smulLo]
    by_cases hxl : 0 ≤ xl
    · rw [if_pos hxl]
      have hxlR : (0 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast hxl
      rw [hcastNat]
      calc ((dl * xl.natAbs / S : Nat) : ℝ) / (S : ℝ)
          ≤ ((dl : ℝ) * (xl : ℝ)) / ((S : ℝ) * (S : ℝ)) := by
            rw [div_le_div_iff₀ hS (mul_pos hS hS)]
            have h1 := nat_div_mul_le_real (dl * xl.natAbs) S
            push_cast at h1
            rw [int_ofNat_natAbs_of_nonneg hxl] at h1
            nlinarith
        _ = ((dl : ℝ) / (S : ℝ)) * ((xl : ℝ) / (S : ℝ)) := by ring
        _ ≤ d * x := mul_le_mul hd.1 hx.1 (by positivity) hd0
    · rw [if_neg hxl]
      have hxl' : xl < 0 := not_le.mp hxl
      have hxlR : (xl : ℝ) < 0 := by exact_mod_cast hxl'
      have h1 : ((dh : ℝ) / (S : ℝ)) * ((xl : ℝ) / (S : ℝ)) ≤ d * ((xl : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonpos_right hd.2 (div_nonpos_of_nonpos_of_nonneg hxlR.le hS.le)
      have h2 : d * ((xl : ℝ) / (S : ℝ)) ≤ d * x := mul_le_mul_of_nonneg_left hx.1 hd0
      have h3 : (-((dh * xl.natAbs + S - 1) / S : Nat) : ℝ) / (S : ℝ) ≤
          ((dh : ℝ) / (S : ℝ)) * ((xl : ℝ) / (S : ℝ)) := by
        rw [show ((dh : ℝ) / (S : ℝ)) * ((xl : ℝ) / (S : ℝ)) =
            ((dh : ℝ) * (xl : ℝ)) / ((S : ℝ) * (S : ℝ)) by ring]
        rw [div_le_div_iff₀ hS (mul_pos hS hS)]
        have hceil := real_le_nat_ceil_div_mul (dh * xl.natAbs) S hS_nat
        push_cast at hceil
        rw [int_ofNat_natAbs_of_neg hxl'] at hceil
        nlinarith
      rw [Int.cast_neg, hcastNat]
      exact le_trans h3 (le_trans h1 h2)
  · dsimp only [smulHi]
    by_cases hxh : 0 ≤ xh
    · rw [if_pos hxh]
      have hxhR : (0 : ℝ) ≤ (xh : ℝ) := by exact_mod_cast hxh
      have h1 : d * x ≤ d * ((xh : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left hx.2 hd0
      have h2 : d * ((xh : ℝ) / (S : ℝ)) ≤ ((dh : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_right hd.2 (by positivity)
      have h3 : ((dh : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) ≤
          (((dh * xh.natAbs + S - 1) / S : Nat) : ℝ) / (S : ℝ) := by
        rw [show ((dh : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) =
            ((dh : ℝ) * (xh : ℝ)) / ((S : ℝ) * (S : ℝ)) by ring]
        rw [div_le_div_iff₀ (mul_pos hS hS) hS]
        have hceil := real_le_nat_ceil_div_mul (dh * xh.natAbs) S hS_nat
        push_cast at hceil
        rw [int_ofNat_natAbs_of_nonneg hxh] at hceil
        nlinarith
      rw [hcastNat]
      exact le_trans (le_trans h1 h2) h3
    · rw [if_neg hxh]
      have hxh' : xh < 0 := not_le.mp hxh
      have hxhR : (xh : ℝ) < 0 := by exact_mod_cast hxh'
      have h1 : d * x ≤ d * ((xh : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left hx.2 hd0
      have h2 : d * ((xh : ℝ) / (S : ℝ)) ≤ ((dl : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonpos_right hd.1 (div_nonpos_of_nonpos_of_nonneg hxhR.le hS.le)
      have h3 : ((dl : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) ≤
          (-((dl * xh.natAbs / S : Nat) : ℝ)) / (S : ℝ) := by
        rw [show ((dl : ℝ) / (S : ℝ)) * ((xh : ℝ) / (S : ℝ)) =
            ((dl : ℝ) * (xh : ℝ)) / ((S : ℝ) * (S : ℝ)) by ring]
        rw [div_le_div_iff₀ (mul_pos hS hS) hS]
        have hfl := nat_div_mul_le_real (dl * xh.natAbs) S
        push_cast at hfl
        rw [int_ofNat_natAbs_of_neg hxh'] at hfl
        nlinarith
      rw [Int.cast_neg, hcastNat]
      exact le_trans (le_trans h1 h2) h3

private lemma dLo_pos_check : ∀ i j : Fin 6, i ≠ j → 0 < dLo i j ∧ 0 < dHi i j := by decide

private lemma diff_gt_26_check : ∀ i j : Fin 6, i ≠ j → 26 < (xhatI j - xhatI i).natAbs := by decide

private lemma d_and_a_bounds {y : Fin 6 → ℝ} (hy : ∀ i : Fin 6, |y i - xhat i| ≤ 13 / (Qx : ℝ))
    (i j : Fin 6) :
    ((dLo i j : ℝ) / (S : ℝ) ≤ |y j - y i| ∧ |y j - y i| ≤ (dHi i j : ℝ) / (S : ℝ)) ∧
    ((aLo i j : ℝ) / (S : ℝ) ≤ 1 / |y j - y i| ∧ 1 / |y j - y i| ≤ (aHi i j : ℝ) / (S : ℝ)) := by
  by_cases hij : i = j
  · subst hij; simp [dLo, dHi, aLo, aHi]
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hQx : (0 : ℝ) < (Qx : ℝ) := by norm_num [Qx]
  have hQx_nat : 0 < Qx := by decide
  have h26 : 26 < (xhatI j - xhatI i).natAbs := diff_gt_26_check i j hij
  have hdiff_abs : |xhat j - xhat i| = ((xhatI j - xhatI i).natAbs : ℝ) / (Qx : ℝ) := by
    dsimp [xhat]
    rw [← sub_div, abs_div, abs_of_pos hQx]
    have h : |(xhatI j : ℝ) - (xhatI i : ℝ)| = ((xhatI j - xhatI i).natAbs : ℝ) := by
      rw [← Int.cast_sub, real_abs_int_cast]
    rw [h]
  have herr : |(|y j - y i|) - (|xhat j - xhat i|)| ≤ 26 / (Qx : ℝ) := by
    calc |(|y j - y i|) - (|xhat j - xhat i|)|
        ≤ |(y j - y i) - (xhat j - xhat i)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(y j - xhat j) - (y i - xhat i)| := by ring_nf
      _ ≤ |y j - xhat j| + |y i - xhat i| := abs_sub _ _
      _ ≤ 13 / (Qx : ℝ) + 13 / (Qx : ℝ) := add_le_add (hy j) (hy i)
      _ = 26 / (Qx : ℝ) := by ring
  rw [abs_le] at herr
  have hd_lo : (dLo i j : ℝ) / (S : ℝ) ≤ |y j - y i| := by
    dsimp [dLo]; rw [if_neg hij]
    have h1 : ((((xhatI j - xhatI i).natAbs - 26) * S / Qx : Nat) : ℝ) / (S : ℝ) ≤
        (((xhatI j - xhatI i).natAbs - 26 : Nat) : ℝ) / (Qx : ℝ) := by
      rw [div_le_div_iff₀ hS hQx]
      have hdiv := nat_div_mul_le_real (((xhatI j - xhatI i).natAbs - 26) * S) Qx
      push_cast at hdiv
      linarith
    have hsub : (((xhatI j - xhatI i).natAbs - 26 : Nat) : ℝ) =
        ((xhatI j - xhatI i).natAbs : ℝ) - 26 := by
      rw [Nat.cast_sub (le_of_lt h26)]; norm_num
    rw [hsub, sub_div, ← hdiff_abs] at h1
    linarith
  have hd_hi : |y j - y i| ≤ (dHi i j : ℝ) / (S : ℝ) := by
    dsimp [dHi]; rw [if_neg hij]
    have h1 : (((xhatI j - xhatI i).natAbs + 26 : Nat) : ℝ) / (Qx : ℝ) ≤
        (((((xhatI j - xhatI i).natAbs + 26) * S + Qx - 1) / Qx : Nat) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ hQx hS]
      have hceil := real_le_nat_ceil_div_mul (((xhatI j - xhatI i).natAbs + 26) * S) Qx hQx_nat
      push_cast at hceil ⊢
      linarith
    push_cast at h1
    rw [add_div, ← hdiff_abs] at h1
    linarith
  have hd_pos : 0 < |y j - y i| := by
    have hpos : (0 : ℝ) < (dLo i j : ℝ) / (S : ℝ) := by
      have := (dLo_pos_check i j hij).1
      positivity
    linarith
  have ha_lo : (aLo i j : ℝ) / (S : ℝ) ≤ 1 / |y j - y i| := by
    dsimp [aLo]; rw [if_neg hij]
    rw [div_le_div_iff₀ hS hd_pos, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hd_hi (by positivity : (0 : ℝ) ≤ (((S * S / dHi i j : Nat) : ℝ)))
    have hdiv := nat_div_mul_le_real (S * S) (dHi i j)
    push_cast at hdiv
    have h2 : (((S * S / dHi i j : Nat) : ℝ) * ((dHi i j : ℝ) / (S : ℝ))) ≤ (S : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hS]; linarith
    linarith
  have ha_hi : 1 / |y j - y i| ≤ (aHi i j : ℝ) / (S : ℝ) := by
    dsimp [aHi]; rw [if_neg hij]
    rw [div_le_div_iff₀ hd_pos hS, one_mul]
    have hdLo_nat : 0 < dLo i j := (dLo_pos_check i j hij).1
    have hceil := real_le_nat_ceil_div_mul (S * S) (dLo i j) hdLo_nat
    push_cast at hceil
    have h1 : (S : ℝ) ≤ (((S * S + dLo i j - 1) / dLo i j : Nat) : ℝ) * ((dLo i j : ℝ) / (S : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; linarith
    have h2 := mul_le_mul_of_nonneg_left hd_lo
      (by positivity : (0 : ℝ) ≤ (((S * S + dLo i j - 1) / dLo i j : Nat) : ℝ))
    linarith
  exact ⟨⟨hd_lo, hd_hi⟩, ⟨ha_lo, ha_hi⟩⟩

private lemma MClosed_bounds {y : Fin 6 → ℝ} (hy : ∀ i : Fin 6, |y i - xhat i| ≤ 13 / (Qx : ℝ))
    (row col : Fin 15) :
    (mLo row col : ℝ) / (S : ℝ) ≤ MClosed (fun i j => |y j - y i|) row col ∧
    MClosed (fun i j => |y j - y i|) row col ≤ (mHi row col : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  let d := fun i j => |y j - y i|
  let a := fun i j => 1 / d i j
  have hd : ∀ i j, (dLo i j : ℝ) / (S : ℝ) ≤ d i j ∧ d i j ≤ (dHi i j : ℝ) / (S : ℝ) :=
    fun i j => (d_and_a_bounds hy i j).1
  have ha : ∀ i j, (aLo i j : ℝ) / (S : ℝ) ≤ a i j ∧ a i j ≤ (aHi i j : ℝ) / (S : ℝ) :=
    fun i j => (d_and_a_bounds hy i j).2
  have hd2 : ∀ i j, (d2Lo i j : ℝ) / (S : ℝ) ≤ d i j ^ 2 ∧ d i j ^ 2 ≤ (d2Hi i j : ℝ) / (S : ℝ) := by
    intro i j; rw [sq]; exact mul_interval (hd i j) (hd i j)
  have ha2 : ∀ i j, (a2Lo i j : ℝ) / (S : ℝ) ≤ a i j ^ 2 ∧ a i j ^ 2 ≤ (a2Hi i j : ℝ) / (S : ℝ) := by
    intro i j; rw [sq]; exact mul_interval (ha i j) (ha i j)
  have ha3 : ∀ i j, (a3Lo i j : ℝ) / (S : ℝ) ≤ a i j ^ 3 ∧ a i j ^ 3 ≤ (a3Hi i j : ℝ) / (S : ℝ) := by
    intro i j; rw [pow_succ]; exact mul_interval (ha2 i j) (ha i j)
  have ha4 : ∀ i j, (a4Lo i j : ℝ) / (S : ℝ) ≤ a i j ^ 4 ∧ a i j ^ 4 ≤ (a4Hi i j : ℝ) / (S : ℝ) := by
    intro i j; rw [show (4 : Nat) = 2 + 2 by rfl, pow_add]; exact mul_interval (ha2 i j) (ha2 i j)
  change (mLo row col : ℝ) / (S : ℝ) ≤ MClosed d row col ∧ MClosed d row col ≤ (mHi row col : ℝ) / (S : ℝ)
  dsimp only [mLo, mHi, MClosed]
  set i := (pairOf row).1
  set k := (pairOf row).2
  set p := (pairOf col).1
  set q := (pairOf col).2
  have hcastNat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => Int.cast_natCast n
  by_cases h1 : p = i ∧ q = k
  · simp_rw [if_pos h1]
    have hsumA : (sumALo : ℝ) / (S : ℝ) ≤ (∑ l : Fin 6, ∑ j : Fin 6, a l j) ∧
        (∑ l : Fin 6, ∑ j : Fin 6, a l j) ≤ (sumAHi : ℝ) / (S : ℝ) := by
      constructor
      · dsimp [sumALo]; simp_rw [← finset_sum_fin6]; push_cast; simp_rw [Finset.sum_div]
        exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (ha l j).1
      · dsimp [sumAHi]; simp_rw [← finset_sum_fin6]; push_cast; simp_rw [Finset.sum_div]
        exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (ha l j).2
    have hsa3 : ((sum6 fun j => a3Lo i j + a3Lo k j : Nat) : ℝ) / (S : ℝ) ≤
        (∑ j : Fin 6, (a i j ^ 3 + a k j ^ 3)) ∧
        (∑ j : Fin 6, (a i j ^ 3 + a k j ^ 3)) ≤
        ((sum6 fun j => a3Hi i j + a3Hi k j : Nat) : ℝ) / (S : ℝ) := by
      constructor
      · rw [← finset_sum_fin6]; push_cast; rw [Finset.sum_div]
        exact Finset.sum_le_sum fun j _ => by rw [add_div]; exact add_le_add (ha3 i j).1 (ha3 k j).1
      · rw [← finset_sum_fin6]; push_cast; rw [Finset.sum_div]
        exact Finset.sum_le_sum fun j _ => by rw [add_div]; exact add_le_add (ha3 i j).2 (ha3 k j).2
    have hdiff : ((Int.ofNat sumALo - Int.ofNat (sum6 fun j => a3Hi i j + a3Hi k j) : Int) : ℝ) / (S : ℝ) ≤
        ((∑ l : Fin 6, ∑ j : Fin 6, a l j) - ∑ j : Fin 6, (a i j ^ 3 + a k j ^ 3)) ∧
        ((∑ l : Fin 6, ∑ j : Fin 6, a l j) - ∑ j : Fin 6, (a i j ^ 3 + a k j ^ 3)) ≤
        ((Int.ofNat sumAHi - Int.ofNat (sum6 fun j => a3Lo i j + a3Lo k j) : Int) : ℝ) / (S : ℝ) := by
      simp only [Int.cast_sub, hcastNat, sub_div]
      constructor <;> linarith
    have hsm := smul_interval (hd i k) hdiff
    have ha2ik := ha2 i k
    constructor
    · simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
      have h' : (-2 * (S : ℝ) + 8 * (a2Lo i k : ℝ) +
          2 * (smulLo (dLo i k) (dHi i k) (Int.ofNat sumALo - Int.ofNat (sum6 fun j => a3Hi i j + a3Hi k j)) : ℝ)) / (S : ℝ) =
          -2 + 8 * ((a2Lo i k : ℝ) / (S : ℝ)) +
          2 * ((smulLo (dLo i k) (dHi i k) (Int.ofNat sumALo - Int.ofNat (sum6 fun j => a3Hi i j + a3Hi k j)) : ℝ) / (S : ℝ)) := by
        field_simp [hS.ne']
      rw [h']
      change _ ≤ -2 + 8 * a i k ^ 2 + 2 * d i k * ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3))
      linarith [ha2ik.1, hsm.1]
    · simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
      have h' : (-2 * (S : ℝ) + 8 * (a2Hi i k : ℝ) +
          2 * (smulHi (dLo i k) (dHi i k) (Int.ofNat sumAHi - Int.ofNat (sum6 fun j => a3Lo i j + a3Lo k j)) : ℝ)) / (S : ℝ) =
          -2 + 8 * ((a2Hi i k : ℝ) / (S : ℝ)) +
          2 * ((smulHi (dLo i k) (dHi i k) (Int.ofNat sumAHi - Int.ofNat (sum6 fun j => a3Lo i j + a3Lo k j)) : ℝ) / (S : ℝ)) := by
        field_simp [hS.ne']
      rw [h']
      change -2 + 8 * a i k ^ 2 + 2 * d i k * ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) ≤ _
      linarith [ha2ik.2, hsm.2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p = i ∨ q = i ∨ p = k ∨ q = k
    · simp only [h2, ↓reduceIte]
      set u := if p = i ∨ p = k then p else q
      set j := if p = i ∨ p = k then q else p
      set v := if u = i then k else i
      have t1 := mul_interval (ha2 u j) (hd2 i k)
      have t2 := mul_interval (ha4 u j) (hd2 i k)
      have t3 := ha2 u j
      have t4 := mul_interval (ha4 u j) (hd2 v j)
      have t5 := mul_interval (hd u j) (ha3 v j)
      constructor
      · simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
        have h' : (-2 * (mulHi (a2Hi u j) (d2Hi i k) : ℝ) +
            3 * (mulLo (a4Lo u j) (d2Lo i k) : ℝ) + (a2Lo u j : ℝ) -
            3 * (mulHi (a4Hi u j) (d2Hi v j) : ℝ) +
            2 * (mulLo (dLo u j) (a3Lo v j) : ℝ)) / (S : ℝ) =
            -2 * ((mulHi (a2Hi u j) (d2Hi i k) : ℝ) / (S : ℝ)) +
            3 * ((mulLo (a4Lo u j) (d2Lo i k) : ℝ) / (S : ℝ)) +
            ((a2Lo u j : ℝ) / (S : ℝ)) -
            3 * ((mulHi (a4Hi u j) (d2Hi v j) : ℝ) / (S : ℝ)) +
            2 * ((mulLo (dLo u j) (a3Lo v j) : ℝ) / (S : ℝ)) := by ring
        rw [h']
        change _ ≤ -2 * a u j ^ 2 * d i k ^ 2 + 3 * a u j ^ 4 * d i k ^ 2 + a u j ^ 2 -
          3 * a u j ^ 4 * d v j ^ 2 + 2 * d u j * a v j ^ 3
        linarith [t1.2, t2.1, t3.1, t4.2, t5.1]
      · simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
        have h' : (-2 * (mulLo (a2Lo u j) (d2Lo i k) : ℝ) +
            3 * (mulHi (a4Hi u j) (d2Hi i k) : ℝ) + (a2Hi u j : ℝ) -
            3 * (mulLo (a4Lo u j) (d2Lo v j) : ℝ) +
            2 * (mulHi (dHi u j) (a3Hi v j) : ℝ)) / (S : ℝ) =
            -2 * ((mulLo (a2Lo u j) (d2Lo i k) : ℝ) / (S : ℝ)) +
            3 * ((mulHi (a4Hi u j) (d2Hi i k) : ℝ) / (S : ℝ)) +
            ((a2Hi u j : ℝ) / (S : ℝ)) -
            3 * ((mulLo (a4Lo u j) (d2Lo v j) : ℝ) / (S : ℝ)) +
            2 * ((mulHi (dHi u j) (a3Hi v j) : ℝ) / (S : ℝ)) := by ring
        rw [h']
        change -2 * a u j ^ 2 * d i k ^ 2 + 3 * a u j ^ 4 * d i k ^ 2 + a u j ^ 2 -
          3 * a u j ^ 4 * d v j ^ 2 + 2 * d u j * a v j ^ 3 ≤ _
        linarith [t1.1, t2.2, t3.2, t4.1, t5.2]
    · simp only [h2, ↓reduceIte]
      have t1 := mul_interval (ha2 p q) (hd2 i k)
      constructor
      · simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
        rw [mul_div_assoc]
        change _ ≤ -2 * a p q ^ 2 * d i k ^ 2
        linarith [t1.2]
      · simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hcastNat]
        rw [mul_div_assoc]
        change -2 * a p q ^ 2 * d i k ^ 2 ≤ _
        linarith [t1.1]

/-! ### Part 7: Explicit integer matrix `MInt`, approximate inverse `BInt`, and contraction -/

private def mIntArr : Array (Array Int) := #[
  #[36, 84, 15, 5, 2, -164, -25, -8, -3, -3, -1, 0, -3, -1, -2],
  #[168, -154, 132, 21, 6, 218, -2, -1, -1, -315, -43, -12, -9, -2, -7],
  #[195, 112, -254, 155, 20, -19, 80, -2, -1, 330, -5, -2, -404, -47, -15],
  #[255, 42, 124, -266, 132, -34, -9, 84, -2, -36, 50, -3, 390, -7, -362],
  #[323, 42, 22, 106, -144, -55, -14, -6, 106, -59, -14, 22, -55, 42, 323],
  #[-101, 56, 0, 0, 0, 23, 86, 14, 4, -162, -22, -6, -2, 0, -2],
  #[-180, -2, 80, 0, 0, 216, -208, 114, 16, 232, -2, -1, -264, -31, -6],
  #[-263, -4, -2, 104, -1, 282, 103, -296, 104, -19, 103, -2, 282, -4, -263],
  #[-362, -7, -3, -2, 132, 390, 50, 84, -266, -36, -9, 124, -34, 42, 255],
  #[-1, -17, 11, 0, 0, -142, 77, 0, 0, 19, 77, 11, -142, -17, -1],
  #[-6, -31, -1, 16, 0, -264, -2, 114, 0, 232, -208, 80, 216, -2, -180],
  #[-15, -47, -2, -1, 20, -404, -5, -2, 155, 330, 80, -254, -19, 112, 195],
  #[-2, 0, -6, 4, 0, -2, -22, 14, 0, -162, 86, 0, 23, 56, -101],
  #[-7, -2, -12, -1, 6, -9, -43, -1, 21, -315, -2, 132, 218, -154, 168],
  #[-2, -1, 0, -3, 2, -3, -1, -8, 5, -3, -25, 15, -164, 84, 36]
]

private def bIntArr : Array (Array Int) := #[
  #[5, 8, 7, 7, 7, -14, -5, -2, 0, -2, -2, -2, -2, -3, -3],
  #[49, -11, 6, 10, 13, 34, 9, 5, 4, -16, -7, -4, -6, -7, -7],
  #[53, 23, -11, 7, 16, 7, 17, 12, 10, 35, 6, 1, -22, -14, -14],
  #[52, 33, 19, -10, 12, 1, 10, 16, 17, 4, 23, 12, 38, -1, -41],
  #[48, 38, 32, 22, -16, 0, 9, 16, 22, -5, 9, 32, 0, 38, 48],
  #[-20, 0, 3, 5, 7, 8, 5, 3, 3, -11, -5, -3, -4, -4, -4],
  #[-29, 0, 3, 8, 12, 37, -9, 5, 6, 34, 6, 0, -18, -11, -10],
  #[-35, 0, 8, 8, 15, 38, 17, -11, 8, 9, 17, 8, 38, 0, -35],
  #[-41, -1, 12, 17, 12, 38, 23, 16, -10, 4, 10, 19, 1, 33, 52],
  #[-6, -7, 0, 4, 6, -13, 4, 4, 4, 8, 4, 0, -13, -7, -6],
  #[-10, -11, 0, 6, 12, -18, 6, 5, 8, 34, -9, 3, 37, 0, -29],
  #[-14, -14, 1, 10, 16, -22, 6, 12, 7, 35, 17, -11, 7, 23, 53],
  #[-4, -4, -3, 3, 7, -4, -5, 3, 5, -11, 5, 3, 8, 0, -20],
  #[-7, -7, -4, 4, 13, -6, -7, 5, 10, -16, 9, 6, 34, -11, 49],
  #[-3, -3, -2, 0, 7, -2, -2, -2, 7, -2, -5, 7, -14, 8, 5]
]

private def mInt (r c : Fin 15) : Int := (mIntArr[r.val]!)[c.val]!
private def bInt (r c : Fin 15) : Int := (bIntArr[r.val]!)[c.val]!

private def checkRowM (r : Fin 15) : Bool :=
  (List.finRange 15).all fun c =>
    mInt r c * Int.ofNat S - Int.ofNat S ≤ mLo r c &&
    mHi r c ≤ mInt r c * Int.ofNat S + Int.ofNat S

private lemma mInt_row_0 : checkRowM 0 = true := by decide
private lemma mInt_row_1 : checkRowM 1 = true := by decide
private lemma mInt_row_2 : checkRowM 2 = true := by decide
private lemma mInt_row_3 : checkRowM 3 = true := by decide
private lemma mInt_row_4 : checkRowM 4 = true := by decide
private lemma mInt_row_5 : checkRowM 5 = true := by decide
private lemma mInt_row_6 : checkRowM 6 = true := by decide
private lemma mInt_row_7 : checkRowM 7 = true := by decide
private lemma mInt_row_8 : checkRowM 8 = true := by decide
private lemma mInt_row_9 : checkRowM 9 = true := by decide
private lemma mInt_row_10 : checkRowM 10 = true := by decide
private lemma mInt_row_11 : checkRowM 11 = true := by decide
private lemma mInt_row_12 : checkRowM 12 = true := by decide
private lemma mInt_row_13 : checkRowM 13 = true := by decide
private lemma mInt_row_14 : checkRowM 14 = true := by decide

private lemma mInt_all_rows (r : Fin 15) : checkRowM r = true := by
  fin_cases r
  · exact mInt_row_0
  · exact mInt_row_1
  · exact mInt_row_2
  · exact mInt_row_3
  · exact mInt_row_4
  · exact mInt_row_5
  · exact mInt_row_6
  · exact mInt_row_7
  · exact mInt_row_8
  · exact mInt_row_9
  · exact mInt_row_10
  · exact mInt_row_11
  · exact mInt_row_12
  · exact mInt_row_13
  · exact mInt_row_14

private lemma mInt_entry_close {y : Fin 6 → ℝ} (hy : ∀ i : Fin 6, |y i - xhat i| ≤ 13 / (Qx : ℝ))
    (r c : Fin 15) :
    |MClosed (fun i j => |y j - y i|) r c - (mInt r c : ℝ)| ≤ 1 := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hall := mInt_all_rows r
  dsimp [checkRowM] at hall
  rw [List.all_eq_true] at hall
  have hc := hall c (List.mem_finRange c)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : (mInt r c : ℝ) - 1 ≤ (mLo r c : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hS]
    have h1 : ((mInt r c * Int.ofNat S - Int.ofNat S : Int) : ℝ) ≤ (mLo r c : ℝ) := by
      exact_mod_cast hc.1
    have hSe : ((Int.ofNat S : Int) : ℝ) = (S : ℝ) := Int.cast_natCast S
    push_cast at h1; rw [hSe] at h1; linarith
  have hhi : (mHi r c : ℝ) / (S : ℝ) ≤ (mInt r c : ℝ) + 1 := by
    rw [div_le_iff₀ hS]
    have h1 : (mHi r c : ℝ) ≤ ((mInt r c * Int.ofNat S + Int.ofNat S : Int) : ℝ) := by
      exact_mod_cast hc.2
    have hSe : ((Int.ofNat S : Int) : ℝ) = (S : ℝ) := Int.cast_natCast S
    push_cast at h1; rw [hSe] at h1; linarith
  have hm := MClosed_bounds hy r c
  rw [abs_le]
  constructor <;> linarith

private def invResidualRow (p : Fin 15) : Nat :=
  sum15 fun q =>
    ((if p = q then DB else 0) - sum15 fun r => bInt p r * mInt r q).natAbs

private def bAbsRow (p : Fin 15) : Nat :=
  sum15 fun r => (bInt p r).natAbs

private lemma inv_row_check (p : Fin 15) : invResidualRow p ≤ 2854 ∧ bAbsRow p ≤ 335 := by
  fin_cases p <;> decide

private lemma kernel_trivial_of_bounds {y : Fin 6 → ℝ}
    (hy : ∀ i : Fin 6, |y i - xhat i| ≤ 13 / (Qx : ℝ))
    {hv : Fin 15 → ℝ}
    (hker : ∀ r : Fin 15, ∑ q : Fin 15, MClosed (fun i j => |y j - y i|) r q * hv q = 0) :
    ∀ q : Fin 15, hv q = 0 := by
  let H : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun q : Fin 15 => |hv q|)
  have hH_ge : ∀ q : Fin 15, |hv q| ≤ H := fun q =>
    Finset.le_sup' (fun q : Fin 15 => |hv q|) (Finset.mem_univ q)
  have hH_nonneg : 0 ≤ H := le_trans (abs_nonneg (hv 0)) (hH_ge 0)
  have hbound : ∀ p : Fin 15, 10000 * |hv p| ≤ 7879 * H := by
    intro p
    have hbm : (∑ r : Fin 15, (bInt p r : ℝ) *
        (∑ q : Fin 15, MClosed (fun i j => |y j - y i|) r q * hv q)) = 0 := by
      simp [hker]
    have hid : (10000 : ℝ) * hv p =
        (∑ q : Fin 15, ((if p = q then (DB : ℝ) else 0) -
          ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ)) * hv q) -
        (∑ r : Fin 15, (bInt p r : ℝ) *
          (∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q)) := by
      have h1 : (∑ q : Fin 15, (if p = q then (DB : ℝ) else 0) * hv q) = 10000 * hv p := by
        simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_univ p)]
        norm_num [DB]
      have h2 : (∑ q : Fin 15, (∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ)) * hv q) =
          ∑ r : Fin 15, (bInt p r : ℝ) * (∑ q : Fin 15, (mInt r q : ℝ) * hv q) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      rw [h1, h2, hbm]
      ring
    have hA : |∑ q : Fin 15, ((if p = q then (DB : ℝ) else 0) -
        ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ)) * hv q| ≤ 2854 * H := by
      calc |∑ q : Fin 15, ((if p = q then (DB : ℝ) else 0) -
            ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ)) * hv q|
          ≤ ∑ q : Fin 15, |((if p = q then (DB : ℝ) else 0) -
            ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ)) * hv q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q : Fin 15, |((if p = q then (DB : ℝ) else 0) -
            ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ))| * H := by
              apply Finset.sum_le_sum; intro q _
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH_ge q) (abs_nonneg _)
        _ = (∑ q : Fin 15, |((if p = q then (DB : ℝ) else 0) -
            ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ))|) * H := by rw [← Finset.sum_mul]
        _ ≤ 2854 * H := by
              apply mul_le_mul_of_nonneg_right _ hH_nonneg
              have hcast : (∑ q : Fin 15, |((if p = q then (DB : ℝ) else 0) -
                  ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ))|) = (invResidualRow p : ℝ) := by
                dsimp [invResidualRow]
                rw [finset_sum_fin15]
                have hterm : ∀ q : Fin 15,
                    |((if p = q then (DB : ℝ) else 0) -
                      ∑ r : Fin 15, (bInt p r : ℝ) * (mInt r q : ℝ))| =
                    ((((if p = q then DB else 0) - sum15 fun r => bInt p r * mInt r q).natAbs : Nat) : ℝ) := by
                  intro q
                  rw [finset_sum_fin15]
                  have h' : ((if p = q then (DB : ℝ) else 0) -
                      sum15 fun r => (bInt p r : ℝ) * (mInt r q : ℝ)) =
                      (((if p = q then DB else 0) - sum15 fun r => bInt p r * mInt r q : Int) : ℝ) := by
                    split_ifs <;> simp [sum15]
                  rw [h', real_abs_int_cast]
                simp_rw [hterm]
                simp [sum15]
              rw [hcast]
              exact_mod_cast (inv_row_check p).1
    have hB : |∑ r : Fin 15, (bInt p r : ℝ) *
        (∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q)| ≤
        5025 * H := by
      have hinner : ∀ r : Fin 15,
          |∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q| ≤ 15 * H := by
        intro r
        calc |∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q|
            ≤ ∑ q : Fin 15, |(MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : Fin 15, (1 : ℝ) * H := by
                apply Finset.sum_le_sum; intro q _
                rw [abs_mul]
                exact mul_le_mul (mInt_entry_close hy r q) (hH_ge q) (abs_nonneg _) zero_le_one
          _ = 15 * H := by simp
      calc |∑ r : Fin 15, (bInt p r : ℝ) *
            (∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q)|
          ≤ ∑ r : Fin 15, |(bInt p r : ℝ) *
            (∑ q : Fin 15, (MClosed (fun i j => |y j - y i|) r q - (mInt r q : ℝ)) * hv q)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 15, |(bInt p r : ℝ)| * (15 * H) := by
              apply Finset.sum_le_sum; intro r _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hinner r) (abs_nonneg _)
        _ = (∑ r : Fin 15, |(bInt p r : ℝ)|) * (15 * H) := by rw [← Finset.sum_mul]
        _ ≤ 335 * (15 * H) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcast : (∑ r : Fin 15, |(bInt p r : ℝ)|) = (bAbsRow p : ℝ) := by
                dsimp [bAbsRow]
                rw [finset_sum_fin15]
                have hterm : ∀ r : Fin 15, |(bInt p r : ℝ)| = (((bInt p r).natAbs : Nat) : ℝ) :=
                  fun r => real_abs_int_cast (bInt p r)
                simp_rw [hterm]
                simp [sum15]
              rw [hcast]
              exact_mod_cast (inv_row_check p).2
        _ = 5025 * H := by ring
    have htot : |(10000 : ℝ) * hv p| ≤ 2854 * H + 5025 * H := by
      rw [hid]
      exact le_trans (abs_sub _ _) (add_le_add hA hB)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000)] at htot
    linarith
  obtain ⟨p0, _, hp0⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun q : Fin 15 => |hv q|)
  have h1 := hbound p0
  change 10000 * |hv p0| ≤ 7879 * H at h1
  have hH_zero : H ≤ 0 := by linarith
  intro q
  have hq0 : |hv q| ≤ 0 := le_trans (hH_ge q) hH_zero
  exact abs_eq_zero.mp (le_antisymm hq0 (abs_nonneg _))

/-! ### Part 8: Sorting an injective `Fin 6 → ℝ` and main theorem -/

private lemma exists_perm_strictMono {x : Fin 6 → ℝ} (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), StrictMono (x ∘ σ) := by
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  let eOrd : Fin 6 ≃o S := S.orderIsoOfFin hcard
  let eX : Fin 6 ≃ S := Equiv.ofBijective
    (fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun i j hij => hx (congrArg Subtype.val hij),
     fun ⟨y, hy⟩ => by
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨i, rfl⟩⟩
  refine ⟨eOrd.toEquiv.trans eX.symm, ?_⟩
  intro i j hij
  have hval : ∀ k : Fin 6, (x ∘ (eOrd.toEquiv.trans eX.symm)) k = (eOrd k : ℝ) := fun k =>
    congrArg Subtype.val (eX.apply_symm_apply (eOrd k))
  rw [hval i, hval j]
  exact eOrd.strictMono hij

end OMA.P_can_six_bodies_H1

theorem OMA.solution : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R1.H1 := by
  intro q hq ⟨e, x, he, hq_eq⟩ h hdiag hsym heq
  have hm : ∀ i : Fin 6, mass 1 i = 1 := fun i => by simp [mass]
  have hx_inj : Function.Injective x := by
    intro i j hij
    apply hq.1
    rw [hq_eq i, hq_eq j, hij]
  obtain ⟨σ, hy_mono⟩ := OMA.P_can_six_bodies_H1.exists_perm_strictMono hx_inj
  let y : Fin 6 → ℝ := x ∘ σ
  have hq_norm : ∀ i : Fin 6, ‖q i‖ = |x i| := fun i => by
    rw [hq_eq i, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hq_dist : ∀ i j : Fin 6, ‖q j - q i‖ = |x j - x i| := fun i j => by
    rw [hq_eq j, hq_eq i, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hy_norm : ∑ i : Fin 6, y i ^ 2 = 1 := by
    have h1 := hq.2.2.1
    simp_rw [hm, one_mul, hq_norm, sq_abs] at h1
    simpa [y] using (Equiv.sum_comp σ (fun i => x i ^ 2)).trans h1
  obtain ⟨ω, hω, hforce⟩ := hq.2.2.2
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hx_force : ∀ i : Fin 6, OMA.P_can_six_bodies_H1.gradV (ω ^ 2) x i = 0 := by
    intro i
    have hdot := congrArg (fun z : Vec2 => inner ℝ z e) (hforce i)
    rw [sum_inner, real_inner_smul_left] at hdot
    have hsum : (∑ j ∈ Finset.univ.erase i,
        inner ℝ ((mass 1 j / ‖q j - q i‖ ^ 3) • (q j - q i)) e) =
        ∑ j ∈ Finset.univ.erase i, (x j - x i) / |x j - x i| ^ 3 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hm j, hq_dist, hq_eq j, hq_eq i, ← sub_smul, real_inner_smul_left,
        real_inner_smul_left, hee]
      ring
    rw [hsum, hq_eq i, real_inner_smul_left, hee, mul_one] at hdot
    unfold OMA.P_can_six_bodies_H1.gradV
    linarith
  have hy_force : ∀ i : Fin 6, OMA.P_can_six_bodies_H1.gradV (ω ^ 2) y i = 0 := by
    intro i
    have h := hx_force (σ i)
    unfold OMA.P_can_six_bodies_H1.gradV at h ⊢
    have hsum : (∑ j ∈ Finset.univ.erase i, (y j - y i) / |y j - y i| ^ 3) =
        ∑ j ∈ Finset.univ.erase (σ i), (x j - x (σ i)) / |x j - x (σ i)| ^ 3 := by
      have h1 : (∑ j ∈ Finset.univ.erase i, (y j - y i) / |y j - y i| ^ 3) =
          ∑ j : Fin 6, (y j - y i) / |y j - y i| ^ 3 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; simp
      have h2 : (∑ j ∈ Finset.univ.erase (σ i), (x j - x (σ i)) / |x j - x (σ i)| ^ 3) =
          ∑ j : Fin 6, (x j - x (σ i)) / |x j - x (σ i)| ^ 3 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (σ i))]; simp
      rw [h1, h2]
      exact Equiv.sum_comp σ (fun j => (x j - x (σ i)) / |x j - x (σ i)| ^ 3)
    rw [hsum]; exact h
  have hy_enc := OMA.P_can_six_bodies_H1.y_coord_enclosure hy_mono hω hy_norm hy_force
  let h' : Fin 6 → Fin 6 → ℝ := fun i j => h (σ i) (σ j)
  have h'_diag : ∀ i, h' i i = 0 := fun i => hdiag (σ i)
  have h'_sym : ∀ i j, h' i j = h' j i := fun i j => hsym (σ i) (σ j)
  have h'_eq : ∀ i k : Fin 6, OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|) i k h' = 0 := by
    intro i k
    have h0 := heq (σ i) (σ k)
    simp_rw [hq_dist] at h0
    unfold OMA.P_can_six_bodies_H1.eqLin
    dsimp only [y, Function.comp, h']
    have hs1 := Equiv.sum_comp σ (fun j =>
      ((3 * (1 / |x j - x (σ i)|) ^ 2 * (-(1 / |x j - x (σ i)|) ^ 2 * h (σ i) j) -
        3 * (1 / |x j - x (σ k)|) ^ 2 * (-(1 / |x j - x (σ k)|) ^ 2 * h (σ k) j)) *
        (|x j - x (σ k)| ^ 2 - |x j - x (σ i)| ^ 2) +
        ((1 / |x j - x (σ i)|) ^ 3 - (1 / |x j - x (σ k)|) ^ 3) *
        (2 * |x j - x (σ k)| * h (σ k) j - 2 * |x j - x (σ i)| * h (σ i) j)))
    have hs2 : (∑ l : Fin 6, ∑ j : Fin 6, -(1 / |x (σ j) - x (σ l)|) ^ 2 * h (σ l) (σ j)) =
        ∑ l : Fin 6, ∑ j : Fin 6, -(1 / |x j - x l|) ^ 2 * h l j := by
      have hinner : ∀ l : Fin 6,
          (∑ j : Fin 6, -(1 / |x (σ j) - x (σ l)|) ^ 2 * h (σ l) (σ j)) =
          ∑ j : Fin 6, -(1 / |x j - x (σ l)|) ^ 2 * h (σ l) j :=
        fun l => Equiv.sum_comp σ (fun j => -(1 / |x j - x (σ l)|) ^ 2 * h (σ l) j)
      simp_rw [hinner]
      exact Equiv.sum_comp σ (fun l => ∑ j : Fin 6, -(1 / |x j - x l|) ^ 2 * h l j)
    have hs3 := Equiv.sum_comp σ (fun j =>
      3 * (1 / |x j - x (σ i)|) ^ 2 * (-(1 / |x j - x (σ i)|) ^ 2 * h (σ i) j) +
      3 * (1 / |x j - x (σ k)|) ^ 2 * (-(1 / |x j - x (σ k)|) ^ 2 * h (σ k) j))
    have hs4 : (∑ l : Fin 6, ∑ j : Fin 6, 1 / |x (σ j) - x (σ l)|) =
        ∑ l : Fin 6, ∑ j : Fin 6, 1 / |x j - x l| := by
      have hinner : ∀ l : Fin 6,
          (∑ j : Fin 6, 1 / |x (σ j) - x (σ l)|) = ∑ j : Fin 6, 1 / |x j - x (σ l)| :=
        fun l => Equiv.sum_comp σ (fun j => 1 / |x j - x (σ l)|)
      simp_rw [hinner]
      exact Equiv.sum_comp σ (fun l => ∑ j : Fin 6, 1 / |x j - x l|)
    have hs5 := Equiv.sum_comp σ (fun j => (1 / |x j - x (σ i)|) ^ 3 + (1 / |x j - x (σ k)|) ^ 3)
    rw [hs1, hs2, hs3, hs4, hs5]
    exact h0
  let hv : Fin 15 → ℝ := fun col =>
    h' (OMA.P_can_six_bodies_H1.pairOf col).1 (OMA.P_can_six_bodies_H1.pairOf col).2
  have hker : ∀ row : Fin 15,
      ∑ col : Fin 15, OMA.P_can_six_bodies_H1.MClosed (fun a b => |y b - y a|) row col * hv col = 0 := by
    intro row
    have h0 := h'_eq (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2
    rw [OMA.P_can_six_bodies_H1.symm_zero_diag_decomp h' h'_diag h'_sym] at h0
    have hlin : OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|)
        (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2
        (∑ col : Fin 15, hv col • OMA.P_can_six_bodies_H1.elemMat
          (OMA.P_can_six_bodies_H1.pairOf col).1 (OMA.P_can_six_bodies_H1.pairOf col).2) =
        ∑ col : Fin 15, hv col * OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|)
          (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2
          (OMA.P_can_six_bodies_H1.elemMat
            (OMA.P_can_six_bodies_H1.pairOf col).1 (OMA.P_can_six_bodies_H1.pairOf col).2) := by
      have hgen : ∀ (s : Finset (Fin 15)) (f : Fin 15 → Fin 6 → Fin 6 → ℝ),
          OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|)
            (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2
            (∑ col ∈ s, f col) =
          ∑ col ∈ s, OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|)
            (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2 (f col) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp [OMA.P_can_six_bodies_H1.eqLin_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, OMA.P_can_six_bodies_H1.eqLin_add, ih, Finset.sum_insert ha]
      rw [hgen]
      apply Finset.sum_congr rfl
      intro col _
      exact OMA.P_can_six_bodies_H1.eqLin_smul _ _ _ _ _
    rw [hlin] at h0
    have hMC : ∀ col : Fin 15,
        OMA.P_can_six_bodies_H1.eqLin (fun a b => |y b - y a|)
          (OMA.P_can_six_bodies_H1.pairOf row).1 (OMA.P_can_six_bodies_H1.pairOf row).2
          (OMA.P_can_six_bodies_H1.elemMat
            (OMA.P_can_six_bodies_H1.pairOf col).1 (OMA.P_can_six_bodies_H1.pairOf col).2) =
        OMA.P_can_six_bodies_H1.MClosed (fun a b => |y b - y a|) row col := fun col =>
      OMA.P_can_six_bodies_H1.eqLin_elemMat_eq_MClosed
        (fun i => by simp)
        (fun i j => abs_sub_comm _ _)
        (fun i j hij => abs_ne_zero.mpr (sub_ne_zero.mpr (hy_mono.injective.ne hij.symm)))
        row col
    simp_rw [hMC, mul_comm (hv _)] at h0
    exact h0
  have hv_zero := OMA.P_can_six_bodies_H1.kernel_trivial_of_bounds hy_enc hker
  have h'_zero : h' = 0 := by
    rw [OMA.P_can_six_bodies_H1.symm_zero_diag_decomp h' h'_diag h'_sym]
    have h0 : ∀ col : Fin 15, h' (OMA.P_can_six_bodies_H1.pairOf col).1
        (OMA.P_can_six_bodies_H1.pairOf col).2 = 0 := hv_zero
    simp [h0]
  funext i j
  have h1 : h (σ (σ.symm i)) (σ (σ.symm j)) = 0 :=
    congrFun (congrFun h'_zero (σ.symm i)) (σ.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact h1
