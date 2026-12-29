import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R2.H2:
-- Upper half of the approximate parallelogram law for the x-height on an elliptic curve
-- over a number field (Silverman VIII.6.2).
-- Credit: @benfavre

namespace OMA.P_weakBSD_R3_H2_R2_H2_R2_H2

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Height

private lemma iSup_fin2 (f : Fin 2 → ℝ) :
    (⨆ i : Fin 2, f i) = max (f 0) (f 1) := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup f 0) (Finite.le_ciSup f 1)

private lemma iSup_fin3 (f : Fin 3 → ℝ) :
    (⨆ i : Fin 3, f i) = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (Finite.le_ciSup f 0)
      (max_le (Finite.le_ciSup f 1) (Finite.le_ciSup f 2))

private lemma local_sym2_upper {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (x y : Fin 2 → K) :
    (⨆ i : Fin 3, v (![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1] i)) ≤
      2 * (⨆ i : Fin 2, v (x i)) * (⨆ j : Fin 2, v (y j)) := by
  rw [iSup_fin3, iSup_fin2, iSup_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set mx := max (v (x 0)) (v (x 1))
  set my := max (v (y 0)) (v (y 1))
  have hmx0 : v (x 0) ≤ mx := le_max_left _ _
  have hmx1 : v (x 1) ≤ mx := le_max_right _ _
  have hmy0 : v (y 0) ≤ my := le_max_left _ _
  have hmy1 : v (y 1) ≤ my := le_max_right _ _
  have hmx_nn : 0 ≤ mx := le_trans (v.nonneg _) hmx0
  have hmy_nn : 0 ≤ my := le_trans (v.nonneg _) hmy0
  have h00 : v (x 0 * y 0) ≤ mx * my := by
    rw [map_mul]
    exact mul_le_mul hmx0 hmy0 (v.nonneg _) hmx_nn
  have h01 : v (x 0 * y 1) ≤ mx * my := by
    rw [map_mul]
    exact mul_le_mul hmx0 hmy1 (v.nonneg _) hmx_nn
  have h10 : v (x 1 * y 0) ≤ mx * my := by
    rw [map_mul]
    exact mul_le_mul hmx1 hmy0 (v.nonneg _) hmx_nn
  have h11 : v (x 1 * y 1) ≤ mx * my := by
    rw [map_mul]
    exact mul_le_mul hmx1 hmy1 (v.nonneg _) hmx_nn
  have hmid : v (x 0 * y 1 + x 1 * y 0) ≤ 2 * mx * my := by
    have htri := v.add_le (x 0 * y 1) (x 1 * y 0)
    linarith
  have hprod_nn : 0 ≤ mx * my := mul_nonneg hmx_nn hmy_nn
  exact max_le (by linarith) (max_le hmid (by linarith))

private lemma local_sym2_upper_nonarch {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (x y : Fin 2 → K) :
    (⨆ i : Fin 3, v (![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1] i)) ≤
      (⨆ i : Fin 2, v (x i)) * (⨆ j : Fin 2, v (y j)) := by
  rw [iSup_fin3, iSup_fin2, iSup_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set mx := max (v (x 0)) (v (x 1))
  set my := max (v (y 0)) (v (y 1))
  have hmx0 : v (x 0) ≤ mx := le_max_left _ _
  have hmx1 : v (x 1) ≤ mx := le_max_right _ _
  have hmy0 : v (y 0) ≤ my := le_max_left _ _
  have hmy1 : v (y 1) ≤ my := le_max_right _ _
  have hmx_nn : 0 ≤ mx := le_trans (v.nonneg _) hmx0
  have h00 : v (x 0 * y 0) ≤ mx * my := by
    rw [map_mul]; exact mul_le_mul hmx0 hmy0 (v.nonneg _) hmx_nn
  have h01 : v (x 0 * y 1) ≤ mx * my := by
    rw [map_mul]; exact mul_le_mul hmx0 hmy1 (v.nonneg _) hmx_nn
  have h10 : v (x 1 * y 0) ≤ mx * my := by
    rw [map_mul]; exact mul_le_mul hmx1 hmy0 (v.nonneg _) hmx_nn
  have h11 : v (x 1 * y 1) ≤ mx * my := by
    rw [map_mul]; exact mul_le_mul hmx1 hmy1 (v.nonneg _) hmx_nn
  have hmid : v (x 0 * y 1 + x 1 * y 0) ≤ mx * my :=
    le_trans (hv _ _) (max_le h01 h10)
  exact max_le h00 (max_le hmid h11)

private lemma local_sym2_lower {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (x y : Fin 2 → K) :
    (⨆ i : Fin 2, v (x i)) * (⨆ j : Fin 2, v (y j)) ≤
      2 * (⨆ i : Fin 3, v (![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1] i)) := by
  rw [iSup_fin3, iSup_fin2, iSup_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set M := max (v (x 0 * y 0)) (max (v (x 0 * y 1 + x 1 * y 0)) (v (x 1 * y 1)))
  have h00 : v (x 0 * y 0) ≤ M := le_max_left _ _
  have hmid : v (x 0 * y 1 + x 1 * y 0) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h11 : v (x 1 * y 1) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM : 0 ≤ M := le_trans (v.nonneg _) h00
  set A := v (x 0 * y 1)
  set B := v (x 1 * y 0)
  have hA : 0 ≤ A := v.nonneg _
  have hB : 0 ≤ B := v.nonneg _
  have hAB : A * B ≤ M ^ 2 := by
    have heq : A * B = v (x 0 * y 0) * v (x 1 * y 1) := by
      simp only [A, B, map_mul]; ring
    rw [heq, sq]
    exact mul_le_mul h00 h11 (v.nonneg _) hM
  have hA_tri : A ≤ M + B := by
    have h1 : x 0 * y 1 = (x 0 * y 1 + x 1 * y 0) + -(x 1 * y 0) := by ring
    calc A = v ((x 0 * y 1 + x 1 * y 0) + -(x 1 * y 0)) := by rw [← h1]
      _ ≤ v (x 0 * y 1 + x 1 * y 0) + v (-(x 1 * y 0)) := v.add_le _ _
      _ = v (x 0 * y 1 + x 1 * y 0) + B := by rw [v.map_neg]
      _ ≤ M + B := by linarith
  have hB_tri : B ≤ M + A := by
    have h1 : x 1 * y 0 = (x 0 * y 1 + x 1 * y 0) + -(x 0 * y 1) := by ring
    calc B = v ((x 0 * y 1 + x 1 * y 0) + -(x 0 * y 1)) := by rw [← h1]
      _ ≤ v (x 0 * y 1 + x 1 * y 0) + v (-(x 0 * y 1)) := v.add_le _ _
      _ = v (x 0 * y 1 + x 1 * y 0) + A := by rw [v.map_neg]
      _ ≤ M + A := by linarith
  have hA_le : A ≤ 2 * M := by nlinarith
  have hB_le : B ≤ 2 * M := by nlinarith
  have h00' : v (x 0) * v (y 0) ≤ 2 * M := by
    rw [← map_mul]; linarith
  have h11' : v (x 1) * v (y 1) ≤ 2 * M := by
    rw [← map_mul]; linarith
  have h01' : v (x 0) * v (y 1) ≤ 2 * M := by
    rw [← map_mul]; exact hA_le
  have h10' : v (x 1) * v (y 0) ≤ 2 * M := by
    rw [← map_mul]; exact hB_le
  rcases max_choice (v (x 0)) (v (x 1)) with hx | hx <;>
    rcases max_choice (v (y 0)) (v (y 1)) with hy | hy <;>
    rw [hx, hy]
  · exact h00'
  · exact h01'
  · exact h10'
  · exact h11'

private lemma local_sym2_lower_nonarch {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (x y : Fin 2 → K) :
    (⨆ i : Fin 2, v (x i)) * (⨆ j : Fin 2, v (y j)) ≤
      ⨆ i : Fin 3, v (![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 1 * y 1] i) := by
  rw [iSup_fin3, iSup_fin2, iSup_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set M := max (v (x 0 * y 0)) (max (v (x 0 * y 1 + x 1 * y 0)) (v (x 1 * y 1)))
  have h00 : v (x 0 * y 0) ≤ M := le_max_left _ _
  have hmid : v (x 0 * y 1 + x 1 * y 0) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h11 : v (x 1 * y 1) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM : 0 ≤ M := le_trans (v.nonneg _) h00
  set A := v (x 0 * y 1)
  set B := v (x 1 * y 0)
  have hA : 0 ≤ A := v.nonneg _
  have hB : 0 ≤ B := v.nonneg _
  have hAB : A * B ≤ M ^ 2 := by
    have heq : A * B = v (x 0 * y 0) * v (x 1 * y 1) := by
      simp only [A, B, map_mul]; ring
    rw [heq, sq]
    exact mul_le_mul h00 h11 (v.nonneg _) hM
  have hA_ul : A ≤ max M B := by
    have h1 : x 0 * y 1 = (x 0 * y 1 + x 1 * y 0) + -(x 1 * y 0) := by ring
    calc A = v ((x 0 * y 1 + x 1 * y 0) + -(x 1 * y 0)) := by rw [← h1]
      _ ≤ max (v (x 0 * y 1 + x 1 * y 0)) (v (-(x 1 * y 0))) := hv _ _
      _ = max (v (x 0 * y 1 + x 1 * y 0)) B := by rw [v.map_neg]
      _ ≤ max M B := max_le_max hmid le_rfl
  have hB_ul : B ≤ max M A := by
    have h1 : x 1 * y 0 = (x 0 * y 1 + x 1 * y 0) + -(x 0 * y 1) := by ring
    calc B = v ((x 0 * y 1 + x 1 * y 0) + -(x 0 * y 1)) := by rw [← h1]
      _ ≤ max (v (x 0 * y 1 + x 1 * y 0)) (v (-(x 0 * y 1))) := hv _ _
      _ = max (v (x 0 * y 1 + x 1 * y 0)) A := by rw [v.map_neg]
      _ ≤ max M A := max_le_max hmid le_rfl
  have hA_le : A ≤ M := by
    by_contra hgt
    push Not at hgt
    have : A ≤ B := by
      rcases le_max_iff.mp hA_ul with h1 | h2
      · linarith
      · exact h2
    nlinarith
  have hB_le : B ≤ M := by
    by_contra hgt
    push Not at hgt
    have : B ≤ A := by
      rcases le_max_iff.mp hB_ul with h1 | h2
      · linarith
      · exact h2
    nlinarith
  rcases max_choice (v (x 0)) (v (x 1)) with hx | hx <;>
    rcases max_choice (v (y 0)) (v (y 1)) with hy | hy <;>
    rw [hx, hy, ← map_mul]
  · exact h00
  · exact hA_le
  · exact hB_le
  · exact h11

private lemma xRep_ne_zero {K : Type*} [Field K] {E : WeierstrassCurve.Affine K}
    (P : E.Point) : P.xRep ≠ 0 := by
  cases P with
  | zero =>
    intro h
    have := congrFun h 0
    simp [xRep] at this
  | some x y hp =>
    intro h
    have := congrFun h 1
    simp [xRep] at this

private lemma mulHeight_sym2x_le {K : Type*} [Field K] [AdmissibleAbsValues K]
    {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    mulHeight (P.sym2x Q) ≤
      (2 : ℝ) ^ Height.totalWeight K * mulHeight P.xRep * mulHeight Q.xRep := by
  open AdmissibleAbsValues in
  have hP := xRep_ne_zero P
  have hQ := xRep_ne_zero Q
  have hPQ := sym2x_ne_zero P Q
  have hnn : ∀ {ι : Type} (v : AbsoluteValue K ℝ) (f : ι → K), 0 ≤ ⨆ i, v (f i) :=
    fun v f => Real.iSup_nonneg fun i => v.nonneg (f i)
  rw [mulHeight_eq hPQ, mulHeight_eq hP, mulHeight_eq hQ]
  have harch :
      (archAbsVal.map fun v => ⨆ i, v (P.sym2x Q i)).prod ≤
        (2 : ℝ) ^ totalWeight K *
          ((archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
            (archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod) := by
    rw [← Multiset.prod_map_mul, ← Multiset.prod_replicate, totalWeight,
      ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => hnn v _) fun v _ => ?_
    have hl := local_sym2_upper v P.xRep Q.xRep
    change (⨆ i, v (![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0,
      P.xRep 1 * Q.xRep 1] i)) ≤ _
    linarith
  have hnonarch :
      (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.sym2x Q i)) ≤
        (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
          (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i)) := by
    rw [← finprod_mul_distrib (by fun_prop) (by fun_prop)]
    refine finprod_le_finprod (by fun_prop) (fun v => hnn v.val _) (by fun_prop) fun v => ?_
    exact local_sym2_upper_nonarch (isNonarchimedean _ v.prop) P.xRep Q.xRep
  calc (archAbsVal.map fun v => ⨆ i, v (P.sym2x Q i)).prod *
        ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.sym2x Q i)
      ≤ ((2 : ℝ) ^ totalWeight K *
          ((archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
            (archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod)) *
        ((∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
          (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i))) :=
        mul_le_mul harch hnonarch
          (finprod_nonneg fun v : nonarchAbsVal => hnn v.val _)
          (mul_nonneg (pow_nonneg (by norm_num) _)
            (mul_nonneg (Multiset.prod_map_nonneg fun v _ => hnn v _)
              (Multiset.prod_map_nonneg fun v _ => hnn v _)))
    _ = (2 : ℝ) ^ totalWeight K *
          ((archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
            ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
          ((archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod *
            ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i)) := by ring

private lemma mulHeight_le_sym2x {K : Type*} [Field K] [AdmissibleAbsValues K]
    {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    mulHeight P.xRep * mulHeight Q.xRep ≤
      (2 : ℝ) ^ Height.totalWeight K * mulHeight (P.sym2x Q) := by
  open AdmissibleAbsValues in
  have hP := xRep_ne_zero P
  have hQ := xRep_ne_zero Q
  have hPQ := sym2x_ne_zero P Q
  have hnn : ∀ {ι : Type} (v : AbsoluteValue K ℝ) (f : ι → K), 0 ≤ ⨆ i, v (f i) :=
    fun v f => Real.iSup_nonneg fun i => v.nonneg (f i)
  rw [mulHeight_eq hPQ, mulHeight_eq hP, mulHeight_eq hQ]
  have harch :
      (archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
        (archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod ≤
      (2 : ℝ) ^ totalWeight K * (archAbsVal.map fun v => ⨆ i, v (P.sym2x Q i)).prod := by
    rw [← Multiset.prod_map_mul, ← Multiset.prod_replicate, totalWeight,
      ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => mul_nonneg (hnn v _) (hnn v _)) fun v _ => ?_
    exact local_sym2_lower v P.xRep Q.xRep
  have hnonarch :
      (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
        (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i)) ≤
      ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.sym2x Q i) := by
    rw [← finprod_mul_distrib (by fun_prop) (by fun_prop)]
    refine finprod_le_finprod (by fun_prop)
      (fun v => mul_nonneg (hnn v.val _) (hnn v.val _))
      (by fun_prop) fun v => ?_
    exact local_sym2_lower_nonarch (isNonarchimedean _ v.prop) P.xRep Q.xRep
  calc ((archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
        ((archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i))
      = ((archAbsVal.map fun v => ⨆ i, v (P.xRep i)).prod *
          (archAbsVal.map fun v => ⨆ i, v (Q.xRep i)).prod) *
        ((∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.xRep i)) *
          (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (Q.xRep i))) := by ring
    _ ≤ ((2 : ℝ) ^ totalWeight K *
          (archAbsVal.map fun v => ⨆ i, v (P.sym2x Q i)).prod) *
        (∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.sym2x Q i)) :=
        mul_le_mul harch hnonarch
          (mul_nonneg (finprod_nonneg fun v : nonarchAbsVal => hnn v.val _)
            (finprod_nonneg fun v : nonarchAbsVal => hnn v.val _))
          (mul_nonneg (pow_nonneg (by norm_num) _)
            (Multiset.prod_map_nonneg fun v _ => hnn v _))
    _ = (2 : ℝ) ^ totalWeight K *
          ((archAbsVal.map fun v => ⨆ i, v (P.sym2x Q i)).prod *
            ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (P.sym2x Q i)) := by ring

private lemma logHeight_sym2x_le {K : Type*} [Field K] [AdmissibleAbsValues K]
    {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    logHeight (P.sym2x Q) ≤
      logHeight P.xRep + logHeight Q.xRep +
        Height.totalWeight K * Real.log 2 := by
  simp only [logHeight_eq_log_mulHeight]
  have h1 : 0 < mulHeight (P.sym2x Q) := mulHeight_pos _
  have h2 : 0 < mulHeight P.xRep := mulHeight_pos _
  have h3 : 0 < mulHeight Q.xRep := mulHeight_pos _
  have hle := Real.log_le_log h1 (mulHeight_sym2x_le P Q)
  rw [Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) h2.ne',
    Real.log_pow] at hle
  linarith

private lemma le_logHeight_sym2x {K : Type*} [Field K] [AdmissibleAbsValues K]
    {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    logHeight P.xRep + logHeight Q.xRep ≤
      logHeight (P.sym2x Q) +
        Height.totalWeight K * Real.log 2 := by
  simp only [logHeight_eq_log_mulHeight]
  have h1 : 0 < mulHeight (P.sym2x Q) := mulHeight_pos _
  have h2 : 0 < mulHeight P.xRep := mulHeight_pos _
  have h3 : 0 < mulHeight Q.xRep := mulHeight_pos _
  have hle := Real.log_le_log (mul_pos h2 h3) (mulHeight_le_sym2x P Q)
  rw [Real.log_mul h2.ne' h3.ne', Real.log_mul (by positivity) h1.ne', Real.log_pow] at hle
  linarith

private lemma addSubMap_eval_fin3 {K : Type*} [Field K] (W : WeierstrassCurve K)
    (a b c : K) :
    (fun i : Fin 3 => (addSubMap W i).eval ![a, b, c]) =
      ![a ^ 2 - W.b₄ * a * c - W.b₆ * b * c - W.b₈ * c ^ 2,
        2 * b * a + W.b₂ * a * c + W.b₄ * b * c + W.b₆ * c ^ 2,
        b ^ 2 - 4 * a * c] := by
  ext i
  fin_cases i <;>
    simp [addSubMap, MvPolynomial.eval_sub, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X]

private lemma addSubMap_sym2x_double {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] {x y : K} (h : E.Nonsingular x y) :
    ∃ c : K, c ≠ 0 ∧
      (fun i => (addSubMap E i).eval
        ((Point.some x y h).sym2x (Point.some x y h))) =
        c • (((Point.some x y h + Point.some x y h).sym2x 0)) := by
  have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ :=
    (E.equation_iff x y).mp h.1
  have hYsq : (2 * y + E.a₁ * x + E.a₃) ^ 2 =
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination 4 * heq
  rw [sym2x_some_some, addSubMap_eval_fin3]
  by_cases hy : y = E.negY x y
  · have hd0 : 2 * y + E.a₁ * x + E.a₃ = 0 := by
      have hneg : E.negY x y = -y - E.a₁ * x - E.a₃ := rfl
      rw [hneg] at hy
      linear_combination hy
    have hc1 : 2 * (x + x) * (x * x) + E.b₂ * (x * x) +
        E.b₄ * (x + x) + E.b₆ = 0 := by
      linear_combination -hYsq + (2 * y + E.a₁ * x + E.a₃) * hd0
    have hsum : Point.some x y h + Point.some x y h = 0 := Point.add_self_of_Y_eq hy
    rw [hsum, sym2x_zero_zero]
    set c := (x * x) ^ 2 - E.b₄ * (x * x) * 1 - E.b₆ * (x + x) * 1 - E.b₈ * 1 ^ 2
    have hvec : ![c, 2 * (x + x) * (x * x) + E.b₂ * (x * x) * 1 +
        E.b₄ * (x + x) * 1 + E.b₆ * 1 ^ 2, (x + x) ^ 2 - 4 * (x * x) * 1] =
        c • ![1, 0, 0] := by
      ext i
      fin_cases i
      · simp
      · simp [hc1]
      · simp; ring
    refine ⟨c, ?_, hvec⟩
    intro hc0
    have hnz : (fun i => (addSubMap E i).eval
        ((Point.some x y h).sym2x (Point.some x y h))) ≠ 0 :=
      addSubMap_ne_zero E (sym2x_ne_zero _ _)
    apply hnz
    rw [sym2x_some_some, addSubMap_eval_fin3]
    change ![c, _, _] = 0
    rw [hvec, hc0, zero_smul]
  · have hd_ne : y - E.negY x y ≠ 0 := sub_ne_zero.mpr hy
    have hd_eq : y - E.negY x y = 2 * y + E.a₁ * x + E.a₃ := by
      simp only [Affine.negY]; ring
    have hd_ne' : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := hd_eq ▸ hd_ne
    rw [Point.add_self_of_Y_ne hy, sym2x_some_zero]
    set c := (2 * y + E.a₁ * x + E.a₃) ^ 2
    have hc_ne : c ≠ 0 := pow_ne_zero 2 hd_ne'
    refine ⟨c, hc_ne, ?_⟩
    ext i
    fin_cases i
    · dsimp
      rw [Affine.slope_of_Y_ne rfl hy, hd_eq]
      set d := 2 * y + E.a₁ * x + E.a₃
      have hmul : d ^ 2 * (((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / d) ^ 2 +
          E.a₁ * ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / d) - E.a₂ - x - x) =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) ^ 2 +
          E.a₁ * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) * d - (E.a₂ + 2 * x) * d ^ 2 := by
        field_simp [hd_ne']
        ring
      change _ = d ^ 2 * _
      rw [hmul]
      simp only [d, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination (E.a₁ ^ 2 + 4 * E.a₂ + 8 * x) * heq
    · dsimp
      simp only [mul_one, c]
      linear_combination -hYsq
    · dsimp
      ring

private lemma addSubMap_sym2x_projective {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (P Q : E.Point) :
    ∃ c : K, c ≠ 0 ∧
      (fun i => (addSubMap E i).eval (P.sym2x Q)) =
        c • ((P + Q).sym2x (P - Q)) := by
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      simp [← Point.zero_def, addSubMap_eval_fin3]
    | some x y h =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i => (addSubMap E i).eval ((0 : E.Point).sym2x (Point.some x y h))) =
        (1 : K) • (((0 : E.Point) + Point.some x y h).sym2x ((0 : E.Point) - Point.some x y h))
      rw [zero_add, zero_sub, sym2x_neg_right, sym2x_zero_some, sym2x_some_some,
        addSubMap_eval_fin3, one_smul]
      ext i; fin_cases i <;> simp <;> ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i => (addSubMap E i).eval ((Point.some x₁ y₁ h₁).sym2x 0)) =
        (1 : K) • ((Point.some x₁ y₁ h₁ + (0 : E.Point)).sym2x (Point.some x₁ y₁ h₁ - (0 : E.Point)))
      rw [add_zero, sub_zero, sym2x_some_zero, sym2x_some_some, addSubMap_eval_fin3, one_smul]
      ext i; fin_cases i <;> simp <;> ring
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have heq1 : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ =
            x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := (E.equation_iff x₁ y₁).mp h₁.1
        have heq2 : y₂ ^ 2 + E.a₁ * x₁ * y₂ + E.a₃ * y₂ =
            x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := (E.equation_iff x₁ y₂).mp h₂.1
        have hfac : (y₁ - y₂) * (y₁ + y₂ + E.a₁ * x₁ + E.a₃) = 0 := by
          linear_combination heq1 - heq2
        rcases mul_eq_zero.mp hfac with hy | hy
        · have hy' : y₁ = y₂ := sub_eq_zero.mp hy
          subst hy'
          simpa [sub_self] using addSubMap_sym2x_double E h₁
        · have hneg : Point.some x₁ y₂ h₂ = -Point.some x₁ y₁ h₁ := by
            rw [Point.neg_some]
            congr 1
            simp only [Affine.negY]
            linear_combination hy
          rw [hneg, sym2x_neg_right, add_neg_cancel, sub_neg_eq_add, sym2x_comm 0]
          exact addSubMap_sym2x_double E h₁
      · have heq1 : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ =
            x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := (E.equation_iff x₁ y₁).mp h₁.1
        have heq2 : y₂ ^ 2 + E.a₁ * x₂ * y₂ + E.a₃ * y₂ =
            x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆ := (E.equation_iff x₂ y₂).mp h₂.1
        have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
        rw [sym2x_some_some, sym2x_some_some, addSubMap_eval_fin3]
        refine ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 hdx, ?_⟩
        set Y₁ := 2 * y₁ + E.a₁ * x₁ + E.a₃
        set Y₂ := 2 * y₂ + E.a₁ * x₂ + E.a₃
        have hY1 : Y₁ ^ 2 = 4 * x₁ ^ 3 + E.b₂ * x₁ ^ 2 + 2 * E.b₄ * x₁ + E.b₆ := by
          simp only [Y₁, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 4 * heq1
        have hY2 : Y₂ ^ 2 = 4 * x₂ ^ 3 + E.b₂ * x₂ ^ 2 + 2 * E.b₄ * x₂ + E.b₆ := by
          simp only [Y₂, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 4 * heq2
        ext i
        fin_cases i
        · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
          rw [Affine.addX, Affine.addX, Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx]
          field_simp [hdx]
          have h16 : (16 : K) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h16
          set A := Y₁ ^ 2 + Y₂ ^ 2 - (E.b₂ + 4 * x₁ + 4 * x₂) * (x₁ - x₂) ^ 2
          have hX3 : 4 * ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
              (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = A - 2 * Y₁ * Y₂ := by
            simp only [A, Y₁, Y₂, WeierstrassCurve.b₂]; ring
          have hX4 : 4 * ((y₁ - E.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.negY x₂ y₂) * (x₁ - x₂) -
              (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = A + 2 * Y₁ * Y₂ := by
            simp only [A, Y₁, Y₂, Affine.negY, WeierstrassCurve.b₂]; ring
          have hprod : 16 * (((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
              (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
              ((y₁ - E.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.negY x₂ y₂) * (x₁ - x₂) -
              (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2)) = A ^ 2 - 4 * Y₁ ^ 2 * Y₂ ^ 2 := by
            calc 16 * _ = (4 * ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
                    (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2)) *
                  (4 * ((y₁ - E.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.negY x₂ y₂) * (x₁ - x₂) -
                    (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2)) := by ring
              _ = (A - 2 * Y₁ * Y₂) * (A + 2 * Y₁ * Y₂) := by rw [hX3, hX4]
              _ = A ^ 2 - 4 * Y₁ ^ 2 * Y₂ ^ 2 := by ring
          have hgoal_eq :
              16 * (((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
                (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
                ((y₁ - E.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.negY x₂ y₂) * (x₁ - x₂) -
                (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2)) =
              16 * ((x₁ - x₂) ^ 2 * ((x₁ * x₂) ^ 2 - E.b₄ * (x₁ * x₂) * 1 -
                E.b₆ * (x₁ + x₂) * 1 - E.b₈ * 1 ^ 2)) := by
            rw [hprod]
            dsimp only [A]
            rw [hY1, hY2]
            simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
              WeierstrassCurve.b₈]
            ring
          linear_combination -hgoal_eq
        · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
          rw [Affine.addX, Affine.addX, Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx]
          field_simp [hdx]
          simp only [Affine.negY, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination -2 * heq1 - 2 * heq2
        · dsimp only [Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
            Pi.smul_apply, smul_eq_mul]
          ring

end OMA.P_weakBSD_R3_H2_R2_H2_R2_H2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2.H2 := by
  intro K _ _ _ E _
  obtain ⟨C₀, hC₀⟩ :=
    WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le E
  let W : ℝ := Height.totalWeight K * Real.log 2
  refine ⟨C₀ + 3 * W, fun P Q => ?_⟩
  let h : E.Point → ℝ := fun R => match R with
    | .zero => 0
    | .some x _ _ => Height.logHeight₁ x
  have hh (R : E.Point) : h R = Height.logHeight R.xRep := by
    cases R with
    | zero =>
      change (0 : ℝ) = Height.logHeight ![1, 0]
      rw [Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight, Height.logHeight₁_zero]
    | some x y hp =>
      exact Height.logHeight₁_eq_logHeight x
  change h (P + Q) + h (P - Q) ≤ 2 * (h P + h Q) + (C₀ + 3 * W)
  rw [hh (P + Q), hh (P - Q), hh P, hh Q]
  obtain ⟨c, hc, hproj⟩ := OMA.P_weakBSD_R3_H2_R2_H2_R2_H2.addSubMap_sym2x_projective E P Q
  have h1 := OMA.P_weakBSD_R3_H2_R2_H2_R2_H2.le_logHeight_sym2x (P + Q) (P - Q)
  have h2 := OMA.P_weakBSD_R3_H2_R2_H2_R2_H2.logHeight_sym2x_le P Q
  have h3 : Height.logHeight ((P + Q).sym2x (P - Q)) =
      Height.logHeight (fun i => (WeierstrassCurve.addSubMap E i).eval (P.sym2x Q)) := by
    rw [hproj, Height.logHeight_smul_eq_logHeight _ hc]
  have h4 := (abs_sub_le_iff.mp (hC₀ (P.sym2x Q))).1
  dsimp only [W]
  linarith
