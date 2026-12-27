import OMAStatements.S_oeis_a348197

open PowerSeries Finset OMA.S_oeis_a348197
open scoped PowerSeries

private abbrev PS := PowerSeries ℚ
private noncomputable def catS : PS := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
private lemma cat_c (n : ℕ) : coeff n catS = (catalan n : ℚ) := by simp [catS]
private lemma cat_e : catS ^ 2 * X + 1 = catS := by
  simpa [catS] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
private noncomputable def dyck : PS := X * subst (X ^ 2 : PS) catS
private lemma dyck_e : dyck = X + X * dyck ^ 2 := by
  have e := congrArg (substAlgHom (R := ℚ) (.X_pow (by decide : 2 ≠ 0) : HasSubst (X ^ 2 : PS))) cat_e
  simp only [map_add, map_pow, map_mul, map_one, substAlgHom_X, coe_substAlgHom] at e
  unfold dyck; linear_combination -X * e
private lemma dyck_c (n : ℕ) : coeff (n + 1) dyck = if 2 ∣ n then (catalan (n / 2) : ℚ) else 0 := by
  simp [dyck, coeff_succ_X_mul, coeff_subst_X_pow (by decide : 2 ≠ 0), cat_c]
private noncomputable def tser : PS := X * (invOneSubPow ℚ 1).val
private lemma sub_t : HasSubst tser := .of_constantCoeff_zero (by change PowerSeries.constantCoeff tser = 0; simp [tser])
private lemma t_id : (1 - X) * tser = (X : PS) := by
  have h := (invOneSubPow ℚ 1).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h; unfold tser; linear_combination X * h
private lemma t_c (n k : ℕ) : coeff (n + 1) (tser ^ (k + 1)) = (n.choose k : ℚ) := by
  simp only [tser, mul_pow, coeff_X_pow_mul']
  split_ifs with hk
  · rw [← Units.val_pow_eq_pow_val, show (invOneSubPow ℚ 1) ^ (k + 1) = invOneSubPow ℚ (k + 1) by
      simp [invOneSubPow_eq_inv_one_sub_pow], invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
      show k + (n + 1 - (k + 1)) = n by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
private lemma subst_c (n : ℕ) : coeff (n + 1) (subst tser dyck) = (motzkin n : ℚ) := by
  classical
  rw [coeff_subst' sub_t, finsum_eq_sum_of_support_subset _ (s := (range (n / 2 + 1)).image (2 * · + 1))]
  · rw [sum_image (fun _ _ _ _ e => by omega)]; unfold motzkin; push_cast
    exact sum_congr rfl fun j _ => by rw [dyck_c, t_c, if_pos (dvd_mul_right 2 j)]; simp [mul_comm]
  · intro k hk; change coeff k dyck • coeff (n + 1) (tser ^ k) ≠ 0 at hk
    obtain _ | k := k; · simp [dyck] at hk
    rw [dyck_c, t_c] at hk
    by_cases he : 2 ∣ k
    · exact mem_image.mpr ⟨k / 2, mem_range.mpr (by by_contra! lt; simp [Nat.choose_eq_zero_of_lt (by omega : n < k)] at hk), by omega⟩
    · simp [he] at hk
private lemma F_repr : F = (X : PS) + X * subst tser dyck := by
  ext n; match n with
  | 0 => simp [F]
  | 1 =>
    have e : coeff 0 (subst tser dyck) = 0 := by
      rw [coeff_subst' sub_t]; exact finsum_eq_zero_of_forall_eq_zero fun k => by cases k <;> simp [dyck, tser, pow_succ]
    simp [F, coeff_succ_X_mul, e]
  | k + 2 => simp [F, coeff_X, coeff_succ_X_mul, subst_c]
private lemma fquad : F ^ 2 - (1 + X) * F + X + X ^ 2 = 0 := by
  have hD := congrArg (substAlgHom (R := ℚ) sub_t) dyck_e
  simp only [map_add, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at hD
  rw [F_repr]; linear_combination X * (X - 1) * hD - X * (1 + subst tser dyck ^ 2) * t_id

private def NN (f : PS) := ∀ n, 0 ≤ coeff n f
private lemma nAdd {f g : PS} (hf : NN f) (hg : NN g) : NN (f + g) := fun n => by rw [map_add]; exact add_nonneg (hf n) (hg n)
private lemma nMul {f g : PS} (hf : NN f) (hg : NN g) : NN (f * g) := fun n => by rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)
private lemma nX : NN X := fun n => by rw [coeff_X]; split <;> norm_num
private lemma nPow {f : PS} (hf : NN f) : ∀ k, NN (f ^ k)
  | 0 => fun n => by rw [pow_zero, coeff_one]; split <;> norm_num
  | k + 1 => by rw [pow_succ]; exact nMul (nPow hf k) hf
private lemma pos_sol {v w e : PS} (idn : v * (1 - w) = e)
    (hw : NN w) (h0 : coeff 0 w = 0) (he : NN e) (n : ℕ) : coeff n e ≤ coeff n v := by
  have eq : v = e + v * w := by linear_combination idn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have c := congrArg (coeff n) eq; rw [map_add, coeff_mul] at c
    have z : 0 ≤ ∑ p ∈ antidiagonal n, coeff p.1 v * coeff p.2 w := sum_nonneg fun p hp => by
      have := mem_antidiagonal.mp hp
      by_cases hz : p.2 = 0
      · simp [hz, h0]
      · exact mul_nonneg ((he _).trans (ih p.1 (by omega))) (hw _)
    linarith only [c, z]

private noncomputable def A : PS := X * catS
private lemma aeq : (X : PS) = A - A ^ 2 := by unfold A; linear_combination X * cat_e
private lemma ncat : NN catS := fun n => by rw [cat_c]; positivity
private lemma nA : NN A := nMul nX ncat
private lemma nF : NN F := fun n => by simp only [F, coeff_mk]; split_ifs <;> positivity
private lemma f0 : PowerSeries.constantCoeff F = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F]
private lemma sf : HasSubst F := .of_constantCoeff_zero f0
private noncomputable def H : PS := subst F F
private noncomputable def dser : PS := (1 - A ^ 2) * F - (A - 2 * A ^ 3)
private lemma Vpos : NN (X * A - (F - X)) := by
  have e : (X * A - (F - X)) * (1 - (X * A + F)) = X * A ^ 4 := by
    have f := fquad; rw [aeq] at f ⊢; linear_combination f
  have p := pos_sol e (nAdd (nMul nX nA) nF) (by simp [f0]) (nMul nX (nPow nA 4))
  exact fun n => (nMul nX (nPow nA 4) n).trans (p n)
private lemma d_low (n : ℕ) : coeff n (A ^ 8) ≤ coeff n dser := by
  let w : PS := F + X * A + X * (X + X * A) + A ^ 2 * (X * A - (F - X))
  have e : dser * (1 - w) = A ^ 8 := by
    have f := fquad; unfold dser w; rw [aeq] at f ⊢; linear_combination -(1 - A ^ 2) ^ 2 * f
  exact pos_sol e (nAdd (nAdd (nAdd nF (nMul nX nA)) (nMul nX (nAdd nX (nMul nX nA))))
    (nMul (nPow nA 2) Vpos)) (by simp [w, f0, A]) (nPow nA 8) n
private lemma excess (n : ℕ) : 2 * coeff n (A ^ 8) ≤ coeff n (H - (A + A ^ 2)) := by
  have hq : H ^ 2 - (1 + F) * H + F + F ^ 2 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_one, map_pow, map_zero, substAlgHom_X,
      coe_substAlgHom, H] using congrArg (substAlgHom (R := ℚ) sf) fquad
  have nHF : NN (H - F) := fun k => by
    rw [show H - F = subst F (F - X) by simp [H, subst_sub sf, subst_X sf], coeff_subst' sf]
    refine finsum_nonneg fun j => mul_nonneg ?_ (nPow nF j k)
    match j with | 0 | 1 => simp [F] | _ + 2 => simp [F, coeff_X]
  let w : PS := (H - F) + (A + A ^ 2)
  have e : (H - (A + A ^ 2)) * (1 - w) = dser + dser := by
    have f := fquad; unfold w dser; rw [aeq] at f; linear_combination -hq + f
  have nd : NN dser := fun m => (nPow nA 8 m).trans (d_low m)
  have h := pos_sol e (nAdd nHF (nAdd nA (nPow nA 2)))
    (by simp [w, show PowerSeries.constantCoeff H = 0 from constantCoeff_subst_eq_zero f0 F f0, A, f0]) (nAdd nd nd) n
  rw [map_add] at h; linarith only [h, d_low n]
private lemma A8pos {n : ℕ} (hn : 7 < n) : 0 < coeff n (A ^ 8) := by
  rw [A, mul_pow, coeff_X_pow_mul', if_pos (by omega : 8 ≤ n)]
  have cp : 0 < catalan (n - 8) :=
    Nat.pos_of_mul_pos_left (succ_mul_catalan_eq_centralBinom (n - 8) ▸ Nat.centralBinom_pos (n - 8))
  have c : coeff 0 (catS ^ 7) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, cat_c, catalan_zero]
    norm_num
  change 0 < coeff (n - 8) (catS ^ 8)
  rw [show (8 : ℕ) = 7 + 1 from rfl, pow_succ, coeff_mul]
  exact lt_of_lt_of_le (by simp [c, cat_c]; exact_mod_cast cp)
    (single_le_sum (fun i _ => mul_nonneg (nPow ncat 7 i.1) (ncat i.2))
      (mem_antidiagonal.mpr (zero_add _) : (0, n - 8) ∈ antidiagonal (n - 8)))

theorem OMA.solution : type_of% @OMA.S_oeis_a348197.main := by
  intro n hn
  have low := excess n; have pos := A8pos hn; rw [A] at pos
  rw [show A + A ^ 2 = A + A - X by linear_combination aeq, map_sub, map_sub, map_add,
    coeff_X, if_neg (by omega : n ≠ 1)] at low
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [A, coeff_succ_X_mul, cat_c] at low
  change 2 * (catalan (k + 1 - 1) : ℚ) < coeff (k + 1) H
  simp only [Nat.add_sub_cancel]; linarith only [low, pos]
