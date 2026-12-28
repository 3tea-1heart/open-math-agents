import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
A006318. Bounded exclusion of complete splitting, p = 1 modulo 4.
Use a common divisor mesh, then follow X under binary powering in the
quotient by the polynomial. A single different constant coefficient at
the required return suffices. The generating-function recurrence is
from the parent reduction, with attribution below. All sieve and
polynomial certificates are checked by kernel reduction.
-/

namespace SchroderCode

open Finset Polynomial OMA.S_oeis_a006318

/- The following recurrence proof, through schPair_eq, is adapted from
reductions/oeis-a006318.R1.H1.R1.H2.R1.H1.R1.lean (@mushfique-dgist,
PR 184558). Copyright 2026 Guillaume Baud and Left to Solve contributors,
Apache License 2.0. We omit the unrelated reciprocal-polynomial cases. -/

private lemma sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma sch_degree (p n : ℕ) [Fact p.Prime] : (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [sch_coeff p n n le_rfl]
    simp [schroder]

private def Agree (N : ℕ) (f g : Polynomial ℚ) : Prop :=
  ∀ k ≤ N, f.coeff k = g.coeff k

private lemma agree_refl (N : ℕ) (f : Polynomial ℚ) : Agree N f f := fun _ _ => rfl

private lemma agree_symm {N : ℕ} {f g : Polynomial ℚ} (h : Agree N f g) : Agree N g f :=
  fun k hk => (h k hk).symm

private lemma agree_trans {N : ℕ} {f g h : Polynomial ℚ}
    (h1 : Agree N f g) (h2 : Agree N g h) : Agree N f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agree_mono {M N : ℕ} {f g : Polynomial ℚ} (hMN : M ≤ N) (h : Agree N f g) :
    Agree M f g :=
  fun k hk => h k (hk.trans hMN)

private lemma agree_add {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ + g₁) (f₂ + g₂) := by
  intro k hk
  simp only [coeff_add, hf k hk, hg k hk]

private lemma agree_sub {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ - g₁) (f₂ - g₂) := by
  intro k hk
  simp only [coeff_sub, hf k hk, hg k hk]

private lemma agree_smul {N : ℕ} (c : ℚ) {f g : Polynomial ℚ} (h : Agree N f g) :
    Agree N (C c * f) (C c * g) := by
  intro k hk
  simp only [coeff_C_mul, h k hk]

private lemma agree_mul {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ * g₁) (f₂ * g₂) := by
  intro k hk
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [hf i (by omega), hg (k - i) (by omega)]

private lemma agree_pow {N : ℕ} {f g : Polynomial ℚ} (h : Agree N f g) (m : ℕ) :
    Agree N (f ^ m) (g ^ m) := by
  induction m with
  | zero => exact agree_refl N 1
  | succ m ih => exact agree_mul ih h

private lemma agree_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℚ)
    (h : ∀ i ∈ s, Agree N (f i) (g i)) : Agree N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [finsetSum_coeff]
  exact sum_congr rfl (fun i hi => h i hi k hk)

private lemma agree_deriv {N : ℕ} {f g : Polynomial ℚ} (h : Agree (N + 1) f g) :
    Agree N f.derivative g.derivative := by
  intro k hk
  simp only [coeff_derivative, h (k + 1) (by omega)]

private noncomputable def P (c N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (N + 1), C ((Nat.choose (m + c) c : ℕ) : ℚ) * X ^ m

private lemma P_zero_mul (N : ℕ) : Agree N (P 0 N * (1 - X)) 1 := by
  intro k hk
  have hid : P 0 N * (1 - X) = 1 - X ^ (N + 1) := by
    unfold P
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul]
    rw [mul_sub, mul_one]
    have hm : (∑ m ∈ range (N + 1), (X : Polynomial ℚ) ^ m) * X =
        ∑ m ∈ range (N + 1), (X : Polynomial ℚ) ^ (m + 1) := by
      rw [sum_mul]
      refine sum_congr rfl (fun m _ => by ring)
    have hsub : ∀ M : ℕ, (∑ m ∈ range (M + 1), ((X : Polynomial ℚ) ^ m - (X : Polynomial ℚ) ^ (m + 1))) =
        1 - (X : Polynomial ℚ) ^ (M + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    rw [hm, ← sum_sub_distrib, hsub N]
  rw [hid, coeff_sub, coeff_one, coeff_X_pow]
  have hne : k ≠ N + 1 := by omega
  simp [hne]

private lemma P_succ_mul (c N : ℕ) : Agree N (P (c + 1) N * (1 - X)) (P c N) := by
  intro k hk
  have hmul : P (c + 1) N * (1 - X) =
      (∑ m ∈ range (N + 1), C ((Nat.choose (m + (c + 1)) (c + 1) : ℕ) : ℚ) * X ^ m) -
      ∑ m ∈ range (N + 1), C ((Nat.choose (m + (c + 1)) (c + 1) : ℕ) : ℚ) * X ^ (m + 1) := by
    unfold P
    rw [mul_sub, mul_one, sum_mul]
    congr 1
    refine sum_congr rfl (fun m _ => by ring)
  rw [hmul, coeff_sub]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [P, Nat.choose_self]
  · rw [sum_eq_single k (fun m _ hm => by simp [Ne.symm hm]) (fun h => (h (mem_range.mpr (by omega))).elim)]
    rw [sum_eq_single (k - 1) (fun m _ hm => by
        have hmk : k ≠ m + 1 := fun h => hm (by omega)
        simp [hmk])
      (fun h => (h (mem_range.mpr (by omega))).elim)]
    simp only [ite_true, mul_one, show k - 1 + 1 = k by omega]
    unfold P
    rw [finsetSum_coeff, sum_eq_single k (fun m _ hm => by simp [Ne.symm hm])
      (fun h => (h (mem_range.mpr (by omega))).elim)]
    simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
    have hpas : Nat.choose (k + (c + 1)) (c + 1) =
        Nat.choose (k - 1 + (c + 1)) c + Nat.choose (k - 1 + (c + 1)) (c + 1) := by
      rw [show k + (c + 1) = (k - 1 + (c + 1)) + 1 by omega]
      exact Nat.choose_succ_succ (k - 1 + (c + 1)) c
    have hpasQ : (Nat.choose (k + (c + 1)) (c + 1) : ℚ) =
        (Nat.choose (k + c) c : ℚ) + (Nat.choose (k - 1 + (c + 1)) (c + 1) : ℚ) := by
      rw [show k + c = k - 1 + (c + 1) by omega]
      exact_mod_cast hpas
    linarith

private lemma P_pow_mul (c N : ℕ) : Agree N (P c N * (1 - X) ^ (c + 1)) 1 := by
  induction c with
  | zero => simpa using P_zero_mul N
  | succ c ih =>
    have heq : P (c + 1) N * (1 - X) ^ (c + 1 + 1) = (P (c + 1) N * (1 - X)) * (1 - X) ^ (c + 1) := by
      ring
    rw [heq]
    exact agree_trans (agree_mul (P_succ_mul c N) (agree_refl N _)) ih

private lemma agree_cancel_one_sub {N : ℕ} {f g : Polynomial ℚ}
    (h : Agree N ((1 - X) * f) ((1 - X) * g)) : Agree N f g := by
  have hm := agree_mul (agree_refl N (P 0 N)) h
  have h1 : Agree N (P 0 N * ((1 - X) * f)) f := by
    rw [← mul_assoc]
    simpa using agree_mul (P_zero_mul N) (agree_refl N f)
  have h2 : Agree N (P 0 N * ((1 - X) * g)) g := by
    rw [← mul_assoc]
    simpa using agree_mul (P_zero_mul N) (agree_refl N g)
  exact agree_trans (agree_symm h1) (agree_trans hm h2)

private lemma agree_cancel_one_sub_pow (m : ℕ) {N : ℕ} {f g : Polynomial ℚ}
    (h : Agree N (f * (1 - X) ^ m) (g * (1 - X) ^ m)) : Agree N f g := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply agree_cancel_one_sub
    have he1 : (1 - X) * (f * (1 - X) ^ m) = f * (1 - X) ^ (m + 1) := by ring
    have he2 : (1 - X) * (g * (1 - X) ^ m) = g * (1 - X) ^ (m + 1) := by ring
    rw [he1, he2]
    exact h

private lemma one_sub_mul_P_even (k N : ℕ) : Agree N ((1 - X) * P (2 * k) N) (P 1 N ^ k) := by
  have h1 : Agree N ((1 - X) * P (2 * k) N * (1 - X) ^ (2 * k)) 1 := by
    rw [show (1 - X) * P (2 * k) N * (1 - X) ^ (2 * k) = P (2 * k) N * (1 - X) ^ (2 * k + 1) by ring]
    exact P_pow_mul (2 * k) N
  have h2 : Agree N (P 1 N ^ k * (1 - X) ^ (2 * k)) 1 := by
    rw [pow_mul, ← mul_pow]
    simpa using agree_pow (P_pow_mul 1 N) k
  exact agree_cancel_one_sub_pow (2 * k) (agree_trans h1 (agree_symm h2))

private noncomputable def S (N : ℕ) : Polynomial ℚ :=
  ∑ n ∈ range (N + 1), C (schroder n : ℚ) * X ^ n

private noncomputable def Cat (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (N + 1), C (catalan k : ℚ) * X ^ k

private lemma S_agree_sum_P (N : ℕ) :
    Agree N (S N) (∑ k ∈ range (N + 1), C (catalan k : ℚ) * X ^ k * P (2 * k) N) := by
  intro n hn
  unfold S
  rw [finsetSum_coeff, sum_eq_single n (fun m _ hm => by simp [Ne.symm hm])
    (fun h => (h (mem_range.mpr (by omega))).elim)]
  simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
  unfold schroder
  push_cast
  rw [finsetSum_coeff]
  have hsplit : (∑ k ∈ range (N + 1), (C (catalan k : ℚ) * X ^ k * P (2 * k) N).coeff n) =
      ∑ k ∈ range (n + 1), (C (catalan k : ℚ) * X ^ k * P (2 * k) N).coeff n := by
    symm
    refine sum_subset (range_mono (by omega)) (fun k hk hkn => ?_)
    rw [mem_range] at hk hkn
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp [show ¬ k ≤ n by omega]
  rw [hsplit]
  refine sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [hkn, ite_true]
  unfold P
  rw [finsetSum_coeff, sum_eq_single (n - k) (fun m _ hm => by simp [Ne.symm hm])
    (fun h => (h (mem_range.mpr (by omega))).elim)]
  simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
  rw [show n - k + 2 * k = n + k by omega]
  ring

private lemma cat_quad (N : ℕ) : Agree N (Cat N) (1 + X * Cat N ^ 2) := by
  intro k hk
  have hcatC : ∀ m ≤ N, (Cat N).coeff m = (catalan m : ℚ) := by
    intro m hm
    unfold Cat
    rw [finsetSum_coeff, sum_eq_single m (fun r _ hr => by simp [Ne.symm hr])
      (fun hf => (hf (mem_range.mpr (by omega))).elim)]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [hcatC 0 hk]
    simp [coeff_add, coeff_one, mul_coeff_zero, coeff_X_zero, catalan_zero]
  · have hxk : (X * Cat N ^ 2).coeff k = (Cat N ^ 2).coeff (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos, coeff_X_mul]
    rw [hcatC k hk, coeff_add, coeff_one, if_neg hkpos.ne', zero_add, hxk, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcat : catalan k = ∑ i ∈ range k, catalan i * catalan (k - 1 - i) := by
      rw [show k = (k - 1) + 1 by omega, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
    rw [hcat]
    push_cast
    rw [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [hcatC i (by omega), hcatC (k - 1 - i) (by omega)]

private lemma agree_comp_zero {N : ℕ} {f g h : Polynomial ℚ}
    (h0 : h.coeff 0 = 0) (hfg : Agree N f g) : Agree N (f.comp h) (g.comp h) := by
  have hpow : ∀ i : ℕ, N < i → Agree N (h ^ i) 0 := by
    intro i hi k hk
    obtain ⟨r, rfl⟩ : ∃ r, h = X * r := ⟨h.divX, (X_mul_divX_add h).symm.trans (by simp [h0])⟩
    rw [mul_pow, coeff_X_pow_mul']
    simp [show ¬ i ≤ k by omega]
  have hsum : ∀ F : Polynomial ℚ, Agree N (F.comp h) (∑ i ∈ range (N + 1), C (F.coeff i) * h ^ i) := by
    intro F k hk
    rw [comp_eq_sum_left, sum_def, finsetSum_coeff, finsetSum_coeff]
    have hsub : (F.support ∩ range (N + 1)) ⊆ range (N + 1) := inter_subset_right
    rw [← sum_subset hsub (fun i hi hni => by
      simp only [mem_inter, mem_range, not_and] at hni
      have : i ∉ F.support := fun hs => hni hs (mem_range.mp hi)
      simp [notMem_support_iff.mp this])]
    rw [← sum_subset (inter_subset_left : F.support ∩ range (N + 1) ⊆ F.support) (fun i hi hni => by
      have hiN : N < i := by
        simp only [mem_inter, not_and] at hni
        by_contra hle; exact hni hi (mem_range.mpr (by omega))
      rw [coeff_C_mul, hpow i hiN k hk, coeff_zero, mul_zero])]
  refine agree_trans (hsum f) (agree_trans (agree_sum (range (N + 1)) _ _ (fun i hi => ?_)) (agree_symm (hsum g)))
  rw [hfg i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  exact agree_refl N _

private lemma one_sub_S_quad (N : ℕ) : Agree N ((1 - X) * S N) (1 + X * S N ^ 2) := by
  let Y := X * P 1 N
  have hY0 : Y.coeff 0 = 0 := by simp [Y]
  have hS1 : Agree N ((1 - X) * S N) (∑ k ∈ range (N + 1), C (catalan k : ℚ) * Y ^ k) := by
    refine agree_trans (agree_mul (agree_refl N (1 - X)) (S_agree_sum_P N)) ?_
    rw [mul_sum]
    refine agree_sum (range (N + 1)) _ _ (fun k _ => ?_)
    have he1 : (1 - X) * (C (catalan k : ℚ) * X ^ k * P (2 * k) N) =
        C (catalan k : ℚ) * X ^ k * ((1 - X) * P (2 * k) N) := by ring
    have he2 : C (catalan k : ℚ) * Y ^ k = C (catalan k : ℚ) * X ^ k * P 1 N ^ k := by
      dsimp [Y]; ring
    rw [he1, he2]
    exact agree_mul (agree_refl N _) (one_sub_mul_P_even k N)
  have hcomp_eq : (Cat N).comp Y = ∑ k ∈ range (N + 1), C (catalan k : ℚ) * Y ^ k := by
    unfold Cat
    rw [Polynomial.sum_comp]
    refine sum_congr rfl (fun k _ => by simp)
  have hCatY : Agree N ((1 - X) * S N) ((Cat N).comp Y) := by
    rw [hcomp_eq]; exact hS1
  have hquadY : Agree N ((Cat N).comp Y) (1 + Y * ((Cat N).comp Y) ^ 2) := by
    have hq := agree_comp_zero hY0 (cat_quad N)
    simpa only [add_comp, one_comp, mul_comp, X_comp, pow_comp] using hq
  have hsub1 : Agree N ((1 - X) * S N) (1 + Y * ((1 - X) * S N) ^ 2) :=
    agree_trans hCatY (agree_trans hquadY (agree_add (agree_refl N 1) (agree_mul (agree_refl N Y) (agree_pow (agree_symm hCatY) 2))))
  have hY_elim : Agree N (Y * (1 - X) ^ 2) X := by
    have he : Y * (1 - X) ^ 2 = X * (P 1 N * (1 - X) ^ 2) := by dsimp [Y]; ring
    rw [he]
    simpa using agree_mul (agree_refl N X) (P_pow_mul 1 N)
  have he2 : Y * ((1 - X) * S N) ^ 2 = (Y * (1 - X) ^ 2) * S N ^ 2 := by ring
  rw [he2] at hsub1
  exact agree_trans hsub1 (agree_add (agree_refl N 1) (agree_mul hY_elim (agree_refl N _)))

private lemma schroder_conv (k : ℕ) (hk : 1 ≤ k) :
    schroder k = schroder (k - 1) + ∑ j ∈ range k, schroder j * schroder (k - 1 - j) := by
  have h := one_sub_S_quad k k le_rfl
  have hx1 : (X * S k).coeff k = (S k).coeff (k - 1) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk]
    rw [coeff_X_mul]
  have hx2 : (X * S k ^ 2).coeff k = (S k ^ 2).coeff (k - 1) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk]
    rw [coeff_X_mul]
  rw [sub_mul, one_mul, coeff_sub, hx1] at h
  rw [coeff_add, coeff_one, if_neg (by omega : k ≠ 0), zero_add, hx2] at h
  have hS : ∀ j ≤ k, (S k).coeff j = (schroder j : ℚ) := by
    intro j hj
    unfold S
    rw [finsetSum_coeff, sum_eq_single j (fun m _ hm => by simp [Ne.symm hm])
      (fun hf => (hf (mem_range.mpr (by omega))).elim)]
    simp
  rw [hS k le_rfl, hS (k - 1) (by omega), sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hsum : (∑ i ∈ range (k - 1 + 1), (S k).coeff i * (S k).coeff (k - 1 - i)) =
      ∑ j ∈ range k, (schroder j : ℚ) * (schroder (k - 1 - j) : ℚ) := by
    rw [show k - 1 + 1 = k by omega]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [hS j (by omega), hS (k - 1 - j) (by omega)]
  rw [hsum] at h
  have hQ : (schroder k : ℚ) = (schroder (k - 1) : ℚ) + ∑ j ∈ range k, (schroder j : ℚ) * (schroder (k - 1 - j) : ℚ) := by
    linarith
  exact_mod_cast hQ

private lemma schroder_rec (k : ℕ) (hk : 1 ≤ k) :
    (k + 2) * schroder (k + 1) + (k - 1) * schroder (k - 1) = (6 * k + 3) * schroder k := by
  let N := k + 2
  have hquad := one_sub_S_quad N
  have hderiv : Agree (N - 1) ((1 - X) * S N).derivative (1 + X * S N ^ 2).derivative :=
    agree_deriv (agree_mono (by dsimp [N]; omega) hquad)
  have hd_lhs : ((1 - X) * S N).derivative = -S N + (1 - X) * (S N).derivative := by
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X]
    ring
  have hd_rhs : (1 + X * S N ^ 2).derivative = S N ^ 2 + 2 * X * S N * (S N).derivative := by
    rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_X, derivative_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hlin : Agree (N - 1) ((2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N)) 0 := by
    intro j hj
    have he : (2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N) =
        (1 + X * S N ^ 2).derivative - ((1 - X) * S N).derivative := by
      rw [hd_lhs, hd_rhs]
      ring
    rw [he, coeff_sub, hderiv j hj, sub_self, coeff_zero]
  have hsq : Agree N ((2 * X * S N - (1 - X)) ^ 2) (1 - 6 * X + X ^ 2) := by
    have he1 : (2 * X * S N - (1 - X)) ^ 2 = 4 * X * (X * S N ^ 2 - (1 - X) * S N) + (1 - X) ^ 2 := by ring
    have he2 : Agree N (X * S N ^ 2 - (1 - X) * S N) (-1) := by
      intro j hj
      have := hquad j hj
      simp only [coeff_sub, coeff_add, coeff_one, coeff_neg] at this ⊢
      linarith
    rw [he1]
    have h1 := agree_add (agree_mul (agree_refl N (4 * X)) he2) (agree_refl N ((1 - X) ^ 2))
    refine agree_trans h1 ?_
    intro j _; congr 1; ring
  have hXprod : Agree (N - 1) (X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)))
      ((1 - 3 * X) * S N - (1 + X)) := by
    have he1 : X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)) =
        (2 * X * S N - (1 - X)) * ((X * S N ^ 2) + X * S N) := by ring
    have he2 : Agree N (X * S N ^ 2) ((1 - X) * S N - 1) := by
      intro j hj
      have := hquad j hj
      simp only [coeff_sub, coeff_add, coeff_one] at this ⊢
      linarith
    have he3 := agree_mono (by omega : N - 1 ≤ N)
      (agree_mul (agree_refl N (2 * X * S N - (1 - X))) (agree_add he2 (agree_refl N (X * S N))))
    rw [he1]
    refine agree_trans he3 ?_
    have he4 : (2 * X * S N - (1 - X)) * ((1 - X) * S N - 1 + X * S N) =
        2 * (X * S N ^ 2) - (1 + X) * S N + (1 - X) := by ring
    rw [he4]
    have he5 := agree_mono (by omega : N - 1 ≤ N) (agree_add (agree_sub (agree_smul 2 he2) (agree_refl N ((1 + X) * S N))) (agree_refl N (1 - X)))
    refine agree_trans he5 ?_
    intro j _; congr 1; simp only [map_ofNat]; ring
  have hode : Agree (N - 1) (X * (1 - 6 * X + X ^ 2) * (S N).derivative + ((1 - 3 * X) * S N - (1 + X))) 0 := by
    have hm1 := agree_mul (agree_refl (N - 1) (X * (2 * X * S N - (1 - X)))) hlin
    have heL : X * (2 * X * S N - (1 - X)) * ((2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N)) =
        X * (2 * X * S N - (1 - X)) ^ 2 * (S N).derivative +
        X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)) := by ring
    rw [heL] at hm1
    have hL2 := agree_add (agree_mul (agree_mul (agree_refl (N - 1) X) (agree_mono (by omega : N - 1 ≤ N) hsq)) (agree_refl (N - 1) (S N).derivative)) hXprod
    exact agree_trans (agree_symm hL2) (by simpa using hm1)
  have hk_mem : k + 1 ≤ N - 1 := by dsimp [N]; omega
  have hS : ∀ j ≤ N, (S N).coeff j = (schroder j : ℚ) := by
    intro j hj
    unfold S
    rw [finsetSum_coeff, sum_eq_single j (fun m _ hm => by simp [Ne.symm hm])
      (fun hf => (hf (mem_range.mpr (by dsimp [N] at hj; omega))).elim)]
    simp
  have hd_S : ∀ j ≤ N - 1, (S N).derivative.coeff j = ((j : ℚ) + 1) * (schroder (j + 1) : ℚ) := by
    intro j hj
    rw [coeff_derivative, hS (j + 1) (by dsimp [N] at hj ⊢; omega)]
    ring
  have hode2 : Agree (N - 1)
      ((X - C 6 * X ^ 2 + X ^ 3) * (S N).derivative + (S N - C 3 * (X * S N) - 1 - X)) 0 := by
    refine agree_trans (agree_symm ?_) hode
    intro j _
    congr 1
    simp only [map_ofNat]
    ring
  have hc := hode2 (k + 1) hk_mem
  rw [coeff_zero, coeff_add, coeff_sub, coeff_sub, coeff_sub, add_mul, sub_mul,
    coeff_add, coeff_sub, coeff_X_mul, mul_assoc (C 6), coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_C_mul, coeff_X_mul, coeff_one, coeff_X] at hc
  have h1 : ¬ k + 1 = 0 := by omega
  have h2 : ¬ 1 = k + 1 := by omega
  have hle2 : 2 ≤ k + 1 := by omega
  simp only [h1, h2, hle2, ite_true, ite_false, sub_zero] at hc
  rw [show k + 1 - 2 = k - 1 by omega] at hc
  rw [hd_S k (by dsimp [N]; omega), hd_S (k - 1) (by dsimp [N]; omega)] at hc
  rw [hS (k + 1) (by dsimp [N]; omega), hS k (by dsimp [N]; omega)] at hc
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [show ¬ 3 ≤ (2 : ℕ) by omega, ite_false, add_zero] at hc
    have hQ : (3 : ℚ) * (schroder 2 : ℚ) = 9 * (schroder 1 : ℚ) := by
      simp at hc
      linarith
    have hN : 3 * schroder 2 = 9 * schroder 1 := by exact_mod_cast hQ
    simp [hN]
  · have hle3 : 3 ≤ k + 1 := by omega
    simp only [hle3, ite_true] at hc
    rw [show k + 1 - 3 = k - 2 by omega, hd_S (k - 2) (by dsimp [N]; omega)] at hc
    rw [show k - 2 + 1 = k - 1 by omega, show ((k - 2 : ℕ) : ℚ) + 1 = (k : ℚ) - 1 by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring] at hc
    have hk_sub : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hk_sub, show k - 1 + 1 = k by omega] at hc
    have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk]
      simp
    have hQ : ((k : ℚ) + 2) * (schroder (k + 1) : ℚ) + ((k - 1 : ℕ) : ℚ) * (schroder (k - 1) : ℚ) =
        (6 * (k : ℚ) + 3) * (schroder k : ℚ) := by
      rw [hk1_cast]
      linarith
    exact_mod_cast hQ

private lemma schroder_one : schroder 1 = 2 := by
  simp [schroder, catalan_eq_centralBinom_div]
  decide

def schPair : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | k + 1 =>
    let p := schPair k
    (p.2, ((6 * (k + 1) + 3) * p.2 - k * p.1) / (k + 3))

lemma schPair_eq : ∀ k : ℕ, schPair k = (schroder k, schroder (k + 1)) := by
  intro k
  induction k with
  | zero => simp [schPair, schroder_one, show schroder 0 = 1 by simp [schroder]]
  | succ k ih =>
    rw [schPair, ih]
    refine Prod.ext rfl ?_
    have hrec := schroder_rec (k + 1) (by omega)
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      show k + 1 - 1 = k by omega] at hrec
    have heq : (6 * (k + 1) + 3) * schroder (k + 1) - k * schroder k = (k + 3) * schroder (k + 2) := by
      omega
    rw [heq, Nat.mul_div_right _ (by omega)]


lemma nextPoly (p k : ℕ) : schroderPoly p (k+1) =
    C (schroder (k+1) : ZMod p) + X * schroderPoly p k := by
  unfold schroderPoly
  rw [sum_range_succ,Finset.mul_sum,Nat.sub_self,pow_zero,mul_one,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show k+1-i=k-i+1 by omega,pow_succ]
  ring

end SchroderCode

namespace Turn

open Polynomial

-- The stored digits are 16-bit words. For multiplication, spread them to
-- 64-bit words. Each entire product has value at 1 below 2^64, so there are
-- no carries. The check compares the coefficients modulo p, not the two
-- large integer values modulo p.
def W : ℕ := 65536
def B : ℕ := 18446744073709551616

noncomputable def words : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 0
  | k+1, z => C (z % W) + X * words k (z / W)

def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,z => z % W + B * spread k (z/W)

def same (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.beq (a % p) (b % p)
  | k+1, a, b =>
      Nat.beq ((a % B) % p) ((b % B) % p) && same p k (a/B) (b/B)

lemma spread_eval (k z : ℕ) : (words k z).eval B = spread k z := by
  induction k generalizing z with
  | zero => simp [words,spread]
  | succ k ih => simp [words,spread,ih]

lemma weight (k z : ℕ) : (words k z).eval 1 ≤ k*W := by
  induction k generalizing z with
  | zero => simp [words]
  | succ k ih =>
    simp only [words,eval_add,eval_C,eval_mul,eval_X,one_mul,Nat.succ_mul]
    have := Nat.mod_lt z (by decide : 0 < W)
    have := ih (z/W)
    omega

lemma length_le (k z : ℕ) : (words k z).natDegree ≤ k-1 := by
  induction k generalizing z with
  | zero => simp [words]
  | succ k ih =>
    cases k with
    | zero => simp [words]
    | succ k =>
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      have := ih (z/W)
      omega

lemma low (P : Polynomial ℕ) (h : P.eval 1 < B) :
    P.eval B % B = P.coeff 0 ∧ P.eval B / B = P.divX.eval B ∧ P.divX.eval 1 < B := by
  have e (r : ℕ) : P.eval r = P.coeff 0 + r*P.divX.eval r := by
    conv_lhs => rw [← X_mul_divX_add P]
    simp [add_comm]
  rw [e 1,one_mul] at h
  have hs : P.coeff 0 < B := by omega
  rw [e B, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0<B),
    Nat.mod_eq_of_lt hs,Nat.div_eq_of_lt hs,zero_add]
  exact ⟨rfl,rfl,by omega⟩

lemma same_cast (p a b : ℕ) (e : Nat.beq (a%p) (b%p) = true) :
    (a : ZMod p) = (b : ZMod p) := by
  have := congrArg (fun r : ℕ => (r : ZMod p)) (Nat.eq_of_beq_eq_true e)
  simpa only [ZMod.natCast_mod] using this

theorem compare_coeffs (p k : ℕ) (P Q : Polynomial ℕ)
    (dp : P.natDegree ≤ k) (dq : Q.natDegree ≤ k)
    (ep : P.eval 1 < B) (eq : Q.eval 1 < B)
    (h : same p k (P.eval B) (Q.eval B) = true) :
    P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p)) := by
  induction k generalizing P Q with
  | zero =>
    have a := eq_C_of_natDegree_le_zero dp
    have b := eq_C_of_natDegree_le_zero dq
    rw [a,b,eval_C,eval_C,same] at h
    rw [a,b,map_C,map_C]
    exact congrArg C (same_cast p _ _ h)
  | succ k ih =>
    obtain ⟨a,b,c⟩ := low P ep
    obtain ⟨d,e,f⟩ := low Q eq
    rw [same,Bool.and_eq_true,a,b,d,e] at h
    have u := ih P.divX Q.divX
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) c f h.2
    have v := same_cast p _ _ h.1
    conv_lhs => rw [← X_mul_divX_add P]
    conv_rhs => rw [← X_mul_divX_add Q]
    simp only [Polynomial.map_add, Polynomial.map_mul,map_X,map_C,Nat.coe_castRingHom,u,v]

noncomputable def rep (p k z : ℕ) : Polynomial (ZMod p) :=
  (words k z).map (Nat.castRingHom (ZMod p))

-- Read a left-to-right binary exponent. Each row gives a bit, a quotient,
-- and the new representative after a squaring and an optional shift.
abbrev Row := Bool × ℕ × ℕ

def test (d p f u : ℕ) (t : Row) : Bool :=
  let a := spread d u
  let b := spread (d+1) f
  let c := spread d t.2.1
  let r := spread d t.2.2
  same p (2*d+1) ((if t.1 then B else 1)*a*a) (b*c+r)

lemma test_sound (d p f u : ℕ) (t : Row) (bound : d ≤ 336)
    (h : test d p f u t = true) :
    (X : Polynomial (ZMod p))^(if t.1 then 1 else 0 : ℕ) * rep p d u * rep p d u =
      rep p (d+1) f * rep p d t.2.1 + rep p d t.2.2 := by
  let e : ℕ := if t.1 then 1 else 0
  have e1 : e ≤ 1 := by unfold e; split <;> decide
  let S : Polynomial ℕ := X^e * words d u * words d u
  let T := words (d+1) f * words d t.2.1 + words d t.2.2
  have ds : S.natDegree ≤ 2*d+1 := by
    have l := length_le d u
    have j : (X^e : Polynomial ℕ).natDegree ≤ 1 := by simpa using e1
    have v := natDegree_mul_le (p := (X^e : Polynomial ℕ)) (q := words d u)
    exact natDegree_mul_le.trans (by omega)
  have dt : T.natDegree ≤ 2*d+1 := by
    have a := length_le (d+1) f
    have b := length_le d t.2.1
    have c := length_le d t.2.2
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
  have ws : S.eval 1 < B := by
    simp only [S,eval_mul,eval_pow,eval_X,one_pow,one_mul]
    have h1 := (weight d u).trans (Nat.mul_le_mul_right W bound)
    exact (Nat.mul_le_mul h1 h1).trans_lt (by decide)
  have wt : T.eval 1 < B := by
    simp only [T,eval_add,eval_mul]
    have a := (weight (d+1) f).trans (Nat.mul_le_mul_right W (Nat.succ_le_succ bound))
    have b := (weight d t.2.1).trans (Nat.mul_le_mul_right W bound)
    have c := (weight d t.2.2).trans (Nat.mul_le_mul_right W bound)
    exact (Nat.add_le_add (Nat.mul_le_mul a b) c).trans_lt (by decide)
  have comp : same p (2*d+1) (S.eval B) (T.eval B) = true := by
    cases z : t.1 <;> simpa [test,S,T,e,z,spread_eval] using h
  have m := compare_coeffs p _ S T ds dt ws wt comp
  simpa only [S,T,e,rep,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_X] using m

def lastWord : ℕ → List Row → ℕ
  | u,[] => u
  | _,t::L => lastWord t.2.2 L

def exponent : ℕ → List Row → ℕ
  | i,[] => i
  | i,t::L => exponent (i+i+(if t.1 then 1 else 0)) L

def steps (d p f : ℕ) : ℕ → List Row → Bool
  | _,[] => true
  | u,t::L => test d p f u t && steps d p f t.2.2 L

lemma ladder (d p f : ℕ) (bound : d ≤ 336) (i u : ℕ) (L : List Row)
    (h : steps d p f u L = true)
    (e : rep p (d+1) f ∣ X^i - rep p d u) :
    rep p (d+1) f ∣ X^(exponent i L) - rep p d (lastWord u L) := by
  induction L generalizing i u with
  | nil => exact e
  | cons t L ih =>
    rw [steps,Bool.and_eq_true] at h
    rw [exponent,lastWord]
    apply ih _ _ h.2
    have a := test_sound d p f u t bound h.1
    let v : ℕ := if t.1 then 1 else 0
    obtain ⟨z,hz⟩ := e
    refine ⟨X^v*z*(X^i + rep p d u)+rep p d t.2.1, ?_⟩
    rw [pow_add,pow_add]
    unfold v
    linear_combination X^(if t.1 then 1 else 0 : ℕ) * (X^i + rep p d u) * hz + a

lemma words_zero (k : ℕ) : words k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih]

lemma first (d p : ℕ) (hd : 2 ≤ d) : rep p d W = X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2+k=k+1+1 by omega]
  simp [rep,words,words_zero,show W/W=1 by decide,show 1%W=1 by decide,show 1/W=0 by decide]

theorem exclude {d p f : ℕ} [Fact p.Prime] (hlo : 2 ≤ d)
    (hhi : d ≤ 336) (deg : (rep p (d+1) f).natDegree = d) (L : List Row)
    (checked : steps d p f W L = true ∧ exponent 1 L = p-1 ∧
      (lastWord W L % W) % p ≠ 1) :
    ¬ rep p (d+1) f ∣ (X ^ (p-1) - 1) := by
  intro bad
  have e := ladder d p f hhi 1 W L checked.1 (by rw [first d p hlo,pow_one,sub_self]; exact dvd_zero _)
  rw [checked.2.1] at e
  have q := dvd_sub bad e
  rw [sub_sub_sub_cancel_left] at q
  have ne : rep p d (lastWord W L) - 1 ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) (sub_eq_zero.mp he)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
    have e' : d=k+1 := by omega
    have c : (((lastWord W L % W : ℕ) : ZMod p)) = 1 := by
      rw [e'] at h0
      simpa [rep,words] using h0
    exact checked.2.2 (by
      have hd := congrArg ZMod.val c
      rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (Fact.out (p := p.Prime)).one_lt] at hd
      exact hd)
  have hn := natDegree_le_of_dvd q ne
  have ll := (natDegree_map_le (f := Nat.castRingHom (ZMod p))).trans (length_le d (lastWord W L))
  have ul := natDegree_sub_le (rep p d (lastWord W L)) 1
  rw [deg] at hn
  rw [natDegree_one] at ul
  unfold rep at hn ul
  omega

end Turn

namespace SchroderCode
open Polynomial Turn OMA.S_oeis_a006318

def encode (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (schPair (k+1)).1%p + W*encode p k

lemma encode_correct (p : ℕ) (pos : 0 < p) (hp : p ≤ W) (k : ℕ) :
    rep p (k+1) (encode p k) = schroderPoly p k := by
  induction k with
  | zero =>
    simp [rep,words,encode,schroderPoly,schroder,show 1%W=1 by decide]
  | succ k ih =>
    have h : (schPair (k+1)).1 % p < W := by
      exact (Nat.mod_lt _ pos).trans_le hp
    rw [encode,rep,words,Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide : 0<W),Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,
        zero_add,Polynomial.map_add,map_C,Polynomial.map_mul,map_X,schPair_eq,nextPoly,← ih]
    simp only [Nat.coe_castRingHom,ZMod.natCast_mod,rep]

lemma impossible (n p : ℕ) (hn : 3 ≤ n) (hl : n ≤ 337) (hp : p.Prime)
    (hs : p ≤ W) (L : List Row)
    (ok : steps (n-1) p (encode p (n-1)) W L = true ∧ exponent 1 L = p-1 ∧
        (lastWord W L % W) % p ≠ 1) :
    ¬ schroderPoly p (n-1) ∣ (X^(p-1) - 1 : Polynomial (ZMod p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have eq := encode_correct p hp.pos hs (n-1)
  have a := congrArg Polynomial.natDegree eq
  rw [sch_degree] at a
  rw [← eq]
  exact exclude (by omega) (by omega) a L ok

end SchroderCode

namespace SchroderCode

open OMA.S_oeis_a006318

-- As in @scsa007316's A113890 ECPP file, test one gcd against a
-- common multiple. Verify divisibility by each integer used in the test.
private def little : ℕ := 0x3d1f2c035c8f1736f93d040
private def bank : ℕ := 0x74098762958673e10b3222da2e2b0e12a5fc908558d741fc31697c1bd63109f4e9457a556528777ecb3ed6988aa7b6f74a7ffe673a08714f29d038ac3e0e48d12128b0b88cbc6748b1a503c4e4c23a81cb8adb77b3f0b8d42ecf5f5fc09d19263fdffd8bd556177c02523b58416f4f504fa036ad382d32e50782542301284baa4ed53d351b4e698572b28c7b89a485c2f6d78599c5b438bb126a5a8ed68af80ff5aa08575bcd7d3db3155b5f422305d146b8ea3fa66dacfc00

set_option maxRecDepth 26000 in
set_option maxHeartbeats 2500000 in
private lemma little_ok :
    ((List.range 64).all fun i => Nat.beq (little%(i+1)) 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4800000 in
private lemma bank_ok :
    ((List.range 1024).all fun i => Nat.beq (bank%(i+1)) 0) = true := by decide +kernel

private def sizeTest (n c m : ℕ) : Bool :=
  decide (1<n ∧ n ≤ c*c) && Nat.beq (n.gcd m) 1

private lemma size_ok {n c m : ℕ}
    (cover : ((List.range c).all fun i => Nat.beq (m%(i+1)) 0) = true)
    (accepted : sizeTest n c m = true) : n.Prime := by
  rw [sizeTest,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨pos,hi⟩,ok⟩ := accepted
  by_contra composite
  have b := Nat.minFac_sq_le_self (by omega : 0<n) composite
  have l : n.minFac ≤ c := by nlinarith
  have f := Nat.minFac_prime (by omega : n≠1)
  have fp := f.pos
  have good := List.all_eq_true.mp cover (n.minFac-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel f.pos] at good
  have one := Nat.dvd_gcd (Nat.minFac_dvd n)
    (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true good))
  rw [Nat.eq_of_beq_eq_true ok] at one
  exact f.not_dvd_one one

private def quick (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime else if n ≤ 4096 then sizeTest n 64 little
  else sizeTest n 1024 bank

private lemma quick_ok {n : ℕ} (h : quick n = true) : n.Prime := by
  unfold quick at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact size_ok little_ok h
  · exact size_ok bank_ok h


-- mesh is divisible by every candidate prime. No primality or completeness
-- of the list used to construct it is taken on trust.
private def mesh : ℕ := 0x150165cce181be65ed4b07f713a991a3f68b74c3a916c9447b68ee335d0e3faebbc7edb58e657584a564da88d485361ef49fb4fda1b050f5caa0152fe6c8ed4b927fe24e1725ca32bc3ef4e20e3bf1afa3146033f8204ae41837ae3eb42b39cfe959702735097dee216d6cab0d88530a4c1503a7eaa73e46368430a0d4e1888197f773414003a316ef821483f82298cb07d18267b783feb6114551469e8144956d49aa9d5eb85e9bbe6c986260920db17b9d40e80c52a776a246fc5dcfdabb29deeb2c90f860d209e75d312ca3db595779cf365e80d3bdb7b69c325de3baadd80d0de23976c149b725b3ef6aa8be6a848afeb36ca7c1f028d6b4babbb88f59984d37be445ab2fbb40516bffff36034178e64650c43ab1edab9b4c993c1036ff510e595ed33804dad934cceae77ad1aa99195a319a790e161f1b4ed806b1a9c89dda08082a485587181bee21cbe0c7deb93a6a4e49919214e15e560fe09f8bfebc71c3fd56f3b640c107d29c8b2e8e3f5286ced4fb21d45bf39b1f30aced6a392acf80e0cb6f1a69740674da8ea666412cd46b673cb8f84d6f585d0b1296a351d0691b7f1e4eaf3c4eeb34f800420b3dea0d8aaaede7ae7b4fe8bbf03cd575ee273373eb2d751ed4db15b62dc9a390c2cdcc4e325d331f2acb5e1d273eafa04b7f412b7e441b5225cbead62dd007a83e2a66623a72ea45170aee7ebe0fa96ce8348fa0ef8bd5dcaf4b13e710caf8b11c535ebc8b7d19bca677bc60e0ca3f6063b3d188621c77647ce342e50aaa42fdded9128fd1d4db5842119228f603daa386848d66e6b27cd9e7ac37523ea668010f29247e13042722e820dd0af461132b155ff703f8140a900ab5c0cef8bb997f91c61f5d95f70868d0b9d50d03b839717998e7ed73781b4b5bce630f35da4ee985872af0ea533516fba62ff8ad3d7077cca592eb62e9644e84e57f10529d8470da4091feb42b25a3a8690fb1518100960a508a3b2641f158bf295230ab7ebd4115a67e9cf4629e491647d7a88e2a7d1b26404ec8efbecd9a706e6778f5688724acaf97e96ae5047ee4f138f3915a3c3fb9440bd6f10777659c20e64b8f8a0df6b3179a65d590a226831c93e0c3ec4582efb1e731a4178626689b1de56f2711a4452e032fbc91632b4a1ec1cdca3bb3e0f6b6f6d0452addc0c927a45d6eb5c1c89225f529f85c5f98958a5cd873645b86f6ee202d05ab978c240594e57dc62261635fa3cfd9d73deb599511e10630a6d9972a04f7c2ad5203c5914b38f15e6ea7e900bb34f04dbe45e234a82bb65f12469803207e17635e169a3bbbe41bdea520447985913f7fdcba111a52b735397bc0bc23cc6c1e3b2c28a52be05f84cff621cb50056160784ad43531a0fbd0706190bcf44ba304db81109f54a8d92ab0cf48ae836eb8b2dae928e2abfac1a4e6b41387db7e8548cb6c2819ec0933c930102502ff799bb7e2fa5e4d6514ebfd72885c00de944603c2dadca661f78c1e20bf7864b8b49bffa5f34583202676d0a677a53d80784c357470ba3be6022ee5dad51b31a2a0503133d67e852a7913af0e04ae4ca83cb5394086e09b4491f12dbacd89059fda1b82f1bc0e20f6566d84fe6508a89a1b67e77f57c44e9af6e5d9595e9e7f71674bff5883638a28163ebaa71c77fddd90edf0b6fc07303b7cf696289c8838b6f7b428fb300ea0a8f1961e075057c9dbad277d6e042d9c02e80c1c62f889fd0d388ec01569f2f0a6fac409fe3c515d6d190fbbb3ca5d4a8a426156f75fbd5ee11ed6152108e092f73795a5df7b0b4c03962c2abd85a8b9d99bd30dbd9d05bbff219d832dbb2a364dbb95f0dd90f97e590bf6abb2d035bfac6b0069ce405ab0eee1ace5fcba3e3c02a87e857b78f537504b9070e9067353d63ca0d5661fea2143df0611cfb5a9719f17825514ff123e30d42122cf638c24eb1a1fbb3063c3544836c3406555f6744447ddd347dfcbad712aec2f6a64559787d7233493ed2fbc3304d7cf88a89962daca23e37d30193caacb2cd43eb941a049a2aa554ce8db82d34a3a4ee6399a3fb33f3567a56ac54fe11a35b107b8875b252f2eb6dd4bcfc36f6967255fa4a4aed352f468eeb595a8041b67314a4942543132298bcac15bfeec2e096a67b091c020a341dd84611390b613dd3638eb6c3b50cc1a31815e8d5a9561b44e261f818ca652991a924f633cd427997d8d8e069b9e3221ba3dfe41c4966a79c1ab076dcb41feea41c3dc740f9a8d4cbbcfce10a3537c3e1754d2ca4508b8436ed60ae1e4a4538dfd27c8f5950baa5fc4b1dd8ce34577fa261bb2207473d04e7278ad22872ba446646841aa814916baee2997fb4aeb7fa8947241a518a0441c97c05d72ba604aeef5bf4423cad33c61a1005ec3c64d1673784876d7effa2658ec8c6878e826bd3a384ddb0ca7cef3a13bd03a3c03036035fffaa9a182b01c66da2a6a4b3e7d70c89595c94a7e18c1c787a072b7ac90d33b15111705ad7e7d59729be783569213970439d7208d9f0ac1a571db1383eb450b7d9b3cfba88907ed135aca052502f178f6b7497c627105414be17b7d8f673ef6cbe44b2eb2dca71d15f7c699d4bca9c977593b86c8cc622285d179e2d4dc8139747505b086b26802e28cc30bca1f35cd2bc95de91ef959b0ef6d949d6026b0780e53fb86695c3093666333580b8a435bbdf89598e772ef0f562b5d2b7304b204411d0e15b3bd077df8a3ec91d85024be2f4db7f94c75ad5c4700cea72d1721c2bf84975cf02870c18cfac95f80b53d9c0ac99a14d67ba10f659d17817fa8801c1da32296d4cf3f3ad5c3b19b83c6b1281dbd15e9ed5d5518cca55636b6a44a8dffae4b7a049abb0345607a719069702adeeb0b7c4e582d30f7b7a4e1b4f9d8f5f9bc7d7dcb9ed8a65ef6c194c2ca44a308eaf4f520790e5fc0ae55bc3206feeccc3e582e8e28129cc0ce74e7c9e3c839e0985e5f7392e4b76b1bf40c4635e0655e57ac86ace3ca6376b77471daf49c4053f98ee9ddf043a4455556e5beda63476828e6ccb30161c2070f741e061976b7d9947d6c51c77dec0022e4576f392bb7da5d7469a9cb354042f776ec2f74da0c48e5347643829e32c4d0ed05ec1865d4a2109243b4b9d7fa4632bb36834feb4ac6ad98a73b47a8c69ea7895a4ba06deeef5e89c4b6b3ad31773d2263ca06ffb240fbe8686ba67b7e3379d1368d67b4da8f46657e77d5c8382445cfa3e6badb4ca6684a05c6bcc2c9d8bf2b83dd79a4d64285844c74cbefdf52b94c7d1cef60bd54186a08ca10f468869c5a03a3dfa10270380b938d3adda666678f3cbe84b8d22b0a3164f747e8a1cc31c63cf2ce45031d371f8ab6929fbc64997bc9b73bca5d8550b5fcd3ee9db6c6e33fdbe6a70244f739a481177f5b3bf8dad0c5f4463c3e41f263757f6379da84d277d30b30122854ede9788b425d2893f00561aabe1f7b607ee8535dda2ce862377328b986e0b33ff8357fa1d6a506de27372d2c7f3eee94d91eadc0b560290a537bfada4ab16cf70e6025917f8eeb15bdc7969bb5c840ac5faebc285de181324223ea0caca0f5cc0020c135194f42a66cb7858f13bb7bdfe3e01899071635991baa71becd9127d3b4c8d2f53a6e608a1abcf1e312895db7634269e994ef1207fcf815a5c598d87e510c33446a9ac6b9a4c8a8ed967c460031c73f8cac56d9281a2fdc11d2e2f666951fa140c609a2008efae9616bac1a6d1a8eb8575e4836251b363686abb9dfbcb1135ac07d1240ce9f05fd64f42e65f55079765d1d37e1ca54836b238f2d3c68cb43a40a7c1bee3dc97e9045cba8660eb7ca66b659fe6c2294cac4794c29e779e938a5a19a8fff169018bfed76ca73b18ffbaca3996cee95c08554dea66c7d14eca475d210dd2fb8a8557d8fb787d3415da42a8f962c00b1ab899818862a54e7b5bb41cfa5ecf3d90c2fed18c9aef00069ac2da45f331f4019b078626e057d7692a20f2532822ea0faf1b2048dcf0c30016bbfb0571b2eac42a873ed1301ea6cab9f69a84d6745e9ddf13fa82af457f811c85dd317775789b9e2a704badc5c3dda0062f1609fb2766fa50bd9bc57615f6318d1dfe797201dea37b0b31451a78b5fdee196cc868b457b4273164d5b49551ed12766976befebf2a658174cd1f822c0106887961334ee132abe7efa57f317bb2dde6de18e16652341c76bc8d6cc97f73de32ef5b73038a9b89f8e4e8da31397e239b4948ebdf7250989061b5ee3757498fbc8dc66866e95116e95be311605d1c8171a76232147614b7c3729739be4ab380e63e246549c6720eb6e909901a9a7c3530239a0fc3ca80ce51b3b1f37ebf493a1e8756df5bbd16a45aff3c277542a08ef8078954661db15e88a42cf6032c743dda76e9667b8b414ae523d85de406062b5e76970be17dfff2a7083854e5d3bf78692c023bf0ce94d760b3cd4bc8d20d1d86acd0ae9c0aee1d4aed659b8480be4dc0a844586e6ee511c43c51e826cef8894876bfd0263bb3b32e2518cf5b14881c353abadb48525b23e62b6245b905e6d9b9b4cc1ba13615d2e0999635acdf5070cc93369988990ecedef451fe9b491a4e936b1c6ea812fa839bc4b17967410a3e2ca649c76fff8b3588495eb5824ef4362d94eeb7679daf99e5203de881881d01cf817b04d9a137137453f14c4554cd5616799a0a9b49af6034d3da68400075e0234717f11f3e74bac7451addb6db519954559c5e0a8bbf35f71383edf77a174c0dbcfab5b7fc61c7cd711138fb8bc155579c41a266562c795abd6850bce022ccc989f06d2cd11996f05b4b5e3d84148ea6b75d31bba460dc4dc065a1742611be72ff6b5be3711ec7378298053e6f9b8a259bb4d92422ee30c46ac434b1455608156c8160ee597dd16ebec2661db69fcf6d6aa266c3138512ba98f73c6592938760640d0649fc27675c0fcd7656221cfc691c137186ad306caf6844a79d12d8f555d51cdf4aabc60d58a87061a0633c14954b66e97a9357faca6c51d306d261a623aa49122745b177549ebf9b7240c50f75ea9c966148c6f84158919952886808931a77d1165a5447523ef1f2c6c20e497ab7b886a1f38449e6dff4d9a36a306c5efeacb3d0dc771b8918dacff11082c273e509989c461b5bf24f36f6978d33a24550bbcce2a44202b379984e9f509ba0f0f1df63c794321213942c78fb1486902a83f71fe4964d2c6d81f1905205912694d7b1cc6af80f81130453f070c657e841eda2007caea4b930fc31d88e504d8cd74955d9f5bf3bd7d545bf7103679aa83b6044aafebfaf53c151c27bff77453130755e2f40d59a458f91760e0cd6b6e965658b98f5be45bd98ebacbd83314ca5b5f91445f56ebe056b6865253fdb4eed054fdf632781a5a598e1872991be6463462c4c31fa6120c6158b1404c5c812f9700b809dec4cc8eb883b83a517942d58c30184309967eb6782054d9e5b886374e8e283afe261583eb2ae3dd2f14da09676c59bb22546a57ce72db488a6b4b6e1be44788a25de34704223eb2647713ed80bfd0bb61173ef73ecfe8d40c4bf3e2134a9a798fc0534f898657073d1afdbd6e3e3fec2046994a7d3c6d2d48a569d092004a74e30251a59d7280e9001e07c724f32641348897affc3234e99b1f680f7d46ecf98058f00b79e2fe4ec8117267243010124c5e17bbd6587ca7857bd5228a7c73f2844adae9e9e35f82eb9f155efcf362520923bea67fd7b2034a3cc337edc906b379203a9715899490c6131fef7494251bf7d95d5045f9d2afa0b633cf4d984e7051b70ab112781e623a20c8e31e724b2d85642a70b8e7a5afd4f519a3e751f70a05ad9a10e8f67caca12b4c7025cf697305bd596350288f44c4827054d619c76a3092a707df9e7d62e1cc6e2d64991f0b79f713e1487d34f46b8aca2f7f95d096cc86553094b1369ba5647e97f63fe5cb6147846835802ef65e5d2282f6223b0869003123b7e34c5ee31eee17e332ffe4853c6d8224406db3e6b7bbaae28c0f17f80edeb6c04a6aa9664b2600fdd9d4fc923f2b602f2cd141123e90f322a408720ca346692305aaef90b2b787059fdf03e0d109b2653dc3a3dc2025205cc608d0956c3e7294e2963dd99ff1e95d93864ced22216dca06b541d9f47dcec0790d4df36fb8088705eefdb9748bc9ec4e1a9ee0e414160474146f513859d20dfbef7dfc97c71558ef045250d1ba668036727a9f300bb86a94782d573982ea63af40f7aa4b46285c92f3fecd3d1c71010d6e526edcc8e0178209eb02f1fa764d5055feb899c95ff247ac0fb0c0d62923849127d155c32fdbbf03c19d6fe8c7326df208c01f4076c25b364ca1ad5c9710301331ac85db1ed58b6d9d896925cc565f223671b72074b1b3e1eaa0350acb5b61eb1d39f4e0dc4b25790997c9bb89f046943403fff982e599d58a11eeff49fc00a0641f450acb67d3467100a02656b3e9f04f6fd6f06bdeb6e78f6336f8ccb99b7a4b4aa2236dc321d8fa10efc5f7369dff1e37f6ef5bc3f3b01c983931ea530dab7e59ecec91429ef655210950ee2d649599c35f3dba549ea5fdd6898d8357f638c310e41ade3163fc6dd33b979c4419ecff74bdcab8b706c6f763427b094547f27ce87a3539e2ec17b28e8ca4c1e430b78e47f523951554d4e6b77f0a64684a43402e5d856f0cb04daffd25b2f6130bb91e9c8d96237358107dbbecba7c4293fb313493e50948f1808580473d04885a082691d9ec3c7410da051fa44b3d63bf3901d0f1718c65eefb8e2e57d2bde8dae365dafc9fa8d93cec460b450db07bf183f3e9009f520514e12fbb680955317fd3dfe2e69b4de293f56429c939385e9141bb2aa13ae7d4f588e06edcc8c183956472cae2201de6805dbca0c7d5f646bba383eb7183e1870e4c4a86322bff6b756b8c8ae592878a6e917ede331a39035a6181eece76144779c6b8539d954b7aee00d8b48bb4933bcff8e52e7b807614a827056a8f92d1f66ed84878515b45f6bcd7963171264e0c308de964bb59c00959f5071dec5d3076359b86149d22359f163d3dc1b67038669361989496171c06623858d63f85e0b27d7c6809f7c6a6fcbb4966dc06bdf2e18945e46f1fe5e55a8f06005b1dd8ba5211a2e4a339d7c1d7cadefdd34ccc59413f475e60a6c92a1282fa46c8a52e9cb947363821cd10945e5022823715526c5cfc63cf27d8624a7a923845511c14fb63b1ee99156faeeb377eec648ae0a6d77a9ead5f48c620039a479238819b656d79438d5cd2c8126975c7aad642a45aacf7a0aa228aff339c4bb026c9fcebd3e162fe9a35f01eba6a0bcce15104729234138087d19f32a9e2958931610046d75549606cea0d0c08169875f8161a051e5c8c598edf2429dcb484c8c145641d9aab7c6696938f3f25eb7692450721aede3053669dc43fcb1ec9e626ea233fb669e46d09017016e07c6949a87d92bfe24f0b44a6d18fd2736ba8298bf71f707125e32fcbde020c1e20080ed322ab704f439f6eb12342ec3f341c92a0075751d01b80d57258acb83402ee3f0963da3d59fb92d0ad3f90caa442f9f51bf535fb19a33a78fd68045d3904aa87d19efb4bc161270f963f93189eba837310968d538593bb10cdc53ebdf367e786161765f14b2b809c8ff9308538af04fa2854407841830cdc5a9f4aecd11087e2feb262eda68e369b44303f91ee024a13aef2bd704c470499842b8f3c40558e49b44201a82a573cde295de52cb021144a95bd0c36fe9a028d87d6b16f91b4caa575b67f28fb978900c126d22757b3f6f4c6cdde86a7084d3afa7ab500dc981035135cd1133fb178533d14b89ec8ec874c5cdeddfef51e8507e83c3d00c26531caf3f91f67c50ccb35ec425adbce1be407bac517693217c5169a9ba80142c7d1592f8c3dbb38662b89ebaf14e0a8a489e40c2a653a922cd778173463cda3a28fda42aa98f304c1c8f256341000185c8b1944b12ebd4ce65812a0ccf913c276c7f2b800eb8786386ee7b4b3c599ab36d5b6706aa5cfae1af38373c29890f11220f9c6d16bdf842d4ed9729c66e09c94736716f85198de4110e8dd2f1d65c0a1375ae3461b59e813bf58ea51f60640df17106f0bd2e3c81a8f0deec3909b8c6a5eb0f57a649306a39ee17a478eb73a98dca26f04e478af9f48b162eb0bfa8b1f5bcc8cbd83af89f6bb4e07637676a14d558849f846312de070dc883cdca8e3cbaafa5b7cf1a2fb365c79dedb23dc8e67dbc4e7607a10bf5d8490e6177292864ca86352560250272afd9056901b812925732e2262b14e121367e1ad9fc7d63c23c281716f2c3ce7efdc53d9374948db0f2f06205afb09e9775dcac8caef7e92c7aeb81be901bba58431d11ad86bc8af9f6e37f47b2632ba7da6beb439281f073b0699f8648e774a1b190cd9d445c71713090990710cf7a2f04e909c219e18321f37b5c9ef40c9e17efa10cd3eec8582c6e5864e40c92c856e44aeaa79a1c4a941c4f96eb0e4bab6d5871a577ff28e815406677400310b2313beb6df682aa2b6c3e602be5835e3159f3b413faec5aa34c271684f96602af3827bb6c2d7c27d7db453ce98d84431e85d50ae37eb7dd67fca96f01a38ff0c22a1d35577396736dae23ed44c3a492563350fa65feb42a5a260e14e54265e256aa991dd12401414828e4a8b79982417c7c8cc718da710453c1a57f9d2eb263b05051cfd7a8a44cf37e2e19426c4ad294d54f36189e4393d97b2be0209b46823851fdd96853ecd6d82cde3bb47308e00d0964b7fc286cd5c530057fc1c43c6a80798adafa5a4c98a02a3e9dc2f1784db6c64897be81e94fab04be31328ae30322cf0b770825c68feafe5f94390272fa25998b09f3240b9d84247c11764cd5cebf57c1d1a44cd51de9baa31629c0328e817e3214d8b2268ee6210b0ed2c42bb0ecd1d19418c3dafbb2cbacb64440a4bc2e666fc594b9d7171c20e8230f936c05654a45f532f1d0d90d0237435f8a6800dde96d3c69248091fc3ae42689878ef23cbc3791843389704790da5b1c6de18fed4370dd1c0b2fc1a4b7b2871cf3606b6be873048ab4b8cc4236e11c794d4c2117d96f0f0bf5888c24137f88938d643965d4834df0a577908094c357560a36e1167612d8694a2a41bf0f21848a5c045c6bc7d8bc34d262c1c6d44c18c9472b6add4b824af4bf88bd48fb6546f03a31edd573d27316e3e987dd6e5c7dc82eea77defb51e7acd53fb92275ffd050241fd819212330a347929d08f23594f465f1f1af97be552ed6febac4ada3bcfc40b8c4fec9c53ca174461e993ccf500a4e5726a8ce868e3db60ca1266d6de0df15c775d1ce07f8df047da3d6e11ba767cfe62580ed3a6a3fda2720d1533b9179885554c2f82ddc37e014daaceb7d6bab3cfb5de0b9b9692dc4f871560f8cd8a799b60c2f80d93d7b8e2a58e596977b18bbb4413eaf74b2c1897557bb89820c554e2988ee2bb8b9301f90133072176351cac18b7905e36e10f23e4956bd977609429b7ea761a77d5cb27c2117dcfd92123bd9c197e40c0fbfe835d7c49a1e7638cdbf127763bc45c8bfa4d93b45b913c3cdf794cd3ef5ef19c3e8bcdfa29a1f014fbceb72d2b65bf21674438534a62b390096e0a8cf28c528f57e3e92a611d7a6217e19667f19f85012d294e823fd8ec0cbf723a3798a903e3a30265b13df82aaf91155d2ad7b843ef8033b34a27be52a782a866f2d8b7eebc7260da2ed56975a959ab03f533f50d939dba5145cb6cb9335ead65b40d2e522c8b89ef3b51c95aba607b544fd1575d77f60b288e3006199d190dd57a6e2be2227a17785fc91a2bd25f177abdb04284633339b40853e4d05914483b510e98cc4890445a318b75971dccfac541ff1066256667d2e79f6bc1d7a66c6f3328ec171bf2254e811b54b2640e671dcc1fc5adb54395fa87bee3404106113fde9dd8a5dc746d856b39bcf02603a75e191ed1764d4faf3cad27597a300de68f432c829ed1677126164be888d101cbbbe92cb07eaec3139fa241d95cec49789e14ce43c02fdf01c742276799ae2cf96b7c909442ab676099b9f98898ee12a17c34caa0eaf4b38e9a1391b13ce1b8f2c2fa2c055f4a5a88a155125aa50715e760fcc1691531e88754173f6c59e7f1635ab6bd21399a7d54dc8f670db57f8786182239a01caba053dab0fd900ae7c1109c721cfa1ff695e1f0c95e4cc9a78b962dc48819e1415046bb7ae82478584a50791b201fd6b0d681c09328b13c281f9ea781ca19edcbc16f6e4e483300873f195d1405bbf3cc98b32832c87fe73f7d10ee6977501d5e054e5e7daf1912ad0bb3d49b7e4be061eabf7014d0788fad4243f9ebd09b12149b194026d49abbc24b5e6475f108bee8fcd1514180c839e265c4915c5d8813b76bd549196c57765002d1897022db6e60cfec598b16e47cbeb428970f6529d5c599a16e6acc57e40db2c3f869e88084ef509c79a5724d07c2092f3568acfc5d681f54d79b387c2e564b62a821ce73f148abfb9445d0f96441db7e3215955041a4ee165ccab294aaa59c95bddbde76ac421430ce05e73cc404674ceadf02aebddab0539f4a3acb90e9b9f4980b0f36fbb4557683bb0a69abc61b9cee0bccf79708482442874896afea53d2823c898b2a7e2d6d297a97322af62f256973c7355cfcc3e324d2a598f4a1753327e8d0c9785057a921b34575c86bb22ca4829b5e557d7d1f53e84640d2c0521e90ca0037f10a256c1e85d40fd2bf44f49d03bfe4692f7a5b9a123c8d437a427a750cd1924d69a54074105d03a62535595344473d7d794def479e4e6dd7463e19261b0710c90f583c5e0dabf2fc05ab755f0fb66dc7ac4f9769c2297f77eccb602a62923b9c406dab798cab1e332547c44091ae271b01d9cf53e691394a60b6953158597e0ce9eb923b79a404616a290e11646ecb4ada53a0d449a240e97dbbaa1aab868f5a13c37ed5299056e984c3bace3a39c17edbdb58bb1428c0c79bccdd12d22cc7a346392f66ae0cf9a03e20a12fe24bcdb92d74c015c5ff92ab30e9d1566f0b730f2d3fc349304550eb221c7cffba4697a19a957732c6cd22820dbfb8d7fa8256883897372a3c1f8e86b3d2012a1cd4aa27e8600d7cdf84a8143aad791501765ed889b838a190c3d1e213236851eb3072cef5a3bb27dccd2c21979a758e38ea0709269a0ab580518fcc5edb68a97d37909ef0cc2e55f3293c50d39e4a652cd5edd94af284e340651a43f653846beb3ab8d2fb932d8b247528431b123d9832180d5d24e6aac8e45cd6873e37eb8163e486e8e92fcdb83a7415e2d3d1c503000d5983c7ef0d9d58785de5690caba8a595c9cdbc5ec0a46927b5507a8ea011f8155116e902250e6da4ec0f81de37b30be9f9ca50e1992be40ebd60080fc4fb865b8192d711da58c3deed0217c0348c8ccf97e356d42d370e1773cd72ebdc368ab87004b26bd0c36f63b5192a7fb8d78c48c635244a44de37371651b120d30cd8619de0d539ed423305fcd95720f48c7892458f14d927b8ec54eac4df672c1f95a58ea05cd59f152e093507621458f554ea5499bfa45422182e62ec3c1595b18afc172a8fe2cc80528f6c4b5ceb24e1cf9cbe3526c80ab336c64507dfe26512c1411ed963018bc2ed9ae19080039d811089f1ee37203e7c570c7f406d526749383cf75c5d0acf2f6438cd7f670d4b4f7bc9b6701f264b6370d41800dac59743e3e758f8b4c7d2d0d6ed5f2b53586d3384e2f9091472d39169a1610afd31727b629569b90201da2579c99e7900d94b4b6e5220f6d874e76fcd642bb2bdc632f5439886c80b48227b18111cdac0d0f5617f2d8508fe8518710cd9d3d9932f1c3cb5cc811b270fb60c30aafb0e25636830fb44327b06df95020627159cde5dc9250fb2d989ef17117124dff7bc89ee3839d38145843624ed5db712aed9636b11a2e8d56c6e174e21a56ce2a2ac29b691b1c60879a9615451b172cb1d3c961a5f5b7cf744aeb41687b005d1bec587edbaf51ac9159bfeaa28baae19f673c998c9bd47dd7bd54b88724f83b8a2a9bd5c38162add1ed10de6b5de94962fd1506528157baf11d9c59ca96b89348fc45878063c803956b3fdd92057bb69b55d1e82db27fdf88a12c05c84193b52252ecae8817dea5d14ae6123b6023b53aaeb4be87443ac5ea4547700c4217e503ab60ba4b13a70e819ef43af2a346986ba2aa58db0deced21abc1050726bcd009accb5337d8a3dfee1c6b5f17b3093c2667e403b44385d9e860a84fdf1ade66275f3c5960b66ce4c5330d2eea83595cd6362be1ba7c56c2a6121946673c83cdf2e35cbc8552d0287e62498f3391e95424100f2d2b891fa931e113c9edfd5fe7012833325a271d52d0d18cec6bee58277637ac6e7ae3434f644844210837c53094192774c6afc135004f72ac3f22fb083e1ac3b40c288c7420b2784eb3c4cd5a9b8bf52d3ed90a4e19628d40236e0c16b30498614852f58be7f95805be89dfecc138312690d615468e8a5b9c59d9dcf87465f89f56287f054d0eccb38217a602afb28e1e27bdc9639c1583d26ee631de7282c1302131f79368d59cee72196a2307c44237dc1b90698b86c19be1fbdd80a354564bc6aeefa844011dadab69db0e642ce1784e97957b1362fb11cb308d232d84577b9d369c2d8f2f91110c275f26efc94cddfb92e9f28325971f60e30ac30168707d6fc4dc03df054cb32a99179092ddaffb8447d932daabfd09beed0951e53c09c2832d2e778634896da521de55498d4e38a32ba99876f958c5c08776e401e4ea5c35225f40c3991c75216b4734c3dd856f846d3c8e08c2b2776febe0ca7352fca40a84e0d579595b936dda6bad8c0f1a2d322e45e6159b6cbd0630d0725412821ebe3079c050bbfecf82670c518d7667d1e8dd08f08bd3111fdba89428bc0e77c15ae894bbc48e227ddee3a33779731a4e2d4a0f1d9c513b9c79c8986e70961eeb75787eba2b9fc2df4f24a3dcad67acf01142aecab75f96ecec5379a9815c4b5ca6fedb767858b35753535333ce7d644a26f29e26a0e2d146f033089480edaf99e0e25474f5f3973ab1e6ac044952ecb64f76523772e6f0f1bbc5f4eb37a5c84d85b1a89de2bf0252e10f9f186d33c73da0677778b93e36376c2621cf4826f55697d31e8f208a9d4ee01a71869f6647d2bd3776a906c87cdd49fa5373a310fd25a7539a5170143c647b641def4e0210aeeef5a4a751b4ddcdb0f886b6bd251415c11412d7ffd2a651d40e7ab1ee15c896946eadc2e11d83ce109fb355a79a31aea7f2b57e663bb7a0007d02e750f8f07185f85f883c3f5ac0edd2d8206fe557c465ac6d3ccb3fd6f5b594988e527c17c49796f6631c9ceee8d7840802016498406e3ef3ac839349344558c5bcdaab1646cfd3ac3788080898fa7cb419930702ab227841fb83a4101e736423d7f141b89b6276e4c2098980dd3265f019f065190958ffa03b5cd19177a26ed74bbd9407d7d876591c2f5be55731142da8452d9a56fa887f9ddd139c551f6c4f20986cb2a6acd26812a94cf5f2c7025226149624c7c54b31d91cb3a20b67717a8cfbb7cce7be61096786dc0cdf22fe9b139082f74b186dce92ec0acb31e448565b238a181438184f159d4d60bb9dd23ea6413ff83fca5f9cbcf061c639e7b37fcb84b288288657781510cbd038e83ff478baf996e7a10fff8cd98b8b7788a05cdb2ed247cc62a406f0cb625ce6cc5a0766b5100d84bfed8f80e7da410999ebcd9fb4546369f26345a16a2dd415e46a3bf08392d15085f5e1458e371c2aab32624edbb9ed7ef5f0c550c19df889932efd9f79a51537a09890ce5c3a6381f372c6f1b3371443bb5307ac6e20c04a411a97e6ad3832875bb098c9560baf945bf444174e8ca549d98c3df2f0ab627ae218c79842099e236b67a48a29a970d32c7a83ea14800334b48d5142b798a586a483db1861385d9ab9f6c40a37d638f57b202540634a8b2fb34fc6dc4db26806f9ffa47dfad790b6c84bc30574085be4d156b4c3a927c01ad6035ab761369cb270256029336e1271a87629679c6fea4f8878c91b826e7cc89e441ce9fdeaf0971a3367f0e2091d18063c36f9803d49fdd95df8d83d6608bc7c9325f7158105ea083c6f559f59dfc19956fa19c0fe99c93d20667519627a94d3781a59580ab583e44a4caa9520545b3e759c630c013692bfe0cfc49d4708ea949739263c48a0d82288627399244de54ddd7741e06ceae9ebcc81385c0883c229e6a9aa84502babaf98b1903190b70195b538291500385a73cab38e12f6f8fc286ac2ed44601fe91bdfa0fdb154debe374adb42c8f4016e567422f520055e09ac7ebaeceab1dd7b0c12a57211fddb57c93f8232db503dd06c2a1457478807040eeb754490ebc30624a2d3a84fbd959cbabf3588f6e7d9d300e45f5f1e72bae83784f26868362862f9d2562a0bfc59195de92f857129574c66de9bb04041d87871152371148d16f9c34c51f663ae2663d6ab1455686ace8a76c91f756a581b34b5e1489bec82b16ae6646181ccd75915e6079d8561c3925bff7dace161e0ced26e674f92fce79dcff227b96bb661847a9741baf184affce79c94ee33516110655c5295c2f146f5f9fd311e355c4fdee9f7b418c06217044f24f754d759e884a357ab86ebaf8c6095824d095afa925de4aba13ca346971a97504c6c3e33b031a22aec77ea6405bc6e6917ad5e6562a9fd8f2f238f6b557a3ec4840f8671ed109abb31c7d195538f59b4454def89c2aa162c459335e3f860ab0bc69a60bd52746ecddf5c20499e17573852aa58f5fe5dbf49ddbacd22bee5a68f68f94be0d76b8ac1e66138d2699e2e02cbb348c5f0348b2aae981c74fe47b82b56d354906d480d1271aab7299fa135349d808002f4f3b3d3250b0b2ff88d97467e34b85a7e6a4cf94cd8adb28bfbed88663a71cb61480a890626bf1fc5a5f4357faca53dbf6936b3f932631a23fc636a82312826ce14f97fe016fa6d475a0b492bec7f4a893680ea63c697e7a016637c32dd2d918011455cec952a18a1a2fb6f3586911e20c91cf60ff3bdeda5e4bf59218b32dd226f3cec6e0a383eefdee59bac6d543b57d31f0aa964cdba4321d5dc915af353c6622624f57f96ee21f4f0c4de1f8a37962fed319dcbaf73dd1b11ae049a4d19e0dac3319758123ef0827c9338c06e22847ab0899a38b5dc6c4da2c4e92b987b5d6b316fbab54e3aabe65a8705e894587da4b8c07de5bdf96f47da70e571a506c1ed1e8487d7192b16c37d709a244eee155354817d84dacb1272b690ad47f955d05833bdc8fa3dfb81304a7001af4daab04d275d5c4916a0ea59db799dcb2f4f52526a2ccf7c1b37c28d28ea686078b8be9dff3772820ed5990dce2b76a0c97d195107ddd7ed794135d5c454b9be18e6877211b65b63a0a2783c65cd295d0436e922bb0e0ae89bff75e39745de97db9390c503290beba24ceb77f1d538bdf38482b96976b01c454964541e6d356c18b1a1210f124aa2f559c1d4b5fecf50c8421fcd3b35f200171486117b64e63c7f1ede20f208b66f17ebf82bef6c0d724f52d12126471f49ba5c4066ca7554b1e8f3d79a7e86e4b3900e878a84e9a120ed743f7a54c8ce3ff8f7d0eb0fbeab95f83b3500ea6e22f2e23387e6126e4f47fd31fe16c587d901945fad5b4a8de97bec8b0a87177f9b66b12875f1ad3e9ba673721e9bf4465f626a576f1479b25b43661759d3485f1a5c674924fed366186ffd351b4580cd003405f8dab1f212f1adb87e928c160af7e8a1ff5738fea105f4872640fea726b4b13408fcf6cbf1e78306eb2dada8876128b7185575dcdd6a17164154ecf7a8a7dde27783ab7afa8770fff4066ffa39081fcfb6a1745a04c3c326c56898c3c759a5dcc2449251982dc979c89bcf15961787519cd7ba76dd5890e1b2b085e3f561b86d30c2fb8f491b31937c8280445ddb44ad6b299cfbc079b99eb47dcda72f9b4dece9fe21d3a556191e27fe7628649568b56809bd89538917de950659aaae3c043280d31b90d115e2495a0ba206353ec4b76a626f0648bdad910318e1a8ada053b5bc3fdf62175d431b3d6e61f5b9bdad63fd1cb046791abb4361c39ec35b717e73c94d991d5f0fe10335b88af0ea01dd8c3fab0b848461cc7dc9495f976b578201362d5fe6570beaa0f524ceb145694b4f3a4e190efe8234c0c1c32616805b9e24ff068405af91144740897b64f0b7566735bd429e13bef3f9aed9fe987e7384efd4278ebd97ffd4ea6cffb60412ee37174a5b31ab74627447db6da02d2858881115661898619b2f75b92875588ad07779f2fc45fee780fc328b748003b0ebfd80e8bffa71c2243ff969a373f4e05e3752cf4689f7e31fe679f1f7a1c60909b825c89d57f1267ee58a2b71c1b27a32764ca76961465ce042bffb8edc878aebe89624448dca403837a0ea611feb42de2df112881185420d5dbb6f60625f0125cd5a9b98ae9138647d40df09aa36c33c06c6e0a574fa2ade9d65025689b4e2e0d469f586d0cfcbbc76e70ae3c1684df7ca3a1f6b3845db3a24b7b08f06835f0267e44b1c5ff91ea2ae88c6a69e2dec8a9c658bc785b2d3e5d22d38526d2f76c3268c6438d21b7ac7356fa9a4afb952b49803fa37eadafba3e7d80f20b628d2a63963561e1b8252f91528a0f35c706cb941d8063e7a3e27e3179e3473b81e07ef369c85602903c44a0182ea27fa28b3f6871e3d238936ebd308520ccce560da3783e38e4bb23c76c78bb9814771db42e490e5d7b3aa4b27cb0fce665c50f3fcec89f3c98ba28835bdff52572006e62a25ce361b1fd1c1e1487d620288ff7fd6dd58cdf6223e935047875ff1dc88f8c504a04aa62964d1a8569723f657ada549573b91f3df6902159eed9740aa30d9c1f9f95e379bddcf933424ee66416c7911e2d1583da50b2ea3d321e51aa2dc267bb3bcbab15fd415a6506f014c95a37fa76e12a1b51064b912050fe63b33f54b54278f7fe83af7ba0489c4a4f50ee6cac2d436798a4a339b4d40b09b1f2cb53c1fe0e6d773992bdf5593d1150c05ad09fd838616537788feea7f84f2c2674f962463efa89732a09c6e6c2d35a8554c955afb002f61db8e0bdc01d4e7cdec9a3df2642195e798d52bc0e2507de1eaacc09ce5091852a04fe32664c38c1fa55c31fceb232c7cf7e54e99300456f7303cc935370225200a4d48fa508c729ea30a49f823c2945d629f5cc22f23d8c5de6d229318977abfe8aaeaecb3da079296a687cd0bbb5a4ca8d49cb35ededfe1ab4b7b598eeea97ef67d4d8d334b3e9737f0c470629c6eb1aaadf10620d15084e0d4f79c5c87bab716aef04077b067383b8b7cb4d82372d8d5c3ecd33847dce3f59b604879ede3c8946174639e2882a38885f90b250b14d097fa4a937f78f3ac9fe1e7442ee653fc7c61022a02a9abd0f6bd29808f1028a06a626914930309bb98e7c67e9fec7ccf4dd051fcca7175af8dc3698da0b3e48898b4a0a1fef8653798ee0a124b222657ac4c5f354cceb95481006d53b9fc432e64878ce5345bac6d9121635167ea43a1bd9efd81363750c24c1b82c17845a7696955853572c364756db178791981defabe95f1fa6957c6f372e5e0320b789321d9a373476535ed08b3a298726277c9722ea7abbdfd8129e01ca2fdd15227c3c28501ffe6b9e22334d3580f3d85931ca8df43215f0e53e1bef951f527caefb91a49f38fb86affce88a7365f77961377ae18e176687ffe3ad1dc3483c1e1adef8e7f7c6034dbd1f1db428a74102d9753594e59ad50f6f3dff85f0af4c50e361e4f15c85eeeaabb86056c8621fc42d80056aa0bd18fcd3deeececbdb55d990b3df859d7f0a3b6f8cae6f7396572079a0f7d37ff0fe08fcb27a6a7a3b0a0a35db951be0b788a69b775ea24d96b7039ca0edb8d41895aec4c7c56d1a4c39b7ba9cdf2c8e15f49bb3f937877e7fad101ede42aaaa3513872f2fc10fd43c9ca5b6b6f1ef475675240a8288c883a239cdced3e5830c293a4ac02440a0968dc1a3ff0d4162a39cceca7aae4db16e12ea9dbf3f8e385f0e2e612228bafb305d083d1e3bd782ad9a5ccb8613adbb431a738dd4aba0f0bc70cc00f25616bbb07345d8ec7992fc9c959455ade0b6f79d53c67b8535915839f6d88b297981b186de2e1602a09b70e1a10efc0200d6dfc1a9fbbbbb934bc4f2192f2777e89a0204a62e2d6a3a2d6ed5bb46c7a7cdc3e15dc7ce0006cdcd93eae8c163739f1f8772bf7e1d1e8fb5bbda601e90405940d1c260995faa3d6d60f50a700f14ebf23f87da41a04d3ea2c9229eea73be74623395ac7707d2eaebb6d9522acb73c0c4bc75849ff6da883101addd43094f720c470955e6bc2a2b022fb789cfb6ea045b10965090eda4f76085e70ecb90197665f57a8ae74663f236f2fc6c1303fcbeea84879eb4d5fb87e6a3aadf9c27b18bc52793720b0d955ffbf41d6952792c99c4af9c2cd78b15fbc04cdde2e9902d20af4bfdea744845283671bf66efdb50bdbddfe59f7d888eb3a2212e951712970203d5ccce12af8cdb19b21b2e59d597ef3775f401aa1d6d22692ceb8daec9f5dc0369608fa0326db7a2ff20b5ed9597b9c93575814cd95da720a611e20ef8a6322a362894de0b9e522a5a4382703957a91edeacd0ca8a7d3ff6e3ff55ac42e172693e116ae49d4d014522e8dcb55b04388297208a8c20a4a70ab9e298d26560d5f95a471ff2751fca9a51bcfeef9a13527a90499ce9b9f4b1b577ce2980086d99720089718f87d616a3fbcbca57fc7387f7ee38d500195eac25e2bb79fe1625e3a2cb3ce9aaa6dff3350eeb89a2dc7d9eaa1787a32f214ee19c854c4b2da6488d299ef01e1c2c224f12bc3112d80ea5724907a22572de80d5c0f5ef496935c7bb0ccefb70947a37c99b57bfe65b2afb395d0e6cb33ee6cd7c7c03021580e0e6ee8d698d7f617b9ef81389ce4bef01a799c6a29e947473687b20ca3a76996da52690c4788d34d0f85b25392d684211e2501c524011a99a752bd518d489771096b6b5845d1f6e9b90b6f0a5be67f1c2abf69e45738c2e2eb69df62347f329038b1658637e98d89408c7f3b97d2233cc4504b379f4dfbc01efb31fb85c61a07e9448271d7a9d2621edd77e60ce21f330e5ed14f0a72e92caa1d4f375baddbf1af4d212d76af824e26d8812fae3a6fbc15bfc5a65822b584edcf53e339ba660e55874996943b2b8df2b344c138bee321f8f0d4d192020dc4b87b5c836b91b40c0c7c6015e06f2ef6a70446d3e24626d66954a85ebdc66c2ca60cd11652bbff3d0b997ba75fdf6836bd539890d78efab4e8954c9ba2b5b67adebe46b0e6fb2cfe0682031a130e0976613278be32f805062afe6e085e89c58de10ee143b902758e89fe93119b4568d2cf42fc041f940887e4867cfbbb28615358fcfc854157a3db53e74cde5d703f13510137ed9b3a98c9c04ecd76032d8daf0cf11a9962a8182641c7fa256e522bea7d5870331c19e39ba36b8676f3e34ec5ee90367eed2dfdf218a2534bd11ce0ee221982918f4387bcc59017ca61e18490ac203e767938ce13e6be7f604962163e2491e54fa57a2fa9654578cfe765cd5d5b2c80f4e3bc284f6bab0e4f62dbf8734d80cf236eb4223fb6aa98a717dfd782f244e04e88f9b52bb9cc97e5378e592cecd8fa5a6b932cc47438f408e69b71edd0631c54786871c2ee4e30b41253934ddb000916ed7f2c50d31623d0eb645ebc5fc198d842f8e7926167883735dfa501f14d4fe8bc0c1a30ccd63b0b272b6f56a0a79a323efb42cb449a51933c71d0b10d085b2be280ff53aa55cb3ee155f676279f90e0efc67aa377ba93495887bf2ca9e5e49cebe6a775bb42025e50fc7c42a8eff62ec0d186846c3b499bf7b90db85544502aaabe590cee8e2473f53fdf76d4575226fae2b6b706a4cf387fbe4663511b234d4b6e6ee824e323135f669d4459b222561e77297aff9c9e8f03c99f8307285b84e67ac5809f38c74cc66abf7b3c6f64efca3d24e258b32f1cdeb1e81236b4a19d4b9d41481ea4a9972b2a709a18b573fe80d86b260b6ef47b5b45bf97fd677a67e3020c52120ce3045fd017339f9400d5aea6a73e61f5526f11c8c7c57aa1028095a4183f4335a9caf01103faa8a4990d5e699fd763b837c0ce87dd62f82f8615a425c8daef19f1e9c1d59a2989d5aaf91c28eabb381f4ba27016540ed966836500323b69b6d13d15b7fdf7d078776bf3c542fa5effb6862fecf3c13120e42ec5c636070d346cb4ff5e3799cb646dccfdb92b1ceac0d4d825707143e7f0f676fcf24a5b715795a849c9238050359e6ab90b1f5ddaa47269e86d9ee3f9f04146e86268bc525e6263fe941490877a91be1adeff9911fce9c296fe24d51754203e7959694c9c42bdafee79245d306005c154555bda0635fcf75e686954d7d88f375fd58892bdccf5b26c774bb6d92e2165575520daee314b26e2d828daf98f8e2e4d80450f2d217c23523173f6122130502fd3246f86ee340dfd834c2299f34943f4f755eee327392b1718776ca24d6f4067679036a3a97980576739af8510f6ae96695ca64cd584e5a6e5f4168341167bfb483279aafa08d3bba54172e62af0d5a7ebc7dc8e0a4b5ed36c28d758e7e044c94f4a454bb1f29e0e6ed4e16539fdc7b10058f04891ceb7902fe62781bec96a838ec7dac9b8278f9203f414dec2d18893d461057f53114d8df304fe20d331d8b33fce051596504f1b190809839eb169f9abc41872f069e92e011e005efa8ca5211db5ece3e4990eeeb1682b1267084f7d6ec279ea26ebd80f30f7e037532c7063941b88b159a8f6cd0a777ca250368a61df50ae97e12bc7263c974a516c45306ae1d0a151dddd5922dc4e8ed86ccb0d9cb4b9104b5def46394eec768f467404ed760173f9dca56decd979d359e46b075300d93252ef5f4bbe40ee04637e5de17d96571c861fffa8656fdc51dfb65ef0941df5cb39172312157249113d42182b706ab35523326bff3ac9859ea302520e43da9a1dba3bdf69dad6aec131e7a1e0487fc59e481b537d1f2c16f5080f254a4995e7c7f377310c2fdbb7bb98ad118d34cbdf6dccac530f3a7753146634923e6aa2bb44ada07d534d268cad8bba14ade1bf295485d43788b0ae468fe90ddfeba8d6c23baec0863d0e12683208340f5d37f2d77ea7b94069ba1b29f0d2d9ec8a03cae37e98b15d76c36a098222a2575cae56a311ac156d3310718643785963737cae519078e579e12657850e1d02b8f2420bb39cac228ae351163af5597aeb188bf68acb2d6153c1684cac5fbf92055c9f6ab2a7930e89561a04f0ceda56628b6dee926e3ce8f2130acace87abc44d8c9baa7dcec28e9c1689a2422b5263b802b8d3812faf38dfe8640e3d3976027c7812f98ece874bbf858d490b975ad72f6a6150f56b3e22e2911dc5c7724af051db36b9e53e873ee0434a04299e5237000361e92013b9233c50d264d58901591591c9eab773b02d655612892ba483590660bbe1dd744916a80f0c29b58d9d1bd69a6ea86740167054cb2609f736127d3319a4eec22f94c39266287ea26c014040876f02c242293e5e13315c6ee8ac25b94ffc55ed127f8f50d604279cf04f63b22b8ee7d9651767534aa90601119273c71b8bd9a7b6ef79a33225b907b4c751213a9308af1416bcb499fb09fde845f315af7a57be681748713b44e37d7c14232cb22bc150cdc44025dc1661ff154fe1bb67c07db07e89b636814ee926666c46f92bab6236856fc46b6f819420d6ed7733914568bce254efe1762a3e2e7402d9bea3b0714197fa7925f62b19d37b8645d93aaa8d8532c6a92db6106723d4100ce228539877ac37037f8dd4d2d3566b01f804dbc1b2247f1cb2eaf802f0aeeedd0ecbf86bc9f19b8428903b16ea09a6042e41f48164525be99676a714ad44695d25f548ee102431dec3d10d31b4df6e0ab686eb8c9b1ca3b35ec15a96712ff9bb9a77f0b14ea95e89231d8d85db11362d377dc81e414230b1891055167f0652ac7085ef39d7c5fe485606846dc12fa24233c2ae517ba20a2493643e801c9ed2d406b8ba5a9162b73c0d55d1a12a1bb67e7a623c1adb5b36d54d3fd48e3754b3b4ab615cf21f48a21355e4ca645e664e2d950d5a93d43f03373a3d60e27d512a378209396c0224b4a8a73331f580e78193fcf4e78cb53f421a7640ab953bdebf3a50a1ff01a1ed4e56e73f7e345b9933bf3a6aa6109709c998234b85513f76425a615aa554d4bef90b1783b399421c3a6f10f797cbe1a1974b41655dd28fce73a863c3275af124f559e2a4157d46d77690d93eff4859c4ab4f902bcbbe0a047455b01bb4f4a3cd1a2d64203c07130dd55b150d1dca4fd1c33752b84460a31a7134f018c4b6c45e28f6695efed3062c49682d4300737def1a17d4e5627f2d55bc5e25f29e2e44c7dc84b099a7df597977918975da8f2bd07d2c5dafd35b31c7015a51380744fcdded5ba9f5563a849e64d556cb5712b39c7a257d7dc498315078a1d568e1b657b0ed58f5332419e088999904eafc297241c565a93a010b6d522cef393d8b4d349626e327d9f5589e2f837cdc98a4dc0a345653c00247e32a175309c192e808ff78421573b18029a53fcb182195de172e2de767039019d73b81a760936b7b90ee1fd018e3904a42fd70aa8709c371285ffb3acfd3f919b0cfb0f8c14002943ff9628ea6c19a8153528a769c0c3688bb562e3bcf9ab0063bd6add84621f3e57875d21e69a5ec6052caf9c4db984692c773d3d8367b95f53caf08ad5121bbc92e65d18994a2dbdc6583d185407002670bfe7e08cd6f2ed9284a0a5e3b4cead076da6a30e0f4f4378487caa22892101732f05edf191f2b35a7e72948537604fea10c087d459199a5fcf29f77abb10bc76df239f11b385e178b6c126867c869aeacef2c3e7772ea11711c62248f22bb80676e2b0edcdcb9e3e9b0caf139241c40be079debcc0705bf0e59092fa346f1636a4e22fc5d9d01bd797cc55646998cbbba341df16207d90426260b728a758c53b03ef86e4b63d86ef72d8c45b42815e2b17bda3649c13c666f9bcbab0301e8427f97d73ea7d027c74ea103fb82788ca2a7afe0e2aa31513635baff8a1b6d58d8781089fafd88df67d66a2939cd4a28a7ff5c67bd817fabd0701a2a505aac7d2c887cfcd9aa804107445325813a43c814bdaf2ad144d1ca6d8e70a8b2254ba5f1c3def80ab5e4b8c734274c99363f03d60e2ec44036fd043e7beff0d9d26067d9825fc1d8589af9ce70ea8527aaf37118eb67fdaa4e6c6b160a6e306e71bed4ae1e85eff803ceb1b3a035e457dbd0675bac9d877c54bba202d9782590e34cb4152c59e411bf6e75fc7cf62add6370b9bf73c334143a4556cf7b85fc5f5d15ea38dd0114923c33da46ea0679d944aa497bc1bd69bc998845875f7c722022dbbad83283e20b47f1a0b42ac045bebfe1b9ac9389c99a5b99e7eaff9263738d08bb97e9e02344ef7c11ecbf4691e019341c2cc815062a0c2c4230629e854d10a013cfcedcf60487dc7549d723f1bd4bed8e67daaab58ffd8e80f50a6ace90bf99d7a2e5807eb288972b7dddf2bfc12f1c232e6fc3b22ef14d6d2912e78f3b266400d767ac425c04f369a2e6ea6bd014ca7b4ecdb2827a40543cca8c3f377fac060d55f50f2c0a8af66bc31a730ea58f7ae35717c872e05d544633ad9b9e3cb5ab8b15b959feb13a0a17a7e3ba11d7cc19d3b347d19d0f25bce8432bdd580b26f7c11cefff1f05f65b542d76a454ef490563c2400deadf8d04be6131590707a76b61b80ef07486772f421f718328e24e6e25ae0d26d7a2b8f5e2df152bb5d5461a19e472f3283ac4d11aac6cc894fc880bd2d238f13c837edf06baf2f8fcf1ed82edc783f55b2a7c6ceb1509788d9cad87241fd787a099877a85b317d2881dfd5a5aaa52ba9d27388f8a651b11c9a4be84049cbba1504b112078fe512bd4b9d7923189976416e45291ad7f5e66bbac667be881c82da782b53b0027faebcde257f1056ec555e8fb6b7a460f37dab73ed28f6f7e475aad09e0016ed121da589050d8cc9cb6e3243788f67283a8a23491d979560fbfcb42abd128e325e1900f25abb81e62ffe867434617ece7580bca7f1a2ba004799182e39686e5e544ece4d039c3b2a25379c48f660a8e88287b8380b31f42bed7b0aa048b899de8408f370e5b22e0d45c719bbcab62b900064eba2cdf14a75d9b07e1b1ecfaff1e42e07902ad9967c32f2c9819f980c4b143cf4562c274c07d7df97bd1b437c194c57e2c50fff60218464d4dd6bb1a3e2f543db1aab1bc841228b8b8da47404996d1eb1d97ed0938ce367d9491072094abd2ebdcca96bfdd4f626d2fd2664f09dc8ecf24621b96c7a92a47618743c1e564177b71b62e5682d7cd463b7a324ca4b60bc82ce92712feba77476b8f4d41d6697ab83c83816934ad978bc76ccf3f55b8459e523a02e5f7fde280b5700b6933a16d31d8d20660c4588b47da619bde7b877df69bac47f697deeebabb6f5250f328ef5a44ae034d8c407d0e6d137a6e112e9d5a2e96cc9a9253d90ac970d6e59e9a817ec79dba5653ee9e68ccb390e92d19b2408108575ace44a89ba3a36922cf2533eded76c5b103e3d1aec6414e222519fb2723ac02d219a5edd5cb4521075ec8b24711942a84f822d92ccbbc3dab47ac44a30806b22adcaaa24c2a8e7327aebaf65d6a350ef3823ccc08e0198b9463e97d150c4ae9bdfa0f9bdac0c0335bc42a66af66b7fb81ae9e1ab1cbad594e4fb1e791b0292a33fa0fcee85696e33a05bf2ec1a5758cdad390104b8565dccd815d77e9f539a134ef5c5c80c290b5a56f5e362bffbeb27a3fd65107e750a1a390c7f40b8bc5bb0b3190fec443bdb67d9bfa7374d305c7156b2055018e3f49c28a81ebea98a8c6647c9b9c03124dcc207ad313c885cc8fdf1bafd2b8103eda56e86d51aabf2c3d5ff94afcdb06bb8197a3457e499ebccb392a2254b6b9b9ed9e54b1b57da3b521e9d4c961c8af0de7ace59988ca7746baf4769a96b1cfe9b86e02c3952cd4318bc89b5a99a93a2c12d467b0ffbd496442e512eb49ef847057fbeead73a81b7818e581bf90ec9dcecf1b97fc0227d65c5a879f4065c6f58a06f23184928073d396b2eaa4c78afffbd0f928b2c06e3e3f250fc527308bc78a2a2bc7f4dd5bdfcbd26e8847fe4d266f57685054285c47a6853852a74c6b1c4d909b3f4fc5f0c88107419c00149fc6ea154abc79bf5102bc611098ebad7f3723854628962304fb402186bf206c9081acc558b6a851940da76eabc4c220b3fae6337f6b7633889dc41b93830d2572b5c1a3211084ef7be05222496fd31cec84397fd5a18122539675b2cad8371fd3386d1f195ac5deef4263da0b083ab1782ce2ba8ad91fe45eec4958f3769a484ce8af97c04996f6e57fde1700dcaf0a92542d8afb8b85c6217645c4b65ea5e882a679332cdeac7d24878aa1c14628e6b9f2fc99ac00ad92857e0bad20837a8919d101959adecaa7753665d6812655c0feb2cd142c89abfa955a165ab6788cd9c613ab4c58d3b448f87daf769adae1a8f686cea3e73d1c1f7eb4c99c9d5a3499923f3b5e8116ad7a94096a585698f3cfb96057ec04764794d6801ab61e8969c990e95cc7196edde18da75b7521c4a6fda462d46f4c7ccddf15f80d7f7289394bf4a7ad5f9220f5d3ff4ec3e3ca33fbe7382994a1666faef9d15257deafbf1aa145f1467280d4f519889cda12de9f51954c3d5fd970d2470c7f844968cb3acedc3e477a793d620caa6ed83f228914a84862a2f65b3726c47a93d1215d44b8c0870859ef4216fb4b2735ad0337b943d2255bb221b8d6391954473f859a74f50ea730430eb591866bfa9a19b316e359f503f590adac0be3daad5977b4d426fbc9dc65e79710bfbd27f5d8a350d9b42858db5c631d50e2696371eeb011bcda752c8bda0508dc2e25b6a4b2441b125752016df13350d7d0daebb6bf17521ad6afcd49b6a78236ba8df0d7f794de24f64639323672ed3e0c32057c963ce7ba05a46722712d420f910d2a9bb77cdbbf25702ee723b471aa2e0fc11dd65286227874ec2bdf4374d1a0133cd16aa40a14de91d7a9b7a279df2098ec8941fc36e9a5fc94172f4a520408ebbdd015ff49a921dfdc2b61d2bf5fa744ba67a6c351336bf3f8dbbd07309d0f5064f0ddcb945c58f78c37bc5fb5ab7134d4f90387d74dff7ac7e58fcee625c692fcf10d393777545679878bb8d3262c75ed0ae0dedce52eae2b2f68bea26553ef2032aaf0819b33115bc20e43bc9b9ffb9a223fd4aa9dc4439746b6a499d682a3674639230221ddd3942d807de211d5f3ebe1d5256aa5c0b16fa32938cbb69e1e3786c21e4cc920c464069097b2f1f10694012c49e49be4d5b2a7d7699035f45b05664be1376bf3b5e0b47d3b854a42f1e005ccf616b6f90f67145cedd3c34d96ec3e65c0f7b3abb118cc96ada4d4f4743201dc277dc28da38da5ce884df916a80fe49131a687ea5984ed4d63f48d42b2cb4da08d5c91f6700c15d0d8a1e61f2b23a098efa502394355b79dabf7534144bfe28be14d05684bda6c4590d83fc419f18d9b866258863a68a92f7055aba3f543c6619359c7421329b2da523c7ebd836f355fe748983c04b7d4bf4a2ab5f8cdd1bd00a7b678a5e43a82a03af60de5dda59503ad678caf32db08cb2c0ab5e272d5914c76f85b2ecaab59e1998cc292b3d4f1dfdb0758f61bc3492763df8edb892b7e08a3a91e60666b759082b66deb619189aa77264f01308457ebe90eb689150554a7e86567cb8664dd9edf089104ffa30a6c83b1773e2562fe5b24b9abdb21919339426bffd9e7b0e34fc884993c1b6d2fd08fe31001d2be33e51e2bebc576b91e69a8677a968e8da55f18ccdb0ea3030b1bd58d9766cbfe5bc9564510dc5e8a70ae71070429d1b59fcf82db2f3a2b8aab755ba3c200346503388b10900bafd6a3e32d948e659bdfd87c5b5319f349c29438c17a6bea8f5b617da8116623f242b779f68183d4a8e35cdd38f96dab52c0d20e570ef0b8f776399e0d8c99598550a76f2eaa5cde28c400bc2a94e1c49b530dfc472a2dc219cbdd8e19648b5e99427cffcd3af9ff929ffe40127a33b1aff330ca56b7d9dfc2f15905e6888e65d2420ba91cd487e3a926de33ea4a713c074b18c46307558a6e5e5f7dfb5fc4bb72dca1f62b5e8bfa1d2dce62a80cc89c3f3644822c9a2f37bc5148eecb8c91cddc9920e6db38fe67e3a3c55a75f2e7f62724679ec89fd2c5b3301f50bc0da7784e9655b8d5c1b34bc23d80e1e1c75b094c490b22f78c6b5a381bea3eff81d2e1e044c32b1287fa8b79d22187e4af6da5eb34ad8724becee6bd7792831253bfe0d7b63e7953f34ac7d3441e3ad5f7c3f27afbe1310c66223c31c475b259ed5ee309613d07b18ee88a209821590626f17ef70d505b3e1586fc45077db4a68db95bc34d114ff9d23278de4b33d299dacf4c3018584dd20a0662e95569fd17f1dc04836cdfbfdd8ad54e92c75871831dfbb83849389f9772133016ac50f58b6bd2bafc879e12bcb9f36baba4eeaddde95c40bb7d2c39196dca18a0b05eb94fbbbc56a59035acf02a9d945ae116d9b3bef2b6c366eab54b4aea1781286661ab7dd0ac88509366ad00b6a573c6f9fe0bf9894ac61f76608f43f03e16925477d1d0e8a6f9769a46ff0ad6a1f80dab5f1e764b8d5d9ee2aad63cf62fd3553b429d316e79e5dba12070fe7cd8e3598be748db7e4ec309a20cff049715dafde1291e4059cb61dae69c2ee4f622c96e24f788327711bda9e36df39b6d7baa3f627490e662fa48da5f9863a534a84c5d3cab56c60c43fd48ed09ff1a8a8df4e14818d2e3a9819b64a69bd23ab27b693fa114eec429995ea96f6ba9a29ca2046db912c0af8a2a87759a448cee57f5e660ec4d3dcb61002dce3a3648157305c11152fe75130db50b90c693b2bb80e9745eccc435bfdf3f5026682d560c3fdca174345a2b73e17beb14eb784cbcb5f52d495793a785e172d729228780408352bba78df517c657f721adcb6fc3ac6180734a7f9cc6937fca0f0843a302986908389d77fee82306b87c644f4d307c27248363170c98aa0d48d2bacd23c35d2493489482207e5ef52671ebcc12452e4db85ace078e19d909fa31bff1687e9e06683b662ca9e6edc42bda78165721306b4352967ab9b3527fdeb01f34256b296753bb730092900816d11b00095c99a541b325f74a8235a483ad01142ddbc28a633c6e923b6a1ab5dbc69faab565523ae904fbdbf40ff80c3d04cc437804b19d4b1a88d335d2c95cede838803368d1e8e4239d460e3c4463bed67657d9436b5ace7bfa3e0be883dc1abbde0c301aa2d1b6a23abc233822c857595b52548f33421907fccbbc4fbd4e74b161b01156fd2ff1fb361e1b1b9c5ddad3d1246f1007fe088bfa68f884437b125efd94f891a7730ad869cc7b7948e5ae61526697673c5b1a2a76ab07a2278a61e8ff048f7d77df2208e559e70f887501d211ef316e246029396dda30b879fc9f856493dedd099d96beb8703b74160324af5aadac1c8e4766a0d0bbf70b0ac362a3a636f455280e90ddb13e925024a1db7d7fd18a9ccaa9e45ce172b3f854c320c78da4f2fd26cc9a380f78c6cd67c5af71286e61f8d3f39c5bf71956c595952af4191855304fbec5bd405a2c4c56e0b34dded15e12837ff5f815140af9fed2db6a48aaad05b75aef27071a458b17f26e9ee24480a3f49843fde7cbbde75f8644319ba644ce7ae89e7dea7f3dcde8296b5decaf03ddfdb472f1f008fbc65d7c9f0f0eb8674af6286e39352cafb7d98f3280317dad0000

-- The product of eight consecutive numbers pairs off from the ends.
private def eight (a : ℕ) : ℕ :=
  let u := a*(a+7)
  u*(u+6)*(u+10)*(u+12)

private lemma eight_ok (a p : ℕ) (lo : a ≤ p) (hi : p < a+8) : p ∣ eight a := by
  have eq : eight a = a*(a+1)*(a+2)*(a+3)*(a+4)*(a+5)*(a+6)*(a+7) := by
    unfold eight
    ring
  rw [eq]
  have dis : p=a ∨ p=a+1 ∨ p=a+2 ∨ p=a+3 ∨ p=a+4 ∨ p=a+5 ∨ p=a+6 ∨ p=a+7 := by omega
  rcases dis with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    repeat first | exact dvd_refl _ | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left

private def piece : ℕ → ℕ → ℕ
  | 0,a => eight a
  | k+1,a => piece k a * piece k (a+8*2^k)

private lemma piece_ok (k a p : ℕ) (lo : a ≤ p) (hi : p < a+8*2^k) : p ∣ piece k a := by
  induction k generalizing a with
  | zero => exact eight_ok a p lo (by simpa using hi)
  | succ k ih =>
    rw [piece]
    rw [pow_succ,mul_two,Nat.mul_add] at hi
    by_cases h : p < a+8*2^k
    · exact dvd_mul_of_dvd_left (ih _ lo h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

-- There are 1779 full blocks of length 64 ending at 113905. A prime
-- under consideration is at least 75, so cannot be supplied by 63!.
private def ranges : ℕ → ℕ → Bool
  | 0,i => decide (113906 ≤ i) || Nat.beq ((mesh * Nat.factorial 63) % piece 3 i) 0
  | k+1,i => ranges k i && ranges k (i+64*2^k)

private lemma ranges_ok (k a : ℕ) (ok : ranges k a = true)
    (p : ℕ) (hp : p.Prime) (big : 63 < p)
    (lo : a ≤ p) (hi : p < a+64*2^k) (small : p < 113906) : p ∣ mesh := by
  induction k generalizing a with
  | zero =>
    rw [ranges,Bool.or_eq_true,decide_eq_true_eq] at ok
    have e := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true (ok.resolve_left (by omega)))
    have v : p ∣ piece 3 a := piece_ok 3 a p lo (by norm_num at hi ⊢; omega)
    exact (hp.dvd_mul.mp (dvd_trans v e)).resolve_right (fun h => big.not_ge (hp.dvd_factorial.mp h))
  | succ k ih =>
    rw [ranges,Bool.and_eq_true] at ok
    rw [pow_succ,mul_two,Nat.mul_add] at hi
    by_cases h : p < a+64*2^k
    · exact ih _ ok.1 lo h
    · exact ih _ ok.2 (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem complete : ranges 11 50 = true := by decide +kernel

private def large : ℕ → List ℕ
  | 37 => [167, 317]
  | 59 => [26209]
  | 61 => [1439, 4517]
  | 67 => [3271]
  | 71 => [22531]
  | 73 => [18521]
  | 79 => [313, 499, 577, 7537]
  | 83 => [191, 3011]
  | 89 => [1103, 1433, 12241]
  | 103 => [269]
  | 109 => [61609]
  | 127 => [457, 24691]
  | 139 => [1913, 2011]
  | 151 => [643, 1429]
  | 157 => [15809]
  | 163 => [359]
  | 167 => [457]
  | 173 => [443, 2287]
  | 181 => [1009]
  | 193 => [7717]
  | 197 => [479]
  | 199 => [1193, 111509]
  | 211 => [641]
  | 251 => [19727]
  | 257 => [1091]
  | 263 => [2113]
  | 269 => [4153]
  | 281 => [42863]
  | 283 => [4993]
  | 293 => [2467, 27611]
  | 311 => [5701, 6301]
  | 317 => [14149, 44819]
  | 337 => [907]
  | _ => []

def pairs : List (ℕ × ℕ) := [(37, 317), (79, 313), (79, 577), (89, 1433), (103, 269), (127, 457), (139, 1913), (151, 1429), (157, 15809), (167, 457), (181, 1009), (193, 7717), (199, 1193), (211, 641), (263, 2113), (269, 4153), (283, 4993), (311, 5701), (311, 6301), (317, 14149)]

private lemma hit {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : p ∣ l.prod) (good : ∀ q ∈ l, Nat.Prime q) : p ∈ l := by
  induction l with
  | nil => exact absurd h hp.not_dvd_one
  | cons q t ih =>
    rw [List.prod_cons,hp.dvd_mul] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp
        (good q List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (.inr (ih h (fun x hx => good x (List.mem_cons_of_mem q hx))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem indexed : ∀ i : Fin 338, 37 ≤ i.val → Nat.beq (Nat.gcd i.val (Nat.factorial 31)) 1 = true →
    Nat.gcd (schPair i.val).1 mesh ∣ (2*i.val).factorial^6 * (large i.val).prod ∧
    ∀ q ∈ large i.val, quick q = true ∧
      (q < i.val*(i.val+1) → q%4=1 → (i.val,q) ∈ pairs) := by
  decide +kernel

theorem locate (n p : ℕ) (hl : 37 ≤ n) (hn : n≤337) (pr : n.Prime)
    (hp : p.Prime) (b : 2*n+1 ≤ p) (u : p < n*(n+1)) (r : p%4=1)
    (z : (schroder n : ZMod p)=0) : (n,p) ∈ pairs := by
  have cp := (pr.coprime_iff_not_dvd.mpr (mt (pr.dvd_factorial (n:=31)).mp (by omega))).gcd_eq_one
  obtain ⟨d,a⟩ := indexed ⟨n,by omega⟩ hl (by
    change Nat.beq (Nat.gcd n (Nat.factorial 31)) 1 = true
    rw [cp]
    rfl)
  change Nat.gcd (schPair n).1 mesh ∣ _ at d
  rw [schPair_eq] at d
  have pu : p < 113906 := lt_of_lt_of_le u (by
    have := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
    exact this)
  have h : p ∣ (2*n).factorial^6 * (large n).prod :=
    dvd_trans (Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp z)
      (ranges_ok 11 50 complete p hp (by omega) (by omega) (by norm_num; omega) pu)) d
  rcases hp.dvd_mul.mp h with k|k
  · have := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow k)
    omega
  · have hm := hit hp (large n) k (fun q hq => quick_ok (a _ hq).1)
    exact (a p hm).2 u r

end SchroderCode

namespace SchCertificates
open OMA.S_oeis_a006318 SchroderCode Polynomial

private def row317n37 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x1013b013b0137,0x12700b700f500ba00d1007e001f013300860008001c012e0027007b00af0108009d00cc009c004b011c00c1007c00f4001800ac00c900ae00bc0106003e009500f7008c00460053),
    (true,0xa700ad007a008500a700c000d8002d0086001a00f2012b00ca00d40029001c00b80015007500a5011f007f0018008f002100a500ba00be00f3007000310028001b010c005e0101,0xb600650080000400ad005c00780106007600f300dc012801180121008700a800c400c5001f00eb00c50097012600c100d5013600c400e30020011000e600d8009400c9013200c4),
    (false,0x9c013a0047012a00b7006e003000c500860016010d00d8012f009200ed005c0031010001060017008b008d00b6012d00d8003c000a002800a8007e01170033012e0083011b,0x11c00e10042006200f000f800db00200131008600e000030092008e01290113010000aa0107008c001e011d00ba00080126000b009e0099004b00350058013300b600db01060001),
    (false,0x8a005a00f7008e011b0039012400dd010b007e00b3010d00840125008a011800cd0131000d004a00e80010011200e800c2005a00cf00f3010b007e008c008a00d9008c00d5,0x6d00a80131001b011a00a000dc013a00cf00930022011400f70082005b00490126004f008f002d0049010b007100a90064013b002500b60056005800b0012e0072010a00600042)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no317n37 : ¬ schroderPoly 317 36 ∣
    (X^(317-1) - 1 : Polynomial (ZMod 317)) := by
  exact impossible 37 317 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row317n37 (by decide +kernel)

private def row313n79 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1,0x1370133012300df00e8004800ce002b00a900be000a00f4005c00ef00bc00840098000400ce00fa00a701370111012e00e2006c00ff009c004101370110005000ae00050068005f007201010019003b00b8006c007100b3004c009a00ed0021006b00bb006e0092005700c7011e00730007010a005e000f0040008900ee0016006500b30046009e001d00130088007d0130005a0127009100400033),
    (false,0x400100044013000a000b300a300bb012400b4004f009800a60033003801250094006f010d005300a90026011c004c007600a60063005b0043002700c000db00a900d60009012600aa00e8011700bc004c013400f7006700eb00e600cc00ef00e9004d0115003b00c900e200ab006c003600ac004f010800f000d400d800ea00eb006d00e10081000a00c4000b008600d6006c00960051000d,0x33000c00fc00fb0000009b00bc00a800de00b100ab008a006400f80009009800740126004b002700a400d800d400a100bc006d012e00bc01020112009300e4011000930013001700d400e9003500f100b9000800bc003e00e70002008100c800e300ff0130008e0123012b00f40117003d00a6004500ba00d8012c011500bf002e00ad011100e300de0129008a00b8002200cf0095007200df0086),
    (false,0x61005b002c0056008e00ee0050006e010400f500830063006800a3003100c9010a00f60028006800dd00d500640102010d011d009b00880091010100b400b600c200c8006b003200c50085008c01350085005000180034004e0031001e00be00ba011500b200240059000c002c010a00bf00ca00cd008401020113010400ad00e700a100b400840102008200e900e5011c011e004300cc0027,0x8e00db00ab0112001d0120000000a10031002900820071005600fe0102007e01320001013500d30006013701110092008b000f011c00a500ed000700fb0133010f00130035013400b50114009900ae008c008a0063007a004000b5010000ec003100360056005b00d2008400f4005b002b00df00c1006b00f9000a007b0018008f00d2006c00c000110104009b00b90034006d00b6003a003000e2)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no313n79 : ¬ schroderPoly 313 78 ∣
    (X^(313-1) - 1 : Polynomial (ZMod 313)) := by
  exact impossible 79 313 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row313n79 (by decide +kernel)

private def row577n79 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1023f023f023b022b01e700b701f60061021701d40131021100840003001a00af0145006701a10109021e006400d7002801f2023100ec007601a40146014800f600db012e020001070127018b006200d700c301b201e000fd014701650093005701da021e021a00b700d301e10045012a013501cb0201010100a50138010d00f201b20175,0x5e0067014c00580128001f00af003c00a0002801c500da017900df007301fd01ae0105002900df001d004400a801410032007a00b600fc001a00f60048010600a001f801c701c000e0017601910110001e023201b50149017e001a01d0006600bd0234020f00e300ca003d01af00d90171017701010226013400d3022500b00090010e01a3011b000e015901e4018e023601d100ff008e0086010b),
    (false,0xb5021a01d5002f003d022601b400c801ad004f010d0003015001d00113014a0076012c003d00ca015c0063016e012f011e004601f1022c01fa00fa003901520048016c004b0108014500d601d9009c00770091013300d100b0007201eb020e0040003301ad010001e6021000b5007500920141009a0100000d00e40075009a00c2003801f20030011a00e100d501bc019a017d01d202290040,0x1d700d0015b008f020b012c021f012901f40038008e0136020401ff020a0084011100a100b900d6000b00af0064020b0025008101a5003d00f600b70173021800140010007100ea0141022a01cd00de00a4010c00f001f0018e00a4002e011d006e015c011d01020030005b00be0184011e002f00340158015201f901c60195001c021e01a700b3003401a5006f000900ab003201630172006c0172),
    (false,0x111016c00df018201220048010e01c6018601b30120000900ab018101f4008e016100ef00b201b900e1002a00d400e000c901510164003a00d101db007001120142007000090170013401aa013300f600ca005a01c0021c012b01ab011900780007013600a40144017001ad00a800ab0144017e0061000e005a0052013601ad01e5017700f000cc00b10171008d00f901a101f30010007c018f,0x1ef0066013700480040004801bc007c0215015301ee011801cf01da01680001016e009501bf01c4007a0131011c01ed00b10150007d01f7010d01f801190136006102060239012700f900c5013601100240003d0183020a004f022201a7009d00d80236015f00b6007101be013800f901b701b9014b010b01ef007f01560219022d00ca021401e900960100006301770080015900ab0014019e016f)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no577n79 : ¬ schroderPoly 577 78 ∣
    (X^(577-1) - 1 : Polynomial (ZMod 577)) := by
  exact impossible 79 577 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row577n79 (by decide +kernel)

private def row1433n89 : List Turn.Row := [
    (false,0x0,0x100000000),
    (true,0x0,0x100000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x10597,0x597058f056b04c3019f0312052c013802bb01fc032005640085053e04450159015c058c032e0189028103d5058a01c203550463003504d000a400d90009044e03d0023d04c1030703cf0300017704fb04640299056e009d04da0407028a04d8027d01ce022500f6051300b703af006b016b0505047b010000ff01b800d7049c00a700e603dd003a0087028600d30549051b014503b104790053009303bf04ad000e01e80288037a01bc041c04360425),
    (true,0x4002000c404500120036a00b302980110046c0063048e00fc0100017f04730007036d04e701280052000e0034000d02e7014602c00566013e009001e70369039b0235025302fc0445047b013901e104f303a70098022c02890269053301a9003f030902d20410048301c600ae01c201ab04a90100014300b2054d01a6040400740535012a0189018f030e01be010101090561013d026d02ae00530364033d021000150017020802440501007100e4,0xc4044f017104aa02ef056d0418029802a2006e032101a401780580050a040604d503cf0177020902c6017f03b70131016e04ce055a01d10210005804da02f301a40537020702bd0084022701cd02dd04900343038802c3020903dd0250040e03ab0287037c003501840287016401fc0149048f0227004904e300400109027801bc032203e401430507019f0191030502e501dc049c032a00e60442057604ee0275030c055904f2021c015c018a0353),
    (false,0x48600a004d502c600fe014c004502200188008d02b7019403d80485054b02dd055a0057000700f501c8024402b5018303ac01f50480017303a502bc038b04c1049e05880192059203550366057a00dd021703cc03cb00150517056b04e0053c032a022a033e041f04bf005d0217015a03700190001003c600ae058d03c2012002c8044e006d0160055f049c039c005502d7000600e7043c00ea0070058e014b0186032201f5028c042204d20350,0x3ab01ce018302c202d70035056904c600fa028502940092013702da003f037604d504250262023d045b01b404ab036e0418025a01d7021504c101a902c5041d042d041a03ee01350085009a036104a0025d03dc030802010256011503170189018e032c0003038904fb0212021903890002033302130077053803e401c401b0052401e9025300d201820265021c00c403e0030001140456016304ce056b014200bd00a301430407008c03d50124027a),
    (false,0x1aa04e40356047f01f000fb051e051f055c044e000c0317006a03ee0355016903450542016503fc02e103ce02d9028a044602a502e300cd04ec028d05960526057603e7024d034f055d009f042b03c8007800ee046c03ce0294017e032c02540149015b03cb00bd025f03eb0552000e02e60514002601b5008f044302b1046d0381005700a904af05150345056a03820598038102fd01c401290074046e047005980513022e047e017200aa02c9,0x25d023b022f0017044c0365040603240046037b017d02050247052c0557019703040414040202e204bd04cc03a50009025f014d055b0009018c01d20500013101d5022d021800b103be020e04950177006e025f0498040602a1045501190453018d03d4001104ae038104b9024d01cc052a00a4022703ea03e00069056b02df018f056e010c03cb01ff0485053701e504b5022601ee052a0312047a037b02f300ed003401e603f2038e058a02fc0041),
    (false,0x26201a10239059800a70297003503e804ef00820415022d033b0497011b0102020502c103d504040558056e0276005b055b0347037b052d0428006004330095025a042403da0190034103f6021004a802a4009b036d0080055403c0009f002f039203f6049d038e0541052b02b6028a036301cf03b4023400ce00bc03bd0536036404b2039a00fa02b5039d0296053403650294005a025702a3016801c904fe034f04ed001e05900012013c016e,0x4a8045e04b603b4031702ca04af013f016002500050039d0043027e03fd00d7049104fd03ca03b4014b02e5033703a603cc0006039102ff014304fb0533037f0451054803e003f1022103d9058204ef01fd031903c802e905330587053004d9022100a404c104e003e503ea05490371012d054e00ad057601c40402006204db001803ac03c702de006402370358052e01f103e3032502c200c803ad00e2010101320119041302f4018503a20250028b)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no1433n89 : ¬ schroderPoly 1433 88 ∣
    (X^(1433-1) - 1 : Polynomial (ZMod 1433)) := by
  exact impossible 89 1433 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row1433n89 (by decide +kernel)

private def row269n103 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (false,0x0,0x100000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1010b010b010700f700b30090004d0032006d00e1005400cd0071003c007e0084007000ed000c002800fb0024007c00800015008c009300ef0032002b00b700fb,0x18001c001500d1002700860019001400fe0075004100620093005d00d400cc00fa0020000100cd009500130046001400af000800300046008d00e800610059003d00d7001d00ac0045006200030012004d0032001a00040033005600e100a7003c00930007010b0090008300c20056009d00b200dc00d6010600e200f000b6009e0090001d006d009200110085003f001a00160090006300810103004b00cc008000a400ac0058004800ec004e00c50062006f00a30015010600bd000600c200b0002e009200fb00f70074),
    (false,0x2600c0006800870063008a007000dc00e4003600ae006b006700e8008e009400b700ec00d100e0006300b900d100ef007f00af003800fa0004000800ba006d00e300d30017009e00ff00b60057007500ee00be004300a600dd008b008f006a00c6008c010c00900077008d00c600d5007e00ac00d0009e0016007e00bc004400fa0043009900dd00fd008c00ff00a500bb00db00ee004c00ee00b500d80065006200c6009800be006200fa00e5007e00b7003b0016006e0097004600be00dc00a900ab008900600089,0x7100610102005400270105005100ba0046004100ab00fb00e40037001e009e0044002f00eb00850107003400e900440011004e00b7005b003d00c40031009100e5008b00d30085003b00d0002900ce00b5007e00fe004d00a6009f005100110085002600be007d004800150090009b0017007900f3010500c9000500bd00ac005e001900c200d8008c00f000c000bb00b200a00030002f00f50046007e00290036001c000600eb005a002f0086004900eb00b50086009f001900fa00b6005e007800f70071005600c200e5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no269n103 : ¬ schroderPoly 269 102 ∣
    (X^(269-1) - 1 : Polynomial (ZMod 269)) := by
  exact impossible 103 269 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row269n103 (by decide +kernel)

private def row457n127 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x101c701c701c301b3016f003f0016007d00010009008101ba00f3010d0046016a0100002800f600060095010b012700a900c80078006001b600790043012000c90064006c015a01230102016d01640139018300fb0133007001a801ad003501a400f8006200b0013e00b3016b00f6011d00550084007600f5005d002e01ba0105016b00b00122016c0033011c000a01b200a2009900d60150019601c1012901870057000201c3001c01670175019301a101a1019c00c80131007600f101bb006201b50014017501c5010a0047,0x18006300e0009500dc0062007b00d7001500df019401c6004b015e0024005a00f80005001d015e01af01a000de007300c00197002000330082004a00b3014000690059001400bc00a100a300f300a400a300a701c4005e00d8011f01180026009401b40123004600420165003f009200f301ae00ec009601bf019d0089014f011a013a010800fb000d010f00360053000b0053014d0022011900eb0018006101b100da0003009c0188014c01330101012f0152008a016e00b80053004d010d00f30037008f00a101180078010000a1013f00a201a300d5000a0199011901c3004a003e019d00de00cc0035013a011701140055016e012d018301c1),
    (false,0x770191012c00b401c500930088017b0061009c015200780096007901c601030028008f0156009d00df00bf00c20032007100d0002900130093011001140051006a015c0020009a001a011300b900220185014000e0017f00ed01840139002b01b301280114015700d50121015501af008e00c0009f008c00d501bc01bd0051018b00500034016200990055006100fe019b01ad01c5009d005400dd00fc004e01810135008f00cd016400d4005000b10017000b005d01ad009701ae01c3005a009901ba00f600d00142004b00a700b9011a019c0173009b01b501c000ea00e90164016600ee0044019400db008d00a100c00032001401470041,0x2b01c3010500e30150009d0018011600cb0134002e007e0053015d010f017d004800af01b700da016b0048005300b7002b019d000d0090000c00340138004900f0017a00d801c8016b00bf00ea00ec0069018001c5002700de00bb002f00c400b2014f01190125010a000000b201440086014e010001590023006800450041003900ab0051006c0148019500b8002b0055018e00bb01b6019f00b600c800c8010700ca00e7005d017d00620097008f009b008e012a016a010d01ac00a8017d00f6012d00680093000500060060002e0039019a00bd0008015200f801bc0000004e014801bc017300f1017e01ab0015007b0191012c006d01be01ae)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no457n127 : ¬ schroderPoly 457 126 ∣
    (X^(457-1) - 1 : Polynomial (ZMod 457)) := by
  exact impossible 127 457 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row457n127 (by decide +kernel)

private def row1913n139 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x10777077707730763071f05ef006b03ef01f401fa041106ca0304068d00150566062b05c30504032304a3001e003303d205d401fb01e4035d017703d40140049d02de0259043e0072045200e406e603850160031604c601b10759016e0304004f075a01b20132015806d905e10503036b06f6059f0681074d0492063100f400bc064503cb04a9022e047005d202260210045404e204d401e106ff029300190354032d06a9019b074f05a905cf0766062e04df0396040d041d043602ad0271020505ca018400a0061c025c,0x4f103df059602a1062a070603070421053a0171018f04d3066201e100d1007a02f106cf02ac03bc016606f401850513025d0585021e025e02180208074706d90503035805680690036006d1008405f2024b03f803d3028c0103020605a7057601bf050c010d031f0138060a04d804c50208077705bf0097007f023b0029000c04f604fb033a03d4010605ad049201fe033604200677050905970537046a02a9032304800174039305bc028b00d6042c04d1014600240431030703b602520031045604d7022e06a100700298056503b90416068c034404e603f404470471025c03a1010205bd074a01730268037a077407570199065b058506fd00ae0241053b057304170555035f066b0083011a04e101f302c5),
    (false,0x3bd04af02810188070d075a0038068c075305fa0244031e0700027f0719026d04c505de02a302190156038401f50540067600eb027d05cd04fe03fa018b01da03bc0766026e00fc02350132033b073004a90759074a06670096068e034904ea0252052e0215038400fb057405ea0377052902e205090188012d04bb028a01770080054c0325044d02e102cb06cd00ab04eb062906c50124050f06c4033a0255002d04a3016e074806f002f603f907750668054b07030707029c03320461055b0202045e06c202e004d802fb00910491073e053b03ad06f20580056c00a4045c011601800136005b02020266068a01b905b8035803b9065300b806e5004105780593015100df05dd002202de070c04a704f5,0x2890336032b046e006a0624062f01f802c4046d01cc012f010805290320007f006105bd038a05370360076106e306010484036b02eb019805f0000d0615062305bd04fb035f05f702c8004f007101b4053403bc03b4071b0262038d005c02cb05ab038d0604012b05e604cf007603ba0517054202e006b401bb05b80463057a00880734049405bc077102d9038f06f00055025a06bc03d706db04230593015504c302260492068b072902f006ef05ac0539066500af037c0562056805d506e500cf003401cc06bd00a301f9057804d7029f0030009b036b06d101ea02f8066d03f7005306cf002a0744046b01bc06f805ee029a07520043029706a0059402c4074a04fd008c043c003a0015014606ed00d101c5),
    (false,0x15502dd04d50698013704ea028c0037049a05590034061e02b6073703d606b601a400f50459063102e306f7038202cb020c05e502c801b2044d0121049204fc0056018e0086004f06fb018f018104230115033b04de022904950305004b05a4025e016601bb0499022503be031c064800b502db02c6053f04b30414035101ad03c8027e013c015e0371022b02590646058903bd054b020d05f9027903da038501a6057305c0036204390721043d054004cd03e90529077306f7052403a20039066901d3045c003b030003cf02fb061b05060169073c040b06fb027300d0057504b50071048401af04ab004d0119007000290088021206cc00d701cf032d034d06cc01aa007203c405b40512053300bf0051,0x3bc032105b9004005a1058c056d03ca076a02c60255023c03410767057603c70566042f05b601cb04ae00380008025706160268024401c7013704db05d604c20120016406a6044104ea04110136061201270409065a02d40778023402e60228019005ca0455003c053f016e055503990327042d002f03c5017100cc04cb016b051905920485029600ca011a0616053f06b3074805a100c10684026807280533019506b906f900f602dd066b02e20414060102bb01d803630442008c045c0004070801d406a403c204f701d2052b026a01f60363054502e406f5037d012f04cc003a070a070505fa036f02470768047302e7055f06da03e70470010a00a9018d0690038306c3005804f3016f015204ad01180450),
    (false,0x59b009b072f06a106e30668053604d806fa04d2045d04f801a3055b058002d800f3003205cc004f024a017b006600310349016a01fd076801df015802e9054e05130222025a06a90696049e032e00b5055b033b0765019f0750039204f804de0205012900e9049f029c0442007603d901f3060d0458057001630080049405d60508024b04c9031101470648056204b502b904ce024803fc03ee021505e50644040d03e504620746048300a301f4020a00d10010038305da0202064a04f8004504c6041c051b034202c0030501370772037b0175040b05f803ba066e056604920608069a0360025506590156005a05dd00d201fb047a0098071405980759023901f9027a0468033d0148030b048506f703d7,0x763002301b406120086066006e5019000c60094074e0192058c050e00870357005d042302e902f4076202a9057f06b70357044205e303c204a502cc0293044503f9039805b300ad0189037102a201950330050f012702b90491073607200026038206ff026b050b06ab004603c805270766047403d50730030a044004790685030f054b0703045104d405cb034300b2074b076904940121009401fe011d01ef01d0071d05ff067f044e02f4072d047006f3022d03c9027500ee03fd0305029a04b801ae00c5053006e4029905f3030f00c306dd05b8037e042a061101b604bd06a805e9034f00c40093022c053c049002b30245005802c302a206bf06db0070035a01d6009602730776024b040d05ec048c0440)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no1913n139 : ¬ schroderPoly 1913 138 ∣
    (X^(1913-1) - 1 : Polynomial (ZMod 1913)) := by
  exact impossible 139 1913 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row1913n139 (by decide +kernel)

private def row1429n151 : List Turn.Row := [
    (false,0x0,0x100000000),
    (true,0x0,0x100000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x105930593058f057f053b040b041c001005040453048d03e701c103f0031d02ea03db02f6023f014c0084034900fd014a02d400ae02940014,0x51000f40526021c028200ac016b03910185048d0122044a00f2048a0328052403780138043203f20551053d02c7005c050c01fa04e804f8000d048902f4053504cd04bb046b054901ec015e00530421004602f702de00c9030101e103b8015c04a904420552058a006801c0028e01e60423008b0160038b01ae0294042a04fd001902fd00a5014c0453020701e504d00251025200b10267046e0039016204420180049202c7003602d701c701a203d9049503b80429009b022b04cd020b03a303ef05410053011c027f0437005204c5023e0447015801a802f90231017f041e0040005f020c0161001601c804f604440108001304ac01bf019e027204c9042a04ee0335030200fb0212021b026803130039019b038b03b501970232000a027501700582055704c9017c047d),
    (true,0x21d0499024402c1051601d80417014900ef03af015102b0055b016000c603e003240248034105110099030d01af0333040d00e401ad0043051c04a0033d02ef01ea050e00070585034b00c5033101bf019804ca0173001001fe0592053404a4019f0028049000ce0471049701e10062027f010704c401ab01cb027f04340014046c04e7030a040004dc02570347017a045b003100be03be052003f501250303052503b30576036c036e03be01ed00f403600113042903a90438053e0570034302ee000003a7055f018400ce0105003c016a010600d4012b01ad01e9049002f5000e0566033a006b04ea01f1013e0315019d041a028f012902a00436057d0025048c00ec00aa030002b50046002901e303bf051c020a01dd02610510042201fd02dc01230093041602190441,0x22d0194049f035d01e103f804b3009a057c03e903830585037a00a1017b00c404c902fa0204037203c100bd02f5033d033103dc04b6032304f60388013802fb03d302de01220295040404f8031a049702ef04b9047c010801980410002900760423053f04e8024303ad021c039c0140010300b2055f00f9010401590339043e00150127000a03fe006504e101b10193008c058f005e016105390449030902f5050004c502e2059003a30062057e053604f601070015048b0310022f017d032001de04eb015400d90075025b00ff0589034e00f70240017e02be00e1035b0178055704da053600cd02c4042503bc019300e60395058f02ec04cd00c4043c007b001000d3009c043100b1007800c70297001600510211056e0454027001f303cb017f011c048303ca00e301d9),
    (false,0x9c040e01e003ca0574044b030801fd02eb0324022e00a70232022b04ae005c04a501ab02b3012f040a02e00575045505560104058a0391054c00a7024b03040018029e03c802ce010702810465045103e104c201bb004902dd005e004b00d500b303fb0590031c02380038014a0428015c042e02480467025204be003003aa047d053701a401c301d500e904fd01c4042e008e0416021702a600f5053201bb01900186025b051405370243012202300429001d0279014a0034020a015101d8031601ba034504fa008b03c7034c048803d60077015b045d02450327029e0574048804e3037a029c00d205540352050d041203d80544015903e801d3013e046503f5054b0084046d003c0270002900da0316042b03f903710512034802660585018800b1043102d101c2,0x4f200710524009b033c001b02550125020d00ec008f011c04df030d021104f90430044e054801cb0545036702bd0579038e010705330033016b054c0045008501bb039003e9021704ad005e001e04c40439041b04ec000c028c03c00006036b048001ee03ac014600200114029700db03a90266025e02bc030502bc04df008d01540148036b003003e20521045601fd002c003e00a50055026e00a4038504fd002c010e012104f5048b01ed050f0177013401b602b300c6021002c10341008d0521010c042b048503b00451003b04d504b100b1039c058f01f5024b007700ff0407002d0037024201070530014c03a10062009701b50414018e01bb015202d900a9046b03400224042704fe02d3056a04fa022b00830558058c017c01b402eb023600a704e6002303cc00dd),
    (false,0x34f0033007c01e7014000bb02d5020e0359054f015203e8039e010d040804a7030104af042e047e028e02c9018e00b001db034902e9000d041c04370439050a050e0103040d030004f000f7045b000c03e10142007a03cb03030511057b035803ea00140130016303740294046903d403d104f7045302a00501036701bb033e0542056804c203b403eb017804e80180005b00fb026d01f602aa01cb026b03fa058c02cb00dc006801590396024b042403d4044e00ea03aa055001b503f4052d000a031c03730478003605090397025204ec034200b80581000002600044040d01ed039900fd01af04de04b8055b006603d3009504cf01ce044b004d02e90011040601b6015900e801ab044503ec0124033602b503210504030b008d04e303d300f80173006902b401f4,0x1402e004f5028c0394015302ed0498031201fb0131039e04e902b304ba03630332031600ab02ed040403e0047f0344033f028402c503880490011c01e6058e009b026d01df020705700113050902d0051401ef00cf00ce02ff05200215054002b6002c008402e603e1055f033204f8010502130210023c0467014f02da006103a501f20268042002f103c30038052b0462017d058b0228053b036c04d70042022601270515018304ed00030118027e0026024100c80384049801e601b3021c0356036e002603e802e705490096058e013e00190481008a000d03d90264034d05340336032300b700be017203fb051303cf01be012700c40143013c009402130001053600c8035a013502d3009003cf04ed048c04ef03ed036b03ae035504e10421012c02a0003700ee0190)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no1429n151 : ¬ schroderPoly 1429 150 ∣
    (X^(1429-1) - 1 : Polynomial (ZMod 1429)) := by
  exact impossible 151 1429 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row1429n151 (by decide +kernel)

private def row15809n157 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x13dbf3dbf3dbb3dab3d673c3736b31c5316d13b7c162c0a09113531021c901e941b842b84094c0e9c1d51135c201310d02ed6326b0ac737e214d1006e1f76304d22b309ab39521b660840339017d8038c0a74305d357a1baa03800d401bb33bcf2f1f031f0a27279706d9104716482f6f0f7d20c51f6e205003522a7a2daa356528742b140ef4274c2c842bca04ef0f5314300b5602d031881004089e354b1c593a7002dc128e286b282721fc2ea22c4f0d0228171260,0x9ee2cc21617198b1f4033f004a2076913ed1da80690361211ee094812e73c2a306a0c4113c02e18212305cd05f016e236f12a222cee278239e631c33cec381c2c0e18f8054912d81ce531ff0f3f306328840d733496385416c825511bfa054a38c525a8164c35c511650d3c33e53b2c0fca25252d381a1808e41dac3ad429fa089217e035382a3e1a430e0f3bf310dc2a943ccb12a01c542f4100a5070c08363b6114b20afb174210b31f7a04601c88234828d91a8638981fb72f10114803303d081e7c2bed0ecb0936058e2a8c08183b2b29572e5b03e11445170c2dce0e2e3a021efc108d1ca02ce92d8208b92db630193c190bd71dcb17492d98295b39883b9908c721e011ef3d3901441e3612f61fb603320ec51ad332d22bc1356a3b7f26d3151220ef32ef24ee0b033bc22567399c3d40098b07a1),
    (false,0x2dac11bd04403bb13af7383d334704a9246d39de1abd1e001c96034d0a8a307615270269287e164b36770a790c6a1bc32c313d2a37b41355324438a002bb13c40932007134bd153508ec0d8022a700622b3f380d240015cc28580ced1d5511f314b82447078202193d3a28082096029b18b003f3153823ac28d22e743aa4134b330f083b25ed07a2057c1a8f1cc12d9227e50445150a14360ac707ef0a2c0aa211ac0e630b880ef40e3322512cae18101c98396800de0b43176f34c50d9415323b402a27220c1c381cf725f924b82acc0f440fa02e9201380f1b283b2fe33723141f27d633cb1e0c13452d2417f501012d271865277c206710212e8c378c0c30136226ab1dd036320aed10a21bca1a3635e20e850fbd23a60efb07633399228316d3107f067b2f66050216d93c4c1d0237e600022e6f,0x3cee20ce2f8b2cf21da02a3d396f16850a38098809860a4b0dad28931c85253712e924a215981e8d2a0d1448258009732a9c2a0d112632970a7b088b0430387a3c1523df24d0113f0cdb28d73c7c369612411f1a34e103c313f1330d39bb0bbe389b147938af11c83291227617ca2cf8029000b617f2126f38cd162112172022134334683d4a2c0f30980861150727c21bf13dbe2c5236c5393820d61d2b3bbe215901cc0c8334c312d82bf40d6f379a2c9738551b132e9d3b0f3abe2c0d15e10ad2110b0f5f017319bb0d11191c33c9357b153a035f142705e63d0d0b2c28ef048d2dbd059108540e4123152c97013005182eb90e0938c008ba09292e7510cc1a8d10691f2737621ac203e60f582cfc334b0f242cba0c232b14286a21c11b0d3a2d039b30170bd12ba418bb392235832cba3382113a0423),
    (false,0x32670c003c9628080aec182c159410963c2814ae303133422fed1cd1217b14890c5d0f18281f28f70a5c39641758128b32af2c2222d91bde266b1d8e0e3222551476164e14141b690acb379e1cf537e0062b1cff12870e7b0f64270a132933952b492992055724f70979143229aa015515bc177c00780a0635451dae274d1db2250e09762da9114d3a2c0f220a42334127421091144428cb223c00b9184238c11f980c4c26d52a263c6a0d272e383a3f26d518fb05f32f461cda3937103803de38bd078b31f5053b2b1711f638f614ec286131a132f12bab165918a51cbc072014272d1b20b533cc3c891fd700793d972f7b3512371f26f10d350a6423cf30bf01bf150e0aea37812a863c282c5a06ec080e3514220a01de24ae365d20001edf2e0a20200af63797371711031db41b0e216c2b0506b7,0x3ac70c0139b02dc2197f0cb503f322792082199b158d1b3117310434030f328e086a3366282c10af14be3823221022091d0b0ded0dc43a5d0aa93bfe3d620e5b01d5396703df059c17c51581188f22753bd827ce0ffd0a071b7c3b462c132fe00ecc1c2e06813c3408e3242718fc250f002c378f109e263f099d28e7220b1db400e405b0189c1bdb22bc33790e130c5d28e311632f602b7326da37a801402be138bd16943c153bab13a70b0318f31e5f2e041b4c38dd113e1297360619e30fde053c34e51edc1d96284a0bdd069d2ac625fc2af82a8e2ecc30f310d000a1103a1e5829e3051312ee1faa2e8e12a01ff121be164816d1031d23d03a2c117939aa2ab4022c3026224406e9250c042d1fb10a141e6e24da2a522d8d23510c501e83090309d027710b1300d63c6823db371727e4249e2036093f),
    (false,0x2d0012b62c15301a0fb838c70af111d61cae255e08361949017012c7258e173d1a330d1f17a52a9d17212ab53048197437360b160a3124ad3831253806d833b21cbf3b51393e39dd313422181ef33cae35cb3d3d1e7c18290fdb27702e4d28653d6d01c416c90c412b7a07230f372ca935cb07db3a221ae22acc13a1036b1baa3649309603cc09e41b991ed12ff80739328d2e1338092cc332cb2d1f362302601169209138f51601138712932fb23c5536cb21f70b653bd409543c63155a33f4060d32c60bb03bc7383426090fcb31cc0c46148638192c8513d2257f08e915c806e41bbd396d20310acf1f5a1ff73b9e0d851d691a1334a41411250f22e8165a0a4314a301db19fa1c4d00f42e94265423e52c4e16902b1a2d2209a335693a0932b43d7c286634a612240adc05de0f35151a3b3f108f,0x53e159100070d940d3c1b022ce212ce36070111258205d42ff41d911de62f8b0db613b41ac715633aba2e213d0004a7096a13cf1b7f0d40202d345c2f0439f322661c6011e6170509dc2c6815a112c436f731410a0f1f2a06273891193705af08a13be83a9234d53c8c3a2831d20b5a28c4140438c535fb10a736ab1833216209301f0f200115cc0fe107d914a40d2c13fb3bc62fa1072e231929232a5839de3a79039438ed24cb313d388a17462db9323b32140e581c9837192ef53beb0f9c025121bf18ae06d5032e092f2fab37bb261c157c2ebb37d935982e342d2c1d952ebc3a541d761dea0c132c80319b013718f5194b1d5d1d380b5533102b4a1647090f2b35312937f91a45319f070416132b1f15d821892cf925dc263b07ae3ba92cfe1f902fbd37c034561acf2c5400fd22a100252bb91a42),
    (false,0x38d31eaf30330f4208a306a33516104b0ccb162d137d3d8c1b52343b162d28ec28a629252bdb3809056b31e53c7e1b2f05d7339038821f98073820d02696258a27bb36bf024d036629b60d5027402d4d186329832b7408193cf01d77374d357d1af00dd5376d27323a200a0120080733159c1c863b38048e27ec09830ce328342c160e2f011d10310460279133633d721bef2bb7336121da34aa0a5234033cca07cd2ab728ce26e514d33a832c090c611bab18c20a8f0ed90ddf26e917130c3901cc22a90458292c3cfb053b27d23d2a14110f91288f38550cc90bc72e9d1bce083a13772b113cf62a9a39ff252d387d1fac09ec13751ae80d1d3a920945325437af375c2d1438a41f7507533b342f2c2dc008103cc63841147432f504b302e325a61faa37ea15012b2403473be02bbf225612a52ba8,0x307926ca3ba236e42909382d34f92f5e23dc07d13d9c3baa23e83bc9296e351132170a6727fd3a081b3402e6089329793d0734f8003309ab384936792e4f04960d4f38862ba030d612bb2271057727152cbb242c23fc2c6529ad1f7c1c7c2c410c6a03c63af0317d0d90012b0daa34af250d1aef074217662daa1c5103dc2a622a7628af089119740fe023980e3025bb3cfb01dc24b424290ae411bd038a03342673138e007b004721d00dee26a42aa80eb223e60f7c29f520c424f10e80280f1ed812be2ef40cd51b48340f36ab2d4d048121992b842abe0c4b36bc195303452a5a21b71af60c660a9713a629060a742c5316ef23b0243c2a6703061e833adf1f3e01cb14d228a2034c1f111fe0398a206a2d7315e723ed1deb1f0931281bb538dc2e1724bf1b4230a714aa1a763ad53c9f315d1f711373),
    (false,0xe2512c63426034517cd208e2a451eeb32bf294e111d34d520fe09b6196e238334412b9735cc319419e30ab02c2d17e52be31ce117870d803a3e17602d9413ba18e034be0f2d1d96245f16b532423a64385d039313eb2ff80d6226d9276414423752199b12a91bbd067e356a37482db50e212457246f1ce0331d2d2030e500a7356e24ce0bcc059528793c471d462acc336f0ca01e4416fc06b104cd33e427103db014d8260a1bf73c54023529c519cf2493332f06d22d4032fd10db06f30a5032ca3bbe1d413319129b354f05e2311b0df02f313bde2fd92bb900823b15205b377e2c2228bf0bfd0acf34c710bb0b62187a341f0d1e2ccb2eb0295839ad239737373c4c0a94035921e71ec324dd05b32bdf33621ea8369d1378181c000e2a92152b213b17282edc3cb51de61b301ee200a13a6d2106,0x22fd25b72ccb17380cbe1d522b0f3699379a3a5f2e55349d0efd19841f7b016b314910b708f2304000af0be4033c04be2e8112b60e47390a05052ddc1eab0f500b8e1798173530a728480ed32dd42df511272a2717931234046333a21e4d23311aab0f9c1d660c5211db03ff300406220ada31363c3d30f33938172e2d1207df15092d8814c80de81fd305803c470416374a31033adc255020e314130455147939d62c050c4c17a61296323a15053daa1d8e38ee11d3236c325929fe22bb08541f1d1d3208432eec2b881be30b4500e52ad40a1d0a0d0d6131260fc931f80afa03dd168724dc033a1e8500c70f89133a330422981ba61e9b0064030e148226a3370e0c9a35881003002b01241dd72dfc1c5a0b7d08d43c02188911113b4c1d6039d236c108ba0fd0191e2aad0dd32636253e02c222443d7f),
    (false,0x32b73a0e26a639a400790b5b0b613143014b27842e5100ea2542352b2da015f40c140ef30d9d33ad05f312fa26d025270b9710aa2a49128b35fc2499210715ea26151fb32af20afe0742385819fa1ae71b1d1132342410b01a6d025133b02c7900c033fe23a1258119690847010933d0356304890f6822aa3b0a039f3d3b263a2c0204ca3a8813d93c9b24942e7d2e6e1f8a335a2b36042918aa2db205a8168f247413562bb62571044c0324186f295e2a2c0441085b1d911d7a09ac07170d91189e224e2db8356129733c8c0172206f30ea2efd220e3be437dd1e7a1a0619bf146c154c210402ea30031d820fae05ea156317931ec7123a34fa02922490311e3c6d364a04ba109d27d328fb23f108b2235b3cc706e8256a10cf08691fe00df828a717fc3d3d1e8e29970bd70d0403a224f839b53947,0x21f0186d1c3123e33261172c33b13cb03248313228d4125c0541067508f4260634a219aa09bc01a108510e22035934050216078f31a111cb2f063073239429823c9a3a381bab22e60ae50a283319386211ad1c432aaa0182394a1c9a1fd8329d028c344514c8020a2aee19f9315123b52ff101fa2b3f0c6132892577088805440d1238380c1a0836060f2cc20f770478020522cb27872afe3a040e39101f17a60c3002290a3835bb34cb1cb415bd117b342421681d2a23f3126e1608096f24060fd4291038613d800db33aaa313e1bba3575312116cb330e3861158a0e700c420a0212c02380112d3d580b261b211d5b2dad3c19143612871bae0b8129c1045c3cd20bdd2a9132c10c68010c2d9d08b631040d6123942d223668077129dc26020b1c0637076616712e0d022b0f0a200b2f3d25a0123d1cf1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no15809n157 : ¬ schroderPoly 15809 156 ∣
    (X^(15809-1) - 1 : Polynomial (ZMod 15809)) := by
  exact impossible 157 15809 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row15809n157 (by decide +kernel)

private def row457n167 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x101c701c701c301b3016f003f0016007d00010009008101ba00f3010d0046016a0100002800f600060095010b012700a900c80078006001b600790043012000c90064006c015a01230102016d01640139018300fb0133007001a801ad003501a400f8006200b0013e00b3016b00f6011d00550084007600f5005d002e,0x1ba00e701520136016500920062015300d901830037010801ab014b014f00c80189008d0050013e01480041001b005d00390009007e0167001300df016a01440167006e01ab012800d8019100e0006600b800b100e3006300c500d60017006201400134019d003300a600bd0044005301b700210069007000ae004600c400b1016701c6003601340197006e012d002201b400f3005d013b0186003c00e6015e00d400eb00fd000f0161019e0185006d004201170145007c015c010c000d00fe016600c3017400570177006d018e00ce019801b200d2003900df0020013c000d007b01b2017400f301a90115013c017e011800ef0190016901620132012201640197002c01450109013d004c007f0183003a00dd0069012f015001300005011900e800ea01a30022004100c500c70060003f00f301c3009300bb0171002100f700b1019c013c00c600b001b3),
    (false,0xe1018501a401050072004101a7013c01b6013d00fe0136006000d0018000be012c0124010b0089015400c6018f001800cb01160010017f0125009000ec014a0010018800b400ba00c9004c011b01a201890169011c01350132007e008001610117009900a6009601ba003f0108011200ec00fb00160063008800fe001a01c5015600b40124015c008a000c0172012b000d00190017001500cb015301b6012d015e009b012c00c9003101a300e400b300cf010101a4001300ce0178006b0072002001ab018b019f01c2017401220015007d004600dd012d0020017600b701a700b5008401a300ee00e500d500ca015801830049000d00e0008100ea018900a600f4003c00890191004b01630065000601ab018200c7010e00ee015900c3000b001d0065008e011601bd019100d6004500b5012f00b2010400310091006a0065005d00e200e600330169,0x3d007100eb018f019200b001c60135002200f50062003d00260018005d00f900c50158002900900026003401960199011a01c801a00004005800af001b010e0156014d00cc00d700be0009014f007d004100a4015200d7012f015100d10086000f006400fe01a1017d001900e50071009a0136010700360117007a00ca01a6007a003900e3001700f5018f00ee01bb017b001c016e014b0097014801640174006e003f01b4000b00ee00f80047015d0034017300e30145002b00aa019a01a300210187001900870173016001b10052018700610014013400d80150005b00bb0048013200f3013700f500d400370111016e00cb005401bf004a00e200ab000c004e003f013d01a400e80101017f01b80158002900a6000c002f00d300d600300078014c00fd0178008f00ad0100011301af0037016700c400b30133012d0082010b01a1010c010b004000d4)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no457n167 : ¬ schroderPoly 457 166 ∣
    (X^(457-1) - 1 : Polynomial (ZMod 457)) := by
  exact impossible 167 457 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row457n167 (by decide +kernel)

private def row1009n181 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x103ef03ef03eb03db0397026700d4020b031802eb021f030902f502320265012302db02ef029b021d03e900b002af013100930012028402ae039d02d003a40107029300d8012401d803b501ee03c502f0005101a3027e012f01a600d601e3030a00dd01c60306038403e302ee0251035d032402de015c0342005403a703a003a8019a002b03cf00470219003a01990023,0x7010b0084039d036e030d03b300ee002a011f01cc02730211038802d5021f01d002f102ce0094032000120179005b03ab014900c101c90183030e029400d501c302a202b6031d028e022400c30205035701f7017902b001b9031901da011401df02e2005a0109002200560219005e03be019a010403ed016b00bb03ac00400397018002b7016f00d701980129019301a500500349024f011601bb004300d80282006f029201c903ae01480152035d037602e903af020c00ea001502440032025f023002390205025000b403b4003f0055018701f302cf0003031f0239032400e700db0171006f009b002c01de0037019e0380015e015902d200a302ba02ef0323016301970243019503a5019c01a8014b01d703af01d700ec01cc01ef02ec01a301be0284037a0077022e021501de03ee031702ab00e30268021f02bd020d03c201cd010900130168010303ec01290179005502f5007602f4035d025f004e025a0134030401ec),
    (false,0x31026503db0018015901750306001103c300d90385000d03ba0156011003e3033e039b00bb001300a903a6035903b500de013f020a01b703a5007202c601b6036f03090009014703a700c30291003f0139027e018102a2022d01a8016702e300e703570065005102eb00a102ee006101de00c8002a02d7010300d60387017c037703aa036700bf033a0292027c030700ec03c90335032f018500d2021803ac03c60094026b035a02e80292015e03c200aa02bf009003970127004302c802aa000702b0008d024801c703c6004c00b5030f03a7038c014802f0011c01ce0050014503a603140371014401e800c401d101e601d3032e025500f7037d031b01130247025c039f0180016b02f9028400e000e8017b026100bd03da004c0265028302d8031d021a007e0018026d02a10218029c01b0028b039003e8022101db029b0353019e02e303000349002300da006b03030108026d033f01e1011501200139013300cb0191,0x19c0115017302b9016b016d0224038a02f1021602930007032c01aa010000850219019902d0001a02a0015b03be01980189005b008b00ff000402f6013b034d02d60362035c025d033603ad016b02840391008c021200f202bd02ea02bb02ca016e02100103025c0146004d025e01290190016203ce011703d002d5012602de013f038c0187037602cc031902ce0275011300110367012002b902af0046011d035103cf0092023c01cd01320376010003dc00ea004e03d9000a006503a30066015e01fd00df0083028f02e20082009e00cd0386002501e300e002fb02f703510257004a03040060004b02d2033802b90355018502db0376022d02bd020b01cf038c006a011c001e000503400363030a021803ab0342037c036103d5002003a60215034c016803f0002f034d03b3028c020b01c001950374013001080382023e030a028200fb02420231033602930225021703af026a008102d9002c02b302d600bc0214016f03da),
    (false,0xe802f7008b003b0170022302fe005401ca037b02af02af0046037f032502100123032e003900b10015003d00b6039103ef004203cf031e01d6015a02410184038003cf008a01fe004c02b900d20112005202db034503a503340035006d02db02af0109005500d70391038a001d0110033402ed01da0319024c006a000f0023032001b1025a00f401a9014f00a401dd037b020c029b019b031b00f002a801af01cd00b8008e024a02e001fe02c000d00055000803b301bf024a0054008c00e900c9015f0007036a02e201a302ad004800b1033800af002e00ad03d402fb01f501b901640303020201410220038b00b502a601c70339013400fe013e003c0146034502e203af02ca012d02f10072037b02c903940068033d02910121027101790331003003ac02ca014100e20207007a015a01ea028903160367007d00d8012d004f0061035400ed01ca00cd035b031301100294008e03820223013b00a803ca007b017c033a,0x1d01360099002a0266013102d1026e007901a000f002d002fd020502e701f3033e037000e100d602f302d003d000a00086024d0130000901e6023601a200780358028d015c01b402c002f103880312004c02fc0147030302d9029502b70394016601a5011400c3033e004a012e01af005502b70196026c003c01e1024f01010261003803ef00f6036001bd0194004a01d702620328029200e803290086029701f802a4019d00b400d801f202f7039100c401ca01c8015b01e90143020e017f03b7004001c603be035e009b00b602600383009a033d028a0290011f018c02bb02e101d30226030301660386029400c4017c01c403d301de0101030902c4022900c8023100f9013a02ba01af03db03a501cb0030029b00d0012f03c502cc0109022403390202004f0233020301e1034c039f029d01140126004e017b007900cf024102b80179028d021c0055012401da005a01be037102b0022a01bf01f400e7008401f500ee00ea)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no1009n181 : ¬ schroderPoly 1009 180 ∣
    (X^(1009-1) - 1 : Polynomial (ZMod 1009)) := by
  exact impossible 181 1009 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row1009n181 (by decide +kernel)

private def row7717n193 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (true,0x0,0x10000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x11e231e231e1f1e0f1dcb1c9b17171adc126c08d50fed01a013901a02164d0f5911b81d660e461e1d0d6e119012ac0e4d065904b0184516be123e05230036141a1b3e115612ab1ca614ac1a1d0d50084301991b6903b60bb90c470d1f13d31043149b,0x13070006193b1df50d57103d130408740a790ac8147e184c1aaa188904590b7d04661a8d080a1a690a5505bb12140819064f01520e9d0b6c00b8036719ba1c7d087d1d9d0c17030b0dca102e0f3404880b4407460cae02cf0238149a1583098806bf17e60c9010c01ad01a1c042f022c0077016f137f1899074f072d079a169912d81d1911c506760d751a611062163e19b3170004d416b8173a1b8b0fad1c8e11051d8c05a211d31a8613ce0493192505841d351d5b149106ac15a913fd1afd07830dfa12e41bce0b2e0c7b1cc01dc314a909bf1096069914cf16a318871981131512dc174311a901ed1d801ddc108c197a09f71c8f1cf2053b069f1d1f132b173d078d1e0e162a0d4c0af2029b0b0a14950bca1dd41cb410340fce019c1e0805f2151603a2132b0f2609dd18c20c6d0ba711f918de1450062e0c280f830e7313f50f4f15b815611ad202cb177211eb13560a5f09170a5e16bb048001840a5a142e0d2d0f5d0e890fd7031f0d4f00a80ab4184012f30f5a090c0b8a09960a14),
    (false,0x11e70ba810db1c781bce059219980c841b0d1df40ade19f3099d19211cec191d15d21099070a0a8604f10b30032f16e50bfb0e9a0a930fe6116b0ff61b7a14f102f61b6a094414ef09bb10700d42045b016b1451092101e40d0f02be0a9719f10e4d0c1418dd036c01211a0e02e6061311580d9e119704c30e77161b1c06132e0c7712d604d00b74071912740f2d18280f7e18e80f64021d05ca174a12ec0c5c1b49073f078a1abf0c3b061b045a1c7109af1511057819f41b0900a70e9719be06c50b870e5b13c109d21d740b9c01861c59063a08d6023201c11bf705af067f0a6713d005b7047f0a530fcd0f501697172800e4086d007017ed1b21093b1de0099c1ab3176e032e0e8d07b31270077f1211133e08a61516185306c20cad1d631e211a7c086b026a008a0f80181f0b9704c806c803cd1d1902fa1cb413f1179a1bcb1be41c9101e413650e5a1b710a1b08161aac041603701a5900a211a81ac8061218410811041510b40ca41d7b0d1f0dbc1ac3014f18e80a8017b1084f,0x138d1cc800f00d450466083709dc197d0e5b081a15290c8404440a5d1df215e80a090136083f043915630f0016ab18ac11dc100a1ae0000709281bb9164304c21d9f1302159704c904a311f6197908e010670a640453028e07ff024c016307f0022309e91c0d067c1de20af7117813640ba6039e12cd1dc807460d3a1d11056c1afa12d1158d00f71a611a6d0e981bd519280bd114400aae148912e607490fd5175714170fb603b900d60cb8177d12921c3f191c05a902fd01b51e100da91d3502da17380fe1069f1033017e0f680437039f1119075314910e57042e116f02a01308076d018e065a025e1b63019d199316121cfe176006b1189c0f4e094403e81cf20f1406c5023f14f414fe070311b2122111f5105a0979023611610e5e18cb1d2a085d0897144c0e5e1c8d062801dd131d1498166d04d50af118d905360346122b18610d2a0c860c250a550c4214a90a880688100900f504c7085a170a1b580bcc18910ad20cd917c600eb03851d7f0d5214e608fc0d8f136314040b2d1503),
    (false,0x283040109f70b3b130f1737017808e0084d14750aa2182c0028090815d106c41d341b830b790fa5097a116f07b91407065f15cb123300aa1cfc093b01201806117e179a0a8318a81d6b1b1210870724000e085a0126193c1458063206680ba803871c191bc70a071e2114880bcf1d421a0b1e0e01b41a360c4609231d4c011201be04750dac171d0d1503ae03cf09f701600dee000200ee083713e9022911be07d410f5170800f11baa1636150e1a9f02321d2e16b40ea2026b15f91cad143b101f0da61d9206cb08f314ec039c0c6011311aa1109d10411dd9044a1a0e0730033313470645130e0289149819290eaf0a2a1846086a192f1e090e7902fa1a5209b81b5609b61c4117e000601b191a6d05871941128702b115391b52034f1d0b117d12c91ca3197c03ed1cdf1034021403f21bdd1a9106230efe07e5142c1e1202bb057f12b3070402b3099707650d0b05430f0610600f070cce1a9f06b30c0a11d10b340d0c02ad0a9914fa0ab114fb054b0f4b10cf09de15d503270eee,0x159171504720bfc147109da1de20ac617670d07050b0baa00141c5e1ae81d771c09075518e11b460b390ef2044c0a72016c1cdf01200bd00f600ca607ca160a11830f291c4c0d26153607221cdd01f60a310a510d79012214da0d9d18bf11b6133912ae02e612f60d86107509ca052b15fc06c7171010940f49108b0a6400d10b250a510f0404f2122211591c07072a15fa0e1402930ce50d0b081f0c3915620f78190a0cbf01bb09e6191e0e1b008a150f0d761a3815bd1bb2100e12290f481c9702011b57031308a50717053b07281708196110ee035d070a08040ffc0d9f00d10e2008e9164f14700e310e7a0c4613da07180b20111711fe055511e500620e3815e702d3176b17a1020f160e1ce50967118511b80b4312d818ca14b011c8194b00fb1a7a091702cb197c08af188c1b4419b10ea81aee12a704df174a16811943095b0f5a1a8106950796172902040f3a02520d691d8e07330c4b01fa08a71b7e125d0493167909e513271caf168a0ce70dd10f0d1c330a460ce0090405bf),
    (true,0xcc60ee3188d04fd1b4d054e180e037200c4182818c008d9059816f50364007b17ae11f61804151708d104631a471ab106fb18660c0300c801671d12163b0a721c700f5504a7021c06d105c416cc193c0f9408400258063707691604069c02e113e41aeb181d05631d7d00531e1117ef0728151c148c18181aac159605db119e14371a7c158b1b4b054a08bb0c720c4f11720ad7135c180b11ea0ca302451bd9119b1666155d19cc1b9f11cf1cd61568054a05b40ca9011a00cb1404165602c70b1c18af1435162314d21d39079318f2181305640f96078213fc109e03d10a8c0dca067a1437060719a8197e05d600d0197c07c215d81642037d172c01bb0ec60aac0eaa1840173f1ad8189f0af20312133c0d6e1ca91c71014c0f6418df140b098f0e2c0f161173042c1a750e7e10b71a28095900c307dd0a7402e70c68034117b918770a1f089909a010d61b1805231dfe09d100c10b030d0f1082027a0b9910231b580d4101cd00b219d3172910bc04c702b31b30151a0f0e0106058402ca,0x130503b7195a12440d8f16ff012801771331001a043e15d80d851c0904700d6115ca1dbd0d0b0c661b7d1909100a007612a105800b8008e31b4a0bdb120b0ca018df11521a0609210d6a18090f0f076f1475139e15840a24154a003319060bde0bb91af91cd90f25103f172c0be00a37009e085c0bfc0918036408ea02c11a731344029000d60eae061906d210fe15aa1017103409210355124d0499091b117106e104690d92044910f71dd911c611b913ea162505ed14be10ef03c41aae11d5136f03811aa515150a6e1ce706d002a6037d0ca015410b1505f11d6500a20e2406d611bd1a5b11d20ddf1019042b0ae6110f1c8616a519660635118e171719d514d7189a09bd1982131618d813dc0a3c1833170018cb008907b9124e057d13ff15bf1ba91b2512c713120242030f1c1a0eb80b1f046d0ece1975142600a40a8c1732004902141b8d1de71db016e8033d0ae10c551324153c03f00e36004f000011d0061e0b7205930dff02d3063413ab1831085a0073148b13b109920621002a),
    (false,0x2191ba9123d1c0f13d001dd19e303a7123a0c8608b5099c0be40e040d2f072517fb00af0e9b09bf167d08cf13dd05aa119f13eb0add0ead1c851d8d01a81a8c07a010151a5010630f1800431c400b771df219dd175e0e9a177519c4000c0d701991084705e41a9110df148515ed002412e907f111620ae71abf114002811cc719e001db176116dc1d360f2e0aa21d85127b08641a8a121a0f8a0c7b0bfd1674042f079c0cf202b80a7a0c5d03ef0ff60f63051112ae180a0b24063e198a0a69065b00871a51177a166b10d0108509a203a9068808b41c3b144f04fd0c6412cd134b021d1dfb087e1cd21c6a082a0b75065514bd16341dc71d301b571dc5072c09a8099d1d17067503d5025a0a9f05201843025d0ea80554047c12250a1008b608e9005319301d97191d0d9b164e134a19f608fa074403550dbc1c1f04e907a7160f07430120046f0be003f81069120112610dac08ea132f0333043417f7009c02f219c103f3131f056514ac12a60b1309c01aa216800f8d06df0b3b0552,0x3d511980f5018bb00f214ba01b1003e0d900f700f08171e048917ff03830f4b096514340640153307d01d0105200adc02ca1a7407950a8d14b119320bbf135802aa1541160f09880ee810831ab5010a16fc09060ded14960ea213db09421266001105dc042c19041c4007c1137c00d91df719c602321a831d710cf802f8192904fc0d270e201a450320176a112901b9042d1247154303910fc708b3129f0bf21083185610720c8313a800ab19400e6a05f2116213bc01b311171aec03eb1c7917fb028a19cf18f904cc024106b3111807d1078e16b807e40d540212131a05cd16b71848117c1891146005211bb51a3b12a00e041c86180118930f1f17c41165090f070c16230c9702850c080ba009a40478005105741adb02e1050b10621a9105d717ad0fa70bd414200e490b180eb519f217290397075b1b440ca8195902560e57159b187603e40e8b00f21bbe1b0f0c3f0c4b0a7b09a816ed049e1b3d0a7d0f77043718bb1a41077f044106a001df0615187b0f131d7f12d0107c0c150ac0),
    (false,0x154d1523163d056002d70c500c5005e50ef71844136c123905a61ae315760b9b0e4415400b150c321ae808ec11570ddf00330c271b6909f805eb177c19130d341b47119216a8173a116d071003cd139d00330ae007b10ed40796139b059f0446126213ea0cf714180cea1a9616100f00167409161575153d119515a1152c0c810fe005ba0a3a128b0c4e05771498151112ab164618501e1b11b710c10de10cd812590c290f8118a400151b9e02f509cf03c9091f015715c20fb90b7c147b0d70080f1302112005921dab1177055404d817c4043011e6055118ec0571084908980829046b02de1b6718c90439069305ec176c0c2d154915391c291bdb1a2a10f70e1f0caa13cb0d3b0219136a1264011b1c1415e903140f3b0bb108351d6a05db17910536181d1d580e42184e0c5f1b5a1db711791036174a11061955017b12a616b601a215a905cd0fc2085514710a790431068502be04f11e05001211a7075405b2073f139a0679022216051c9d169e11bc0f2707d10cb713b904b30abe,0x76e09a0126108ea1d4c11e2101412ba000d16360187095e02ed1cec02800c63017f12fd160f1cba08210e491d9a16fa1a9e0725026e16b9185c077e0734178319570bb8174a0e731ce40358088d17790ff301e4014d187f169c0fd60d1b109512a811f60ded1567003a119f0e0e020f0302050502b81226123908291b9617fa0395058301450b3516cd009218a312c403cb14a3102403d106d40a5110b503420474121f02da13f207de07121b730d2e10fa10df1128114312480dee116314bf0b1f065310db150c00fc15511414125d08120cff09d518b51c3f0b85075e060c1d8f18d3126b0b7b0175040f07910b1b009018d707a10c090c7e0f4b1ce01849135e1bbe01a11dd30edf0cc81a8c03730ee6129506fc151c18ee1183149b115c1d2919b7001510d20fe4151a148401cc0bbd0a39056d0af800a510b414fc1e0c1ad91b23119e1c0e14520c020425154303271cf8162c1331020c0512112e1b8407ea05b0179a089b0fc4042312c21460012f062e0e871b020ce604b60be905c1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no7717n193 : ¬ schroderPoly 7717 192 ∣
    (X^(7717-1) - 1 : Polynomial (ZMod 7717)) := by
  exact impossible 193 7717 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row7717n193 (by decide +kernel)

private def row1193n199 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x104a704a704a30493044f031f024403da00a9012300c0044001e8018c022b034002d6020404560250032d00b802e403fb029202f2027f0264030203cf0499027402ab02c9025f0035006602b801b200fc0147037b01bc00590243044b027e032e00a7035300a70413015502e3006c0150035803ad03a1043903b10028001001f7042500d2020903b001de02c600960002000f02cb044000ea01a802c6000b01d6014703a703d600f101a1045c033e0394024400470398013d03d5006800b3006303f603dd03500215,0x3003700090038701cb003b016b045e011400d1035003e700d0021a008d03b60167015201420049000104920212040e00b60278036b044b01be024c03c902e901f402d9032503c8003002e800150388042802b703ed01db041700530494032b03e8028501a3029e003e022601fa047f044e039e01d3005102680389047f031d03de039b0219012f004d00ba016e024900ad046f03090192012a043d02c301fb042c0303027b03a10316009c0008027b0200014d0021009402b3036c014f0288020901d0019d021e00010140044500a101e3026400f7009803df01c40243045701ac045d04850408000901c3002102570137019a029600d202ee012a007c000003b603fb016703d804170344006a03ef01fb0001037d0447034f02f300f903e2025e004b044a02a4019002f8000f03750460019504270305043b049d02aa00bc000601aa0160016103f60304028501500016014c024b0198000203950191028a03e301ed047501b502ec033d03f4022e00b5048e03a5023b04520289007d01e0023701830438048e00080101),
    (false,0x457046e010502360255038c026c02da02a701fc0469025803f5038d040f0069045d01ad043c01aa01a5032202a6007c040600c302e00010012b024903b60289010e01c1020a025b0367049d00cc01e400c503a9019001e7003e00bd02c501f1007c032f03a900d9011002a802360025046304930338005602a8046902f7027501f503c600f9032f00d2017f005200ac030c029d01b101ee00710329030d01b2045500d4009b0217009901aa033701a00478008c01ab01d203fb045a01ab042300fb013200cb02db02b80054040b03780144006602cc01b00012012503b20328014b0113006d004e031c048f045c016602e201460190006300db018903790294039902140004021a044d02ee0113016802ac02d1048f036701d70225038c024303e7001f03b6038d013900e500990431013603fa0425039903c302fb00d302f102e603ae02f0020d0146030f0365044801b601b6017e048c03490084007d020c03d10151048500d20446001c032203d20256012d02eb03e3004d014004560210015e04a5014a015a0239,0x9f032502d60000029a02e2023801180323031a038f0267003c0303045b03f002be036e022f010f00bf0331013c00be0432009800bd049e038f027a032f04470074018f01e3022a000e042c000c000803e3010f02e4025d006d045e008b0181016f00ec005901ea011b000e0329049100830307049602cf024302d702ec013b03b60493041c00c20378031f02b60155003901be0155027503de017c0339042b012e0046026400be034503ff004c0358047a02c8019c02d1012f007e007c018b02ee035f02ba02f4041e0414039a00470108011900ef021f042b02fc000503480357000f00f4015c0295033403c300de021f01c5025003bc024b010c023e031500810408042e0215017a01d6001f01d901e200720372004c04790117016804a6000c038a013202300498035a037401f7002f032600270012034c03ca021c001300b5029803ed0167027000c40222049f0196007002db000502bd00ec01ee011a01d404290351018201cc000401d801cc002301830071039703f801de033e03b20492033f02ef002d0353018b),
    (false,0xe400e800ce003a035c00d304240269045602b400ad0191002e002c00ae0445041501e3016d0225006b03bc03e002c50072013402bd02cd006d00da02f303cb048200b5032600da021a00d00210033e00ca0142013800da0390002803dc01e1035d0260024300e9008f0359032f040302dc0002001103c60334030200ce00d000950211035e02d502d202c302d20199015d02b00107004000cc016e02e3047a02c8035a0323002c00bc01a1030503e60378035a035c047b00bc049f015002ba021d01f1017e0309022603bc0368046f015c00d501ec007d01c8017a018e020600cd017f043f00760012018d014803640168037004520325033a02c9041704a6037b0417018a0189029402450395009e006601970172012003be000b018e00ae016b033f033800b901c70095025300ee031c011902a001ea012a0439038e034f03c6027a029d00dc01b2048b014303b7019900a3033e012a00e002ce00a80218005a006500c7000f0269045300020414008903b30359029b032702aa03ce0213035b037a00ee026900a0,0x36602c604680390022b032b01200310003a01ee025103b6047b047b00ad03c201b40293016a02f1020003850160020001ed048000cb0081030702a301a0003b00ef0259008003b002c702f401eb017400a102b304340104027b037b028f0005006a044304a0006a00cf02550254025100b200dd04880483025800b102b4011304080411016600a302c5009b0113049e031f03d7006602ca00570380038000e8004c035402c201c2011b029c029901ac01cd03ce043602a40106013101f40394021e0200017403360388016200f200ad02550379030100300484046f034f021203ed002e049c025c01f5036604110287029f0329025e0456011400f902a6032901ce01be031f0293020f037400bf046601aa02ad00b402ae006104a8043702020486026203c901fe022b00ad005701ab03c30128018603d2011503a401b6023a01e7006b01c20323029e011d01c702da02d800e903b0006102350276024702a5021800c703d00114017e02ba03fc040101e8020d01c8032902cb00dd045b00d6001704a501e6013d018503b1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no1193n199 : ¬ schroderPoly 1193 198 ∣
    (X^(1193-1) - 1 : Polynomial (ZMod 1193)) := by
  exact impossible 199 1193 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row1193n199 (by decide +kernel)

private def row641n211 : List Turn.Row := [
    (false,0x0,0x100000000),
    (true,0x0,0x100000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1027f027f027b026b022700f7007501a0004f0130003d023d021100ba01c5015d019501b9013401550219026200fb009d01180214011101120275014600da009600fd0243001100d0007d01790026002f012b00260238025d0049006d008e025b0153011600830233026b009f006201df00d101e0004d015b0230004001c40180024b01a80063013d01050127013e00aa017a026d0154025a00da003f01fe018201f401bf0149025000a30054008b01b80237024f0010006501b4017f020501b7007b00760242011401da000800fd0215022000150224011c00f2008e,0x1000ce0111018b021901b1001a01f100e601df024f01b0015200e902260085008c00b3016300fe0255008001b001a50203019c020801b8027d007c008c006e015302390183008700d201bd026200ac023a013f001b01b401db0067019d017d02550122020f02510248006900d8022e01b700f10040011e0021012501b300e60243004a0098006001cf0264010601200161024901a201d000c000b60231027c020e01ed0269005f02430065020d010000df00c9025300e7025801f5004100400252001f017f0204003c01bb010601fa017a005700a3011800ce003a026a0027022e012201c300f3012c025200850017012401d00224014b01e6018c00af004f01a7005601a301070068025c011f024b01b100ca009e0090003d002a000400ac0031021a0126027302070004000a01da007a0146020e0127000f00ac024c00ad00dc01fd020c0223000d01c10203013e027d027202770118011701680197018000cc015e01a400ac0084007b0039003a010d007c012d010700cb01b0000200be01f1001e019c00c001a3012f026801bf0063023c0077005b01b9004200e401c802430116),
    (false,0x1000137012a0168011501df01c80262017c0106023e022e00ec0044017101d8008801e3002000320177010f007a026501a1025b01d201400258009a007901170168018f016b0017002301a60262013301530111009b00b0017c0109022200c800f1003b005901b30220001a0158014a0066019d027e00af016e01f9011d027c018a0018002700fa00b800ce0111005201da019a00950108014502620080001300640227027601e401570069005a008201dc00be008e002b00ad011b019001a6013c00c00154025900c201bb00e301cd01ae027801c3002a015d0146022100b000250063013600c501ed00b1005f022f01eb001c024b025800ec008000fa01b90223021f01fb01d4001e00dc00a9027001a20080008500040199016a01c20093018d020101c7023c00c600e2026c025800ae000b0174002c0026020001ea0112000200b901d70040013701a4009d003f015602640214003d0121021600c600ed00a701eb02300253009901c5006c00f002550118027b004d011801cd009a01e401fe014e01f500a70226014b0077026801e8010d01a1008000bb01aa018e007c005b,0x1980005017c01a7012f013c014f01b2015e007800910229012300be01bb0016011b0083015b020d020e021e00a5011002440056005a01de01af01e8004a019a01b101e700b70231013a01550271009701fa02410210002d01a5027c020500f9021201cd00fa013400ea0098002c025c01e1011c0100007d01ed01f2012e002d0088027a01350002005300f60084013201ab00d4006e004b018b01cf01880128007a0278013c0021004c019e001d0207015100c4023b017e0090003400cc019f01350115026f00ae020d00450174014501ec021000780243006f000d022e022d001d010401e600aa01440236026d017b004b024b00e500db01b001ce017100de0126018e0071000c020a00df0097019700c8025a003b004b00f0007b0010003301f10157009400c300e6011d0031019500cf007e00f401ac0170006b001b000f0232003e010000cb00da00af027e0230007400f700ba00db01dd012701320184009b005b00680266025302010032020e004601d300a90243001d020601a400c4018d025c0072007e01ff00940142000b026700320166016d00dd027a002b0166011300ac)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no641n211 : ¬ schroderPoly 641 210 ∣
    (X^(641-1) - 1 : Polynomial (ZMod 641)) := by
  exact impossible 211 641 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row641n211 (by decide +kernel)

private def row2113n263 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (false,0x0,0x100000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1083f083f,0x83b081f079704fb0044011007a102b300fa053d07ef006603a605f2069506e605a70738030304b100700510015f047a077200c60361035d05c901f302c106c2021e032300b601cd046e0777024a016f06d1073e02a00228074d06b307e002e904b502b2069b016806a40337047b068f039e001900bf0412041b05e80074069a01ec037700eb008600b800a2059b05c5047d0346045d06aa0488044d06340174015204df014303440179025903e60480025b078f0522016a037e00c0033e017b046b010006170089066d01dd05ce045303c801ca0223066504e304e7064d01c50662072107ba018f050e068f00d907930829082e07cb06d702d0045507cb00ba018a05e3010e06d704d307ea044b022502df04ee011f058a0335013b0778033800040381080201e3062000ef002d064f081b072f00bb04e6018105c801fc061103410655081c06dd04e4061504fd0321069305cd053306fa00eb0224063107da05bd019200a201e302a40788007406b8006d060203b2069b00d3075306e4048f00cd06f00416057d04d4026f070e038e00aa057103f403720650069604fe00d301b3006500a304240621048204a100560211066006fa0486023002d105f207a902d4010d069b0370082d003804120450051e06540052009e01d6024b03b6012004fc04b203e1072c008100bf005b0413071401c307e40810022f060604a5024f011c05d001a60674005f0806),
    (false,0x24015000c305ea01fd024100a004ec06fe011f01e1027a03f104480252060a03cc039a003906c6025c0776001d075b00860754044d06560191007d067e052005c8011401ea0743023b07ee073e02090246012e034006bb05e701d6044c05a0022b00590469083307130771069206e60471072b06b804cc029606f106340494005b011f013802a2059c0825078e07d703770742000e006e00a40514041e050c04ff07330815073b044401f500d9032f03b9054704af051800b102d7077802f8014503d1043a077702ca05fe058d051902cd0531030307ee037407bc01e807d706ae06fe054104cf032205ec0135082404c40064078501930691057c0404022403c8047a00bd034702ab032a049d04c103c3071b07da049002e3000d03cf02e00581003a045807c7038905d705af071000330566031e01d806ea009502700623008903dc02fd014c0513031e03fb014505ae082d06a2070b06f407b3069605fd06e4054a022e01800740049e029d01c006d307d7058c0563023d001d082407d705c1079b047f021500ce009c009101f701da0560028c00680708056407ef016c00dd00f0068f057c0610036600d503e70572049f04b803fe03e5037501fb0700028a001e056f03ba04ba0727015305bf06760418001f01b603f002c20303074b04f7025f07e7008e06a9033b0650027f00d902690745068c0715058804fb0323082b0391000a0500071e,0x4a50306006d031a04d2024f031703a702d4003e065d0768024e051403a705930306002d05af01c8029006b207ad0744018b02300615032604a6013902f3028307f905fb07b8054a055d0464059e014b037f062d07a306c502d70638022f0832006d076601df04d7008e04f403d104a8019c07e10257063f0334044d076b06fb06a907f5018d071a022d02a6008307190488020104660781063101d206c90826001c03a1053501a5065403f604e000d5062d03990017038a07a105ee0289003e06b3037401140243015f0378077005230716061d02a2039b05f50612044304850127078f082e066a031f06aa05c1069503c8061e02bb0068037b053b034e00e0052c007a027e052405220558081903d1037c074f04f6073d059502d104a201d4016407ba054802f2019a042e030701a20345017602eb04c7028006c500810027083b0560044106350090035c048206c1017800ba0060081e07e30798078d0307070a074e077a065d0223079405b700a205c3004e0426080a07cd067c012c012a05d9013404610458049805e8038b023e038401650539030807f300b402cc0597073f02b00833063c01ca006f009f052b04d2051a0029032306130670009004d7016c04ee07b605c1013903ec035e00ac0459077c03d500b60516067706010635063a06cf03b907ec046405c802ca03ec01c106e8063b02a205980290033b02610429059d04a80745016600b3),
    (false,0x7c07de07af04a200f400c2029e042b006b073c025e037f06ee06b107c100fd037e0320073806f600fc023404c70360039c067c01ea042c076601bc00bd0002064607830702083606320753030705fc054505a80613028702a406f205e001c7064b0071062e02ae03f102c4048805b905b304c80430077a0502076e04c6009300cc013c074103b603460176014f06a8062704d106b407ae004b0383011e0522070303bf07f605a2049104be0586083802990278019101ff03ee01d1008101fc0137055f07c80606075401bc02b8053204a707d906bc039e037302fd068e007f05f302da060e07a60122027b034103d0041b054000910294011001f600f6016d06b30483081e03690552034d01b5056a070e0535049b00a5028b00ab00d70698050107af02290737034201e907f803e401d803cf001d037d043f046707dd005d056d052e03a70170075c061f076a04e4079902e503f10069051b005e068f072c06ad03f5080805990397035c030e016101c00595021806ea07a5028506c105f80686035106a2073800bb028a067906cc048204dc04df00ae07bd0536007b00d401f402a000260061063b00020338018c014e00ee05f2061103fa01bf00c20636042506f3045901c202e303a1056907c10251008407d400e0014c0275048a01b4083205a0064d073e04960067047f045808000001068306a10143075b032d06e9014c077d04400234068c,0x290760062202d505d2009c01b9043601fc050406bb073c0236083a02a2052901ea007a0515032c06d904f9017201c0026d06e604b405a604d9033f0130080201dd07b307be021102b704b503ed01e404d706c202e507f201ab01ee00de061106ac021b059e012e051d063d045d04ed01c4016e0490043f03340603075c02050743044406e10811027f05a0029207ed049006170310067705a50396068d03390527065107b80042061805ad05d006a90137031b0551020e022a059b05030420058e03a10763053902fe06c30040046700c7001a024702bd04f5068a00b50429021e05f504c805dc05750283006c05af031804d4053a065d0586034f081006f3074f045902b403ca051c077803970503015d06d206da04cb009100160825051c036507c2067b00d600ab062000f0002107240229078d016e030a036b0198054a04a905d3020005de06ad04c307300106055803470564035e016100eb07940015068b02c903e5038b05c70593006c072c053f0456015e011102a3062205a100ef01d70818059f00dd04e5057a00a603b9059c00aa0743029c02200558004d030d06ed053503f501fd02cf02a9030503c400b50233075201b8042a02260293023203d90407019903b7067002f1062305d404ab02150230065706360217052b04c10178015c026f07aa065b03ca02cf052407c6075e0493001e02c60257070402d106e201b605b801a703bf04a5),
    (false,0x6910597064305ba045306b307c701730159013c03c2003b05f701eb042d005c016b03a80777013203b2070301cc03d405f50027009504e30326082c02c004fc00bb04e9036900e80035077c065707a2056203fa05dd05e2073c07c501d7064c04f80537009f065c011e05e70094040601340798015006e607d0007203b60106065303b3065e05b700fe0374045d036a00a001db040606bc018f047605f2069706b2066600000699027f06630711021201fd0387011507d101d1017901a2061b051200b601cd0514049a0840052b041c04c204dd06a3011c02f1012c04e70073081b004804440423033601dc02df05b40080012d066004da0368080401e7065c048b062e032202270805009705ae001a07bd02a5083203d6062a02220805034b042b052a05510506062f047b070a07f7025903ee00a002340421076f077001660637002c00e8046f079a0711030204f104de07e205b905760322082d032e07a1050f060a05e50017041606640793082807fd06cd06c80711056f003004b3056200cf0167063d03b3021f0316005a00e901eb068e0630047d04e207c903bf06b70407071c0055043f04760629053707c403cd037107e002a800e101d5027a005b003001b807fb030007590290038a05ac0729055103a906ad027d036c075f068d07560133026e041500310056075a019e041c0288020a00ac0435049f0296045e056906ef04930523076a,0x47b00e8074801dc07da006c004f021f069e0838036806ab04e2067b0592017804040120007801460328005607b6062800ae05c60612050a02de0191014c064f067a027402dd048a08390011020a05b804d606db026804f001f20342054d045e02b30100065c0567032604f100610438077b04e504a50345011e07920111008200f7035904d503db056e0204065b043a02b406390381031104b804bd076c03e000160204021c06a0026004bf02bb02a7070e011106d30631083f076f015704c30060070d067807f603da00b7033604080247004c010c0683051c06ba07ec001902680718065206ac00d500a804630055011403ab018600020346082001110419006b024207040217006f00ad00c50366041b07d20405077e04c4042a04bb04b706f404c501a8073d032c000e072e03590021043c061a06e202500469000705dd05880726035106ba0119020d0126073c042307e007bf077302fd026300eb01eb045700c905b3007605ce049f0683071803ba03c6083a055b078c078907c8017601f5050402540271009900eb02d8041d0546059d080c02fd080005b6011d00c00150039303ca02c003c8062a02190292040e068d059a0511023d072106a803f9036b032d004f010b03440447071b0057050301dd070a071b076c06c8033b059b02b2034302b601eb027e068000a902530137047405c807b707be0709024e00c8069e017e0773018e07f90499)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no2113n263 : ¬ schroderPoly 2113 262 ∣
    (X^(2113-1) - 1 : Polynomial (ZMod 2113)) := by
  exact impossible 263 2113 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row2113n263 (by decide +kernel)

private def row4153n269 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (false,0x0,0x100000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x110371037103310230fdf0eaf092b0f3d100106100214065d0ff40e6a06ac065105340f3e0ef60bad0a8308de0af809540e6805d00cec0a4009410cb306100e8b05840ffd0fdc0a4b0bcc044a0b5c0f660b9d0c5600a5023208e30de90fdf02270a880662008a099b10020ee9095b03700f7d016609b30c6c020b0f940c0c03040e2c0388076b02b208050983024200c50f78086c095d0a7b0d0d08120b55039704d20a7e0c0507fd0b4006bd079d02a106e0050908170b2307ad07f609860e100dcd0b750d84036300cd035b05d509640e2f0af40e79026e0e2501db03cc0e270f580182076304610ad60931075b0f27038302930c3a09630bc90e5b03190e7d034a03bb09a00233024c0d4b053f04880ee4070f04af038306990175024e05d603880308024b08c9058300c505f00ab80d540db102230a800faa07390b560a4e05b107320c350f8e0bc50d900b9401110db00c810c4005960527066b063b0a4b07d10f6c003d06880ad8071e0c8a009d0f140419010d09fd0ea503ea0b1800d907e90ffd048b0ba3045f05b80fcf017901ac0469005304440655000b067a026d047f022503bb01220978078a063b026d03d30fc801d20282079200fd0339019306da0ef30ace05e4094a0c99050a04ab01450d5c0b6e0e1f0d2604ac05a403100c7d0e87099a0a43068d06600de10452078f084d0575,0x63105930c71100d0a24045403b90b0d032a00e80c510d2600dc0b7203320be20af20fdb07ef0c0307de025d0fe40cef0dc50642084d04830dde036d0dca092c0d82031e01cc057a037c050705890da70ad900a00277023a0fdf06d9092107820a110f4d0748044b00210f440ebf06ac0810064203060a330e8b0876061403890f941001080d09030418034c073708000f2b08fa02e905f1040a0b3b041a069c0d75076702d705be0d2c04550cc501680f5e066c06f005a60e220fe90cc106780bea005607f7067704fc067a0f500f09034c05c90ac00447068a038401c70d4206a50ab402b50f670579001e0dd10ef20ae40f6d0f150bd004aa0a25088d0236019c0aba0f45076d0f3f0389013e07df0ca00b4f070b0b980761085a0f020a54067e05cc0e11081207a00496011502800f14052d046d090c067f0db208c007070ca10c4705c703420703033202f409480a0801d909ef0d7907fc02940218015e0016003d064f07950adf012f035a0ece027401f005800f1504960d89000e0782099103980aef017b0461060108cd0b310de5045500a300370f3508820e230a2d06a107c904e6059406ee0fe004be071e03e00a150b2d075509230a040170003e0fdc05e70e4d0b8709f70cd10e39066d053d01c40a4a07190c7a05830a630ccf0bbc030305f707270ab500c20ea40f9f0eb10863031a015707d8066c097f0ee20a0b0adb015300d401590cc504bf08e002630f7e0d160570),
    (false,0xee506750258051e00a008d90ef204df0e6c068001b001e404600e9d03310f1f09a5000f077b0cf1000f063109710b650bbe0be1082d08da08af014c0d4901e002c200bf056a06ee03d10d4e0eda02fe0067009b0a2607760c8c05970854097d02f70aa304a40d18043e04ba0d2002db04e21003021b0b1900940fc307a806bd012c03840e6f028b0b7e06e1055004460acb0a380e530df7083206b80d5a0a02046f00ba002e0dc50dff0bb805ca0e7b068c05ab0983045306d30716009204cf0d9d0ef4048e0df207c808040df109f50893057405ac001b03d20ed509ab06900a8f024a05590fe9044801e00d2e0e460a910a5f0e450b7e04b105d0014e0e150fef0e3507b30fb4006201140bbc0981050a0c6604b20ba70fa30f8905e507850e9d0f7506c80bc908c208d80393095304620854064f005b0685026b0625037e0b591033012d03e207c9092d05600c55078202ee07960d06102e002001a604b807c004f6041b0a5005af0e4d0f0b03700a3d0ff50686074005ec03e008e90b6f06ff0b4e06840d100b9e0a0b081905310c980e6d00620b270ab00a2d0ab900cd0c1a0e140c1709260fc80c390dd60aab02c003950e6406a60948080603990eff0ea90bc300cb0d1008040c2301740b310b800b2f089e076c0f0305aa0f3f064a0726076b01a9029605c90aad0fd50cf20e600a020cc10209099907e30c9a0f110a7908320b350ea005f60f3d0e390198032b02a40f36,0x28f05cc00c00aea0cce051c061207ba0b57039c01f40c78052d041203ac050b0e8705bb0fb300d505f80e71067a05710191071200c9010d0cc60396102900db0aeb06a50a2e0c72102d04c8004a040104fd07c30d4a01cb025709a900fc00e109530cf909ad0580007c0e850d5c01260ede02800c580a4e079309d40e0b00b903ed0bf60fe7056f087e03e30ebd08e60771023304780cad0e6b05950aa20e110423074c0ca606f101d00cb8087d06dd07bc0d6f0a0a0825070803df07f50e330801039309b200070b6b097207c60cef0a2207550b010e8c076d00ac07f202c8042b0cd204b90dfa086404bc08a403760ad303b50020089900440c340b8e01d90a3c102806ce0236025a018203230c0d031a075007670e7700c90edc0946021407500d6e0ab0081309f3042a03fe01330ebf03610b73003e0f2a05c6078205090e430da60d480dc107f6013801e70ad203c50a0f0d12075800090feb0c4b0404055b029710310b4b05b70b9a03a0029f0dca093506c4026c0b5107d300420cda0858027d02d3091304c50eb40e060643045508010ecf022d0b890c1c0d9506a10fe3032e066d04be0e5b05330fff00370cbe0e130a6a0124095f0bd107aa04910d3c0e860064098a09a7037f035a0b7c013d02450dd7026207ae037d02a30c920fb60bb30ff10da11034007e005d07ac04b2053908c804b9067e062009fa0c0002df0a330c2601770eed0185065509a10f05014105b50e2e),
    (false,0x4f2080900660d2e08bb06e20ee70c5702c706df07f9046a09f10faf072807bc0814019b08e8053f0efd0a2f05b403370050094f0e130e7509190ed10b550ef707b30c2e01d70de705c6082b0c1a00a70dd80a880adc06f70df2090005e30d2508670a76017203d905020b4401b401c80ef210000b40083700c108dd08ef04960a64005d08700f4a01f20c210fe101b60c8909be0f7605a3016e063505d500d201090f4e085004a50e2f02e106540e3706d606fa0a6e08ae058306dc0107084904890fda06370cd0054b0ac00aae0b4b07af0bce06ed0d300176010b0d3706ba053707310ea605140a85060b04700d000bd4093003ae03760aaa0d78048c0e290b9e0539034d0f480c650de00c410029064809ad05c70db10716008e005e0fe305d6024e0f5507960820010e09940f67000101d804fc0cbf0b730fa5007b086b00ee0539045e024408160d8904ce0a5f0c180460006c054507e9090c02d602c60457102e0eb8096e012a09b101ba058b07ef0b4b04890c3405610e980b6e0820016f0f0f063e05ac0008026210180fc70e4708460a7d076f04810a8d0e4000f309c1079306b20f7302e30b960da0020a00e20901022b03790c8e08e8024f063c0a3a0bf0083a01680f5e05290226075609370bb2059d024c0c230b97068308fe050509a80691056b0b960909069a0a5708d109db0da604700ae304600fca092101c004c40074068e021b08c60b8c003806e1052409a6,0xca50dd1035f0675068f01110ea908d30bd60353018a0ac609510f0605a909f300c10fac03a403930adc0ade0a110ec904ba02810d720253081508950eca030f093c0c0f0945102c07540b6905f8080307300aa301b90e9207ad07740d02062b09aa0d210ac7011b0f5f03a0022b0d3c031e0496053106260a08090f070c0db002ba0396018803dc037100cd08340bb4098a09d604a60fff071e0a1704a60c560abb093500ab0a8d0c0f0de306fb0f53009701c406700c7a06e50ff20bef04e60e86057502530c0c09e306100ea90916090007730a83030d04ed0e3f0c460f0f0c2d0173031d0a19018c0c2f048d01d90e7e05340b5d0f0a0e3800f5058310070188077109b30766005a02c40ae30f61002602ba0e7d0beb0a360c2109920a6903e705a10cdc08ec00060678102c0b5f05b2042d0e6405580d1302880e170db104c202d60084000d05fa0630062c03220f14036b0fc2035906b000a6028d07b201720e39038f0a550e690f7b04bc0165034009200ae70e43007302d703bc0be4082e0ed109c30fcd0c30020f05d204cf032602230080102501b60da30b230b5208300365084b00530a3a08f7018a0e380e9c06ea0a43067b0e5b0be8003d0a2403c5071703170ef40f6e004f01d4038e02b603370d4d09ea0cd00b4407cf05a600d105a4028a10380bc504f60d8309d50c8f0aca0a5d00fa0f660e69030f0935017205d70ae20a240f1a099804d0000a04b5000f0e53039e),
    (false,0x960abd02350c73026b0cb809620d6d07550d370ac105510d62002202f80c3004e801c00f9e05ed04b50b3300b60b6403810abe0acc0a34096705cc03a600e90fc00d4b018d015a0d86039210350b880cf30f02093d0eb90357059403aa0e6605a604b201e4059d06af0dc9015f0bd50a7702670ee903cf012a039e0558083a101d0ec110000e6d094003920c33058f06ac0db60867077503e40b2500630dd904e8055d019d0eda05ee0f9602c80c9b0c830b030eb100e5013b0916001501f802e6082107730aef001600a60ea8083d0f860a2a05b60f9f0bb10a6d049101150f960f67067e020103c4029a04900610013802a30a070e040a100b350e40026c05ea078d0301083f0ccb02aa0396003201940f1c08ec055b0a0c076604c70dc708980998003709890b5405c20e740ca2079402170805000109f30c4402cc0e6e06920d3201620f0a0ea2056008160a1d020d09ba0c7b08c5091708710d650fd9079006b603c8098e0e8204f609d705be0eb403a90d8c01e41020089d03a607e9023606b90fbe0cae08fa086b0455037c02fe071d00160bca0e8f06a40bf7088f08dd0ca406350b7d101005b11032088b06b8018e03860fc00ea70b2204f70a150cc203ce01f0006b09970144030801f00064060708750f5f02780b6003b40f690bf50ff00cdc0a8100620ca60d4d09b8052908e106b1013e00f60e9508f30c6f02b7017f05590d3b07a8038208e70b7602ba091a02f8,0xef40cbb0b3c0dec0f100f5b0bd00a6e09b8069d0c040cac02dc018601c802070686011c0dba088e0e68102d0b20058e055706d702430d5a019609b2000806ff100109f1087e0bfc07840ab907e1018a044e03a403b201c80139028c0bdf0b9707070cff0aea0fbf04d30f4902fa0def0cf5048e0d3c0f2006c3012106fd0ed301e60b1e09110437015804490d0b01f404df0f4a012d0b4f10350fac0f990d3209cf0344082a0ee40bb60950078909d506cf07b102bf05db09aa09f008ec09370a3a05ce0ee40ad30f2200b004830bfa048f03d503650f030b4b06600afc0c91020204640e8a080603d80638094b080d000f0f090f5b0e9006430154070200d708cb008a00f80da4029907a905e408ff08510ac706b004540c2d0554014c07430d1300a402550275089d0cf6098c05f0080f0a060d1f06fe0139033405900cc00a3e081f09d0071006520c9505bc0eff06c108fa0d2404160218019605ec01eb015503cb05bd03d9044e01bf0fb8087504fe07fa0ef406d806e801f9014901ef00260f520be80bd60372024f04820a0e0e3301c308af03f00be906e80edf0dfd05650b3b0d9109f2030a049d0d160dc002d10d1c06630a600d3008880c35055206c90bb80f7a000c0be7051804d50a8b0c0807fa0030034f08860f6803180fd406b405d10b390dcb023b0a2e0f10052600200ce10fbf096d050f00a2092e0c100ffb0ecf0b6105f60535002b04b401e6076100870f7c0972)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no4153n269 : ¬ schroderPoly 4153 268 ∣
    (X^(4153-1) - 1 : Polynomial (ZMod 4153)) := by
  exact impossible 269 4153 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row4153n269 (by decide +kernel)

private def row4993n283 : List Turn.Row := [
    (false,0x0,0x100000000),
    (false,0x0,0x10000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x1137f137f137b136b132711f70c7305940d170e18033a101f0f92080e0b890633106210ad057a038b097903cd1152128610ad0b2202c10a93135c10f7,0x3e1110107dc1063065f1056005502d90f410e76078510b8021001a4106e003a005e0c590b2d04ef053e0f5d028a119a06e803c90378125b0dc3131111f00be412f40dcf01260206091f11ff037a0fa50f3f0ee60ab312aa0fbf0f9d114205940cb6106300fe111a00991039003b0d69041a03af06450c790b1702ff05400665095d0eff0441061a04580caf023f01a6047f0d320e0506f1068d0d8b0c5310700b780b070eee039c04ab019011a200ac09390a490008106f0051132908c703db09d8115f048d0141050200a304f6097a07ab0d1501df08e20c910b6e0e0d11e50bb10a52122e0f090bbe008b05c10dda10e7034410fc122a03bf0a8f032603940c1b0dc90a5708300ec40f4a009b0343063309520ceb0ca8083b0bcc018b0619082e017b04c30cc2094c136111a401fd004604d9085b085c095b0a100fe20e630311089f08d9041e01dc105000a104fd00580d2310a80e7212a907490899074e010310670faf0d7906db03aa116e057712f00f8203a9009a05500108127c0a8f0254119d085d0cd311b70174123f04830beb0e6b00a7077f07d20d3a031e0368132e0d210a79006d01c711fd0f2f0f890c3d010e09ba093a121a082c0fe40651022a004702a00ae609680e5e07f008500f201038020a0dfb03f60eb0080d041e05c200a608df1160095b0eff00b6099612640c030b750f0c10c2020712b504a0064c0455033e0d0603e804620443054e01810fc30f970d0d09c0079a0c5407ad05900ab90e4c067905800e3210370aa3051b05f4),
    (false,0x97c0908095207180a6402ad0b500ca00ae20c5710700c6f0280059a0ac10f9e04140f410cec1242121602ca00a1089a0d5705c507e301d905730c97010205c20ad7038b0a8910da05ca085b0213010a01240c10015713480bbc073004a711680b6e0535044a0caa040d054e0d6b102f015203f602dd059d031d0de701560d610b03104e05ee10d202fc0d9906730e1413100a4f06da129e098305e6056e0586077005a6041e071e09cd0c8d01200b22058d0173056b077612bc0dcd069d07a80044107a0b4d102f12c3088510f606cd1058024707580e7d103d0352092c051206eb0cb00c6b122e114508fb131808da0d590b970dc20611088a12a9120b04960477065906b30f7512cf0cac06e609af0a7606200309056903ed0b9106a60e1201650887033d037e067903500ab70917063705200c9f0b6201530a930591043c094900f7006306cc0543068a04870a390ec0051b07d904f60ca200130d570ac911d4065503120c4d09e1033708a9034407600f540ae212e7095400a10a2e07e50cfe11f30c1406f2132103b0134a037001a1115d025b13230e6a083e09a7028f0b0410030cb30073044b079d0aca0ce312f10df00e2f0921061c0b3505f8056110350dab06490430011c0c8e0b6403be043f132708860f5e0d300cb50e9700a30d7511ea0b1510c807ae083e0dbb09760e1f076e09c900ba0ff812da11890e68008a0541122709bf06ff0606137a091508731151096c005112e60664043a022f07060956026b1095127e008c128501850cc1,0x2730776041012a40322091612ae0fe80c3b006c0d080b390d1d102b0ec7050a12e7077a010b0985044501860492037704da0e4a0799118d011908ee01c20dce112904e60bcc086c12790410011c0c7707280e0e11340f990e410a0b105e12e403f503d01148091310d307ea10bc0c1b01fa0c5b05d802fd0f9505a30eb703010400048209cf0d9913640a3c09e10403021402d60d2f0b9903a311c70b8301a103ec0bb50e6b122c040a036507a0009901b6088e030b11300ae3079901b5028d0f84042804da049100cc0b5f0669020e0e16056e02a2039806c70ceb0c60110011b8025711a4073d0f9c0c6e06230e210ad21370028006e90b130ba005140ac30c4c01a904d40d8607ec09610a6c0c1f116410c10374064b01b209450fc2133b06d30f550b780d90090f0aa10b3b089112f4045b08f0016b0e4d01ae055a00c1028110790b1b0caf00980c6104970a0407aa0174020c07350323122e0b1e101c08a9133e0ad404c400890695055504e6118f0dde10190d4a12df120607cb0da1051910000b8010e40cad0e8b08300b4001f1091e0bef021f0b7a097e01b10ce8036a09020fb403560fad09501069072a042308de0a3f0ac7094d06d310580ae80fd103f203290595006c048d05960d7d0a6012170f0c003d097208d4082c0fb208c31169077e08ab0d4b0fa3102608d312fa045c118f121808ed09a80a2c007010da0fae0d400f810cce097d09fb108f0e0a0bf9130a0059118e0946068506ee0e06055a0bcf1088062a04d409ed0c32015203f3),
    (false,0xe5b047012e80d200ad80eae0c8910dc01dd07e106dd0b80047e01b3032a05610d9106750d37126b04f50221071507b50ac902500bc80bd3122b0e8801660175049d0adc0c220974021405e70a1c12700759034b11430067067811ad0fbd11980bae0ae011c40d3c0fb000f9029e12bb0acf10b01164099507b80a0a05c00c4e0c010ff60de60aad0d2206a4003b0b5e0ae9133b10900997079903a60fb2135f081300ca06d3018010b20e4c05130fd304e305bf114d10d6016c05220d61131d091c11a2006408cf0284101e097907f901b90d2f0d8b033c0385007b07e7065b0ac900d002660cf8095f0ebd02f8014c07ea1212106901e609a809b60933115c02af09790c0b04c510150a9610520883124a0b4a12d60a7d07a809d7081101b8039b0ffd1178000103200b6d019d04ce04fc03b0080002a10463016f032f0fe004b90a7307550ed10ada0248018f0c6e0135005d01a103560edc0b7a04e713760f6e00250cb404dc11d20d270ed30014000b001d01b811470f7508df11cd0f000c460dc110190ab412430ae2042309ac035802650878030412bf12dc0358074710d9116d0b840d950fe710180e360b2b06930ad108ca0409112d110a0d180d13017f09a212740572069a117c0ce50d6706ec0f02121211ea11fd04b700210e0403b50b11130b0af6089f06480949052607d3093e047d0392069207c908850a3d0d8b11940f550e541301088e0ed605050db5002c0cb31083119003ed1089135d06c507c612d40ae20eb1133c0c5d085400d9,0x121a129f054e05d70d470e37020403320f3e0b310b58021d0d4e08150a3b12b30d2c00fa060509b50e780e5d1240086e08cc018f0fac0ba50e540c2d07b8122709fd01e20a100b180d0b01a805ef03e10a460afe02af093d113f07ad0904051f12f710ff082e08530568103f08b80043102604d70c240c0b0e550d740d1d0c171181031c072f0b45126d065007b201c700a407c70a2a02d1048a066e077305d306f809f0043707c6021402df122d12b7117608e505d60840126912bf11af10d60124006502f90e49081e08e70f1305db05660fe30c80060c11df12ab0c880f07078b0fee080a01a8049707900eb41279121c0496020f017105ad0f250a34032604f20b7903ae10540c0408e3135510cf079a09380de309c7080a0be100d20bab0085085309d0094400d312d80bdb078b0336121505501244012d0fbc11b20a40102f005c03950ff500930460130402aa12eb0c3109b00c5811690000022c0e9100c207c4090e073c01570fb906170aef08ec0dc411ca0c5f094608eb1098000e0d1b03c0129900ba11c90a29129500a2005201980fa40a5710200f3a07b30eab0bee08730b100c910ce1109c102706730de402d409d509a602e20f870cbe119d013f129d00f60bc307f30a0b088b12e502051321059a09c010cb0f930845073e0b2e0911136108d1007f0d60098b0cd30bc80bf607280fb60d350a0401140a4610c40eb0089c12920b3011bf0c70102609000d9208790ebb0f1408bd13750f750dc00d8411110db5016c0a840ef301e51066060e),
    (false,0xfd8110e06540624060010250d9201e6023c050504300de91004022809f0069f089104e300ca04a700ea08ad0db10c3910ab07f5102b1083079f06cd032802e4057207a70cd30b7909180e6905ba0c751072002909ed089508820d3b092308d60fc30ef50dc300750e480a8103ba0d7e03f603700e2a0ff10cd201ec0d2d12fd049f079a0fa40917114c0c7b0e9412ed0260093404b105420edd0a6d128f0c2d0afb0bdf097c043804470ab70119013d127a10570a4a04da0eaf0a930ce309c504e400850f960453102d0e11106d09df0c160a8010e711ca07eb0c1a01000a2a0f750d0811a412f60a9f00c80c580de70713102609e812b213450f4200f10a3b097d0b530e9d0dc905c212d60974106902eb0ecb0bc8113e0f120ff409a611af0ba40f69006207af130d00130d170c150e4412d004230a3a056c03ad11a20567063d11201231096711f60a540a07109b0537004e047109f10ff40b6308f4040a0dfd015603500b5b11c0062e0fe60bf401a109080d8a0ac4011f039e038708cf03670b4800a6033100080a86068201ef0c881212041d0f81083a1121107f0a9f1369086d011c0990138003f603fb067708f208910a12051f04450e6f0f650f9f0b2b04270e0e133d0d590d06112400140e5b0d3d042d04e1068002820d77029006830c9c096809f50dec0f8303c410a301c70b3d11e4122509ef005c09400f1900360c350aba11f91169057509c10780020005800f1e113a07a1051909e90af8076e0371102f015e0ed303f800420e870a56,0x1a700b305480b5e050f0a0a07c509bd06c503bc00d8017c07de01640d5a0f7611e8111a08660513077207cb130e0771023e0d300799117d064a010e127408f8007d0c8c11ea0b4e101e11d20efe0c72005809b904ed09dc09bc037b121b0b660eab130811c5125213400daa0feb056710db03e20ef1006110bf112e07da0d491337086d0aae0fe6013309ae038e11df0cc80dfb132e01c50fd60e7911ba01b8013705a508d9079910d00bfc024501800e4f03650dcf0fad0d140177052306b60696010f006406ea11e610d8088e044700e00c7c0f1d07240ac50dfc049a04b013610bf30a270fda11860b14061f009a00b506ef05d50b8d10960cca0a82130e054f00ad09fe01210e84046e0aff0c8001000a380251124f06fa0c0210470fce04a808bc0f300fa70f6411d80ea50d970b7b00f3079d069309ae0f59092909170b800e250e8b0ffa1055135e05ae03540d7410fe0a7f0e690cb9015e111900050c1e008404e30444111609ea077d03a80f331351087211950f4f100f015a0afa00d60d4a0fe104650ec80022068b0df40f380adb05890fbd00640dac11fd0b250f580897069e0976072c020f02eb06b20e3b030302f310200cd10b880148116a0d8d06d903dd09b801d504fd121008dd0bc6122508af0f74105006bb0fa204b90e840cd3024700fb034207f307cb0c2a057911d203f50f8f0974123b07ce07410d4210020019040e039409410ee205f90811113d05e212ab05ae091e061c073a0b5b03410761019310860b5f084104bf128b0e80),
    (false,0x104e0cd2033c06850f9e08d810b309950e30070a0c0507e007bf0ed607d1034d05f4027d0b93113409121283099d088311240ba8046507d1008c0b76096e060c047c0c3e03061304042b0d1c025b041a0fce0759088b07c00de006320ef80f11107d02de0d9905ea037a1266080710bb0b750bdd118f10e50c7212ad0a7b08d710a30a8b09d100f109ee020902e3133f059206b408c60320114c076c031c12e00e020db708220b950feb0da60b6a133e0c3d04b80732083912d9029d0c041190059f06e0107a122c01640a170fb6120d12bb0278111001910cfc0b8b018e014111930893101e04500ec50e010581069501fc137600b202ae00d70a880e26025806210fa403b603330935120602b005770d8e08c5121a04f504500f0102280c840c0c05b401da054208780f7d121d0ec00c670837132f047d000509c80dc40a250bbe129a132b01dc124d090f02ef10190c2612ef0ee002660af61273025d09360d15059b091008ed0f2311ba0e7b02330203056508040197057d0fad12e900ad005b0499106500510aeb0e3b030c032d0aed01f703ef11370550129810dc06500b4b0c1a053302b3133d0b4b10d0132e018a0c1801f0074009fe0b3f0a39035a0f13127d05d30e70099f05e20fb405660dca01f801c105930ee2050008141328064409020b060ac20289132512a10e20077113250d1d0914029608710e20129a032500170b7311fe0f4a0d5f082706fa0109090c0cb008130fc600c400a40dfa088708f101bd007c10c6110b119804d20243,0x5f051d01bb073c092d08c50faf0c9806bf0b55068f03320b9b0c9411db0ac712b5095410b3035e071d0b1310230eef07a90b2d1040030010090de4049f09c60d0d06220ff50fdf007605a8137211cb0a2b03f109fe03010eec05a705fd0b750eb7032705230fc109f212100c4008ee0ff70b880857030800aa0be30d3600ee0e69125b0ee30ae90dfa0e7c0e0903790835098403e70bcd0af10bf6093d0436105d11f80a8c05ac10eb0122009e010a127901170daa097f077b12bb0922046d0a3a042b0794074b08ce06c309010c44078809e412c003bc088d03900e5c0f69137d02280cb20c240dbb0bd9006011590e4300ab0b5f10be0475127a0423089b0d2b080212c606fc0d46040d0c000eb70bc107320d9504311197118a030a0fb50a2706a7024a014911a40aa8008a06ad058f092f0ab70a580e9a106c11730bef0c07004801bd0670045f030906b00277062c000707630ec507e306530607046e01920f0e0cd7040900d610620fc80ce20f611180011006a60e7507750c91051c022309680bc410c109f20f35041c1233029009a411ba0691016308c003550ec10ee4033907ee11ff11080d13057c0f78043d0cb90a1b0466020a07970cc511ba0ccb0af000d00d9007dd10d10b46113b071c09b5016c0ddc03c30158108108ee12ce01480b630e3002761158116c104c10a41186020d0928037c0b760aba0f9e101001ad0e4100a4045010250fe0096e0b6c10be05b0044404f2048d0d3008ce02e80aab0b2204f50a690c2e07cc074c103e1295)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no4993n283 : ¬ schroderPoly 4993 282 ∣
    (X^(4993-1) - 1 : Polynomial (ZMod 4993)) := by
  exact impossible 283 4993 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row4993n283 (by decide +kernel)

private def row5701n311 : List Turn.Row := [
    (false,0x0,0x100000000),
    (true,0x0,0x100000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x116431643163f162f15eb14bb0f370b1c0fb612e715bd0adf10ff062806490ddd16320a4f0daa05d50e6b12e30071083a0ed50e0e022011040699024001241267114e0db2081c08180e77131015401002009912d10a0115360847028f,0xdbf01ff10a10e7a0ec30b3a01d10cf60606128414780e34019f1622048b031014ef136a0e2f005a0bee153005ce039500000ac6065d040815980516065906c90c6601c51352131d0e010b7e032400fc03b302180124014c15a106d300480d00094f0598053f02d710a210690af80d5f0bc1144f01ab01da0d20129c0df70e34044e04cd0baa052001140e800d1b07f311a311ea040b001b0aee0699101715f903cb106305bc032d14a702ec132d04c6117b062f047b09c805e205580b1e156601be15b70e2e117d0a540df30eac126a15da06270a5c02d507c90dae15a1078f05830ea40bb6159f146f11a010800ade0bc500150b6d046112df160004b70d9109641021032008250e660c240bb201d007931331045a043e14c7122f147a01ec152b070d12c40f6e0f0b034d16110f2d04af0a390c0403150ae10ecb00b3056c13b406d50eba02a70a7d0d9a0bdf0a5800ab11b107ee0ebb13180a6201c11291073a026e117c0fbf073d051111920f190af507021588109b15d70bce04fb02901328162d07d901e305ff006b11de0fb9035a0e480773020006c60b060d7915260fc1028106d104cd1280053303fb02d610c4063004dc049d022b113a0144152d0c5f00ea089a07e1014b158d117308e1049a04c60fde0bfc130f0b400c0a12a211fe130f13ba155b15680d08018f1197041d0f0a095e0297049e02590bf904ee13ab10fb05920a6a15bf143f15ae162400d4144507320504149c03220eb9043401fa00a501e91174010313160b1304b1065e10e40e790a290fcb06bd08ab01e115e50d3d08f2087e0b8208280bc811770f8503c40d54084b00a30cf612a6077f037d04ce11e40760087e0f26),
    (false,0x3150c8a046e0a050986152015db0c250be20dd403b50ad215900ae0054e037008221036020502f314420ec413d30c1f09c110c8032e0133155c0ef0035908a9115b113810a006a4095115f106020ebb01910fed0fae0dec074307e50a4304d1096003160c6f0ccc0b3405e1156b02c70a77103e02380ca30cc4140d0f2406b603ab14e1122f1268074205f70193103a0bea1072065e034507a10ebb131309ae0d3a05f7095709540bd90e0415bd1634157712a21529154e016b06a0064a03e00b1109570dd408ea142014e500161628100e0b2415cb15b409d3011f119913860aa50815143f0e0b02fe0ad506110c1d08c20a4f093012a4100b042a035f089f02a40150025c009f02cd0b5d109a025403a70c1402de06bd023d007905fe08ce0e9f14d60777117e01af15ca007b151d031106c9144f0f9500120cd10d2d0a5c0e110c970b380c1d0cb406b213e704d406b605a20cac07b308b211da086b13220538129310a904250cea0bd80a8010be07fb065605ed0d9609ca11f80414028b0afa0e0d0cc71151089e0a07025f0c8112e4052f13f30cdd0d7804e1136413c81021059d0dc0089f00b2075d104b146d019d0c7f0e91122315b10d100d1b093410f30e1f06a8055515c10626113d0e64074c0c7703e709dc00cf14ec0c040a0d06f401c7015c0aec0d1d0019063411420ce70717020c036f049611560c6905b008e705bb134c125f0ddd01a50ff500b615f60a77031e0a70079101e109c4048015f305a2048c02b30eb50b150a170cac0dd201660a420362074709821158092e139a0c86067b090415d807720d280522116b04660e21076c0adc053714c715970c8d106208b8052b1054,0xbbe1387083b06e206d51478064e0a790bec021a0b0a14c10d2805b007080a21162d0c2c0df31368012415ff08c502910660094008b2009900a00ead10ad06150ff20a96106e085c102506170da8031a0ca90d6108980f0b03b9039a0b8d0ceb073103030d440d43044714c704b308600a8308c1134209ac00bc104e128615aa130b05270a7b03890c920402033a128c0ec008271244143f0b471213160d05e903cc000411330aeb140f06d60155130b0448052f034001ee03bf008e0c500fa00ace1431144e0a8d128214b41377079e06b6102615560f9e0dcc0b9200ca058f0d62119e052a037912110ad404e3004210600efd02dc0d520bf101b40480100a0a080b1f01e20a0401c00615122c079914ed0d320aa012e715f50cd912ce096115010bb20d820df402770fab0b6b033413970b19157707361062019f01090961159807d610fe0b0202880dc906bf02b7054d025f04e10f5d13e104ef143301d80f1d0d3008b4139a0a6d10ac0bb613ae0e3c0c6b00d704c80e160bf30e3f070211000a030b650e7d099410a30cc603e0117d0df9124f1117022409e8133d0931079d05e40a68008a03fe128b088104cd008805c40d4f059815b108df150106d40527088c000b099b07980943052e0b0912ea14c9028f0749109c072900670fda03c1009e007e05f90d960c610dd60f7709310e180e3012af05a6069b00050e260daf14c40c9005cb12050b8609df1440007405bf075e061702240e2e13f414ee055003351516029711820f820ccf12d709c2070402a5118d11f5124a09eb01be142b13b401d4105e055d121c096b0d0a03c213ac09b214dd0b1a00bd15e8127301c60f7b12150b5607cc04da),
    (true,0x16141013160e024314f80f2310090c0e09321247068b02260395082510d51038159111110d1811a4029215df1638092616260f820e0515b511ff05a70cab0f72131704480c3712bc0bd70b8f049414d101f815fa0722051c11de12fe0cb1043205a50cb907c6109e067f14aa01a304e213160333033b060c02e615130a2506ae08650cb005010aa506170a84042f04d915fc0aac13b505a10aa515de06de1183149f11830632004206a00d1c1458015f0d2b0d5114360d5f0b2905f9131412220b88117c02c4128704c108fc098f047f09c412a706e408ba120a14ef13f5096f05b90e2003230e42161a02d9035c13040d6e0c4505f608de13890a1908ad116e128810320722041e12e91597106f07b509b8015a03eb0660140a0e4105520b200b1009fb05ae06c60d4c10f00763103c062406b0061601e1156205cc10f50feb08410c790ae9093211de0b2d050811250816121012c20e9a06d2041c0bca058d05a111a70bd903b506cd120e110e024810a30a3b0666024c14ae03430e9a146f063a09f703e405920b2f0b390c200d8312fa0a0002290c16006405fc062003b8039d10ac05b10afa0424023f12a401dd0339106106f1038f05981309148a0c87017e0d2a013c039100ea0f061335081114a812cb02ce07200e1a037511ba0fe2020a11fc0202107a08c514a901a01561088b0ad7163613d6158c07eb0ac201e90f340bb01501127c0ef2019607f00f14056014a402df11c60ae307d50f7e138307120060119605f60c940422001a1603062103400c6b063f0bf108b201ea0bb10d870c12042005a1097a0285160f10d310e114a8107703210409006f017a0bb30d9e06b211201509118a1554,0x402161110c40aad0a481632152c12af02dd0da8005f0055047308bb04fd026e0c7311b20350032c07d60ea90633144b092d04e203ff0b4011000c7204af09a0011c15b8065b0a6d112402cf1021087f0bc106b50bdf0197128b0bab0756054b15d100da00790852072d03130afd0b27136401530d5a0b1e0a0a00490ca109aa0a30068d000013f7109102ec07700e5300e204760a6e072810bc096509e00da803041205084412eb01a8157003b512e901ee02be00ee07b10eec106a00430a91082003d9028708080267042d0a8b097009210f1906b102df0c06022f0de111fb15ed000e00081352107001f813320ed6082f05d3044f00c608a410d303300d1a035803bd0c88130c0fee0b410b8b09ca0bcc09330c5d01cf115311180dcb0893009f06e906f002c114b40ff7155415991443009f01a80e9b14060eef0dc00b5314560dbb09ce0ed3061d06b401340a2e0798135009ac10dd14e409920ea109730e1509ea04df0c250421137416030a18043b065a070c101d0daf041a003208b1072207440d1f092c0c17085813cb045901f30ff10f240de906dc13e71531035a023c08100b30082c0cc70b080f46020f163f071f0115162309200ba913fc0cc114a106cc0e63104411490a3904040ff30a8b0c771172024a15950c5202470d0e03b805b7048014bf057010f509ad087c0c4d10780ce215dd095904180c510d79073800bb0d480f0e110d009314c3026e050f08a40ee5138e0459152f12441310114412a10424120113ce099d0bab061a09e405370b1104aa0ba6010514fc083e142e162c086b06610c4f03491454092901eb14ba0906087a09ad048a156e001c05c20865020f05090adb0a2b),
    (false,0xe6c16010a4706f407070ad705330f0411a80635007d0500143d132e11620cb301c5057d012413a413a608220b73097c12990a8f087b134a0e4c0af20bb506de0f9c02cf098611cd0946020a1350053c13bd070a104c0a1613620fbf043a050a02230b2e04510b6509110e7705a103dd09650ec2155901bd0c5d09dd0aa70638147810bf08d405c20e2e105f02b215d90e4e0bdc09be081306f9026902780eac032b062304db0b810e680556049308fe045d02830a6913db15df00df0b22159d0a150bcf0f5c16410be5098b01850ea9051911330e6412bf0df310c804f00fd1083203fc07ba037a1483128f114d0ede11a3045812870510092b15400a12140511250413130c092d07e7145d04530f5100c7108d03230b5004830bc912f81346006c13f909e604e4055d0533109d0899056f14860851022d120e074915831285054b135813d10a8c095408cc013f14730dbf0b810a1e05c201dc0ef703000c0609870eda13ca10b800ad05520502022c0cbd10cc03d0055b0da5030f0c3805ec068612f9081508ab0c33015e035d08c3015e0c9009f1088b0201105c000e067d04d709d1096607dd015912790e2001830ce000ad1351108f0f1e0bde13a40214011008d60dbd0aa607fa06c3093d10110c9e12c9004e089811ff1593110501f603b9089f0742139f0b3915aa0ea615be0299147a0f7e146b102a113814fc148c0a72084906c70481131c045308960e93153d0eb805c70e060b53150f053a01910b160551036f0ce511a604a909cf044d016914bf0a2b02ff0f710ab1005608400a000c12116a03e8067c0a1a02e600910a4908b609c210250aba0053050f041404ad0cbb11790a4515fc,0x15fd1427105c05ac03bb12b509870e24074b1247038c15ed0bd5008713ac0100024e0863035c09760f6f061d09e90b400d6b059800ba060a051303ba10bc08ec0bc20f74048d0af5122a14fb0e1211f604a105b20c8314b410a90fe6163505660a7e03a511000e0c024e0b2400bf138309831586043614e40d4b098404fc154d00eb0c5f0912050b0e1802f900661192157d0007025a0e63015a1012018114df0f960dfb029311d609ab005803da0b2f104f0442111e0a4f155e076d129c0fc3142f0b370a9e06ac046b0a710ffb12d80b5113d00ad206990f3e11500af615cf082e05ad129904a707f906eb1379107501d80ace0fa50b3002590dfb103a0d1b013b1507036a149102d00c6d0be90aaa0e0d14b50e10066b15290b90138d0a9a0bb20e7f00ce0b6d125d0431077a15390db30a8f116101a711490f510a4804ea148610a4016e05d515fd13050b5a11cc006c0f0c062a06790d230296110d0bd7004504fd0ca80ba115190be20a73130c077410260c7514ed13de101e13a80fb90ffb00870e28124c069201010dd213640dc0088106e804e613c30e380e7713f2104312ad0b0f139e0125123a011814530ffd13c60fdc0189088008b1010a05d61051085514391291143a06f51154038d070a02f616181396155212010bff0dc9076701290ba00b7b137200ba03310780079d07ef00b50f29161903f30fb61106039e019c047d09920e0b0fb0135209c4016a0414051c01fb0add0358085604ef12e802b9055f0cb8087500a80eb010070559094106e904b104ed0c6804650a7e0f22040f06bd15fa014201c10df3081506f609e109b406cb03870f4a15ed029f147307fb0eff06dd0a870407),
    (false,0x144013690c280f360f080cee100500150eab0b35150a03080cea045505bc046c013e0f6607fe087307fd0f1706f7011b0b7315d1014e01cd069613fe0c41078c16370125129115ef052900fc00130bd41457142711e6123c04da0045030f02df162a0b990a670fcf16210cd10a5d08581078129f12810666062e05c8139903a80bce06e2119512e10275005600700cde06d2057b0ff4096a0e5d0a4112f10d25137c0c740a46010912dd14bc1087137801cf066c0d810b3c09b801eb03db15d214690b1a001c052011c40aff13b80307035606ec0ab90b2605960cb702c70e6601740a9c134e03de0cc7110103f500f1092b0016110f03230998074f0d1b028b08f10549138404ce0a940bfd0cf6069911b615850022078503d402d5054409a30312034e085a12210d2e02a102a202c1085b027d10b614de00b70eb515ff0a9504870ceb00e915e302480076052903aa069212450af510d214b1131d1069000c0295063b0ab209fa053c13050c6006f603ab0bab0d9d148d0c3813ab0aca083c01770bc6118a0a8314a1013400e60f1f059b0b9f04330ed8115610620fc611a8044903af079815210c2807c509f603650a8306050caf15ea1317079c012a0afd078d0a12037e00e6003907c10d670c8713dd055510ef07cc06cd03560495104609c402d90d95033f0e150e20055c128a10961406040e0d1b0c9d0ba207490dbc066b14440fcf13a30ecd0321024b0ae610dc020704ba0bee043c014d046106a10af5156f10cd09a8073f053010aa13600fa0033f0537003000080e3515720bc7013605850d0c11df0f4a151f04ad02ab0c4e01e50fb501cd08e40d5b11650e51158103b7106c0c6e0656,0x13ef137c02df006a10450a1a0b530a2410a2126d01480446120a03a90d8e0fc607f50ce70e530ed10c23036d095303071270157d01d5051e0d6f0f0211400df1136010f506140e8b0950111d017904480dfa0d5e11480d140088012d0e5d14fb01e10cc1036e149e105402310c851039018b0b46091c00d30b4704ea0bac109a00aa0cf503f9159f102e12d40f66031f0f840d8d0e080acb0b960b530c0e0b510086145107ac0a8f082e0d95100e003713f5044a038105c3065c0ee505a90f46052910b3076a01c01335107c0430155103a2136d0af80c5c14990e37042901bc0dc4125d042a10500d6a076a1142016e12a80b1800000f090b3c12a201e803a60dc70e64042800d506f2140709a8134d02f40bae03d714500e520e761081132a01d20aed0e380a8f12520872148814810b1f0e58154205ad0f390d1e0d76110006a515a4008b0dac1132048413b50bba10c9057b04b115c4090e09b90bd711970b4a11d4066106a41629026c14c40f6304db0d9a0b1e10e40bf700ca0314117f0a550c8a12c20b370aa404b105f105b1068c0c5b152414f505c80dff07f805bd036e0d0d06d1033f161c13db05c903f80364117b0df30dc315f614360ade0d83098011f8160406dc0c00014810d503e10bc20332017415340fb9080207b9061212fa096313950a3f0d181383054b01aa118a0ae40563121501b505d20db000d504241603147e10220ca2106f0cf8106213b40388126813df0cb615cc14fa0c84088701030ed701d613480a47116a0ead119d1220043e065b053a0444124b12d4025906ec078f058a0ae112691193033215ee0e10096a157e01bd080a0d460ca2148e1467074f0b85125a0bab)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no5701n311 : ¬ schroderPoly 5701 310 ∣
    (X^(5701-1) - 1 : Polynomial (ZMod 5701)) := by
  exact impossible 311 5701 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row5701n311 (by decide +kernel)

private def row6301n311 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (false,0x0,0x1000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000),
    (false,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x1189b189b1897188718431713118f0fcc09d9072b079b163f118f09c7093714a006ca142714270d7e0fb414340e0c0c1c1286032314740e030ddb025f167600ed16ec03ef00ee10190ffb12fa00100d93035e132f0d8214b105ab02db060b04c21600113d1452162b0ab10e15142b15cf119f0f43160a0ebf006206de025a0d63106502cd0c2800f714ca0e9908a006f1140c13b707160a1c05ad0796003f06c30ef80b1e169a,0x66f0ff40f42013d09cf0f88035d1887066213540f35035400f30e5d0d8e1735180e0a67143318470196181e02d10e0e070206d801a30b4301b30e32148704be111408bc0a170038080c0d440020021701b2137800b3092605eb02230c990cae148b129801dd07a8030402ad087b0b8e10fe138917be080f15e911f717e608af17360dce047f0c6908d517f9144a02710b1914271260183c145b00340bad12230189146d14aa15ad1166132a0c60039117c70f9f0339150e17a00298031d059116e3072c07ac145e0b9f134307fd08d20272128b004f019904ee0e8f10260f8a1036107a004b13ea03e105160ec50f1a0fee060b16df0e4408ab0ae9052f04b705ac1159052907b318600249122d104a165615440d37122d09fa016e12d217c20170036115e903fc0d43027215b9055d0bd80de10d4a0fd80bc9026911c9134100a700c3160c05c0105b15ac087805b9091e0cf605e9106813db0573098b0d2405ab05f7094908da0961047b172202fd126a16d402b314d5065011200dd016470e0a063b02e9162a02e500770375155507af08990a9a180100dd14d409b10c6118710ad600d702cb0f680a4f14d00570106500cc0684127713560c3f0c180e22060f16a10cf017ee105007620b750fbd16b3021c14a715ed07b2041700dc057b058b0767061504eb0695114900ac0a0808300472094004ce0980108201a102500518153a174f10c00c8916d30c03185b02d4103b114f0b6c06e509ce0f85059f128204b20c4111e6041802be09920c6004880ab00a681509068714eb047117df185512e50f1407a904d40d1414540f34169013780870165a05a517e4092e11b209f90dca167701a411d90c4d),
    (true,0xc6b00041809007a0f8515ba0081044c0c56052316ed168012f012440c1605df0f1304371740016a00ba15871727093703200db10c9507dc11f0177a06e709c00f3712330fef06ee09400a711476175311f90d6c05e00aea135f0ba30c10021c10df145217cd088b1009018c111c1402047a17040829083000900dda05c514f1131b16d0061a161209dc13dd185a14ed0f8912b5028c13ea085f02af0eb10cce14a4006a116f181a087615af0f77031307a2039c06670d82059e0ba8113c0ee70ab402d710fd152e12500ab60eba0b1504d3118317c308a200a318870a8f12a50e1011dd1666180113180225057c090105c415e0102b180108a2020c161d1671091905e40e5500c801d509651851181d150c186404f70a67044700b3090111d005041107116f1843131201c80aa10fc0057c087f03b20c0a0f50116b09f908330ee80b2801f300bb11410b5d03980484006b055908ae07140d901215156704980f19161201fd09b30627130e15f6115701ac1665115015440a8f0d240e70151f0fc809050c15185d1834074d10e803d113bd019201b007f6127a05d9063d02a3052e046614b00c980af108030d7309670e600711123c03be169a0d8400590b3710ce0e1d0eb907200b6f13e005cf001b101b0dee0ceb17ad1767159b09cc056b142c1553091c16cf05f202a713390d880c1f030108510108104c01cd13b909cb03b80c210f890edb0d2816e00ba1051e15ae117d0c251319114312840f250c1a0f6208ee085f137b16fb0f28180a0ff614cb148d045501e814f818230abd10b70d5e11e2053c11900e9001a307451083127b116c135a0a9105a209c915420cd800a60460110014e204f60777,0x8110f4b151d10e3178506b8115407b117d70df311cc0d5001831031064b0ac809d7146115ac0f8b07950bdf0a58098f0852104e0b350ae20017094203d9118f0647180e0591101316540b1b033503e70e5d0b4304540f55163806a617d3112012ec003b0c25086f12101255127a0a7c1463184508bb140d0a7b02070e7d0ab606260f55024e00fa0cf11709075512e9035715e6011908a50d7a14a20f8c0c921223107d10e901ae0cfc119d057a087e02b5094d0e04169311880bc013ae16ee14d4030706fb162c0cff02370a950b110be117d5110f07fd13c40daa18830605025702cc129e01d30a0a05e302cd0daf093f10570f750d2502da073d0863039a04e0107b10f2176d1037154809d112d105ce03660a5a109808820ce01791122e15070ccf0da113900ac9058d10741665188c0cb3048312da0f630b0d187c0c7117a60ccf0d3614ab15460fd70f501189100712cf07b2140c0476022502270c7703f211a7159c0bb807a009060714150d0d5d08ac13ca04680f98026e11a0072811ac04a60a6b15b41005166013350ba800230e4b0bb2045f16c40bae0df400d5000207320bd2111f0d37083e14b603f91146021404250f50151f02c60b9b08da050f0ed7098808c3059a156e0556048302c003f9119f0f130cfe0a511780056d0e040094056e151b06c50d12186b170108ea17a40f230d26096503a816420a0e18170096085413d400990073109b0c6d115f134a05cc03bf0eac093b14f106ff10c11810090d16da0a8705e9165314bb0d0b05e701ae161d0c700ec30586091400a40337010e0eba059c0e7f029a12d60673097e0cf20ade0cc0046014a309740ca507c405e80d92071a0d55),
    (true,0x128d0e680d08172e034e131800870c710c3e05e5038c130c15e416520e500b9b0aa5124c0af3104c161117540a1d0751130700a401c813850df20b1e184305f30456061c102912bb0af10cbd02b5042c1222080c171d0987129115c4157004590581020f0a010448154206b80e8e0c1006e00a1313310f770140038a038a01db138903b81576169315d8168400671133128b0ab5114c09060afd070712eb00761630012f1270095a119d05f30aef067d0a1c103a0d2b0b640be6085a1463167e17320e5a180b01bb13a205fa122d08d50cf7044007710511023706b208390d9613540c0d11d107cb03d50f6c0abd033f0b4e082a0fa60adf0d9701b70a9a06270f0e0ff2109511ec10d516a8051e0d7813ab05f20a7f0f8c0fc307da03aa01a60e6f0509058d118b0b6401ef1898172616870eb013621731032113a00ea2123817a5047b05110f090a0d0634066617e000fd09ff14af0ce90bf40f9b0f3002cc0a6e0b050cd90dab0b6b015b0e261696021d158e18110fb40cbf049c0b7001e702ca061d0a4a026317720dec1403162c03ee0ffb0780159a04ac00210875172b13f301ca08cf11e00b67164e02ae17ba09aa15da162a004003520b4c0b7c0bac029609e60ffa06a30c7212d3042c0874135215471700041708fa0013032b049b13a1161c0412026d01ff17d517dc04f805860e6204da17990bf713d70e0911fd04870012129502c902e30b720b461683045203620ade093d0193103a043c1191165c0b5f08670ef0092100c6024b099b015f0e040e440af6170f0b9f04ed08aa110d106114430f610e30099705e50c1a098a02800f3302d300a4133d00590ae911a414c30c63034602f80461,0x72308af042605880a3b15311763028a15111025139e0331087110c506ab05da0cd30d1e163e0ae1027d095006a0182f147107ff0fa80289032e08a014650c230f950ad4164c030e0d7313a815310676043100f8037717be1312173215e309bc08da00dd0f8205190d12127c09550cce0fb40c7e03600a5d086918890a120d8b01c301270638056711f609c204a20fd70b3c01e11257107a106012350869071a05ba183e189a184f0383125c0c5b162800d006d617500f8800220211143e0aec0cee076407cb04fc041c0112142e010a0ef513ae067b14fb0c6f08e004150fe30b4008a615e9027e10c90f160ea8035a16ab04df0c8614be007002a610d306e608cf03a0032c029703070ce0091912ce08b11736034910cf0b4207b10b88036312ce0c6804f004e2082f033108d71691066e147716010e220e63119800580b580450178109f71778106c01020c12156e115909f31128109c0a5f02de040104ad03380ee6135806bc0e89110e0a73117405340961136c011402f013ee0a4a09cd0a7d1734031104c203b213290fb2120001790abc020e14d615ae112513550b67146814570ec215760cb016321092089604d90462052a046702ab1531107617ea040309c60a0b0df80283024e177107fd172101b1105701bc13ee12c70aa7055f165d0a89032000240a7112ff045607c90938087e09870c0e11d20e6f0ef412b70c100f520d96121c028b10c9162002c4097a0fa80abe00ad0fb1100410f91492002f0b6c137001a202810d2f11fd153c0b66093c0a010fa41728043704ac17180958109e08060a55134d156f0fcd0ca0167405d709c1008f00c4038b09e910af05450b4d15900fd513c30c5e),
    (false,0x125c0fd709450baf0a040d2b07f80cb90c9c17b90af803650346135e0c741115186d082006270cce04c61355047303f5146d13f70cf310a405030a80114e16710ec0180f06260b65104310ee017818340be00dd617240ec50168141b02e406f7134a02e100a90f10151e0fe005e40b990c9d017509eb0a0a040c16c413120b4908b705d508180674121e040a11961042157e016613020b750a9511710af90493004d0c900df0053506200cd1144005bf0149180002cf06ff07ab181c1327064905ab0e0d14d7170400e30e5202ef0e6c025b10b007b704f20f8a11a309cb0f2f0472172102d004ee176209990e231770051a0e6b072d0b2211a508c50af11634157309fa03a90d6b01d50b0810240f8c140708840b8602e7118c0d2a06fa187f0b37014816720a380087043d174f004f0f0504eb0a49041004910e1012170aa41685172c010d13b7085d15c5097e126c047e1183097806700b880c010d780df00a2e115d13b70dbe11a601ce17fb149d18030db402830f0815e8172d0b2c124514cd1619129e0fab17380ef1037c0dc80246165307ff03d2038812ed01b6097c0aaa0f8d0cea11d0018b13a306af07b81745053e047f004b188d1756009e01680bc312e00f1d01cb0eea00de0a08145d072b17340a2814ee011e056c01a90829144506c70d70000e1562152d172100ee08af144c142f0c1107b500eb0e0b0dfa0f0b047002ce0d69118c11e7059d0359129d07de02b610de11440d2703da11510f890dc40d670f58024f05840d5506f20c1b100e0b670dc7173b0d2e07ea0dda02ce10940f0d10a109b507350c5010be0142134900cf01a217940977046e033514e40d0a024810b90fe4,0x147911620e2c03e808de05650d4413040c6600ec134f07ca12e3022614ec0f991600070b12fe12880b98172f071f0efc06620ac9130a0d3b0c1d0d6e0bdc0e7b039d11731235108616190773171c080209ff0d0112ae178915b916ba12af0d66041c1832011d0fc817110904010c08f9068511e815c514860bcc15ac16ec10a90ce306d304e1186a08f116170da1073008131117026203470a1a132e0540085813080ae60e0601be073603a30202164a090f0bd80b4d15d711a30a5a01880c5509f506310efe080b118b16e30c980e850a5f10710242037512dd114f0e7b00f207a11713063f08cc05360e83178114df166d036e140e0f940c7f022306da0c3e10f302d50df9069806e404ea092b04df1295041914c90888020d10b1018908b311fe0de81484008205c216e3152301830740097918700f680b4d026e05ff026f020909e303980aed08bc013a014d0940064d0f2709de04950aae09cf0e6401530964031e0cc3166203f3160007c201d7100212d80cf817d60b8213e205d30f1c0263006f025d130a06c111e712b51654018006640f5801d2177109b00aa20832061414ee049b0b170b460f9a107303a70211051313ec018b0f4a0f050e810d960739018906f303db0a9601120305089e0b63017b03d7009612a2170e1570043a10150c510bc008ee024d07bb144104391691023c134c073b16b90fa90f18112915d30a3201ba0ce20e951561166a09ce1371018302e91654007310b9176702ad07090b19138f0f2c17230a5a12f102550f8f116f132b04c913501075075b0ae80fd6063413bf03521465002d064c08c50793145a1089158b04c704de0ace133114b80b0008be0239134a16ef),
    (false,0x7e60356163108041213087d0a88017f182816e4132f04440f44153b021c012c0d2f08dc04d415b714a115160743146414f31026061113a811cd126a043608770e770b2d00660f3014dc023b1128188e0de70b50074f0851136e006c145618411778025c02ce0d610cc6121607eb1754038e0fc8139c09b101a80c51145e01770150011d12bc03d714fa0c7c0e120ddb180e0c28028311c4189918330f7500bb0cb2032e17f1092107d9029f0dcd0efa0e8b1277132307ae01d716fe104a181c0e370ab814a3140d06ed17d312f80cb516e9121a0bde0d9812701805028c0ab6154400bf04810a1a007306f0097009fd00f5156110c009fe14c1061a16061567128b121908d30794131503ec1581163c0c4410f6166212290fbf0b6407080992047713ae086d0152150917ee05f90e380a1103e303e907ff11ee13380d2a084104fa00f9057f080b07aa133813d60f0d16411101116600650a070f30013813a60d2c050800c6118410cd04800cc705d5169002da0cbe03d905cb17f904e514a30d67020b050300c10c8b013803d9053e157a0c5711b70e4005f81060047d0352126d0e5a0a0c1521004517c306d1117600e516e915d40fc403450eee053d111600710c9314590901067f09d0101404030fde004f138d02640e1d0c8a0f3405f20bcc0b6d159b066512640bef0fa505f7039e01421645036c07460eb805c317e802371686181a17540f9817cf04d501a3068b0176039b04c41010023313fe09fe11c018230b0b037c104508df1255098c10b909cd0e830d0617410c7a073b00750afa1382103c07e90bc4038904eb097109490bc505a007f30c9002b005ae015b120410fc16080f730aac,0xb21119910da0514086f101b025f0fab12b7006d1372007512d11170064f01230ebc0b3c0e3213d0133614ed138a0da30bc7107214f102bb02250e4e1665174a120d03c011d31356105a09830ce610b2080416830fe5075b05cc0f8d0b17155105cc03d2185206350cea0cf40e07172607e6003f12680f2d1581084d0a6c1078010d0dcc0f0116e405610c0112420e2c06fa014100be112e012f0ee715ad06d90caa0e470fe7144500600d9307b60ef0063f1736011d0d2e137f14310ccf1395164c0f70037e17c30c870d54050a060f0dfa0f03024c07250b5b0c9700590112093d0d9b03ca08690c870710059c0e9612110e4b027e0b9407361682011c11ba0aec16c20a7703aa051a016c0a5f04600dad17c90a9b00b809b915120be311fd02e006ea0d410806061703f91611124417160da203fd0b67127b0e06030d0eab096c12620b6c062e1482018916080ce01852090401d3178f1452150b0be60780122a10a01472080f186a01d717240b3a143e000008d4067f109011f3162e0071021401130e080d780ed7141c06c214c8114310800a9110a217630b4910f40f9e14920e7f0dca02670849005d13eb150a0bea16a70c910a2b003805aa0fc51269054108a6114c168c13cf0aad0141105b166a024d16fc03440298140506d104f412c9046b0af60d0d17da0131100508ab16da064514e00101114214d7156a16610f710030128f096e0b4b108f14e11318043e16b2106f0bc6145d063312450b38118b020b0ab90d240d0c0f67020b11420189025504e10e4a04350dda05d605c6005915a600d806f107f510bc1092076f0a790a7606cf02aa16990c3814800e35111e0ee218770896023a0ac2)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no6301n311 : ¬ schroderPoly 6301 310 ∣
    (X^(6301-1) - 1 : Polynomial (ZMod 6301)) := by
  exact impossible 311 6301 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row6301n311 (by decide +kernel)

private def row14149n317 : List Turn.Row := [
    (true,0x0,0x1000000000000),
    (false,0x0,0x1000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000),
    (true,0x0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true,0x0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false,0x137433743373f372f36eb35bb303715d7035d17f9245c308d2668158829541b9a19ee1b7f2dc20c45153e28562057018923783480330900243626202c2bdb05bf031712fc1ffb2a21265e293b1c240c740012146d0cd12fb50e2f08e52d71002b33f02a5a2cf301fe112e18a4221d16e62576215620e913eb3109245d158821a40d642e68310f229d0e76103f0e9f2f4d2655052d16602de80e922dda1ffe16a10a5618ed2a551815217b05c227be0cc62c6632a22be3199d1c8036b109b63676077708cb27b21ddd119d13df34a207a00e7f295115a726d02dd93736015a1d470c910244234d018102db28be144c006535cd32421f0b1aa720312922,0x359b0fb9090b33830670090330cd354e0a38328a1eaa1e4718ca05f127b01e23133b1299070c18431d1c317b1b6f00e01d6e2f4018de14601fa0031a17c513af1eef1d5c0b651596266b21fb33d3092528f622bd22232cce241f044d281203a4373821a812de0d8f0a3122e41fb009d2223601af313101cc1f430b6e2fbe0fd734e4216303bf0b2131e4203a2df501c00a6c118f1a6f06ce24d820c018de2eca283e218a2e9f1c8501df159c1c08214532cc1be810c329fc0a0311da312306da1d941a21178f1e1a0f7117d010452ad7010d07aa1eaa215f240f12e631c01ba40fa716b830f534330e7c155e34bc353d2a1734eb06281ec708f52b7903571dfd2dee0b1e1a8810c1307f2a85025416480b3f10d535ca2004106c121913df0b5b10232650309d05a3082803fa10842028230115362d3d0d552ea007331c180bdf29472bcd2a842bf9040f001a19ad21b50f8c0eac2a2015530cdb1bee261c12d01f322b6209e0225a321c0ec819c20c5507bf1b0000e80682200c1a3128b0159608e61a592d1e010c263815d626e70140364c333131d022352e1f19ee18e51c5823e012fc343d026b152a169130bc1dc5219e113429b12e7f13970a3629850fa008f019811183301733d11c13114732ed218e1a3634ff1cad279903182a91028834b82e641b2730262d400e9a0551115b2f5d350a337f0ddc309214d822c211f403fd02872b83079f26c61140239902c2331d02bb021e31401362221329c0270d0c210efb2f5612c135d22ebc231036e0018c18752c98214a153e1a3e2c791cbf368032261fd12c602d1c21543073373809ff053a1d8c3137087e373e1ead30af0dbf2b6426a90f4a0a0b2b22199c003d0be21ef811d8000f),
    (false,0x2da83605261d222d3689221309af0bc31f1e22821027288e0ca20a3a2016197506512bfd2a6e2be22d3632e7221e320435ea1cbe165d16242de535611cc8241e0c8321a91c1e2d9310e80c4a1d0a1d3012702c7b23c22ded0fed23e62537328a1048309d138711092504179100e40f1d2f2e32141c2b0b0124710a0e068b1016062c0c5c1bdc2a3b2d151fdc0093062b09b2282f0f6b361a2e2f104004aa1c0c354b2e8f2c282d13198f0d292dd9243523140c481e83022e1659296c023622d11a8c0c9f0bbb118925661ad0097507ff00b80f8e34f2138e07a7124e27bf1aa728f50e3f08000bfa2d5c114029452ce600ae34641abd35790add26dc21e50e4c0cb6278507da055f0f39354030ef2e4c2d671dcf1a481b0c144024051bfe137b23021401303b16292fc62dde106e034811f21e4b1e9c28d5208c30cb0e7212d724530b66054f0822085b2f071ea40764239b0ce3307a2b4a1ac007eb018e0e931080087931b80cfe2d2b2b640992241f0ba9175f2c4501772cdc1fc921ea075232752e232b8e07901a972b132bff0db1322908cf34a428bd22c72bdd35181be7141018a61e000aa5094c09ca23dc1a2b2a49238b350e371d1bfe325d3038088522e9292226611ca614820eb71d3e142913da30531a57030413e40d871ba31abe05c21f3c35f635ad0a401ea70d581f8f2f792e0731e9329907061f9207cc04a524da35ca0c4921d70b50101f23611e3e2e012f3b054d13ba114c2cdc038a18df315b1b2e0c272635334e197f211a20340dcd1aa020d836602cb2099831a135ec0e6432050a5b182601990bce1f50000d34ff29ab066f29d52a7107421d9712f928ee1de026fc33052ca3075522fe2e78109f2b7018a7,0x202f19933245269b221928ae01b3318d245a1f3135dd1dd906a53657066e210d001824602c58098032462e192561162f1c9a1aab2169248916ad1ff4277411f7081120c7209927961ffe121409a937290551002018af2fd832822a071fee23c4174f0182224e259a15f52a1803fb2c422a360114173818350592369e22f221b0025d2c6f293331ae2e7b32fa181e31a1266f0d560d7812e420c335280c0e20d3272f2bba0f461f7c0dee0f6b2ad52ac536a212611fe812f42b1f1b7e161805e7369316e207341d153608205734db1a6615741c190ee20fa000f61d6b13d62f651c2c0a6b0b2637151403000f2eb92fec10952a461d650a390c7e25840e1107d025fa2be805061420054204fc1709060b20f70d87194828900e5f2f3f056204c71b9e08f4004f25750fb10b422c250f1509962266193d34e42c2c2ab227f0207a305732dd122f2ba719cc31671aa70fd31acf06c216bc10262e1e28592134284c2e9e15ef0d2430e11f340bb51cac20841f4a09d23011048e02df12a212ca2d5135fb22620cfd28a034ed2356100003532aef0b3731de300600e3168311842b4b288507791e9a1a8a2b370a1533720d0205b71e5430a31e851edd044c12d929cb0f8c03481337143a1b4e09360fb10ae0246d103911f813090677036f00761b8130c300771d121b8903b92f18226420711c39058e1e092a7c175a002024fd00c214d302ef15ef242e29de0621219b12e2077915bb1267248b23c620d102dc2b932e3f03601b94034b111a023011bb0d6e258722901de52df50f22226a11d50ade0c1435f330c2001619e428422afe0e8916bf086f1c59291f040433cc314212b1254d138c034508a73094056813ab0ce110392356106916b9),
    (false,0x20b01af70ae531e22ad434ed1a821eac102610ef191f2f5307491f63116713f5066a125f06c60f4d26052e8329b612fe325906f72f3a286c21b10940258c1bc735df2c22092a33f51a051a1e37120daf1b160bc51f061788078c17e0182c1a9219351bf823a802f70bed016429c6090d058136740bcc370e36a827af255d32ed326534770f4022ea05550a72114e050d26f002d50ae109cc0dd12b02140c0f3e21d41c372e5d153c16851b2a169f128c2dae2612250e0e2b19161901150d2d7903052bea32ee2d940aab29cf04ce009b1a162317106e1a9b11c6046d156e16b31a9b2eae0d3007791e6601cd12201d542bea11be18042c8020941a421c3e03ea349d0c31158d19e427c010de04cd0f362fb303f93016268d17732637368232e01baf2b342e28157732921b051f52261a016f14b609cb24cd2df4136027381df319be35e513cf04bd1245133f1e8c0e2f10640ba20e76329a349f1451230f1b7a2e0b0c6b1a32217402531eb1373b0e2c15840843283131f935dd029d09b1134c360531531f23192d14c211a326b00e752e612ad602001f8a3619114f030318d826630703281b286016451dd423752ce114b62fd4307d0498367232b718a40c4f316101b4337a2a753137034d0453273400702de103a6138719f4297520d331fc09741dfa20b10c2b149b316b2c52280903e80cc32cbd2c360ea021c1221e12ef204605c317c71f8201a629d633e126261fdd0e1c145e1cae00ee20cd06f411ce169a25fd347301f00e95352e1c1a32a60d791213038218650b600bf8010436bb004235ba11fc02ee296812f907b8056e31c135a131d42a4e2537087123f6195426280cd107e323f206dc32da16f711c327b724e0133a,0x6532bf93505290c04720ea816f50fd52b291da603e225130f3a0f87154019d026e401ae08fa0bcb11222b30294c1a1f33042c192058000205c8013b011d34e6233a026713d3232d0b042ae2166b263301f92f1e19cb22a224c42ea8046a122718ef2396174e18451fe82fda0dd9041f325c32c013a524cb1666318826910c591bad069233bd10a7126512192daa05d634d91fd532972c9b1fbd0b801d991c42363d365708db3119033b115f1c1f010d057300a7343a058121220b0213df28c02330053a17ae12fa0fc313e906ea105e07d5253429a415d8019b15bf35a3067426ef00e81a23175233081cdf15c614db295035b2302824bd06682d27122119b824462f140d0025671c881760283e17412d2e191a11c91d210428316f1b390876065e230a01e5119637371e4c1f6213762f84231536473113046b1d691029164215392b4b158f0b8e2f4a2c3f09361b8b0f9529c9202133350eb6232c16842a652d382dfc1fc135272052036b351f2c9a0e15336606070d8d2e5f34c60d280b800bd519df066031e22d232ccd1c9103ff2dbd2d720069268313182a8e24b40c8312761a890b1417f613c3233b05021d3c0e18047630f20ee236e707dc2994285a29781720058509fe301c20df28eb2f1036b5235a27d71282335a00cb0139021a0d710fca1f66343a2f2319780092104803531b9b34dc35da1b26113f072d17f70fc002960eaa06df24622bfd262d13c22bea2b661f2b341d15b10fb805bb2f000d022e5f105731740fb51c6b342417ac2f1a30b017f00041293a0b3f045e085a0e860cfc1bab129e0f3d07c71e57363a1e9a2ff90eae06f9063c35bd28742c2e11cd20140f7810cd273428a111b434c31e4b2003261f1323),
    (true,0xe0c2453193a2ac125421f8a0cc5290131400ee00967180f13e4135a350834fc198c349f1df40a0820250edc1d741faf021b2a8b09cb1fb61b4d068a28190b3101171d39033f2ac210fb114003c82a4e32e026bc0caa28740b2807622ef310f825e82577038f04b71b712cd821581a712e6c0801336735e921c70583012d0a6f197d28dd02d201be019513d219d40aa90d0b2b781731101235c91c9417e50a4413e400fc32f634a004cd22af14a02dfc3658373a058d218b242e2ba12f371f0a1390153d0e791a8a24e61459320c082933322aaa24a521ba32672a49173b0a84129e18e20f8c2abb22f7274225521e0c32f909a323332858187434f12616361623da24f125d4235235f9131612450f73140d13560f8723b60bbf129c0e7001ae152a03cd36a9355d1ef420c9282e323c066310d3174b19d6314e369f06481ff30286026c25ee2b8f224c10aa042f06731cde200c2cc534e22b6226a1175b0c71343e0a6f33fa12121a862fd0150e099c2fd311cc22a81fab3378207b23d61de00a550a8e0c7b190b30f635951155229e33b01b6f1d961612215b21a605781d25342b0c1912bd01b1081c086c35aa168a158221840d1c1440285614150185251b2d840430006d23480bea1a35309d016305112a040f5714d032e42cc72da110e115f20fb51e6f32c7045506301e041981076e18a3300d2c980aa00ec005a60d5513ca2e09215f31d3055b06bb16a718ba16c9099b173e2e8f173e18ba01a01ce20e7b192b23a7295911f41ff40dfd1dee074b290f2f0a17652e3212e4068420740c6d1c771c561f300af413be0e5b1f1122cd1b1325e3154725f912e8250808061f901de53346243b0d852f8f33202e5815cd31051c8001d1,0x22c1142244a015803dd110f0b8014320c32367f31bd306e2450295203a1176210c70faf353b27222ff32c38174111dd130515f733392d4e054c3166021427500d0916b7286817e224f82c033266134f17d22138360c1ee42f5d309a369819792ffb234912b90ac8311f230d273003b6302c0f4809ff2d881fa422fe258c29912e3030c02cce129e19812c962a7d28ea05b5324f04612c201e2d09dc157a01820551351118910d2f15ea0d5e26a92478303812e210e422e00651188b29771f01191403090f6d1d411e3000bf210f1bc300cb18bd254b21180c59045f060901e6244333321b92035a2b2322412fdc1db9035c03141c6b1205291f125907b2352a30b40cf6292a05ac13b308fa0b7d0b6a2baa27e22d4b26871e962f74302a17a826c934501c062dc734a3316d16db14712cd114a62cb70c0f1af1197b0bd31731173f00871e970a9d260832101e7910c832222ba520c02b602287060b0b4b18a9153901ce189007982bdc2ce8159e16e90b78328e278b0603094c2dbd0e33199701a2012d0ae811251c9f1b6b23ea0197343c2a5c0de92f94260307f733b611901cae08bf161c2a47328213e2214e02460d6c0909057d23a6091700190b8023481b6704400688284e318f1c3236c2347a2b7c35e90de030f5131b01b00c3e0d1a29e81fb6104f333808b109ec13480e382cfa2a701c670b6325e11ab231d22bed123917361408032b12841d551cdd05b7316f114e2d9e140f25461aaa28f8163015ef34522e6a350113ec0662032a0acf11eb0dd0202130cb1d6b173c0ff11a6d2abb33723251064429a200ef220f1e9d26c307a407be3601287b10a0013c0b621d9e1a8b29c106ef105f06fb30021a3a0d99096b317323ab),
    (false,0x2ee71ce51b6d2cb52919321d127a0986345d1d8a2be90e7e1626171b18442acf0d19200d093a0fd815ac107913362ca137111875046e367316171522100a2e2328851ae301ec090f157f31bd270c2e242dda1da82b26000a02102ac72cbf1f6029cd29c409e8174415a7025027c70bb21acd353d333708a2100c32b21aec2ffa0d19226d1416265717b2048829e604922dd32f8005f81b151a0c04b40fe60f96137e309c33141c2903ed1deb26d12a2c2ca900901c721e5a081025913184020113fc25f8338b1ac3260d1fe3335b337205d00f0a095e23d22182018207cf2dab06431fb833c52bc127a822cd134705dc1a0e041c1bed330f22ea366a205933682850032b32cf2b063121316735bc01bd3319226b1bec107110071c06063f19d911e42f03147113ab287129a51d75050231831ded27c221eb27ec3112109f09dc2d0502a20d5f059918d834fa0cc02cdc11a41e1a1af0210213a209ca1f2f07cf151013a206d631f716f0147c034c04161d6d1d38061f274f2f8d2885326105382c041d002eb33578001623781cdb17a5222204cf189c2154036e2537289700731de232ea05d2163410e40ef0117029b02ab21c12269f27b11482109c262c256c0b4d20bf0a9636d12236067624a0135b1eb01bd22c050300130324a12d6033fd00272fd9071134f7281b0b7d00761198140d028d02e50f8003a827b824c11c89211020df2c1527a51d802d592fe800e51c743004163917671c491621175812430ab02b5313910e9117e11bc50e4434d81d971d70114331700c9b2c002a3a05dd0a561b7115e21af1334331410970295b14171e4b1dd202d62d600f5a150f0fee08f7059b0ba70108252016b311320fd319552d1115f4,0x1c3b160b33c1075626c904ab045221741bc32bb52fc416b1056d0e982e0b2bd01a0f19582c64181325912b98088016c0374017772a601b4d30e7189f22092ca10639346c28e91d940b5f053a2b4a247316511ab130b61ec726431f5336f60fd32cae09951ad507480a1a08082275020514b0313d27b117fd0a34271726d1111a2ee6121c0e0a156f0d7e15ca1cd20eb2116b28f318053729123627431d45082b21d32bb20ffd184f0f6e2c422ef0153632cc2807227404ab3282245a1fe70e3815e717040b7c34be2eca0155333329f00cde26ad017316812f190638148707ba14a72b550d500cd218a8238132962b371689021133b81e1a16c3293633261532348b0dcc29442a2808c7163035b429792edd0c850af81e2f02470a20144a0eb82d56287104c7232b1a45025009c5015414cd04af2e6b210715002e7503510da80fb2110d102b2b4c32c225330e2905c906321e383544181c099d30fc26692078128d0ee01fb128a921ca052a02eb00a72195142f18ba1dd01f8e27502b300b32205e32cf257e04d3018905bb011834c11c4509cc2bb2108c115219f21673166e1c33131929661814050f214f31941c670b74179e04d5208435ef22060dc8287b08cb04b50bc433980dd409d01aed2bef16de03912b331b3827d0309f203418c7282332bf352213cd11672f3e2d0435a21ae3147f12b02b8736711c5e29ac1b62269d0c4905c534152bc3117e01610c302be80c93076c01b723fa08ab05c608be1d8d213924f222eb337413a10fd0093a279635341f4222bc16c0081a234c1bb62da91d6b05df0d8f2bc8287933af00b00e73304c170a0a8a28ac2f2300a01f961b5d178f23492ac5097111611e0035ef353b195d00a11f9c),
    (false,0x15c22f3f05ec20a40bca150727c233a32da9193e0b0f2b4901800f84268a1aaf31b429e10f20367617e813111f65309814d71ad91b181e69094613c022fb33e40fb2066d1b0d23c31125070b196632e00c132e7c011906c219e811d30fab044a0f5b12641e3d333c35af24aa2f970fcb297426f50f5a1bdb22ff31bd26d2239f136c0f6e037a17bb0ef91a6b1fb920e20f5710d11bb71ad00ea509751d400bf61c8030e92a2d10b407710fae3656230603a827bc1e1430582e0e131a204407f01abb372f21811da23623292d1d872f133370058d08e821f7040825ae054d327a0f0113450a3b1e63361726fa1c4600391c181be50b8b02f925fd36711e3e0c3e06d8343726f823942a380f1c17ef2c3e2cc62f8e17831592205c10df221724e622f400833059341330fb1b100a1f14190d4a033c104626491fa2121a124e231f135b06cc09a413d7101e11451e7f365b24c414021ab12bb81b0737272c530d132b6e139821673305354736d70dde068f04af08ba0b77160e15c60dac183f00ca257d2bfb271836e6096f0dab1d05336e316f227b14d502023426262a0704337e35be343f020c2ab618ec20b614bd061f14232ff8347a0f181c6a2de1269a26c0315725e22af100562b13264c0421187d2487153924d3035f2038086a265514e7212931b423342a512b3f2dd333e50882080c02660da9345d17012156140c0e021f8b2f9b14b20ca01f551a38079233fb15ff0c0a324124c31bba06a1084526a5242b14e035c620ff1f85111c108b28d60c0613a1279f0ec1090c08f61d263367096223e235cb0c0210e82dcd2c3f2b591622327b25d7177d221418d91ef200d528f706d51c8c1f791a3a0dab117d18ff24d907752679,0x111c15eb2af62f3226d81ea633c31b141c8103c0067727ae1311105636c32dbe0cf20e3b32590242132801e21d722d2b128a15cb075f1c5914cf1457257d112f09ea370b02e017d5367d23e113c21268024c120d18fc243520f227df20c02bdd08d00fcf0c5f25001d0503d81d2629a2116517662a810d7b19202b6400c41b1d1ad0280808450ae2233f2ea4331536660bb818d31ce30d390e070d9d0825236e170b1da62d711ef300ba137208a3271b08c11a27163c100a02e1060f07df100e05f507902b9d280f24711e8a21f51e5b15fd15d824de00942d452b462108001f08f72aa225d320d9101a2f2427b41ae319bb123417870b3c2da8361a1f1e2a69028d2be01738339f13d50ede268c2c191be617172ffa2cd4195b11e81b3e253a0a4617e527da012e008b1cf010ca0c8921a7326507e403cc133a12ac2305151c1291260f0c290f8f08290ee0067911ff12511bea336329e030261fb5002d0b6e156604052bd428af2cf72cce25260cf12cd91b14265908d6150f01df315f0e641df22836357a344e248c279e230706102ec82d932b5b13c72ed535121b5329f904ad1e813554301d26eb2c572a7c2960165b16a600e70d781dc010a3275d05d51575061a075d31790a0305742ef80400146930a31f57107d07391b3c13082c82062129fb3087347619d6309717e62f18085006a40ff508da29be0c4710b8008732a502d90be2252e10ea008902720924338e2d021fad1c330fd431e12e90098918a127da05d7120f34f835b51af40ce5287033e113141add34c51649348c34392c0b006533f4112f261b04c704b71eb625bf27bb02c92cb5231a1f4d30e920f514f628c72a70330e04bb1f6727e10a882e212062170328d7)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no14149n317 : ¬ schroderPoly 14149 316 ∣
    (X^(14149-1) - 1 : Polynomial (ZMod 14149)) := by
  exact impossible 317 14149 (by decide) (by decide) (quick_ok (by decide +kernel))
    (by decide) row14149n317 (by decide +kernel)


end SchCertificates

open SchCertificates OMA.S_oeis_a006318 SchroderCode in
theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hn pr p hp b u r z _
  have caseset := locate n p hl hn pr hp b u r z
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at caseset
  rcases caseset with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no317n37
  · exact no313n79
  · exact no577n79
  · exact no1433n89
  · exact no269n103
  · exact no457n127
  · exact no1913n139
  · exact no1429n151
  · exact no15809n157
  · exact no457n167
  · exact no1009n181
  · exact no7717n193
  · exact no1193n199
  · exact no641n211
  · exact no2113n263
  · exact no4153n269
  · exact no4993n283
  · exact no5701n311
  · exact no6301n311
  · exact no14149n317
