import OMAStatements.S_mo_456701_c2

namespace OMA.P_mo_456701_c2

open Finset Nat PowerSeries
open OMA.S_mo_456701_c2

/-- coefficients of the generating function -/
noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk (fun n => x n / (n ! : ℚ))
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk (fun n => x (n + 1) / ((n + 1)! : ℚ))

lemma x_zero : x 0 = 0 := by simp [x]
lemma x_one : x 1 = 1 := by simp [x]

lemma x_rec (n : ℕ) : x (n + 2) = (n : ℚ) ^ 2 * x n := by
  rcases n with _ | _ | n
  · simp [x]
  · simp [x]
  · unfold x
    have h : (n + 1 + 1 + 2) % 2 = (n + 1 + 1) % 2 := by omega
    rw [h]
    split_ifs
    · have e1 : n + 1 + 1 + 2 - 2 = n + 2 := by omega
      have e2 : n + 1 + 1 - 2 = n := by omega
      rw [e1, e2, Nat.doubleFactorial_add_two]
      push_cast
      ring
    · simp

lemma F_eq : F = X * G := by
  ext n
  rcases n with _ | n
  · simp [F, x_zero]
  · rw [coeff_succ_X_mul]; simp [F, G]

lemma bell_eq (n k : ℕ) (h : k ≤ n) :
    bell n k x = (n ! : ℚ) / (k ! : ℚ) * coeff n (F ^ k) := by
  set N := n - k + 1 with hN
  set a : ℕ → ℚ := fun j => x j / (j ! : ℚ) with ha
  set P : ℚ⟦X⟧ := ∑ j ∈ Icc 1 N, C (a j) * X ^ j with hP
  have hPk : coeff n (P ^ k) = ∑ c ∈ (piAntidiag (Icc 1 N) k).filter
      (fun c => ∑ j ∈ Icc 1 N, j * c j = n),
      (Nat.multinomial (Icc 1 N) c : ℚ) * ∏ j ∈ Icc 1 N, a j ^ c j := by
    rw [hP, Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ((Nat.multinomial (Icc 1 N) c : ℕ) : ℚ⟦X⟧) * ∏ j ∈ Icc 1 N, (C (a j) * X ^ j) ^ c j
        = C ((Nat.multinomial (Icc 1 N) c : ℚ) * ∏ j ∈ Icc 1 N, a j ^ c j) *
          X ^ (∑ j ∈ Icc 1 N, j * c j) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        map_mul, map_prod, map_pow, map_natCast, mul_assoc]
    rw [this, coeff_C_mul, coeff_X_pow]
    simp [eq_comm]
  have hFP : coeff n (F ^ k) = coeff n (P ^ k) := by
    set G' : ℚ⟦X⟧ := PowerSeries.mk (fun i => if i < N then a (i + 1) else 0) with hG'
    have hPG : P = X * G' := by
      ext i
      rw [hP, map_sum]
      simp only [coeff_C_mul, coeff_X_pow]
      rcases i with _ | i
      · simp
      · rw [coeff_succ_X_mul, hG', coeff_mk]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]
        have : (1 ≤ i + 1 ∧ i + 1 ≤ N) ↔ i < N := by omega
        simp only [this]
    have hd : (X : ℚ⟦X⟧) ^ N ∣ G - G' := by
      rw [X_pow_dvd_iff]
      intro i hi
      simp [G, hG', hi, ha]
    have h2 : (X : ℚ⟦X⟧) ^ (k + N) ∣ F ^ k - P ^ k := by
      rw [F_eq, hPG, mul_pow, mul_pow, ← mul_sub, pow_add]
      exact mul_dvd_mul_left _ (hd.trans (sub_dvd_pow_sub_pow _ _ _))
    have h3 := X_pow_dvd_iff.1 h2 n (by omega)
    rw [map_sub] at h3
    linarith
  rw [hFP, hPk, bell, ← hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc1 := (mem_piAntidiag.1 (Finset.mem_filter.1 hc).1).1
  have hm := Nat.multinomial_spec (Icc 1 N) c
  rw [hc1] at hm
  have hm' : (∏ j ∈ Icc 1 N, ((c j)! : ℚ)) * (Nat.multinomial (Icc 1 N) c : ℚ) = (k ! : ℚ) := by
    exact_mod_cast hm
  have h0 : (∏ j ∈ Icc 1 N, ((c j)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (Nat.factorial_ne_zero _)
  have hm0 : (Nat.multinomial (Icc 1 N) c : ℚ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm'
    exact (Nat.factorial_ne_zero k) (by exact_mod_cast hm'.symm)
  rw [← hm']
  change (n ! : ℚ) / (∏ j ∈ Icc 1 N, ((c j)! : ℚ)) * ∏ j ∈ Icc 1 N, a j ^ c j = _
  field_simp

/-- the first differential equation -/
lemma ode1 : (1 - X ^ 2) * d⁄dX ℚ (d⁄dX ℚ F) = X * d⁄dX ℚ F := by
  have key : ∀ n : ℕ, x (n + 1) / ((n + 1)! : ℚ) * (n + 1) = x (n + 1) / (n ! : ℚ) := by
    intro n
    have := Nat.factorial_ne_zero n
    rw [Nat.factorial_succ]; push_cast; field_simp
  have c1 : ∀ n, coeff n (d⁄dX ℚ F) = x (n + 1) / (n ! : ℚ) := by
    intro n
    rw [coeff_derivative, F, coeff_mk, key]
  have c2 : ∀ n, coeff n (d⁄dX ℚ (d⁄dX ℚ F)) = x (n + 2) / (n ! : ℚ) := by
    intro n
    rw [coeff_derivative, c1]
    have := Nat.factorial_ne_zero n
    rw [Nat.factorial_succ]; push_cast; field_simp
  ext n
  rw [sub_mul, one_mul, map_sub, c2, coeff_X_pow_mul', x_rec]
  rcases n with _ | _ | n
  · simp
  · simp [coeff_succ_X_mul, c1, x_one]
  · rw [if_pos (by omega), coeff_succ_X_mul, c1, show n + 1 + 1 - 2 = n by omega, c2]
    have := Nat.factorial_ne_zero n
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma ode2 : (1 - X ^ 2) * (d⁄dX ℚ F) ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · have h := ode1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination 2 * d⁄dX ℚ F * h
  · have : constantCoeff (d⁄dX ℚ F) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, F, coeff_mk]
      simp [x_one]
    simp [this]

lemma ode3 (p : ℕ) : (1 - X ^ 2) * d⁄dX ℚ (d⁄dX ℚ (F ^ (p + 2))) =
    ((p : ℚ⟦X⟧) + 2) * ((p : ℚ⟦X⟧) + 1) * F ^ p + X * d⁄dX ℚ (F ^ (p + 2)) := by
  have h1 := ode1
  have h2 := ode2
  have e1 : d⁄dX ℚ (F ^ (p + 2)) = ((p : ℚ⟦X⟧) + 2) * (F ^ (p + 1) * d⁄dX ℚ F) := by
    rw [Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    rfl
  have e2 : d⁄dX ℚ (d⁄dX ℚ (F ^ (p + 2))) = ((p : ℚ⟦X⟧) + 2) *
      (((p : ℚ⟦X⟧) + 1) * F ^ p * (d⁄dX ℚ F) ^ 2 + F ^ (p + 1) * d⁄dX ℚ (d⁄dX ℚ F)) := by
    have e0 : ((p : ℚ⟦X⟧) + 2) = ((p + 2 : ℕ) : ℚ⟦X⟧) := by push_cast; rfl
    rw [e1, e0, Derivation.leibniz, Derivation.map_natCast, Derivation.leibniz,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [e2, e1]
  linear_combination ((p : ℚ⟦X⟧) + 2) * ((p : ℚ⟦X⟧) + 1) * F ^ p * h2 + ((p : ℚ⟦X⟧) + 2) * F ^ (p + 1) * h1

noncomputable def A (n l : ℕ) : ℚ := (n ! : ℚ) / (l ! : ℚ) * coeff n (F ^ l)

/-- coefficient form of an equation `(1 - X^2) H'' = K + X H'` -/
lemma coeff_ode (H K : ℚ⟦X⟧) (h : (1 - X ^ 2) * d⁄dX ℚ (d⁄dX ℚ H) = K + X * d⁄dX ℚ H) (n : ℕ) :
    ((n : ℚ) + 2) * (n + 1) * coeff (n + 2) H = (n : ℚ) ^ 2 * coeff n H + coeff n K := by
  have h' := congrArg (coeff n) h
  rw [sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul'] at h'
  rcases n with _ | _ | n
  · simp [coeff_derivative] at h' ⊢
    linarith
  · simp [coeff_derivative, coeff_succ_X_mul] at h' ⊢
    linarith
  · rw [if_pos (by omega), coeff_succ_X_mul, show n + 1 + 1 - 2 = n by omega] at h'
    simp only [coeff_derivative] at h'
    push_cast at h' ⊢
    linear_combination h'

lemma A_rec_one (n : ℕ) : A (n + 2) 1 = (n : ℚ) ^ 2 * A n 1 := by
  have h := coeff_ode F 0 (by rw [ode1, zero_add]) n
  simp only [map_zero, add_zero] at h
  unfold A
  rw [pow_one, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  linear_combination (n ! : ℚ) / (1 ! : ℚ) * h

lemma A_rec (n p : ℕ) : A (n + 2) (p + 2) = (n : ℚ) ^ 2 * A n (p + 2) + A n p := by
  have h := coeff_ode (F ^ (p + 2)) (((p : ℚ⟦X⟧) + 2) * ((p : ℚ⟦X⟧) + 1) * F ^ p) (ode3 p) n
  have e : ((p : ℚ⟦X⟧) + 2) * ((p : ℚ⟦X⟧) + 1) * F ^ p = C (((p : ℚ) + 2) * (p + 1)) * F ^ p := by
    have h2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat _ 2
    rw [map_mul, map_add, map_add, map_natCast, map_one, h2]
  rw [e, coeff_C_mul] at h
  unfold A
  have h1 : (p ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have e2 : ((p + 2)! : ℚ) = ((p : ℚ) + 2) * (p + 1) * (p ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have e3 : ((n + 2)! : ℚ) = ((n : ℚ) + 2) * (n + 1) * (n ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [e2, e3]
  have h2 : (p : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (p : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination h

lemma A_self (l : ℕ) : A l l = 1 := by
  have h1 : (l ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have : coeff l (F ^ l) = 1 := by
    rw [F_eq, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    simp [G, x_one]
  rw [A, this, mul_one, div_self h1]

lemma A_zero (n : ℕ) (h : 0 < n) : A n 0 = 0 := by
  simp [A, coeff_one, h.ne']

/-- the index set of `sigma` -/
def J (n : ℕ) : Finset ℕ := (range n).filter (fun j => 0 < j ∧ j % 2 = n % 2)

lemma J_succ (n : ℕ) (h : 0 < n) : J (n + 2) = insert n (J n) := by
  ext j
  simp only [J, mem_filter, mem_range, mem_insert]
  omega

lemma J_not_mem (n : ℕ) : n ∉ J n := by simp [J]

lemma J_card : ∀ n : ℕ, (J n).card = (n - 1) / 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    rw [J_succ (n + 1) (by omega), card_insert_of_notMem (J_not_mem _), J_card (n + 1)]
    omega

lemma J_pos {n j : ℕ} (h : j ∈ J n) : 0 < j := (mem_filter.1 h).2.1

lemma sigma_def (k n : ℕ) : sigma k n = ∑ T ∈ powersetCard k (J n), ∏ j ∈ T, 1 / (j : ℚ) ^ 2 := rfl

lemma sigma_pos (k n : ℕ) (h : k ≤ (n - 1) / 2) : 0 < sigma k n := by
  rw [sigma_def]
  refine Finset.sum_pos (fun T hT => Finset.prod_pos fun j hj => ?_)
    (powersetCard_nonempty.2 (by rw [J_card]; exact h))
  have : (0 : ℚ) < j := by exact_mod_cast J_pos ((mem_powersetCard.1 hT).1 hj)
  positivity

lemma sigma_zero (n : ℕ) : sigma 0 n = 1 := by simp [sigma_def]

lemma sigma_succ (k n : ℕ) (h : 0 < n) :
    sigma (k + 1) (n + 2) = sigma (k + 1) n + 1 / (n : ℚ) ^ 2 * sigma k n := by
  have hn := J_not_mem n
  rw [sigma_def, sigma_def, sigma_def, J_succ n h, powersetCard_succ_insert hn, sum_union, sum_image,
    mul_sum]
  · congr 1
    refine sum_congr rfl fun T hT => ?_
    rw [prod_insert fun hh => hn ((mem_powersetCard.1 hT).1 hh)]
  · intro T hT T' hT' he
    have h1 : n ∉ T := fun hh => hn ((mem_powersetCard.1 hT).1 hh)
    have h2 : n ∉ T' := fun hh => hn ((mem_powersetCard.1 hT').1 hh)
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun U => erase U n) he
  · rw [disjoint_left]
    intro T hT hT'
    obtain ⟨U, _, rfl⟩ := mem_image.1 hT'
    exact hn ((mem_powersetCard.1 hT).1 (mem_insert_self _ _))

def Q (n : ℕ) : ℚ := ∏ j ∈ J n, (j : ℚ) ^ 2

lemma Q_pos (n : ℕ) : 0 < Q n := by
  refine Finset.prod_pos fun j hj => ?_
  have : (0 : ℚ) < j := by exact_mod_cast J_pos hj
  positivity

lemma Q_succ (n : ℕ) (h : 0 < n) : Q (n + 2) = (n : ℚ) ^ 2 * Q n := by
  rw [Q, J_succ n h, prod_insert (J_not_mem n), Q]

lemma Q_sigma (l : ℕ) : Q l * sigma ((l - 1) / 2) l = 1 := by
  rw [sigma_def, ← J_card l, powersetCard_self, sum_singleton, Q, ← prod_mul_distrib]
  refine prod_eq_one fun j hj => ?_
  have : (0 : ℚ) < j := by exact_mod_cast J_pos hj
  field_simp

lemma closed : ∀ l m : ℕ, A (l + 1 + 2 * m) (l + 1) =
    Q (l + 1 + 2 * m) * sigma (l / 2) (l + 1 + 2 * m) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro m
    induction m with
    | zero =>
      have := Q_sigma (l + 1)
      rw [Nat.add_sub_cancel] at this
      rw [mul_zero, add_zero, A_self, this]
    | succ m im =>
      have e : l + 1 + 2 * (m + 1) = (l + 1 + 2 * m) + 2 := by ring
      rw [e, Q_succ _ (by omega)]
      rcases l with _ | _ | l
      · rw [A_rec_one, im]; simp [sigma_zero]
      · rw [A_rec, im, A_zero _ (by omega)]; simp [sigma_zero]
      · have h2 := ih l (by omega) (m + 1)
        have e2 : l + 1 + 2 * (m + 1) = l + 1 + 1 + 1 + 2 * m := by ring
        rw [e2] at h2
        rw [A_rec, im, h2, show (l + 1 + 1) / 2 = l / 2 + 1 by omega, sigma_succ _ _ (by omega)]
        have : ((l + 1 + 1 + 1 + 2 * m : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp

end OMA.P_mo_456701_c2

open OMA.S_mo_456701_c2 OMA.P_mo_456701_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_456701_c2.main := by
  intro l m hl
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hA : ∀ m, bell (l + 1 + 2 * m) (l + 1) x =
      Q (l + 1 + 2 * m) * sigma (l / 2) (l + 1 + 2 * m) := fun m => by
    rw [bell_eq _ _ (by omega), ← closed]; rfl
  have hs := sigma_pos (l / 2) (l + 1 + 2 * m) (by omega)
  have hQ := Q_pos (l + 1 + 2 * m)
  rw [Nat.add_sub_cancel]
  refine ⟨by rw [hA]; positivity, hs, ?_⟩
  have h2 := hA (m + 1)
  rw [show l + 1 + 2 * (m + 1) = l + 1 + 2 * m + 2 by ring, Q_succ _ (by omega)] at h2
  rw [h2, hA]
  push_cast
  field_simp
