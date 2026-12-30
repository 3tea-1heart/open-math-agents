import OMAStatements.S_mo_458529_c2

namespace OMA.P_mo_458529_c2

open Polynomial Finset OMA.S_mo_458529_c2

lemma diff_zero (f : ℝ → ℝ) (x : ℝ) : diff 0 f x = f x := rfl

lemma diff_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diff (n + 1) f x = diff n f (x + 1) - diff n f x := by
  unfold diff
  rw [Function.iterate_succ_apply']
  rfl

lemma diff_congr (n : ℕ) (f g : ℝ → ℝ) : ∀ x : ℝ, (∀ i ≤ n, f (x + (i : ℝ)) = g (x + (i : ℝ))) →
    diff n f x = diff n g x := by
  induction n with
  | zero => intro x h; simpa [diff_zero] using h 0 le_rfl
  | succ n ih =>
    intro x h
    rw [diff_succ, diff_succ, ih x (fun i hi => h i (by omega)), ih (x + 1)]
    intro i hi
    have := h (i + 1) (by omega)
    push_cast at this
    rw [show x + 1 + (i : ℝ) = x + ((i : ℝ) + 1) by ring]
    exact this

lemma diff_lin (n : ℕ) (f g : ℝ → ℝ) (a b : ℝ) : ∀ x : ℝ,
    diff n (fun t => a * f t - b * g t) x = a * diff n f x - b * diff n g x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp only [diff_succ, ih]; ring

lemma leibniz (n : ℕ) (f g : ℝ → ℝ) : ∀ x : ℝ, diff n (fun t => f t * g t) x =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x + k) := by
  induction n with
  | zero => intro x; simp [diff_zero]
  | succ n ih =>
    intro x
    have key := Finset.sum_choose_succ_mul (R := ℝ)
      (fun k m => diff k f x * diff m g (x + k)) n
    simp only [← mul_assoc] at key
    rw [diff_succ, ih, ih, key, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [show n + 1 - k = (n - k) + 1 by omega, diff_succ (n - k), diff_succ k]
    push_cast
    rw [show x + 1 + (k : ℝ) = x + k + 1 by ring, show x + ((k : ℝ) + 1) = x + k + 1 by ring]
    ring

lemma falling_eq (z : ℝ) (k : ℕ) : falling z k = ∏ i ∈ range k, (z - i) :=
  descPochhammer_eval_eq_prod_range k z

lemma falling_split (z : ℝ) (k m : ℕ) : falling z (k + m) = falling z k * falling (z - k) m := by
  rw [falling_eq, falling_eq, falling_eq, prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  push_cast; ring

lemma falling_ne (z : ℝ) (k : ℕ) : falling z k ≠ 0 ↔ ∀ i < k, z ≠ i := by
  rw [falling_eq, prod_ne_zero_iff]
  simp [sub_ne_zero]

lemma diff_inv (x : ℝ) (m : ℕ) : ∀ y : ℝ, falling (x - y) (m + 1) ≠ 0 →
    diff m (fun t => 1 / (x - t)) y = (m.factorial : ℝ) / falling (x - y) (m + 1) := by
  induction m with
  | zero => intro y _; simp [diff_zero, falling_eq]
  | succ m ih =>
    intro y h
    have e1 : falling (x - y) (m + 1 + 1) = falling (x - y) (m + 1) * (x - y - (m + 1)) := by
      rw [falling_split _ (m + 1) 1, falling_eq _ 1]; simp
    have e2 : falling (x - y) (m + 1 + 1) = (x - y) * falling (x - (y + 1)) (m + 1) := by
      rw [show m + 1 + 1 = 1 + (m + 1) by ring, falling_split _ 1 (m + 1), falling_eq _ 1]
      simp [sub_sub]
    have h1 : falling (x - y) (m + 1) ≠ 0 := fun h0 => h (by rw [e1, h0, zero_mul])
    have h1' : x - y - (m + 1) ≠ 0 := fun h0 => h (by rw [e1, h0, mul_zero])
    have h2 : falling (x - (y + 1)) (m + 1) ≠ 0 := fun h0 => h (by rw [e2, h0, mul_zero])
    have h2' : x - y ≠ 0 := fun h0 => h (by rw [e2, h0, zero_mul])
    rw [diff_succ, ih y h1, ih (y + 1) h2, e1, Nat.factorial_succ]
    have e3 := e1.symm.trans e2
    have e4 : falling (x - (y + 1)) (m + 1) =
        falling (x - y) (m + 1) * (x - y - (m + 1)) / (x - y) := by
      field_simp; linarith
    rw [e4]
    push_cast
    field_simp
    ring

lemma closed (j : ℕ) (f : ℝ → ℝ) (x y : ℝ) (h : falling (x - y) (j + 1) ≠ 0) :
    diff j (fun t => f t / (x - t)) y = closedForm j f x y := by
  have e : (fun t => f t / (x - t)) = fun t => f t * (1 / (x - t)) := by
    funext t; rw [mul_one_div]
  rw [e, leibniz, closedForm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := by simpa [Nat.lt_succ_iff] using hk
  have s := falling_split (x - y) k (j - k + 1)
  rw [show k + (j - k + 1) = j + 1 by omega] at s
  have h1 : falling (x - y) k ≠ 0 := fun h0 => h (by rw [s, h0, zero_mul])
  have h2 : falling (x - y - k) (j - k + 1) ≠ 0 := fun h0 => h (by rw [s, h0, mul_zero])
  rw [diff_inv x (j - k) (y + k) (by rwa [← sub_sub]), ← sub_sub, s, Nat.cast_choose ℝ hk']
  have := Nat.factorial_ne_zero k
  have := Nat.factorial_ne_zero (j - k)
  field_simp

/-! ### Orthogonal polynomials -/

variable {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}

lemma ip_add (f g h : ℝ[X]) : ip N ρ (f + g) h = ip N ρ f h + ip N ρ g h := by
  simp only [ip, ← sum_add_distrib, eval_add]
  exact sum_congr rfl fun _ _ => by ring

lemma ip_comm (f g : ℝ[X]) : ip N ρ f g = ip N ρ g f :=
  sum_congr rfl fun _ _ => by ring

lemma ip_C (a : ℝ) (f g : ℝ[X]) : ip N ρ (C a * f) g = a * ip N ρ f g := by
  simp only [ip, mul_sum, eval_mul, eval_C]
  exact sum_congr rfl fun _ _ => by ring

lemma ip_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (g : ℝ[X]) :
    ip N ρ (∑ i ∈ s, F i) g = ∑ i ∈ s, ip N ρ (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ip_add, ih]

lemma ip_shift (a : ℝ) (f g : ℝ[X]) : ip N ρ ((X - C a) * f) g = ip N ρ f ((X - C a) * g) :=
  sum_congr rfl fun _ _ => by simp only [eval_mul]; ring

lemma ip_self_eq_zero (hρ : ∀ k ≤ N, 0 < ρ k) (f : ℝ[X]) (hf : f.degree < (N + 1 : ℕ))
    (h : ip N ρ f f = 0) : f = 0 := by
  unfold ip at h
  rw [sum_eq_zero_iff_of_nonneg (fun k hk => mul_nonneg (mul_self_nonneg _)
    (hρ k (by simpa [Nat.lt_succ_iff] using hk)).le)] at h
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range (N + 1))
    (v := fun k : ℕ => (k : ℝ)) (f := f) (fun a _ b _ hab => Nat.cast_injective hab)
    (by simpa using hf) fun k hk => ?_
  have h1 := h k hk
  have h2 := (hρ k (by simpa [Nat.lt_succ_iff] using hk)).ne'
  simpa [h2] using h1

lemma expand (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (hm : m ≤ N + 1) :
    ∀ q : ℝ[X], q.degree < (m : ℕ) → ∃ c : ℕ → ℝ, q = ∑ i ∈ range m, C (c i) * P i := by
  induction m with
  | zero => intro q hq; exact ⟨0, by simpa using hq⟩
  | succ m ih =>
    intro q hq
    obtain ⟨hM, hD⟩ := hP.1 m (by omega)
    have hd : (q - C (q.coeff m) * P m).degree < (m : ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · have : (P m).coeff m = 1 := by rw [← hD]; simpa [hD] using hM.coeff_natDegree
        simp [this]
      · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := P m) (by omega),
          (degree_lt_iff_coeff_zero _ _).1 hq i (by omega)]
        simp
    obtain ⟨c, hc⟩ := ih (by omega) _ hd
    refine ⟨fun i => if i = m then q.coeff m else c i, ?_⟩
    rw [sum_range_succ]
    simp only [if_true]
    rw [sum_congr rfl (g := fun i => C (c i) * P i), ← hc]
    · ring
    · intro i hi
      rw [if_neg (by simp at hi; omega)]

lemma norm_ne (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (k : ℕ) (hk : k ≤ N) :
    ip N ρ (P k) (P k) ≠ 0 := by
  obtain ⟨hM, hD⟩ := hP.1 k hk
  intro h
  refine hM.ne_zero (ip_self_eq_zero hρ _ ?_ h)
  rw [degree_eq_natDegree hM.ne_zero, hD]
  exact_mod_cast Nat.lt_succ_of_le hk

/-- The kernel `𝒦_{m}(·, y)` as a polynomial. -/
noncomputable def kp (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]) (m : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ k ∈ range (m + 1), C ((P k).eval y / ip N ρ (P k) (P k)) * P k

lemma kp_eval (m : ℕ) (x y : ℝ) : (kp N ρ P m y).eval x = kernel N ρ P m x y := by
  simp only [kp, kernel, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun _ _ => by ring

lemma kp_ip (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m ≤ N)
    (i : ℕ) (hi : i ≤ N) :
    ip N ρ (kp N ρ P m y) (P i) = if i ≤ m then (P i).eval y else 0 := by
  rw [kp, ip_sum]
  simp only [ip_C]
  split_ifs with h
  · rw [sum_eq_single i]
    · have := norm_ne hρ hP i hi
      field_simp
    · intro b hb hbi
      rw [hP.2 b (by simp at hb; omega) i hi hbi, mul_zero]
    · intro h'; simp at h'; omega
  · refine sum_eq_zero fun b hb => ?_
    rw [hP.2 b (by simp at hb; omega) i hi (by simp at hb; omega), mul_zero]

lemma kp_repro (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ)
    (hm : m ≤ N) (q : ℝ[X]) (hq : q.degree < (m + 1 : ℕ)) :
    ip N ρ (kp N ρ P m y) q = q.eval y := by
  obtain ⟨c, hc⟩ := expand hP (m + 1) (by omega) q hq
  rw [hc, ip_comm, ip_sum, eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  rw [ip_C, ip_comm, kp_ip hρ hP m y hm i (by omega), if_pos hi', eval_mul, eval_C]

lemma deg_le (hP : IsMonicOrthogonal N ρ P) (k : ℕ) (hk : k ≤ N) : (P k).degree = (k : ℕ) := by
  obtain ⟨hM, hD⟩ := hP.1 k hk
  rw [degree_eq_natDegree hM.ne_zero, hD]

lemma coeff_top (hP : IsMonicOrthogonal N ρ P) (k : ℕ) (hk : k ≤ N) : (P k).coeff k = 1 := by
  obtain ⟨hM, hD⟩ := hP.1 k hk
  have := hM.coeff_natDegree
  rwa [hD] at this

lemma coeff_big (hP : IsMonicOrthogonal N ρ P) (k : ℕ) (hk : k ≤ N) (i : ℕ) (hi : k < i) :
    (P k).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [(hP.1 k hk).2]; exact hi)

lemma shift_coeff (a : ℝ) (f : ℝ[X]) (i : ℕ) :
    ((X - C a) * f).coeff (i + 1) = f.coeff i - a * f.coeff (i + 1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

lemma kp_coeff (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m ≤ N) :
    (kp N ρ P m y).coeff m = (P m).eval y / ip N ρ (P m) (P m) := by
  rw [kp, finsetSum_coeff, sum_range_succ, coeff_C_mul, coeff_top hP m hm, sum_eq_zero]
  · simp
  · intro i hi
    simp at hi
    rw [coeff_C_mul, coeff_big hP i (by omega) m hi, mul_zero]

lemma kp_coeff_big (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m ≤ N) (i : ℕ)
    (hi : m < i) : (kp N ρ P m y).coeff i = 0 := by
  rw [kp, finsetSum_coeff, sum_eq_zero]
  intro k hk
  simp at hk
  rw [coeff_C_mul, coeff_big hP k (by omega) i (by omega), mul_zero]

/-- Christoffel-Darboux, as an identity of polynomials. -/
lemma cd (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m + 1 ≤ N) :
    (X - C y) * kp N ρ P m y + (C (-((P m).eval y / ip N ρ (P m) (P m))) * P (m + 1) +
      C ((P (m + 1)).eval y / ip N ρ (P m) (P m)) * P m) = 0 := by
  set T := (X - C y) * kp N ρ P m y + (C (-((P m).eval y / ip N ρ (P m) (P m))) * P (m + 1) +
      C ((P (m + 1)).eval y / ip N ρ (P m) (P m)) * P m) with hT
  have hn := norm_ne hρ hP m (by omega)
  have hdeg : T.degree < (m + 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hT, coeff_add, coeff_add, shift_coeff, coeff_C_mul, coeff_C_mul,
      kp_coeff_big hP m y (by omega) (i + 1) (by omega), coeff_big hP m (by omega) (i + 1) (by omega)]
    rcases Nat.eq_or_lt_of_le (show m ≤ i by omega) with rfl | h
    · rw [kp_coeff hP m y (by omega), coeff_top hP (m + 1) hm]; ring
    · rw [kp_coeff_big hP m y (by omega) i h, coeff_big hP (m + 1) hm (i + 1) (by omega)]; ring
  have horth : ∀ i ≤ m, ip N ρ T (P i) = 0 := by
    intro i hi
    rw [hT, ip_add, ip_add, ip_C, ip_C, ip_shift, hP.2 (m + 1) hm i (by omega) (by omega)]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · have hq : ((X - C y) * P i - P (i + 1)).degree < ((i + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, shift_coeff, coeff_big hP i (by omega) (k + 1) (by omega)]
        rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl | h
        · rw [coeff_top hP i (by omega), coeff_top hP (i + 1) hm]; ring
        · rw [coeff_big hP i (by omega) k h, coeff_big hP (i + 1) hm (k + 1) (by omega)]; ring
      have r := kp_repro hρ hP i y (by omega) _ hq
      have e : (X - C y) * P i = ((X - C y) * P i - P (i + 1)) + P (i + 1) := by ring
      rw [e, ip_comm, ip_add, ip_comm _ (kp N ρ P i y), r, ip_comm _ (kp N ρ P i y),
        kp_ip hρ hP i y (by omega) (i + 1) hm, if_neg (by omega)]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      field_simp
      ring
    · have hq : ((X - C y) * P i).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X_sub_C, deg_le hP i (by omega)]
        exact_mod_cast (by omega : 1 + i < m + 1)
      rw [kp_repro hρ hP m y (by omega) _ hq, hP.2 m (by omega) i (by omega) (by omega)]
      simp
  refine ip_self_eq_zero hρ T (hdeg.trans_le (by exact_mod_cast (by omega : m + 1 ≤ N + 1))) ?_
  obtain ⟨c, hc⟩ := expand hP (m + 1) (by omega) T hdeg
  have : ip N ρ T T = ip N ρ (∑ i ∈ range (m + 1), C (c i) * P i) T := by rw [← hc]
  rw [this, ip_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [ip_C, ip_comm, horth i (by simpa [Nat.lt_succ_iff] using hi), mul_zero]

lemma cd_eval (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (x y : ℝ)
    (hm : m + 1 ≤ N) : (x - y) * kernel N ρ P m x y =
      (P (m + 1)).eval x / ip N ρ (P m) (P m) * (P m).eval y -
        (P m).eval x / ip N ρ (P m) (P m) * (P (m + 1)).eval y := by
  have h := congrArg (eval x) (cd hρ hP m y hm)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, kp_eval, eval_zero] at h
  linear_combination h

lemma no_common (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (a : ℝ)
    (hm : m + 1 ≤ N) (h1 : (P (m + 1)).eval a = 0) (h2 : (P m).eval a = 0) : False := by
  have h := cd hρ hP m a hm
  rw [h1, h2] at h
  simp only [zero_div, neg_zero, C_0, zero_mul, add_zero] at h
  have h0 : kp N ρ P m a = 0 := (mul_eq_zero.1 h).resolve_left (X_sub_C_ne_zero a)
  have r := kp_repro hρ hP m a (by omega) 1 (by
    rw [degree_one]; exact_mod_cast Nat.succ_pos m)
  rw [h0] at r
  simp [ip] at r

lemma rep (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (hm : m + 1 ≤ N)
    (j : ℕ) (x y : ℝ) (h : falling (x - y) (j + 1) ≠ 0) :
    diff j (fun t => kernel N ρ P m x t) y =
      closedForm j (fun t => (P m).eval t) x y / ip N ρ (P m) (P m) * (P (m + 1)).eval x +
      -(closedForm j (fun t => (P (m + 1)).eval t) x y / ip N ρ (P m) (P m)) * (P m).eval x := by
  rw [← closed j _ x y h, ← closed j _ x y h, diff_congr j _ (fun t =>
    (P (m + 1)).eval x / ip N ρ (P m) (P m) * ((P m).eval t / (x - t)) -
        (P m).eval x / ip N ρ (P m) (P m) * ((P (m + 1)).eval t / (x - t))), diff_lin]
  · ring
  · intro i hi
    have hne : x - (y + i) ≠ 0 := by
      have := (falling_ne _ _).1 h i (by omega)
      intro h0; exact this (by linarith)
    have := cd_eval hρ hP m x (y + i) hm
    field_simp at this ⊢
    linear_combination this

end OMA.P_mo_458529_c2

open OMA.S_mo_458529_c2 OMA.P_mo_458529_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_458529_c2.main := by
  classical
  refine ⟨?_, fun n f g x => leibniz n f g x, fun j f x y h => closed j f x y h, ?_⟩
  · intro h
    have := h 1 (fun t => t) (fun t => t) 0
    norm_num [Finset.sum_range_succ, diff_succ, diff_zero] at this
  · intro N ρ P hρ hP n hn hnN j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have key : ∀ x y : ℝ, ∃ a b : ℝ,
        (diff j (fun t => kernel N ρ P m x t) y =
          a * (P (m + 1)).eval x + b * (P m).eval x) ∧
        (falling (x - y) (j + 1) ≠ 0 →
          a = closedForm j (fun t => (P m).eval t) x y / ip N ρ (P m) (P m) ∧
          b = -(closedForm j (fun t => (P (m + 1)).eval t) x y / ip N ρ (P m) (P m))) := by
      intro x y
      by_cases h : falling (x - y) (j + 1) = 0
      · by_cases h1 : (P (m + 1)).eval x = 0
        · have h2 : (P m).eval x ≠ 0 := fun h2 => no_common hρ hP m x hnN h1 h2
          exact ⟨0, diff j (fun t => kernel N ρ P m x t) y / (P m).eval x,
            by field_simp; ring, fun h' => absurd h h'⟩
        · exact ⟨diff j (fun t => kernel N ρ P m x t) y / (P (m + 1)).eval x, 0,
            by field_simp; ring, fun h' => absurd h h'⟩
      · exact ⟨_, _, rep hρ hP m hnN j x y h, fun _ => ⟨rfl, rfl⟩⟩
    choose A B hAB using key
    exact ⟨A, B, fun x y _ => (hAB x y).1, fun x y h => (hAB x y).2 h⟩
