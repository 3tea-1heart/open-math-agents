import OMAStatements.S_arxiv_1911_03942_c2

namespace OMA.P_arxiv_1911_03942_c2

open OMA.S_arxiv_1911_03942_c2 Polynomial MeasureTheory Nat

/-! ### Hermite polynomials over the reals -/

noncomputable def q : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * q (n + 1) - 2 * ((n : ℝ[X]) + 1) * q n

lemma q_succ (n : ℕ) : q (n + 1) = 2 * X * q n - 2 * (n : ℝ[X]) * q (n - 1) := by
  cases n with
  | zero => simp [q]
  | succ n => simp [q]

lemma der_q (n : ℕ) : derivative (q (n + 1)) = 2 * ((n : ℝ[X]) + 1) * q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [q]
    | 1, _ => simp [q]; ring
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show n + 2 + 1 = (n + 1) + 2 by ring, q]
      simp only [derivative_sub, derivative_mul, derivative_X, h1, h0, derivative_add,
        derivative_natCast, derivative_one, derivative_ofNat]
      have h2 : q (n + 2) = 2 * X * q (n + 1) - 2 * ((n : ℝ[X]) + 1) * q n := by rw [q]
      rw [h2]
      push_cast
      ring

lemma der_q' (n : ℕ) : derivative (q n) = 2 * (n : ℝ[X]) * q (n - 1) := by
  cases n with
  | zero => simp [q]
  | succ n => rw [der_q]; simp

lemma der_he (n : ℕ) : derivative (hermite (n + 1)) = ((n : ℤ[X]) + 1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, ih, derivative_mul,
      hermite_succ n]
    simp
    ring

lemma he_rec (n : ℕ) : hermite (n + 2) = X * hermite (n + 1) - ((n : ℤ[X]) + 1) * hermite n := by
  rw [hermite_succ (n + 1), der_he]

lemma phys_eq (n : ℕ) (x : ℝ) : physHermite n x = (q n).eval x := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [q, physHermite]
    | 1, _ => simp [q, physHermite]; rw [← mul_assoc, h2]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [q]
      simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_natCast, eval_ofNat, ← h1,
        ← h0]
      simp only [physHermite, he_rec, map_sub, map_mul, map_add, map_one, map_natCast, aeval_X,
        pow_succ]
      linear_combination (√2 ^ n * √2 * x * aeval (√2 * x) (hermite (n + 1)) -
        √2 ^ n * ((n : ℝ) + 1) * aeval (√2 * x) (hermite n)) * h2

/-! ### The Gaussian functional -/

lemma integ (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x * Real.exp (-2 * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    refine (hp.add hr).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [add_mul]
  | monomial n a =>
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num) (s := n)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)).const_mul a
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_assoc]

noncomputable def E (p : ℝ[X]) : ℝ := √(2 / Real.pi) * ∫ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2)

lemma E_add (p r : ℝ[X]) : E (p + r) = E p + E r := by
  unfold E
  rw [← mul_add, ← integral_add (integ p) (integ r)]
  simp [add_mul]

lemma E_C (a : ℝ) (p : ℝ[X]) : E (C a * p) = a * E p := by
  unfold E
  have : (fun x : ℝ => (C a * p).eval x * Real.exp (-2 * x ^ 2)) =
      fun x => a * (p.eval x * Real.exp (-2 * x ^ 2)) := by
    ext x; simp [mul_assoc]
  rw [this, integral_const_mul]
  ring

lemma E_zero : E 0 = 0 := by simp [E]

lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, E_add, ih]

lemma E_one : E 1 = 1 := by
  unfold E
  simp only [eval_one, one_mul]
  rw [integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp
  rw [this, Real.sqrt_one]

lemma E_ibp (p : ℝ[X]) : E (derivative p) = E (C 4 * (X * p)) := by
  have key : E (derivative p + C (-4) * (X * p)) = 0 := by
    unfold E
    rw [integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun x : ℝ => p.eval x * Real.exp (-2 * x ^ 2)) ?_ (integ _) (integ p), mul_zero]
    intro x
    have h1 := p.hasDerivAt x
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x ^ 2))
        (Real.exp (-2 * x ^ 2) * (-2 * (2 * x))) x := by
      have := (((hasDerivAt_id x).pow 2).const_mul (-2)).exp
      simpa using this
    convert! h1.mul h2 using 1
    simp
    ring
  rw [E_add, E_C] at key
  rw [E_C]
  linarith

/-! ### Three polynomials -/

noncomputable def T (n m l : ℕ) : ℝ := E (q n * q m * q l)

lemma T_rec (n m l : ℕ) : T (n + 1) m l =
    -(n * T (n - 1) m l) + m * T n (m - 1) l + l * T n m (l - 1) := by
  have h := E_ibp (q n * q m * q l)
  have e1 : derivative (q n * q m * q l) = C (2 * (n : ℝ)) * (q (n - 1) * q m * q l) +
      (C (2 * (m : ℝ)) * (q n * q (m - 1) * q l) + C (2 * (l : ℝ)) * (q n * q m * q (l - 1))) := by
    simp only [derivative_mul, der_q', C_mul, C_ofNat, map_natCast]
    ring
  have e2 : q (n + 1) * q m * q l = C (1 / 2) * (C 4 * (X * (q n * q m * q l))) +
      C (-2 * (n : ℝ)) * (q (n - 1) * q m * q l) := by
    have h3 : (C (1 / 2) * C 4 : ℝ[X]) = 2 := by
      rw [← C_mul]; norm_num; exact map_ofNat C 2
    rw [q_succ, ← mul_assoc (C (1 / 2)), h3]
    simp only [C_mul, C_neg, C_ofNat, map_natCast]
    ring
  rw [e1, E_add, E_add, E_C, E_C, E_C] at h
  unfold T
  rw [e2, E_add, E_C, ← h, E_C]
  ring

lemma T_swap (n m l : ℕ) : T n m l = T m n l := by
  unfold T; congr 1; ring

lemma T_rot (n m l : ℕ) : T n m l = T l m n := by
  unfold T; congr 1; ring

lemma odd_step (z : ℤ) (hz : Odd z) : oddFactorial (z + 2) = (z + 2) * oddFactorial z := by
  obtain ⟨t, rfl⟩ := hz
  rcases le_or_gt 0 t with h | h
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : (2 * (s : ℤ) + 1 + 2) = Int.ofNat (2 * s + 1 + 2) := by simp
    have e2 : (2 * (s : ℤ) + 1) = Int.ofNat (2 * s + 1) := by simp
    rw [e1, e2]
    simp only [oddFactorial, Nat.doubleFactorial_add_two, Int.ofNat_eq_natCast]
    push_cast
    ring
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = -(s : ℤ) - 1 := ⟨(-t - 1).toNat, by omega⟩
    cases s with
    | zero =>
      have e1 : (2 * (-((0 : ℕ) : ℤ) - 1) + 1 + 2) = Int.ofNat 1 := by simp
      have e2 : (2 * (-((0 : ℕ) : ℤ) - 1) + 1) = Int.negSucc 0 := by simp
      rw [e1, e2]
      simp [oddFactorial]
      norm_num
    | succ s =>
      have e1 : (2 * (-((s + 1 : ℕ) : ℤ) - 1) + 1 + 2) = Int.negSucc (2 * s) := by
        rw [Int.negSucc_eq]; push_cast; ring
      have e2 : (2 * (-((s + 1 : ℕ) : ℤ) - 1) + 1) = Int.negSucc (2 * (s + 1)) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [e1, e2]
      simp only [oddFactorial]
      rw [show 2 * s / 2 = s by omega, show 2 * (s + 1) / 2 = s + 1 by omega,
        show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
      have h3 : ((2 * s + 1)‼ : ℝ) = (2 * s + 1) * ((2 * s - 1)‼ : ℝ) := by
        cases s with
        | zero => simp
        | succ s =>
          rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by ring, Nat.doubleFactorial_add_two,
            show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
          push_cast; ring
      have h4 : ((2 * s - 1)‼ : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      have h5 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
      rw [h3]
      push_cast
      field_simp
      ring

lemma odd_ne (z : ℤ) : oddFactorial z ≠ 0 := by
  cases z with
  | ofNat s =>
    simp only [oddFactorial]
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  | negSucc s =>
    simp only [oddFactorial]
    have : ((s - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) this

lemma odd_prod (z : ℤ) (hz : Odd z) (j : ℕ) : oddFactorial (z + 2 * j) =
    oddFactorial z * ∏ i ∈ Finset.range j, ((z : ℝ) + 2 + 2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
      show z + 2 * ((j + 1 : ℕ) : ℤ) = z + 2 * j + 2 by push_cast; ring,
      odd_step _ (hz.add_even (even_two_mul _))]
    push_cast; ring

noncomputable def G (n m l : ℤ) : ℝ :=
  if Even (n + m + l) then
    oddFactorial (n + m - l - 1) * oddFactorial (n - m + l - 1) * oddFactorial (-n + m + l - 1)
  else 0

lemma G_swap (n m l : ℤ) : G n m l = G m n l := by
  unfold G
  rw [show m + n + l = n + m + l by ring, show m + n - l - 1 = n + m - l - 1 by ring,
    show m - n + l - 1 = -n + m + l - 1 by ring, show -m + n + l - 1 = n - m + l - 1 by ring]
  split_ifs <;> ring

lemma G_rot (n m l : ℤ) : G n m l = G l m n := by
  unfold G
  rw [show l + m + n = n + m + l by ring, show l + m - n - 1 = -n + m + l - 1 by ring,
    show l - m + n - 1 = n - m + l - 1 by ring, show -l + m + n - 1 = n + m - l - 1 by ring]
  split_ifs <;> ring

lemma G_rec (n m l : ℤ) : G (n + 1) m l =
    -(n * G (n - 1) m l) + m * G n (m - 1) l + l * G n m (l - 1) := by
  unfold G
  by_cases h : Even (n + 1 + m + l)
  · rw [if_pos h, if_pos (by grind), if_pos (by grind), if_pos (by grind)]
    have ha := odd_step (n + m - l - 2) (by grind)
    have hb := odd_step (n - m + l - 2) (by grind)
    have hc := odd_step (-n + m + l - 2) (by grind)
    rw [show n + 1 + m - l - 1 = n + m - l - 2 + 2 by ring,
      show n + 1 - m + l - 1 = n - m + l - 2 + 2 by ring,
      show -(n + 1) + m + l - 1 = -n + m + l - 2 by ring,
      show n - 1 + m - l - 1 = n + m - l - 2 by ring,
      show n - 1 - m + l - 1 = n - m + l - 2 by ring,
      show -(n - 1) + m + l - 1 = -n + m + l - 2 + 2 by ring,
      show n + (m - 1) - l - 1 = n + m - l - 2 by ring,
      show n - (m - 1) + l - 1 = n - m + l - 2 + 2 by ring,
      show -n + (m - 1) + l - 1 = -n + m + l - 2 by ring,
      show n + m - (l - 1) - 1 = n + m - l - 2 + 2 by ring,
      show n - m + (l - 1) - 1 = n - m + l - 2 by ring,
      show -n + m + (l - 1) - 1 = -n + m + l - 2 by ring, ha, hb, hc]
    push_cast
    ring
  · rw [if_neg h, if_neg (by grind), if_neg (by grind), if_neg (by grind)]
    ring

lemma T_eq (N : ℕ) : ∀ n m l : ℕ, n + m + l = N → T n m l = G n m l := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have step : ∀ n m l : ℕ, n + 1 + m + l = N → T (n + 1) m l = G ((n + 1 : ℕ) : ℤ) m l := by
      intro n m l h
      have h1 : (n : ℝ) * T (n - 1) m l = n * G ((n : ℤ) - 1) m l := by
        cases n with
        | zero => simp
        | succ n => rw [ih (n + m + l) (by omega) _ _ _ (by omega)]; simp
      have h2 : (m : ℝ) * T n (m - 1) l = m * G n ((m : ℤ) - 1) l := by
        cases m with
        | zero => simp
        | succ m => rw [ih (n + m + l) (by omega) _ _ _ (by omega)]; simp
      have h3 : (l : ℝ) * T n m (l - 1) = l * G n m ((l : ℤ) - 1) := by
        cases l with
        | zero => simp
        | succ l => rw [ih (n + m + l) (by omega) _ _ _ (by omega)]; simp
      rw [T_rec, h1, h2, h3]
      have := G_rec n m l
      push_cast at this ⊢
      exact this.symm
    intro n m l h
    match n, m, l with
    | n + 1, m, l => exact step n m l h
    | 0, m + 1, l => rw [T_swap, G_swap]; exact step m 0 l (by omega)
    | 0, 0, l + 1 => rw [T_rot, G_rot]; exact step l 0 0 (by omega)
    | 0, 0, 0 =>
      have : (0 : ℤ) - 1 = Int.negSucc 0 := by simp
      simp [T, q, E_one, G]
      rw [show (-1 : ℤ) = Int.negSucc 0 by simp]
      simp [oddFactorial]

/-! ### Linearisation -/

noncomputable def D (l : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (l - i)

lemma D_succ (l : ℝ) (j : ℕ) : D l (j + 1) = D l j * (l - j) := by
  simp [D, Finset.prod_range_succ]

lemma D_succ' (l : ℝ) (j : ℕ) : D l (j + 1) = l * D (l - 1) j := by
  unfold D
  rw [Finset.prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, sub_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

lemma D_zero (l j : ℕ) (h : l < j) : D l j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

noncomputable def A (l k j : ℕ) : ℝ := 2 ^ j * D l j * k.choose j

lemma lin_prod (k : ℕ) : ∀ l : ℕ, q l * q k =
    ∑ j ∈ Finset.range (k + 1), C (A l k j) * q (l + k - 2 * j) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => intro l; simp [q, A, D]
    | k + 1, ih =>
      intro l
      have r1 : q l * q (k + 1) = q (l + 1) * q k + C (2 * (l : ℝ)) * (q (l - 1) * q k) -
          C (2 * (k : ℝ)) * (q l * q (k - 1)) := by
        rw [q_succ, q_succ]
        simp only [C_mul, C_ofNat, map_natCast]
        ring
      have s1 : q (l + 1) * q k = ∑ j ∈ Finset.range (k + 1),
          C (A (l + 1) k (j + 1)) * q (l + 1 + k - 2 * (j + 1)) + q (l + 1 + k) := by
        rw [ih k (by omega) (l + 1), Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
        have z1 : A (l + 1) k (k + 1) = 0 := by simp [A]
        have z2 : A (l + 1) k 0 = 1 := by simp [A, D]
        rw [z1, z2]
        simp
      have s2 : C (2 * (l : ℝ)) * (q (l - 1) * q k) = ∑ j ∈ Finset.range (k + 1),
          C (2 * l * A (l - 1) k j) * q (l + 1 + k - 2 * (j + 1)) := by
        cases l with
        | zero => simp
        | succ l =>
          rw [ih k (by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show l + 1 - 1 + k - 2 * j = l + 1 + 1 + k - 2 * (j + 1) by omega, C_mul (b := A _ _ _),
            mul_assoc]
      have s3 : C (2 * (k : ℝ)) * (q l * q (k - 1)) = ∑ j ∈ Finset.range (k + 1),
          C (2 * k * A l (k - 1) j) * q (l + 1 + k - 2 * (j + 1)) := by
        cases k with
        | zero => simp
        | succ k =>
          rw [Finset.sum_range_succ]
          have z1 : A l (k + 1 - 1) (k + 1) = 0 := by simp [A]
          rw [z1, ih (k + 1 - 1) (by omega), Finset.mul_sum]
          simp only [mul_zero, C_0, zero_mul, add_zero]
          refine Finset.sum_congr (by simp) fun j _ => ?_
          rw [show l + (k + 1 - 1) - 2 * j = l + 1 + (k + 1) - 2 * (j + 1) by omega,
            C_mul (b := A _ _ _), mul_assoc]
      rw [r1, s1, s2, s3, Finset.sum_range_succ' _ (k + 1)]
      have z2 : A l (k + 1) 0 = 1 := by simp [A, D]
      rw [z2, add_right_comm, add_sub_right_comm, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_mul, ← sub_mul, ← C_add, ← C_sub]
        congr 2
        · have a1 : 2 * (l : ℝ) * A (l - 1) k j = 2 * 2 ^ j * D l (j + 1) * k.choose j := by
            cases l with
            | zero => simp [D_succ']
            | succ l => rw [D_succ']; simp [A]; ring
          have a2 : 2 * (k : ℝ) * A l (k - 1) j =
              2 * 2 ^ j * D l j * ((j + 1) * k.choose (j + 1)) := by
            cases k with
            | zero => simp
            | succ k =>
              have := Nat.add_one_mul_choose_eq k j
              have h' : ((k : ℝ) + 1) * k.choose j = (k + 1).choose (j + 1) * (j + 1) := by
                exact_mod_cast this
              simp only [A, Nat.add_sub_cancel]
              push_cast
              linear_combination 2 * 2 ^ j * D l j * h'
          have a3 : D ((l + 1 : ℕ) : ℝ) (j + 1) = D l (j + 1) + (j + 1) * D l j := by
            rw [D_succ', D_succ]; push_cast
            rw [add_sub_cancel_right]; ring
          rw [a1, a2]
          simp only [A, a3, Nat.choose_succ_succ]
          push_cast
          ring
        · congr 1; omega
      · simp; congr 1; omega

/-! ### The polynomial `P_k` in an arbitrary commutative ring -/

noncomputable def Pg {R : Type*} [CommRing R] (k : ℕ) (n m l : R) : R :=
  (-1) ^ k * ∑ j ∈ Finset.range (k + 1), 2 ^ j * (k.choose j : R) *
    (∏ i ∈ Finset.range j, (l - (i : R)) * (n + m - l - k + 1 + 2 * i)) *
    ∏ i ∈ Finset.range (k - j), (n - m + l - k + 1 + 2 * i) * (-n + m + l - k + 1 + 2 * i)

lemma P_eq (k : ℕ) : P k = Pg k (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := rfl

lemma Pg_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (n m l : R) :
    f (Pg k n m l) = Pg k (f n) (f m) (f l) := by
  have h2 : f 2 = 2 := map_ofNat f 2
  simp [Pg, map_sum, map_prod, h2]

lemma eval_P (k : ℕ) (v : Fin 3 → ℝ) : MvPolynomial.eval v (P k) = Pg k (v 0) (v 1) (v 2) := by
  rw [P_eq, Pg_map]; simp

lemma Pg_swap {R : Type*} [CommRing R] (k : ℕ) (n m l : R) : Pg k n m l = Pg k m n l := by
  unfold Pg
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    ring

/-! ### The integral of four polynomials -/

lemma int_eq (n m l k : ℕ) : hermiteIntegral n m l k = E (q n * q m * (q l * q k)) := by
  unfold hermiteIntegral E
  congr 2
  ext x
  simp only [phys_eq, eval_mul]
  ring

lemma int_sum (n m l k : ℕ) : hermiteIntegral n m l k =
    ∑ j ∈ Finset.range (k + 1), A l k j * T n m (l + k - 2 * j) := by
  rw [int_eq, lin_prod k l, Finset.mul_sum, E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T, ← E_C]
  congr 1; ring

lemma int_term (n m l k j : ℕ) (hj : j ≤ k) :
    A l k j * T n m (l + k - 2 * j) = A l k j * G n m ((l : ℤ) + k - 2 * j) := by
  rcases le_or_gt j l with h | h
  · rw [T_eq _ _ _ _ rfl]
    congr 2
    push_cast [show 2 * j ≤ l + k by omega]
    ring
  · simp [A, D_zero l j h]

lemma formula (n m l k : ℕ) : hermiteIntegral n m l k =
      if Even (n + m + l + k) then
        (-1) ^ k * oddFactorial (n + m - l - k - 1) * oddFactorial (n - m + l - k - 1) *
          oddFactorial (-n + m + l - k - 1) * Pg k (n : ℝ) (m : ℝ) (l : ℝ)
      else 0 := by
  rw [int_sum]
  split_ifs with h
  · have h' : Even ((n : ℤ) + m + l + k) := by exact_mod_cast h
    have sq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    unfold Pg
    rw [show ∀ a b c d s : ℝ, a * b * c * d * (a * s) = (a * a) * (b * c * d * s) by
      intros; ring, sq, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rw [int_term _ _ _ _ _ hj, G, if_pos (by grind)]
    have e1 := odd_prod (n + m - l - k - 1) (by grind) j
    have e2 := odd_prod (n - m + l - k - 1) (by grind) (k - j)
    have e3 := odd_prod (-n + m + l - k - 1) (by grind) (k - j)
    rw [Nat.cast_sub hj] at e2 e3
    rw [show (n : ℤ) + m - (l + k - 2 * j) - 1 = n + m - l - k - 1 + 2 * j by ring,
      show (n : ℤ) - m + (l + k - 2 * j) - 1 = n - m + l - k - 1 + 2 * (k - j) by ring,
      show -(n : ℤ) + m + (l + k - 2 * j) - 1 = -n + m + l - k - 1 + 2 * (k - j) by ring,
      e1, e2, e3, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    unfold A D
    have p1 : ∏ i ∈ Finset.range j, ((((n : ℤ) + m - l - k - 1 : ℤ) : ℝ) + 2 + 2 * i) =
        ∏ i ∈ Finset.range j, ((n : ℝ) + m - l - k + 1 + 2 * i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    have p2 : ∏ i ∈ Finset.range (k - j), ((((n : ℤ) - m + l - k - 1 : ℤ) : ℝ) + 2 + 2 * i) =
        ∏ i ∈ Finset.range (k - j), ((n : ℝ) - m + l - k + 1 + 2 * i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    have p3 : ∏ i ∈ Finset.range (k - j), (((-(n : ℤ) + m + l - k - 1 : ℤ) : ℝ) + 2 + 2 * i) =
        ∏ i ∈ Finset.range (k - j), (-(n : ℝ) + m + l - k + 1 + 2 * i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [p1, p2, p3]
    ring
  · have h' : ¬ Even ((n : ℤ) + m + l + k) := by exact_mod_cast h
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rw [int_term _ _ _ _ _ hj, G, if_neg (by grind), mul_zero]

/-! ### Symmetry -/

lemma Pg_nat (n m l k : ℕ) (h : Even (n + m + l + k)) :
    Pg k (n : ℝ) (m : ℝ) (l : ℝ) = Pg k (n : ℝ) (l : ℝ) (m : ℝ) := by
  have h1 : hermiteIntegral n m l k = hermiteIntegral n l m k := by
    rw [int_eq, int_eq]; congr 1; ring
  rw [formula, formula, if_pos h, if_pos (by grind)] at h1
  rw [show (n : ℤ) + l - m - k - 1 = n - m + l - k - 1 by ring,
    show (n : ℤ) - l + m - k - 1 = n + m - l - k - 1 by ring,
    show -(n : ℤ) + l + m - k - 1 = -n + m + l - k - 1 by ring] at h1
  have hs : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (-1 : ℝ) ^ k * oddFactorial (n + m - l - k - 1) * oddFactorial (n - m + l - k - 1) *
      oddFactorial (-n + m + l - k - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs (odd_ne _)) (odd_ne _)) (odd_ne _)
  apply mul_left_cancel₀ hc
  rw [h1]
  ring

lemma P_swap23 (k : ℕ) : P k =
    Pg k (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) := by
  have hinf : ∀ c : ℕ, (Set.range fun a : ℕ => ((2 * a + c : ℕ) : ℝ)).Infinite := fun c =>
    Set.infinite_range_of_injective fun a b hab => by
      have : 2 * a + c = 2 * b + c := by exact_mod_cast hab
      omega
  refine MvPolynomial.funext_set
    (fun i : Fin 3 => Set.range fun a : ℕ => ((2 * a + (if i = 0 then k else 0) : ℕ) : ℝ))
    (fun i => hinf _) fun x hx => ?_
  obtain ⟨a, ha⟩ := hx 0 trivial
  obtain ⟨b, hb⟩ := hx 1 trivial
  obtain ⟨c, hc⟩ := hx 2 trivial
  rw [eval_P, Pg_map]
  simp only [MvPolynomial.eval_X]
  rw [← ha, ← hb, ← hc]
  exact Pg_nat _ _ _ k (by simp; grind)

lemma Pg_swap' {R : Type*} [CommRing R] [Algebra ℝ R] (k : ℕ) (n m l : R) :
    Pg k n m l = Pg k n l m := by
  have h := congrArg (MvPolynomial.aeval (R := ℝ) ![n, m, l]).toRingHom (P_swap23 k)
  rw [P_eq, Pg_map, Pg_map] at h
  simpa using h

lemma perm_key (k : ℕ) (x : Fin 3 → MvPolynomial (Fin 3) ℝ) (a b c : Fin 3) (h1 : a ≠ b)
    (h2 : a ≠ c) (h3 : b ≠ c) : Pg k (x a) (x b) (x c) = Pg k (x 0) (x 1) (x 2) := by
  have s1 := fun a b c : MvPolynomial (Fin 3) ℝ => Pg_swap k a b c
  have s2 := fun a b c : MvPolynomial (Fin 3) ℝ => Pg_swap' k a b c
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide
  rcases h a b c h1 h2 h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact s2 _ _ _
  · exact s1 _ _ _
  · exact (s2 _ _ _).trans (s1 _ _ _)
  · exact (s1 _ _ _).trans (s2 _ _ _)
  · exact (s1 _ _ _).trans ((s2 _ _ _).trans (s1 _ _ _))

lemma P_symm (k : ℕ) : (P k).IsSymmetric := by
  intro e
  have h := Pg_map (MvPolynomial.rename (R := ℝ) e).toRingHom k (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2)
  rw [← P_eq] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
  rw [h, P_eq]
  exact perm_key k MvPolynomial.X (e 0) (e 1) (e 2) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))

/-! ### The recursion -/

lemma D_choose (l i : ℕ) : D l i = (i ! : ℝ) * l.choose i := by
  have h : ∀ i, D l i = (l.descFactorial i : ℝ) := by
    intro i
    induction i with
    | zero => simp [D]
    | succ i ih =>
      rw [D_succ, ih, Nat.descFactorial_succ]
      rcases le_or_gt i l with h | h
      · push_cast [h]; ring
      · rw [Nat.descFactorial_of_lt h]; simp
  rw [h, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

lemma block (d : ℝ) (M : ℕ) : ∏ a ∈ Finset.range M, ((d - M + 1 + 2 * a) * (-d - M + 1 + 2 * a)) =
    (-1) ^ M * ∏ a ∈ Finset.range M, (d - M + 1 + 2 * a) ^ 2 := by
  have h : ∏ a ∈ Finset.range M, (-d - M + 1 + 2 * (a : ℝ)) =
      (-1) ^ M * ∏ a ∈ Finset.range M, (d - M + 1 + 2 * (a : ℝ)) := by
    rw [← Finset.prod_range_reflect, ← Finset.card_range M, ← Finset.prod_const,
      Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha := Finset.mem_range.1 ha
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Finset.prod_mul_distrib, h, Finset.prod_pow]
  ring

lemma recur (k j : ℕ) (hj : j < k) (m n : ℝ) : Pg k (j : ℝ) m n =
    (∏ i ∈ Finset.range (k - j), (m - n - k + j + 1 + 2 * i) ^ 2) * Pg j (k : ℝ) m n := by
  rw [Pg_swap, Pg_swap', Pg_swap j, Pg_swap' j]
  unfold Pg
  have hsub : Finset.range (j + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    have hb := block (m - n) (k - j)
    rw [Nat.cast_sub hj.le] at hb
    have c1 := D_choose j i
    have c2 := D_choose k i
    unfold D at c1 c2
    have e1 : ∏ a ∈ Finset.range (k - i), ((m - n + j - k + 1 + 2 * (a : ℝ)) *
        (-m + n + j - k + 1 + 2 * a)) = ((-1) ^ (k - j) *
        ∏ a ∈ Finset.range (k - j), (m - n - k + j + 1 + 2 * (a : ℝ)) ^ 2) *
        ∏ a ∈ Finset.range (j - i), ((m - n + k - j + 1 + 2 * (a : ℝ)) *
        (-m + n + k - j + 1 + 2 * a)) := by
      rw [show k - i = (k - j) + (j - i) by omega, Finset.prod_range_add]
      congr 1
      · rw [show ∏ a ∈ Finset.range (k - j), (m - n - k + j + 1 + 2 * (a : ℝ)) ^ 2 =
          ∏ a ∈ Finset.range (k - j), (m - n - (k - j) + 1 + 2 * (a : ℝ)) ^ 2 from
          Finset.prod_congr rfl fun a _ => by ring, ← hb]
        exact Finset.prod_congr rfl fun a _ => by ring
      · refine Finset.prod_congr rfl fun a _ => ?_
        push_cast [hj.le]; ring
    have e2 : ∏ a ∈ Finset.range i, (m + n - (j : ℝ) - k + 1 + 2 * (a : ℝ)) =
        ∏ a ∈ Finset.range i, (m + n - (k : ℝ) - j + 1 + 2 * (a : ℝ)) :=
      Finset.prod_congr rfl fun a _ => by ring
    have e3 : (-1 : ℝ) ^ k * (-1) ^ (k - j) = (-1) ^ j := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [show j + t + 1 - j = t + 1 by omega, show j + t + 1 = j + (t + 1) by ring, pow_add,
        mul_assoc, ← mul_pow]
      simp
    rw [e1, Finset.prod_mul_distrib, Finset.prod_mul_distrib (s := Finset.range i), c1, c2, e2,
      ← e3]
    ring
  · intro i hi hi'
    have hi' : j < i := by simpa [Nat.lt_succ_iff] using hi'
    have : ∏ a ∈ Finset.range i, (((j : ℝ) - (a : ℝ)) * (m + n - j - k + 1 + 2 * a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hi') (by simp)
    rw [this]; ring

/-! ### The degree -/

noncomputable abbrev L1 : Submodule ℝ (MvPolynomial (Fin 3) ℝ) := MvPolynomial.restrictTotalDegree (Fin 3) ℝ 1

lemma L1_X (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ∈ L1 :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)

lemma deg_nat (a : ℕ) : (a : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
  rw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.totalDegree_C]

lemma L1_nat (a : ℕ) : (a : MvPolynomial (Fin 3) ℝ) ∈ L1 :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by rw [deg_nat]; omega)

lemma L1_shift (p : MvPolynomial (Fin 3) ℝ) (hp : p ∈ L1) (k i : ℕ) :
    p - (k : MvPolynomial (Fin 3) ℝ) + 1 + 2 * (i : MvPolynomial (Fin 3) ℝ) ∈ L1 := by
  have h : p - (k : MvPolynomial (Fin 3) ℝ) + 1 + 2 * (i : MvPolynomial (Fin 3) ℝ) =
      p - (k : MvPolynomial (Fin 3) ℝ) + ((1 + 2 * i : ℕ) : MvPolynomial (Fin 3) ℝ) := by
    push_cast; ring
  rw [h]
  exact add_mem (sub_mem hp (L1_nat k)) (L1_nat _)

lemma L1_mul (p r : MvPolynomial (Fin 3) ℝ) (hp : p ∈ L1) (hr : r ∈ L1) :
    (p * r).totalDegree ≤ 2 := by
  have h1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp
  have h2 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hr
  exact (MvPolynomial.totalDegree_mul p r).trans (Nat.add_le_add h1 h2)

lemma deg_prod (M : ℕ) (f : ℕ → MvPolynomial (Fin 3) ℝ) (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (∏ i ∈ Finset.range M, f i).totalDegree ≤ 2 * M := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
  simp [mul_comm]

lemma deg_le (k : ℕ) : (P k).totalDegree ≤ 2 * k := by
  rw [P_eq]
  unfold Pg
  have hs : ((-1 : MvPolynomial (Fin 3) ℝ) ^ k).totalDegree = 0 := by
    rw [show (-1 : MvPolynomial (Fin 3) ℝ) ^ k = MvPolynomial.C ((-1) ^ k) by simp,
      MvPolynomial.totalDegree_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [hs, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  have hj : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have b4 : (2 ^ j * (k.choose j : MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 0 := by
    have := deg_nat (2 ^ j * k.choose j)
    push_cast at this
    exact this.le
  refine (MvPolynomial.totalDegree_mul _ _).trans (le_trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add b4 (deg_prod j _ fun i => ?_)))
    (deg_prod (k - j) _ fun i => ?_)) (by omega : 0 + 2 * j + 2 * (k - j) ≤ 2 * k))
  · exact L1_mul _ _ (sub_mem (L1_X 2) (L1_nat i))
      (L1_shift _ (sub_mem (add_mem (L1_X 0) (L1_X 1)) (L1_X 2)) k i)
  · exact L1_mul _ _ (L1_shift _ (add_mem (sub_mem (L1_X 0) (L1_X 1)) (L1_X 2)) k i)
      (L1_shift _ (add_mem (add_mem (neg_mem (L1_X 0)) (L1_X 1)) (L1_X 2)) k i)

lemma deg_ge (k : ℕ) : 2 * k ≤ (P k).totalDegree := by
  have h := MvPolynomial.aeval_natDegree_le (P k) le_rfl ![(X : ℝ[X]), 0, 0] (n := 1)
    (by intro i; fin_cases i <;> simp)
  have e : MvPolynomial.aeval ![(X : ℝ[X]), 0, 0] (P k) = (-1) ^ k *
      ∏ i ∈ Finset.range k, ((X + C (-(k : ℝ) + 1 + 2 * i)) * (-X + C (-(k : ℝ) + 1 + 2 * i))) := by
    have h := Pg_map (MvPolynomial.aeval (R := ℝ) ![(X : ℝ[X]), 0, 0]).toRingHom k
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    rw [← P_eq] at h
    have h' : MvPolynomial.aeval ![(X : ℝ[X]), 0, 0] (P k) = Pg k X 0 0 := by simpa using h
    rw [h']
    unfold Pg
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Finset.range_zero,
        Finset.prod_empty, one_mul, Nat.sub_zero]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [C_add, C_neg, C_mul, map_natCast, C_1, C_ofNat]
      ring
    · intro j _
      rw [Finset.prod_range_succ']
      simp
  have hf : ∀ c : ℝ, ((X + C c) * (-X + C c)).natDegree = 2 := by
    intro c
    rw [show (X + C c) * (-X + C c) = -((X + C c) * (X - C c)) by ring, natDegree_neg,
      (monic_X_add_C c).natDegree_mul (monic_X_sub_C c), natDegree_X_add_C, natDegree_X_sub_C]
  rw [e, show ((-1 : ℝ[X]) ^ k) = C ((-1) ^ k) by simp,
    natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_prod] at h
  · simp only [hf] at h
    simp at h
    omega
  · intro i _ h0
    have := hf (-(k : ℝ) + 1 + 2 * i)
    rw [h0] at this
    simp at this

end OMA.P_arxiv_1911_03942_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03942_c2.main := by
  open OMA.P_arxiv_1911_03942_c2 in
  refine ⟨fun n m l k => ?_, ?_, fun k => ⟨P_symm k, le_antisymm (deg_le k) (deg_ge k)⟩, ?_⟩
  · rw [formula, eval_P]; rfl
  · rw [P_eq]; simp [Pg]
  · intro k j hj m n
    rw [eval_P, eval_P]
    exact recur k j hj m n
