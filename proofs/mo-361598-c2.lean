import OMAStatements.S_mo_361598_c2
open Polynomial
namespace OMA.P_mo_361598_c2

/-! ### q-numbers over the integers -/

noncomputable def qn (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

lemma qn_one : qn 1 = 1 := by simp [qn]
lemma qn_zero : qn 0 = 0 := by simp [qn]

lemma qn_monic {n : ℕ} (h : 1 ≤ n) : (qn n).Monic := by
  exact Polynomial.monic_geom_sum_X (by omega)

lemma qn_add (a b : ℕ) : qn (a + b) = qn a + X ^ a * qn b := by
  simp only [qn, Finset.sum_range_add, Finset.mul_sum, pow_add]

lemma qn_dvd_mul (m k : ℕ) : qn m ∣ qn (m * k) := by
  induction k with
  | zero => simp [qn_zero]
  | succ k ih =>
    rw [Nat.mul_succ, qn_add]
    exact dvd_add ih (Dvd.intro_left _ rfl)

lemma qn_dvd {m n : ℕ} (h : m ∣ n) : qn m ∣ qn n := by
  obtain ⟨k, rfl⟩ := h
  exact qn_dvd_mul m k

lemma qn_geom (n : ℕ) : (1 - X) * qn n = 1 - X ^ n := by
  have := mul_geom_sum (X : ℤ[X]) n
  unfold qn
  linear_combination -this

lemma dvd_qn_gcd (φ : ℤ[X] →+* ℚ[X]) (h : ℚ[X]) (m n : ℕ) :
    h ∣ φ (qn m) → h ∣ φ (qn n) → h ∣ φ (qn (Nat.gcd m n)) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h2; simpa using h2
  | H1 m n hm ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    refine ih ?_ h1
    have e : qn n = qn (n % m) + X ^ (n % m) * qn (m * (n / m)) := by
      rw [← qn_add, Nat.mod_add_div]
    have e2 : φ (qn (n % m)) = φ (qn n) - φ (X ^ (n % m)) * φ (qn (m * (n / m))) := by
      rw [e, map_add, map_mul]; ring
    rw [e2]
    exact dvd_sub h2 (Dvd.dvd.mul_left (h1.trans (map_dvd φ (qn_dvd_mul _ _))) _)

noncomputable def U (n : ℕ) : ℤ[X] := ∏ j ∈ Finset.range n, qn (Nat.gcd (j + 1) n)

lemma U_monic (n : ℕ) : (U n).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro j _
  exact qn_monic (Nat.gcd_pos_of_pos_left _ (by omega))

lemma U_pow (d m : ℕ) : U m ^ d = ∏ j ∈ Finset.range (m * d), qn (Nat.gcd (j + 1) m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, Nat.mul_succ, Finset.prod_range_add]
    congr 1
    unfold U
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [add_assoc, Nat.gcd_mul_left_add_left]

lemma U_pow_dvd (d m : ℕ) : U m ^ d ∣ U (m * d) := by
  rw [U_pow]
  unfold U
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => qn_dvd ?_
  exact Nat.gcd_dvd_gcd_mul_right_right _ _ _

lemma qn_dvd_U {n : ℕ} (h : 1 ≤ n) : qn n ∣ U n := by
  have := Finset.dvd_prod_of_mem (fun j => qn (Nat.gcd (j + 1) n))
    (Finset.mem_range.2 (show n - 1 < n by omega))
  simpa [U, Nat.sub_add_cancel h] using this

/-! ### the abstract recursion -/

section abstract
variable {K : Type*} [Field K] [CharZero K]
open PowerSeries

/-- logarithmic derivative of `1 + a X^k` -/
noncomputable def ell (a : ℕ → K) (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun m => if k ∣ m ∧ m ≠ 0 then (-1) ^ (m / k - 1) * (k : K) * a k ^ (m / k) else 0

noncomputable def fac (a : ℕ → K) (k : ℕ) : PowerSeries K :=
  1 + PowerSeries.C (a k) * PowerSeries.X ^ k

noncomputable def PP (a : ℕ → K) (N : ℕ) : PowerSeries K := ∏ k ∈ Finset.Icc 1 N, fac a k

noncomputable def D (f : PowerSeries K) : PowerSeries K := PowerSeries.X * PowerSeries.derivative K f

lemma coeff_D (f : PowerSeries K) (m : ℕ) : PowerSeries.coeff m (D f) = m * PowerSeries.coeff m f := by
  unfold D
  cases m with
  | zero => simp
  | succ m =>
    rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_derivative]
    push_cast; ring

lemma D_mul (f g : PowerSeries K) : D (f * g) = D f * g + f * D g := by
  unfold D
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]; ring

lemma D_fac (a : ℕ → K) {k : ℕ} (hk : 1 ≤ k) : D (fac a k) = ell a k * fac a k := by
  ext m
  rw [coeff_D]
  unfold fac
  rw [mul_add, mul_one, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  unfold ell
  simp only [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases hkm : k ∣ m
  · obtain ⟨t, rfl⟩ := hkm
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | h'
      · simp at hm
      · exact h'
    have e1 : k * t / k = t := Nat.mul_div_cancel_left t hk
    have e2 : k * t - k = k * (t - 1) := by rw [Nat.mul_sub, mul_one]
    have e3 : k * (t - 1) / k = t - 1 := Nat.mul_div_cancel_left _ hk
    have e4 : k ≤ k * t := Nat.le_mul_of_pos_right _ ht
    rw [e2, e1, e3]
    rcases Nat.lt_or_ge 1 t with h1 | h1
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      have h5 : k * (s + 2) ≠ k := by nlinarith
      have h6 : k * (s + 2) ≠ 0 := by positivity
      have h7 : k * (s + 2 - 1) ≠ 0 := by
        have : s + 2 - 1 ≠ 0 := by omega
        positivity
      have h8 : s + 2 - 1 = s + 1 := by omega
      simp only [h8] at h7 ⊢
      simp [h5, h6, h7, e4]
      ring
    · obtain rfl : t = 1 := by omega
      have : k ≠ 0 := by omega
      simp [this]
  · have h1 : m ≠ k := by rintro rfl; exact hkm dvd_rfl
    have h2 : ¬ (k ≤ m ∧ k ∣ m - k) := fun h => hkm ((Nat.dvd_sub_iff_left h.1 dvd_rfl).1 h.2)
    have h3 : m ≠ 0 := by omega
    by_cases h4 : k ≤ m
    · have h5 : ¬ k ∣ m - k := fun h => h2 ⟨h4, h⟩
      simp [hkm, h1, h3, h5]
    · simp [hkm, h1, h3, h4]

lemma D_PP (a : ℕ → K) (N : ℕ) : D (PP a N) = (∑ k ∈ Finset.Icc 1 N, ell a k) * PP a N := by
  induction N with
  | zero => simp [PP, D]
  | succ N ih =>
    have e : PP a (N + 1) = PP a N * fac a (N + 1) := by
      unfold PP; rw [Finset.prod_Icc_succ_top (by omega)]
    rw [e, D_mul, ih, D_fac a (by omega), Finset.sum_Icc_succ_top (by omega)]
    ring

/-- The sum of the source over divisors. -/
noncomputable def LL (a : ℕ → K) (n : ℕ) : K :=
  ∑ d ∈ n.divisors, (-1) ^ (d - 1) * ((n / d : ℕ) : K) * a (n / d) ^ d

lemma LL_eq (a : ℕ → K) (n : ℕ) :
    LL a n = ∑ k ∈ n.divisors, (-1) ^ (n / k - 1) * (k : K) * a k ^ (n / k) := by
  unfold LL
  rw [← Nat.sum_div_divisors n (fun k => (-1) ^ (n / k - 1) * (k : K) * a k ^ (n / k))]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)]

lemma coeff_sum_ell (a : ℕ → K) (N m : ℕ) (hm : 1 ≤ m) (h : m ≤ N) :
    PowerSeries.coeff m (∑ k ∈ Finset.Icc 1 N, ell a k) = LL a m := by
  rw [LL_eq, map_sum]
  simp only [ell, PowerSeries.coeff_mk]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hm, (Nat.le_of_dvd hm h1).trans h⟩, h1, h2⟩

lemma coeff_sum_ell_zero (a : ℕ → K) (N : ℕ) :
    PowerSeries.coeff 0 (∑ k ∈ Finset.Icc 1 N, ell a k) = 0 := by
  rw [map_sum]; simp [ell]

lemma coeff_PP_zero (a : ℕ → K) (N : ℕ) : PowerSeries.coeff 0 (PP a N) = 1 := by
  unfold PP
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun k hk => ?_
  have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
  simp [fac, this]

lemma coeff_PP_mem (R : Subring K) (a : ℕ → K) (N : ℕ) (h : ∀ k, 1 ≤ k → k ≤ N → a k ∈ R) :
    ∀ m, PowerSeries.coeff m (PP a N) ∈ R := by
  induction N with
  | zero =>
    intro m
    simp only [PP, Finset.prod_empty, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      PowerSeries.coeff_one]
    split_ifs
    exacts [R.one_mem, R.zero_mem]
  | succ N ih =>
    intro m
    have e : PP a (N + 1) = PP a N * fac a (N + 1) := by
      unfold PP; rw [Finset.prod_Icc_succ_top (by omega)]
    have ih' := ih fun k h1 h2 => h k h1 (by omega)
    rw [e, fac, mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow']
    refine R.add_mem (ih' m) (R.mul_mem (h _ (by omega) le_rfl) ?_)
    split_ifs
    exacts [ih' _, R.zero_mem]

theorem abstract_mem (R : Subring K) (a c : ℕ → K) (hc0 : c 0 = 1)
    (hc : ∀ m : ℕ, 1 ≤ m → (m : K) * c m = ∑ j ∈ Finset.range m, LL a (j + 1) * c (m - 1 - j))
    (hR : ∀ m, c m ∈ R) : ∀ n, 1 ≤ n → a n ∈ R := by
  -- coefficients of the finite products
  have key : ∀ N m : ℕ, 1 ≤ m → (m : K) * PowerSeries.coeff m (PP a N) =
      ∑ j ∈ Finset.range m, PowerSeries.coeff (j + 1) (∑ k ∈ Finset.Icc 1 N, ell a k)
        * PowerSeries.coeff (m - 1 - j) (PP a N) := by
    intro N m hm
    obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [← coeff_D, D_PP, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', coeff_sum_ell_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : m + 1 - (j + 1) = m + 1 - 1 - j := by omega
    rw [this]
  have agree : ∀ N m, m ≤ N → PowerSeries.coeff m (PP a N) = c m := by
    intro N m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · rw [coeff_PP_zero, hc0]
      have hm0 : (m : K) ≠ 0 := by exact_mod_cast h0.ne'
      apply mul_left_cancel₀ hm0
      rw [key N m h0, hc m h0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [coeff_sum_ell a N _ (by omega) (by omega), ih _ (by omega) (by omega)]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have h1 : PowerSeries.coeff (N + 1) (PP a (N + 1)) = PowerSeries.coeff (N + 1) (PP a N) + a (N + 1) := by
      have e : PP a (N + 1) = PP a N * fac a (N + 1) := by
        unfold PP; rw [Finset.prod_Icc_succ_top (by omega)]
      rw [e, fac, mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow']
      simp [-PowerSeries.coeff_zero_eq_constantCoeff, coeff_PP_zero]
    have h2 := agree (N + 1) (N + 1) le_rfl
    have h3 : a (N + 1) = c (N + 1) - PowerSeries.coeff (N + 1) (PP a N) := by
      rw [← h2, h1]; ring
    rw [h3]
    exact R.sub_mem (hR _) (coeff_PP_mem R a N (fun k h1 h2 => ih k (by omega) h1) _)

/-- the exponential identity, `b n` plays the role of `[n]` -/
theorem exp_identity (q : K) (b : ℕ → K) (hb0 : ∀ n, 1 ≤ n → b n ≠ 0)
    (hbq : ∀ n, q ^ n = 1 - (1 - q) * b n) (hbadd : ∀ i j, b (i + j) = b i + q ^ i * b j) :
    ∀ m : ℕ, 1 ≤ m → (m : K) * (∏ i ∈ Finset.range m, b (i + 1))⁻¹ =
      ∑ j ∈ Finset.range m, ((1 - q) ^ j / b (j + 1)) * (∏ i ∈ Finset.range (m - 1 - j), b (i + 1))⁻¹ := by
  set F : ℕ → K := fun m => (∏ i ∈ Finset.range m, b (i + 1))⁻¹ with hF
  have hFs : ∀ m, F m = b (m + 1) * F (m + 1) := by
    intro m
    simp only [hF, Finset.prod_range_succ, mul_inv]
    have := hb0 (m + 1) (by omega)
    field_simp
  -- telescoping
  have tel : ∀ m, ∑ j ∈ Finset.range (m + 1), (1 - q) ^ j * q ^ (m - j) * F (m - j) = F m := by
    intro m
    rw [← Finset.sum_range_reflect]
    have : ∀ t, t ≤ m → ∑ i ∈ Finset.range (t + 1), (1 - q) ^ (m - i) * q ^ i * F i
        = (1 - q) ^ (m - t) * F t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Finset.sum_range_succ, ih (by omega), hFs t, hbq (t + 1)]
        have : m - t = m - (t + 1) + 1 := by omega
        rw [this, pow_succ]; ring
    have h := this m le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : m + 1 - 1 - i = m - i := by omega
    have e2 : m - (m - i) = i := by omega
    rw [e1, e2]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  clear hm
  have simp1 : ∀ j, m + 1 - 1 - j = m - j := fun j => by omega
  simp only [simp1]
  change ((m + 1 : ℕ) : K) * F (m + 1) = ∑ j ∈ Finset.range (m + 1), ((1 - q) ^ j / b (j + 1)) * F (m - j)
  induction m with
  | zero => 
    have h1 := hb0 1 le_rfl
    simp [hF]
  | succ m ih =>
    have hne := hb0 (m + 2) (by omega)
    apply mul_left_cancel₀ hne
    have ih := ih (fun j => by omega)
    have e : ∀ j ∈ Finset.range (m + 2), b (m + 2) * (((1 - q) ^ j / b (j + 1)) * F (m + 1 - j)) =
        (if j < m + 1 then ((1 - q) ^ j / b (j + 1)) * F (m - j) else 0)
          + (1 - q) ^ j * q ^ (m + 1 - j) * F (m + 1 - j) := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have hbj := hb0 (j + 1) (by omega)
      have e1 : m + 2 = (m + 1 - j) + (j + 1) := by omega
      have e2 : b (m + 2) = b (m + 1 - j) + q ^ (m + 1 - j) * b (j + 1) := by
        rw [← hbadd]; congr 1
      rw [e2]
      split_ifs with h
      · have e3 : m + 1 - j = m - j + 1 := by omega
        rw [hFs (m - j), e3]
        field_simp
      · have e3 : m + 1 - j = 0 := by omega
        have hb00 : b 0 = 0 := by
          have := hbadd 0 0
          simpa using this
        rw [e3, hb00]
        field_simp
        ring
    rw [Finset.mul_sum, Finset.sum_congr rfl e, Finset.sum_add_distrib, tel (m + 1),
      Finset.sum_range_succ, if_neg (by omega), add_zero,
      Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.1 hj)), ← ih, hFs (m + 1)]
    push_cast; ring

end abstract
/-! ### the source's functions -/

open OMA.S_mo_361598_c2

noncomputable abbrev φ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
noncomputable abbrev ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)

lemma ι_inj : Function.Injective ι := RatFunc.algebraMap_injective ℚ
lemma φ_inj : Function.Injective φ :=
  Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))

lemma br_eq (n : ℕ) : br n = φ (qn n) := by
  simp [br, qn, φ]

lemma polyGcd_eq (j n : ℕ) (hj : 1 ≤ j) : polyGcd (br j) (br n) = φ (qn (Nat.gcd j n)) := by
  classical
  have hm : (φ (qn (Nat.gcd j n))).Monic := (qn_monic (Nat.gcd_pos_of_pos_left _ hj)).map _
  unfold polyGcd
  rw [br_eq, br_eq, ← hm.normalize_eq_self]
  apply normalize_eq_normalize
  · exact dvd_qn_gcd φ _ j n (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  · exact EuclideanDomain.dvd_gcd (map_dvd φ (qn_dvd (Nat.gcd_dvd_left _ _)))
      (map_dvd φ (qn_dvd (Nat.gcd_dvd_right _ _)))

lemma u_eq (n : ℕ) : u n = φ (U n) := by
  unfold u U
  rw [map_prod, Finset.prod_congr rfl
    (fun j hj => polyGcd_eq j n (Finset.mem_Icc.1 hj).1), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by simp) fun j _ => by rw [add_comm]

noncomputable def b (n : ℕ) : RatFunc ℚ := ι (φ (qn n))
noncomputable def v (n : ℕ) : RatFunc ℚ := ι (φ (U n))

lemma image_ne_zero {p : ℤ[X]} (h : p.Monic) : ι (φ p) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ ι_inj, map_eq_zero_iff _ φ_inj]
  exact h.ne_zero

lemma b_ne {n : ℕ} (h : 1 ≤ n) : b n ≠ 0 := image_ne_zero (qn_monic h)
lemma v_ne (n : ℕ) : v n ≠ 0 := image_ne_zero (U_monic n)

lemma X_eq : (RatFunc.X : RatFunc ℚ) = ι (φ X) := by simp [φ, ι]

lemma r_rec (n : ℕ) (hn : 1 ≤ n) : r n = ∑ d ∈ n.divisors with 1 < d,
      (-1) ^ d * (v n / ((d : RatFunc ℚ) * v (n / d) ^ d)) * r (n / d) ^ d
    + (1 - RatFunc.X) ^ (n - 1) * v n / ((n : RatFunc ℚ) * b n) := by
  have hu : ∀ m, ((u m : ℚ[X]) : RatFunc ℚ) = v m := fun m => by rw [u_eq]; rfl
  have hb : ∀ m, ((br m : ℚ[X]) : RatFunc ℚ) = b m := fun m => by rw [br_eq]; rfl
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [r, if_neg (by omega)]
    simp only [hu, hb]
    congr 1
    exact Finset.sum_attach ({d ∈ n.divisors | 1 < d}) (fun d =>
      (-1) ^ d * (v n / ((d : RatFunc ℚ) * v (n / d) ^ d)) * r (n / d) ^ d)
  · obtain rfl : n = 1 := by omega
    rw [r, if_pos rfl]
    have : ({d ∈ Nat.divisors 1 | 1 < d}) = (∅ : Finset ℕ) := by decide
    rw [this]
    simp [v, b, U, qn_one]

lemma LL_r (n : ℕ) (hn : 1 ≤ n) :
    LL (fun k => r k / v k) n = (1 - RatFunc.X) ^ (n - 1) / b n := by
  have hs : n.divisors = insert 1 ({d ∈ n.divisors | 1 < d}) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨h1, h2⟩
      have := Nat.pos_of_dvd_of_pos h1 hn
      rcases Nat.lt_or_ge 1 d with h | h
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
      · left; omega
    · rintro (rfl | h)
      · exact ⟨one_dvd _, by omega⟩
      · exact h.1
  have hn0 : (n : RatFunc ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hv := v_ne n
  have hb := b_ne hn
  unfold LL
  rw [hs, Finset.sum_insert (by simp)]
  simp only [Nat.div_one, pow_one, Nat.sub_self, pow_zero, one_mul]
  have e : ∑ d ∈ n.divisors with 1 < d,
      (-1 : RatFunc ℚ) ^ (d - 1) * ((n / d : ℕ) : RatFunc ℚ) * (r (n / d) / v (n / d)) ^ d
      = - ((n : RatFunc ℚ) / v n) * ∑ d ∈ n.divisors with 1 < d,
      (-1) ^ d * (v n / ((d : RatFunc ℚ) * v (n / d) ^ d)) * r (n / d) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    have hd0 : ((t + 1 : ℕ) : RatFunc ℚ) ≠ 0 := by exact_mod_cast (show t + 1 ≠ 0 by omega)
    have hw := v_ne (n / (t + 1))
    rw [Nat.cast_div hd.1.1 hd0, Nat.add_sub_cancel, div_pow, pow_succ (-1 : RatFunc ℚ) t]
    field_simp
  rw [e, r_rec n hn]
  field_simp
  ring

/-- `r n` lies in `ℚ[q]` -/
lemma r_poly (n : ℕ) (hn : 1 ≤ n) : ∃ P : ℚ[X], r n = ι P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [r_rec n hn]
    have hmem : ∀ x : RatFunc ℚ, (∃ P : ℚ[X], x = ι P) ↔ x ∈ ι.range := fun x => by
      simp [RingHom.mem_range, eq_comm]
    rw [hmem]
    have hc : ∀ m : ℕ, ((m : RatFunc ℚ))⁻¹ ∈ ι.range := fun m =>
      ⟨Polynomial.C ((m : ℚ)⁻¹), by simp [ι]⟩
    refine Subring.add_mem _ (Subring.sum_mem _ fun d hd => ?_) ?_
    · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hm : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) (by omega)
      have h1 := (hmem _).1 (ih (n / d) (Nat.div_lt_self hn hd.2) hm)
      obtain ⟨w, hw⟩ := U_pow_dvd d (n / d)
      rw [Nat.div_mul_cancel hd.1.1] at hw
      have h2 : v n = v (n / d) ^ d * ι (φ w) := by
        unfold v; rw [hw]; simp only [map_mul, map_pow]
      have hv := v_ne (n / d)
      have h3 : v n / ((d : RatFunc ℚ) * v (n / d) ^ d) = (d : RatFunc ℚ)⁻¹ * ι (φ w) := by
        rw [h2]; field_simp
      rw [h3]
      exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
        (Subring.mul_mem _ (hc d) (RingHom.mem_range_self _ _))) (Subring.pow_mem _ h1 _)
    · obtain ⟨w, hw⟩ := qn_dvd_U hn
      have h2 : v n = b n * ι (φ w) := by
        unfold v b; rw [hw]; simp only [map_mul]
      have hb := b_ne hn
      have h3 : (1 - RatFunc.X) ^ (n - 1) * v n / ((n : RatFunc ℚ) * b n)
          = (1 - RatFunc.X) ^ (n - 1) * ((n : RatFunc ℚ)⁻¹ * ι (φ w)) := by
        rw [h2]; field_simp
      rw [h3]
      exact Subring.mul_mem _ (Subring.pow_mem _ (Subring.sub_mem _ (Subring.one_mem _) (RingHom.mem_range.2 ⟨_, X_eq.symm⟩)) _)
        (Subring.mul_mem _ (hc n) (RingHom.mem_range_self _ _))

/-- elements of `ℚ(q)` with a monic integral denominator -/
noncomputable def RR : Subring (RatFunc ℚ) where
  carrier := {x | ∃ M P : ℤ[X], M.Monic ∧ ι (φ M) * x = ι (φ P)}
  mul_mem' := by
    rintro x y ⟨M, P, hM, h⟩ ⟨N, Q, hN, h'⟩
    refine ⟨M * N, P * Q, hM.mul hN, ?_⟩
    simp only [map_mul]; rw [← h, ← h']; ring
  one_mem' := ⟨1, 1, monic_one, by simp⟩
  add_mem' := by
    rintro x y ⟨M, P, hM, h⟩ ⟨N, Q, hN, h'⟩
    refine ⟨M * N, P * N + M * Q, hM.mul hN, ?_⟩
    simp only [map_mul, map_add]; rw [← h, ← h']; ring
  zero_mem' := ⟨1, 0, monic_one, by simp⟩
  neg_mem' := by
    rintro x ⟨M, P, hM, h⟩
    refine ⟨M, -P, hM, ?_⟩
    rw [map_neg, map_neg, ← h]; ring

lemma a_mem (n : ℕ) (hn : 1 ≤ n) : r n / v n ∈ RR := by
  refine abstract_mem RR (fun k => r k / v k) (fun m => (∏ i ∈ Finset.range m, b (i + 1))⁻¹)
    (by simp) ?_ ?_ n hn
  · intro m hm
    have hq : ∀ n, (RatFunc.X : RatFunc ℚ) ^ n = 1 - (1 - RatFunc.X) * b n := by
      intro n
      have := congrArg (fun p => ι (φ p)) (qn_geom n)
      simp only [map_mul, map_sub, map_one, map_pow] at this
      rw [← X_eq] at this
      unfold b
      rw [this]; ring
    have hadd : ∀ i j, b (i + j) = b i + (RatFunc.X : RatFunc ℚ) ^ i * b j := by
      intro i j
      unfold b
      rw [qn_add, X_eq]
      simp only [map_mul, map_add, map_pow]
    rw [exp_identity RatFunc.X b (fun n h => b_ne h) hq hadd m hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LL_r (j + 1) (by omega), Nat.add_sub_cancel]
  · intro m
    have hM : (∏ i ∈ Finset.range m, qn (i + 1)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => qn_monic (by omega)
    refine ⟨_, 1, hM, ?_⟩
    have h0 := image_ne_zero hM
    have e : ∏ i ∈ Finset.range m, b (i + 1) = ι (φ (∏ i ∈ Finset.range m, qn (i + 1))) := by
      simp only [map_prod]; rfl
    rw [e, mul_inv_cancel₀ h0]; simp

end OMA.P_mo_361598_c2

open OMA.P_mo_361598_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_361598_c2.main := by
  intro n hn
  obtain ⟨P, hP⟩ := r_poly n hn
  obtain ⟨M, Q, hM, h⟩ := a_mem n hn
  have hv := v_ne n
  have h1 : ι (φ M * P) = ι (φ (Q * U n)) := by
    rw [map_mul, ← hP, map_mul, map_mul, ← h]
    change _ = _ * v n
    field_simp
  have h2 := ι_inj h1
  have h3 : M ∣ Q * U n := by
    have : φ M ∣ φ (Q * U n) := ⟨P, h2.symm⟩
    exact (Polynomial.map_dvd_map _ (RingHom.injective_int (Int.castRingHom ℚ)) hM).1 this
  obtain ⟨T, hT⟩ := h3
  refine ⟨T, ?_⟩
  have h4 : P = φ T := by
    rw [hT, map_mul] at h2
    exact mul_left_cancel₀ (hM.map _).ne_zero h2
  rw [hP, h4]
  rfl
