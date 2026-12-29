import OMAStatements.S_mo_152261_c2
namespace OMA.P_mo_152261_c2
open Filter Topology OMA.S_mo_152261_c2

lemma log1 {x : ℝ} (h1 : x ≤ 1/2) : -x - 2*x^2 ≤ Real.log (1-x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1-x by linarith)
  have : (1-x)⁻¹ ≤ 1 + x + 2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  linarith

lemma log2 {x : ℝ} (h1 : x ≤ 1/2) : Real.log (1-x) ≤ -x := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1-x by linarith)
  linarith

noncomputable def M (n : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p

lemma log_fact (n : ℕ) : Real.log (n.factorial : ℝ) =
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
  · rw [Nat.support_factorization]
    refine (Finset.sum_subset (s₂ := (Finset.Icc 1 n).filter Nat.Prime) ?_ ?_).trans ?_
    · intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have h2 := (h.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp)
      simp [h, h2, h.one_lt.le]
    · intro p _ hp
      have : n.factorial.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.1 hp
      simp [this]
    · refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      rw [Real.log_pow]
  · intro p hp
    have h := Nat.prime_of_mem_primeFactors (by simpa using hp)
    exact_mod_cast (pow_pos h.pos _).ne'

lemma M_upper (n : ℕ) (hn : 1 ≤ n) : M n ≤ Real.log n + Real.log 4 := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le_pow n)
  have h2 := Chebyshev.theta_le_log4_mul_x h0.le
  have h3 : Chebyshev.theta n = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta, Nat.floor_natCast]; rfl
  have h4 : n * M n - Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [log_fact, h3, M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.2.pos
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have : (n:ℝ)/p - 1 ≤ (n.factorial.factorization p : ℝ) := by
      have a : n / p ≤ n.factorial.factorization p := by
        have := (hp.2.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n) (k := n/p)).1 ?_
        · exact this
        · have h5 : (p * (n/p)).factorial ∣ n.factorial :=
            Nat.factorial_dvd_factorial (Nat.mul_div_le n p)
          refine dvd_trans ?_ h5
          generalize n/p = k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]
            have h6 : p ∣ (p*(k+1)).descFactorial p := by
              refine dvd_trans ?_ (Nat.factorial_dvd_descFactorial _ _)
              exact Nat.dvd_factorial hp.2.pos le_rfl
            have h7 := Nat.factorial_mul_descFactorial (show p ≤ p*(k+1) by nlinarith)
            rw [← h7, show p*(k+1)-p = p*k by rw [mul_add, mul_one, Nat.add_sub_cancel]]
            exact mul_dvd_mul ih h6
      have b : (n:ℝ)/p < (n/p : ℕ) + 1 := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.lt_floor_add_one _
      have c : ((n/p : ℕ):ℝ) ≤ (n.factorial.factorization p : ℝ) := by exact_mod_cast a
      linarith
    calc (n:ℝ) * (Real.log p / p) - Real.log p = ((n:ℝ)/p - 1) * Real.log p := by ring
      _ ≤ _ := by gcongr
  have : n * M n ≤ n * (Real.log n + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left this h0

lemma M_lower : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → Real.log n - K ≤ M n := by
  have hs : Summable (fun m : ℕ => 4 * (1 / (m:ℝ)^(3/2:ℝ))) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _
  refine ⟨1 + ∑' m : ℕ, 4 * (1 / (m:ℝ)^(3/2:ℝ)), fun n hn => ?_⟩
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have a : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have b : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    linarith
  have h2 : Real.log (n.factorial : ℝ) ≤ n * M n + n * ∑' m : ℕ, 4 * (1 / (m:ℝ)^(3/2:ℝ)) := by
    have : ∑ m ∈ (Finset.Icc 1 n).filter Nat.Prime, 4 * (1 / (m:ℝ)^(3/2:ℝ)) ≤
      ∑' m : ℕ, 4 * (1 / (m:ℝ)^(3/2:ℝ)) := hs.sum_le_tsum _ (fun i _ => by positivity)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left this h0.le))
    rw [log_fact, M, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have a : (n.factorial.factorization p : ℝ) ≤ n / (p-1) := by
      have := Nat.factorization_factorial_le_div_pred hp.2 n
      calc (n.factorial.factorization p : ℝ) ≤ ((n/(p-1) : ℕ):ℝ) := by exact_mod_cast this
        _ ≤ (n:ℝ)/((p-1:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by rw [Nat.cast_sub hp.2.one_lt.le]; simp
    have b : (n:ℝ)/(p-1) ≤ n * (1/p + 2/p^2) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have c : Real.log p ≤ 2 * (p:ℝ)^(1/2:ℝ) := by
      have := Real.log_le_rpow_div hp0.le (show (0:ℝ) < 1/2 by norm_num)
      linarith
    have d : (p:ℝ)^2 = (p:ℝ)^(3/2:ℝ) * (p:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_add hp0, ← Real.rpow_natCast]; norm_num
    have e : 2/(p:ℝ)^2 * Real.log p ≤ 4 * (1/(p:ℝ)^(3/2:ℝ)) := by
      have : 0 < (p:ℝ)^(3/2:ℝ) := by positivity
      have : 0 < (p:ℝ)^(1/2:ℝ) := by positivity
      calc _ ≤ 2/(p:ℝ)^2 * (2 * (p:ℝ)^(1/2:ℝ)) := by gcongr
        _ = _ := by rw [d]; field_simp; norm_num
    calc _ ≤ (n * (1/p + 2/p^2)) * Real.log p := by gcongr; exact a.trans b
      _ = n * (Real.log p / p) + n * (2/(p:ℝ)^2 * Real.log p) := by ring
      _ ≤ _ := by gcongr
  have : n * (Real.log n - (1 + ∑' m : ℕ, 4 * (1 / (m:ℝ)^(3/2:ℝ)))) ≤ n * M n := by linarith
  exact le_of_mul_le_mul_left this h0

lemma interval : ∃ K : ℝ, 0 < K ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
    |(∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p) - Real.log (z/w)| ≤ K := by
  obtain ⟨K, hK⟩ := M_lower
  refine ⟨|K| + 2 * Real.log 4, by have := Real.log_pos (show (1:ℝ) < 4 by norm_num); positivity,
    fun w z hw hz => ?_⟩
  have hcw : 2 ≤ ⌈w⌉₊ := by
    have := Nat.ceil_mono hw
    simpa using this
  have hfz : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hle : ⌈w⌉₊ ≤ ⌊z⌋₊ + 1 := by
    have := Nat.ceil_mono hz
    exact this.trans (Nat.ceil_le_floor_add_one z)
  have e : (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p) =
      M ⌊z⌋₊ - M (⌈w⌉₊-1) := by
    rw [eq_sub_iff_add_eq, M, M, ← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (h | h)
        · exact ⟨⟨by omega, h.1.2⟩, h.2⟩
        · exact ⟨⟨by omega, by omega⟩, h.2⟩
      · rintro ⟨h, h2⟩
        by_cases h3 : ⌈w⌉₊ ≤ p
        · exact Or.inl ⟨⟨h3, h.2⟩, h2⟩
        · exact Or.inr ⟨⟨h.1, by omega⟩, h2⟩
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
  have u1 := M_upper ⌊z⌋₊ (by omega)
  have u2 := M_upper (⌈w⌉₊-1) (by omega)
  have l1 := hK ⌊z⌋₊ (by omega)
  have l2 := hK (⌈w⌉₊-1) (by omega)
  have w0 : 0 < w := by linarith
  have z0 : 0 < z := by linarith
  have c1 : ((⌈w⌉₊-1 : ℕ):ℝ) = (⌈w⌉₊:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 := Nat.le_ceil w
  have c3 := Nat.ceil_lt_add_one w0.le
  have c4 := Nat.floor_le z0.le
  have c5 := Nat.lt_floor_add_one z
  have a1 : Real.log ((⌈w⌉₊-1 : ℕ):ℝ) ≤ Real.log w :=
    Real.log_le_log (by rw [c1]; linarith) (by rw [c1]; linarith)
  have a2 : Real.log w - Real.log 2 ≤ Real.log ((⌈w⌉₊-1 : ℕ):ℝ) := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by rw [c1]; linarith)
  have a3 : Real.log (⌊z⌋₊:ℝ) ≤ Real.log z := Real.log_le_log (by linarith) c4
  have a4 : Real.log z - Real.log 2 ≤ Real.log (⌊z⌋₊:ℝ) := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have p2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ak := le_abs_self K
  rw [e, Real.log_div z0.ne' w0.ne', abs_le]
  constructor <;> linarith

lemma abel (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, 2 ≤ n → -K ≤ ∑ m ∈ Finset.Icc 2 n, a m) :
    ∀ n : ℕ, 2 ≤ n → (∑ m ∈ Finset.Icc 2 n, a m) * (1 / Real.log n)
      - K * (1 / Real.log 2 - 1 / Real.log n) ≤ ∑ m ∈ Finset.Icc 2 n, a m * (1 / Real.log m) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have h1 := h n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h2 : 1 / Real.log ((n+1:ℕ):ℝ) ≤ 1 / Real.log n := by
      apply one_div_le_one_div_of_le hl
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ (∑ m ∈ Finset.Icc 2 n, a m) + K by linarith)]

lemma S_pos {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (hκ : 0 < κ) (h : SieveData κ A₁ A₂ L γ S) :
    0 < S := by
  have hsq : Summable (fun n : ℕ => 1 / (n:ℝ)^2) := Real.summable_one_div_nat_pow.2 (by norm_num)
  set T := ∑' n : ℕ, 1 / (n:ℝ)^2 with hT
  set K := L + κ * Real.log 2 + κ * Real.log 4 with hKdef
  have p2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have p4 := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  have hK : 0 ≤ K := by have := h.L_pos; positivity
  set a : ℕ → ℝ := fun m => if m.Prime then (γ m - κ) * (Real.log m / m) else 0 with ha
  have hA : ∀ n : ℕ, 2 ≤ n → -K ≤ ∑ m ∈ Finset.Icc 2 n, a m := by
    intro n hn
    have h1 := (h.dimension 2 n le_rfl (by exact_mod_cast hn)).1
    have h2 := M_upper n (by omega)
    have h3 : M n = ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log p / p := by
      rw [M]; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨⟨h2.two_le, h.2⟩, h2⟩
      · rintro ⟨h, h2⟩; exact ⟨⟨by omega, h.2⟩, h2⟩
    have h4 : ∑ m ∈ Finset.Icc 2 n, a m =
        (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, γ p * Real.log p / p) - κ * M n := by
      rw [h3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [ha]
      split_ifs <;> ring
    rw [Nat.ceil_ofNat, Nat.floor_natCast, Real.log_div (by positivity) (by norm_num)] at h1
    rw [h4]
    nlinarith
  have hB : ∀ n : ℕ, 2 ≤ n → -(K / Real.log 2) ≤ ∑ m ∈ Finset.Icc 2 n, a m * (1 / Real.log m) := by
    intro n hn
    have h1 := abel a K hK hA n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h2 := mul_le_mul_of_nonneg_right (hA n hn) (one_div_nonneg.2 hl.le)
    have : K * (1 / Real.log 2 - 1 / Real.log n) = K / Real.log 2 - K * (1 / Real.log n) := by ring
    linarith
  have key : ∀ N : ℕ, 3 ≤ N → Real.exp (-(K / Real.log 2) - 2 * κ * T) ≤
      ∏ p ∈ (Finset.range N).filter Nat.Prime, (1 - γ p / p)⁻¹ * (1 - 1 / (p : ℝ)) ^ κ := by
    intro N hN
    have fac : ∀ p : ℕ, p.Prime → Real.exp (a p * (1 / Real.log p) - 2 * κ * (1/(p:ℝ)^2)) ≤
        (1 - γ p / p)⁻¹ * (1 - 1 / (p : ℝ)) ^ κ := by
      intro p hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0:ℝ) < p := by linarith
      have hlp : 0 < Real.log p := Real.log_pos (by linarith)
      have d := h.density p hp
      have q1 : 0 < 1 - γ p / p := by linarith [h.A₁_pos]
      have q2 : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
      have q3 : 0 < 1 - 1/(p:ℝ) := by linarith
      rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_inv, Real.log_rpow q3]
      have l1 := Real.log_le_sub_one_of_pos q1
      have l2 := mul_le_mul_of_nonneg_left (log1 q2) hκ.le
      have e : a p * (1 / Real.log p) = γ p / p - κ * (1/p) := by
        simp only [ha, if_pos hp]; field_simp
      rw [e]
      have : (1/(p:ℝ))^2 = 1/(p:ℝ)^2 := by rw [div_pow, one_pow]
      rw [this] at l2
      linarith
    calc _ ≤ Real.exp (∑ p ∈ (Finset.range N).filter Nat.Prime,
          (a p * (1 / Real.log p) - 2 * κ * (1/(p:ℝ)^2))) := by
          rw [Real.exp_le_exp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have e1 : ∑ p ∈ (Finset.range N).filter Nat.Prime, a p * (1 / Real.log p) =
              ∑ m ∈ Finset.Icc 2 (N-1), a m * (1 / Real.log m) := by
            rw [Finset.sum_filter]
            symm
            refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
            · intro m hm
              simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_range] at hm
              rw [if_neg]
              intro hp; have := hp.two_le; omega
            · intro m _
              simp only [ha]
              split_ifs <;> simp
          rw [e1]
          have e2 := hB (N-1) (by omega)
          have e3 : ∑ p ∈ (Finset.range N).filter Nat.Prime, 1/(p:ℝ)^2 ≤ T :=
            hsq.sum_le_tsum _ (fun i _ => by positivity)
          have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 2*κ by positivity)
          linarith
      _ ≤ _ := by
          rw [Real.exp_sum]
          exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
            (fun p hp => fac p (Finset.mem_filter.1 hp).2)
  exact (Real.exp_pos _).trans_le (ge_of_tendsto h.series (eventually_atTop.2 ⟨3, key⟩))

lemma exists_data (κ : ℝ) (hκ : 0 < κ) : ∃ A₁ A₂ L γ S, SieveData κ A₁ A₂ L γ S := by
  obtain ⟨K, hK, hint⟩ := interval
  set γ : ℕ → ℝ := fun p => if 2*κ ≤ p then κ else 0 with hγ
  set P := ⌈2*κ⌉₊ with hP
  set B := ∑ p ∈ Finset.range P, κ * (Real.log p / p) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ =>
    mul_nonneg hκ.le (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have dens : ∀ p : ℕ, p.Prime → 0 ≤ γ p / p ∧ γ p / p ≤ 1 / 2 := by
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    simp only [hγ]
    split_ifs with h
    · refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    · norm_num
  set t : ℕ → ℝ := fun p => if p.Prime then
    Real.log ((1 - γ p / p)⁻¹ * (1 - 1 / (p : ℝ)) ^ κ) else 0 with ht
  have hts : Summable t := by
    have hsq : Summable (fun n : ℕ => (2*κ^2+2*κ) * (1 / (n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
    refine hsq.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop P] with p hp
    simp only [ht]
    split_ifs with hpp
    · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0:ℝ) < p := by linarith
      have hk : 2*κ ≤ p := Nat.ceil_le.1 hp
      have hg : γ p = κ := by simp only [hγ, if_pos hk]
      have q2 : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
      have q3 : 0 < 1 - 1/(p:ℝ) := by linarith
      have q4 : κ/(p:ℝ) ≤ 1/2 := by
        rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
      have q5 : 0 < 1 - κ/(p:ℝ) := by linarith
      rw [hg, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_rpow q3,
        Real.norm_eq_abs, abs_le]
      have a1 := log1 q4
      have a2 := log2 q4
      have a3 := mul_le_mul_of_nonneg_left (log1 q2) hκ.le
      have a4 := mul_le_mul_of_nonneg_left (log2 q2) hκ.le
      have e1 : (κ/(p:ℝ))^2 = κ^2 * (1/(p:ℝ)^2) := by ring
      have e2 : (1/(p:ℝ))^2 = 1/(p:ℝ)^2 := by ring
      have e3 : κ/(p:ℝ) = κ * (1/p) := by ring
      have e4 : 0 ≤ κ * (1/(p:ℝ)^2) := by positivity
      have e5 : 0 ≤ κ^2 * (1/(p:ℝ)^2) := by positivity
      rw [e1] at a1
      rw [e2] at a3
      constructor <;> nlinarith
    · rw [norm_zero]; positivity
  refine ⟨1/2, κ*K+1, κ*K+B, γ, Real.exp (∑' p, t p), by norm_num, by positivity, by positivity,
    fun p hp => ⟨(dens p hp).1, (dens p hp).2.trans (by norm_num)⟩, ?_, ?_⟩
  · intro w z hw hz
    have h1 := abs_le.1 (hint w z hw hz)
    have hl1 := mul_le_mul_of_nonneg_left h1.1 hκ.le
    have hl2 := mul_le_mul_of_nonneg_left h1.2 hκ.le
    have b1 : (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, γ p * Real.log p / p) ≤
        κ * ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ this
      simp only [hγ]; split_ifs <;> linarith
    have b2 : κ * (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p) - B ≤
        ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, γ p * Real.log p / p := by
      rw [sub_le_iff_le_add, Finset.mul_sum, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      have nn : ∀ p : ℕ, 0 ≤ κ * (Real.log p / p) := fun p =>
        mul_nonneg hκ.le (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      calc _ ≤ ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime,
              if p < P then κ * (Real.log p / p) else 0 := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with h
            · have : 0 ≤ γ p * Real.log p / p := by
                rw [mul_div_assoc]
                refine mul_nonneg ?_ (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
                simp only [hγ]; split_ifs <;> linarith
              linarith
            · have hk : 2*κ ≤ p := Nat.ceil_le.1 (not_lt.1 h)
              simp only [hγ, if_pos hk]
              rw [mul_div_assoc]; linarith
        _ ≤ B := by
            rw [← Finset.sum_filter, hB]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => nn p)
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at *
            exact hp.2
    constructor <;> nlinarith
  · have h1 := (Real.continuous_exp.tendsto _).comp hts.hasSum.tendsto_sum_nat
    refine h1.congr fun N => ?_
    simp only [Function.comp, ht]
    rw [← Finset.sum_filter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.1 hp).2
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have q2 : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
    have q3 : 0 < 1 - 1/(p:ℝ) := by linarith
    have q4 : 0 < 1 - γ p / p := by linarith [(dens p hpp).2]
    exact Real.exp_log (by positivity)

open Classical in
/-- step function: `u` on the short intervals `[a, a+e)`, `a ∈ X`, and `v` elsewhere. -/
noncomputable def G (X : Finset ℝ) (e u v : ℝ) (x : ℝ) : ℝ :=
  if ∃ a ∈ X, a ≤ x ∧ x < a + e then u else v

lemma ev_right (X : Finset ℝ) (e x : ℝ) :
    ∀ᶠ y in 𝓝[≥] x, ∀ a ∈ X, ((a ≤ y ∧ y < a + e) ↔ (a ≤ x ∧ x < a + e)) := by
  rw [Filter.eventually_all_finset]
  intro a _
  have h1 : ∀ b : ℝ, ∀ᶠ y in 𝓝[≥] x, (y < b ↔ x < b) := by
    intro b
    by_cases h : x < b
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      exact ⟨fun _ => h, fun _ => hy⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h2 => lt_of_le_of_lt hy h2, fun h2 => absurd h2 h⟩
  filter_upwards [h1 a, h1 (a+e)] with y h2 h3
  rw [← not_lt, ← not_lt, h2, h3]

lemma ev_nhds (X : Finset ℝ) (e x : ℝ) (h1 : x ∉ X) (h2 : ∀ a ∈ X, x ≠ a + e) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ X, ((a ≤ y ∧ y < a + e) ↔ (a ≤ x ∧ x < a + e)) := by
  rw [Filter.eventually_all_finset]
  intro a ha
  have h3 : ∀ b : ℝ, x ≠ b → ∀ᶠ y in 𝓝 x, (y < b ↔ x < b) := by
    intro b hb
    rcases lt_or_gt_of_ne hb with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      exact ⟨fun _ => h, fun _ => hy⟩
    · filter_upwards [Ioi_mem_nhds h] with y hy
      exact ⟨fun h2 => absurd h2 (not_lt.2 (le_of_lt hy)), fun h2 => absurd h2 (not_lt.2 h.le)⟩
  filter_upwards [h3 a (fun h => h1 (h ▸ ha)), h3 (a+e) (h2 a ha)] with y h2 h3
  rw [← not_lt, ← not_lt, h2, h3]

lemma G_congr {X : Finset ℝ} {e u v x y : ℝ}
    (h : ∀ a ∈ X, ((a ≤ y ∧ y < a + e) ↔ (a ≤ x ∧ x < a + e))) : G X e u v y = G X e u v x := by
  have : (∃ a ∈ X, a ≤ y ∧ y < a + e) ↔ (∃ a ∈ X, a ≤ x ∧ x < a + e) :=
    exists_congr fun a => and_congr_right fun ha => h a ha
  simp only [G, this]

lemma G_right (X : Finset ℝ) (e u v x : ℝ) :
    ∀ᶠ y in 𝓝[≥] x, G X e u v y = G X e u v x :=
  (ev_right X e x).mono fun _ h => G_congr h

lemma G_deriv (X : Finset ℝ) (e u v x : ℝ) : deriv (G X e u v) x = 0 := by
  by_cases h : DifferentiableAt ℝ (G X e u v) x
  · have h1 := h.hasDerivAt.hasDerivWithinAt (s := Set.Ici x)
    have h2 : HasDerivWithinAt (G X e u v) 0 (Set.Ici x) x :=
      (hasDerivWithinAt_const x _ (G X e u v x)).congr_of_eventuallyEq (G_right X e u v x) rfl
    exact (uniqueDiffWithinAt_Ici x).eq_deriv _ h1 h2
  · exact deriv_zero_of_not_differentiableAt h

lemma G_abs {X : Finset ℝ} {e u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (x : ℝ) :
    |G X e u v x| ≤ 1 := by
  unfold G; split_ifs <;> assumption

lemma G_piecewise (X : Finset ℝ) {e u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Piecewise (G X e u v) (X ∪ X.image (· + e)) := by
  refine ⟨fun x _ hx => ?_, ⟨1, ?_⟩, fun x _ => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
    have := ev_nhds X e x hx.1 (fun a ha h => hx.2 a ha h.symm)
    exact (contDiffAt_const (c := G X e u v x)).congr_of_eventuallyEq
      (this.mono fun _ h => G_congr h)
  · rintro _ ⟨t, _, rfl⟩
    simp only [G_deriv, abs_zero, add_zero]
    exact G_abs hu hv t
  · exact (tendsto_const_nhds (x := G X e u v x)).congr' ((G_right X e u v x).mono fun _ h => h.symm)

lemma gMax_le {X : Finset ℝ} {e u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    gMax (G X e u v) ≤ 1 := by
  refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  simp only [G_deriv, abs_zero, add_zero]
  exact G_abs hu hv t

lemma gMax_nonneg {X : Finset ℝ} {e u v : ℝ} : 0 ≤ gMax (G X e u v) := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  positivity

lemma G_meas (X : Finset ℝ) (e u v : ℝ) : Measurable (G X e u v) := by
  classical
  unfold G
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : ℝ | ∃ a ∈ X, a ≤ x ∧ x < a + e} = ⋃ a ∈ X, Set.Ico a (a+e) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico, exists_prop]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

lemma G_int (κ : ℝ) (hκ : 0 < κ) (X : Finset ℝ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..1, G X (1/((n:ℝ)+1)) u v x * x^(κ-1)) atTop (𝓝 (v/κ)) := by
  have hi : IntervalIntegrable (fun x : ℝ => x^(κ-1)) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have e : v/κ = ∫ x in (0:ℝ)..1, v * x^(κ-1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp [hκ.ne', div_eq_mul_inv]
  rw [e]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => x^(κ-1))
    ?_ ?_ hi ?_
  · refine Eventually.of_forall fun n => ?_
    exact ((G_meas X _ u v).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have : 0 ≤ x^(κ-1) := Real.rpow_nonneg hx.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
    exact mul_le_of_le_one_left this (G_abs hu hv x)
  · have h0 : ∀ᵐ x : ℝ, x ∉ (X : Set ℝ) := by
      have := (X.finite_toSet).measure_zero MeasureTheory.volume
      exact MeasureTheory.measure_eq_zero_iff_ae_notMem.1 this
    filter_upwards [h0] with x hx _
    refine Tendsto.mul_const _ ?_
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ a ∈ X, ¬ (a ≤ x ∧ x < a + 1/((n:ℝ)+1)) := by
      rw [Filter.eventually_all_finset]
      intro a ha
      have hne : x ≠ a := fun h => hx (h ▸ ha)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Eventually.of_forall fun n h2 => absurd h2.1 (not_le.2 h)
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (sub_pos.2 h)
        filter_upwards [this] with n hn h2
        linarith [h2.2]
    filter_upwards [h1] with n hn
    unfold G
    rw [if_neg]
    rintro ⟨a, ha, h2⟩
    exact hn a ha h2

lemma density' {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (h : SieveData κ A₁ A₂ L γ S) {p : ℕ}
    (hp : p.Prime) : 0 ≤ γ p ∧ 0 < p - γ p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have d := h.density p hp
  constructor
  · have := mul_nonneg d.1 hp0.le
    rwa [div_mul_cancel₀ _ hp0.ne'] at this
  · have h1 := d.2
    rw [div_le_iff₀ hp0] at h1
    nlinarith [mul_pos h.A₁_pos hp0]

lemma g_nonneg {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (h : SieveData κ A₁ A₂ L γ S) (d : ℕ) :
    0 ≤ g γ d := by
  refine Finset.prod_nonneg fun p hp => ?_
  have := density' h (Nat.prime_of_mem_primeFactors hp)
  exact div_nonneg this.1 this.2.le

lemma g_prime {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (h : SieveData κ A₁ A₂ L γ S) {p : ℕ}
    (hp : p.Prime) : γ p / p ≤ g γ p := by
  have := density' h hp
  rw [g, hp.primeFactors, Finset.prod_singleton]
  exact div_le_div_of_nonneg_left this.1 this.2 (by linarith)

lemma diverge {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (hκ : 0 < κ) (h : SieveData κ A₁ A₂ L γ S)
    (k : ℕ) : ∃ D : ℕ, k * (κ/4) ≤ ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, γ p / p := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    set w : ℝ := max (D+2) (Real.exp (2*L/κ)) with hw
    have w2 : (2:ℝ) ≤ w := le_trans (by linarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)]) (le_max_left _ _)
    have wD : (D:ℝ) + 2 ≤ w := le_max_left _ _
    have w0 : 0 < w := by linarith
    have wl : 2*L/κ ≤ Real.log w := (Real.le_log_iff_exp_le w0).2 (le_max_right _ _)
    have lw : 0 < Real.log w := Real.log_pos (by linarith)
    have h1 := (h.dimension w (w^2) w2 (by nlinarith)).1
    rw [show w^2/w = w by field_simp] at h1
    refine ⟨⌊w^2⌋₊, ?_⟩
    have hsub : (Finset.Icc 1 D).filter Nat.Prime ∪ (Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime ⊆
        (Finset.Icc 1 ⌊w^2⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at *
      rcases hp with hp | hp
      · refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.le_floor ?_)⟩, hp.2⟩
        nlinarith
      · exact ⟨⟨hp.2.one_lt.le, hp.1.2⟩, hp.2⟩
    have hdis : Disjoint ((Finset.Icc 1 D).filter Nat.Prime)
        ((Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      have a : w ≤ p := Nat.ceil_le.1 h2.1.1
      have b : (p:ℝ) ≤ D := by exact_mod_cast h1.1.2
      linarith
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => γ p / p) hsub
      (fun p hp _ => (h.density p (Finset.mem_filter.1 hp).2).1)
    rw [Finset.sum_union hdis] at h2
    have h3 : ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime, γ p * Real.log p / p ≤
        (2 * Real.log w) * ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime, γ p / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hp.2.pos
      have a : Real.log p ≤ 2 * Real.log w := by
        have : Real.log p ≤ Real.log (w^2) :=
          Real.log_le_log hp0 ((Nat.le_floor_iff (by positivity)).1 hp.1.2)
        rwa [Real.log_pow] at this
      calc _ = Real.log p * (γ p / p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right a (h.density p hp.2).1
    have h4 : 2 * L ≤ κ * Real.log w := by
      rw [div_le_iff₀ hκ] at wl; linarith
    have h5 : κ/4 ≤ ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime, γ p / p := by
      have : (2 * Real.log w) * (κ/4) ≤
        (2 * Real.log w) * ∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊w^2⌋₊).filter Nat.Prime, γ p / p := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    push_cast
    linarith

lemma partA {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (hκ : 0 < κ) (h : SieveData κ A₁ A₂ L γ S)
    (C : ℝ) : ∃ z₀ : ℝ, ∀ z ≥ z₀, ∃ G J, Piecewise G J ∧
        C * (S * L * gMax G * Real.log z ^ (κ - 1)) < |error κ γ S z G| := by
  have hS := S_pos hκ h
  have hL := h.L_pos
  have hΓ := Real.Gamma_pos_of_pos hκ
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  refine ⟨Real.exp (C' * L * Real.Gamma κ * (2*κ) + 1), fun z hz => ?_⟩
  have z0 : 0 < z := (Real.exp_pos _).trans_le hz
  have lz : C' * L * Real.Gamma κ * (2*κ) + 1 ≤ Real.log z := (Real.le_log_iff_exp_le z0).2 hz
  have lz0 : 0 < Real.log z := by
    have : 0 ≤ C' * L * Real.Gamma κ * (2*κ) := by positivity
    linarith
  set X := (Finset.Ico 1 ⌈z⌉₊).image (fun d : ℕ => Real.log d / Real.log z)
  have u1 : |(0:ℝ)| ≤ 1 := by simp
  have v1 : |(1:ℝ)| ≤ 1 := by simp
  obtain ⟨n, hn⟩ := ((G_int κ hκ X u1 v1).eventually_const_lt
    (show 1/(2*κ) < 1/κ from one_div_lt_one_div_of_lt hκ (by linarith))).exists
  set e : ℝ := 1/((n:ℝ)+1) with he
  have e0 : 0 < e := by positivity
  refine ⟨G X e 0 1, _, G_piecewise X u1 v1, ?_⟩
  have hs : ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, (ArithmeticFunction.moebius d : ℝ) ^ 2 * g γ d *
      G X e 0 1 (Real.log d / Real.log z) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have : G X e 0 1 (Real.log d / Real.log z) = 0 := by
      unfold G
      rw [if_pos]
      exact ⟨_, Finset.mem_image_of_mem _ hd, le_rfl, by linarith⟩
    rw [this, mul_zero]
  set I := ∫ x in (0:ℝ)..1, G X e 0 1 x * x^(κ-1)
  have hI : 0 < I := lt_trans (by positivity) hn
  have hlk : 0 < Real.log z ^ (κ-1) := Real.rpow_pos_of_pos lz0 _
  have hpow : Real.log z ^ κ = Real.log z ^ (κ-1) * Real.log z := by
    rw [← Real.rpow_add_one lz0.ne']; ring_nf
  rw [error, hs, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have g0 := gMax_nonneg (X := X) (e := e) (u := 0) (v := 1)
  have g1 := gMax_le (X := X) (e := e) u1 v1
  calc C * (S * L * gMax (G X e 0 1) * Real.log z ^ (κ - 1))
      ≤ C' * (S * L * 1 * Real.log z ^ (κ - 1)) := by
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC'
        gcongr
    _ = S * Real.log z ^ (κ-1) * (C' * L) := by ring
    _ < S * Real.log z ^ (κ-1) * (Real.log z / Real.Gamma κ * I) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        have h1 : C' * L ≤ Real.log z / Real.Gamma κ * (1/(2*κ)) := by
          rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans_lt (mul_lt_mul_of_pos_left hn (by positivity))
    _ = _ := by rw [hpow]; ring

lemma partB {κ A₁ A₂ L : ℝ} {γ : ℕ → ℝ} {S : ℝ} (hκ : 0 < κ) (h : SieveData κ A₁ A₂ L γ S)
    (hκ1 : κ ≤ 1) (C : ℝ) : ∃ n : ℕ, ∃ z₀ : ℝ, ∀ z ≥ z₀, ∃ G J, Piecewise G J ∧ J.card ≤ n ∧
        C * (S * L * gMax G * Real.log z ^ (κ - 1)) < |error κ γ S z G| := by
  have hS := S_pos hκ h
  have hL := h.L_pos
  have hΓ := Real.Gamma_pos_of_pos hκ
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_nat_ge ((C' * (S * L) + 2) / (κ/4))
  rw [div_le_iff₀ (by positivity)] at hk
  obtain ⟨D, hD⟩ := diverge hκ h k
  refine ⟨D + D, max (Real.exp 1) (D+1), fun z hz => ?_⟩
  have z1 : Real.exp 1 ≤ z := (le_max_left _ _).trans hz
  have z2 : (D:ℝ) + 1 ≤ z := (le_max_right _ _).trans hz
  have z0 : 0 < z := (Real.exp_pos _).trans_le z1
  have lz : 1 ≤ Real.log z := (Real.le_log_iff_exp_le z0).2 z1
  have lz0 : 0 < Real.log z := by linarith
  set X := (Finset.Icc 1 D).image (fun d : ℕ => Real.log d / Real.log z)
  have hX : X.card ≤ D := Finset.card_image_le.trans (by simp)
  have u1 : |(0:ℝ)| ≤ 1 := by simp
  have v1 : |(1:ℝ)| ≤ 1 := by simp
  set c := S * Real.log z ^ κ / Real.Gamma κ with hc
  have hc0 : 0 < c := by have := Real.rpow_pos_of_pos lz0 κ; positivity
  obtain ⟨n, hn⟩ := ((G_int κ hκ X v1 u1).eventually_lt_const
    (show 0/κ < 1/c by rw [zero_div]; positivity)).exists
  set e : ℝ := 1/((n:ℝ)+1) with he
  have e0 : 0 < e := by positivity
  have Gnn : ∀ x, 0 ≤ G X e 1 0 x := fun x => by unfold G; split_ifs <;> norm_num
  refine ⟨G X e 1 0, _, G_piecewise X v1 u1,
    (Finset.card_union_le _ _).trans (add_le_add hX (Finset.card_image_le.trans hX)), ?_⟩
  have hs : (k:ℝ) * (κ/4) ≤ ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, (ArithmeticFunction.moebius d : ℝ) ^ 2 *
      g γ d * G X e 1 0 (Real.log d / Real.log z) := by
    refine hD.trans (le_trans (Finset.sum_le_sum (g := fun d : ℕ =>
      (ArithmeticFunction.moebius d : ℝ) ^ 2 * g γ d * G X e 1 0 (Real.log d / Real.log z))
      fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => ?_))
    · have hp' := Finset.mem_filter.1 hp
      have : G X e 1 0 (Real.log p / Real.log z) = 1 := by
        unfold G
        rw [if_pos]
        exact ⟨_, Finset.mem_image_of_mem _ hp'.1, le_rfl, by linarith⟩
      simp only [this, ArithmeticFunction.moebius_apply_prime hp'.2]
      have := g_prime h hp'.2
      push_cast
      linarith
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at *
      refine ⟨hp.1.1, Nat.lt_ceil.2 ?_⟩
      have : (p:ℝ) ≤ D := by exact_mod_cast hp.1.2
      linarith
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (g_nonneg h d)) (Gnn _)
  set I := ∫ x in (0:ℝ)..1, G X e 1 0 x * x^(κ-1)
  have hI : c * I < 1 := by
    have := mul_lt_mul_of_pos_left hn hc0
    rwa [mul_one_div_cancel hc0.ne'] at this
  have hlk : 0 < Real.log z ^ (κ-1) := Real.rpow_pos_of_pos lz0 _
  have hlk1 : Real.log z ^ (κ-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos lz (by linarith)
  have g0 := gMax_nonneg (X := X) (e := e) (u := 1) (v := 0)
  have g1 := gMax_le (X := X) (e := e) v1 u1
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [error, ← hc]
  calc C * (S * L * gMax (G X e 1 0) * Real.log z ^ (κ - 1))
      ≤ C' * (S * L * 1 * 1) := by
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC'
        gcongr
    _ < _ := by linarith

end OMA.P_mo_152261_c2

theorem OMA.solution : type_of% @OMA.S_mo_152261_c2.main := by
  intro κ hκ
  exact ⟨OMA.P_mo_152261_c2.exists_data κ hκ, fun _ _ _ _ _ h =>
    ⟨OMA.P_mo_152261_c2.partA hκ h, OMA.P_mo_152261_c2.partB hκ h⟩⟩
