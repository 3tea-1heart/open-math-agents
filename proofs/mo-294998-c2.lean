import OMAStatements.S_mo_294998_c2

namespace OMA.P_mo_294998_c2
open OMA.S_mo_294998_c2 Filter Topology Polynomial

/-- `D k` is the `k`-th Dirichlet power of the constant function one. -/
noncomputable def D (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

lemma d_succ (k n : ℕ) (hn : n ≠ 0) :
    d (k + 1) n = ∑ x ∈ n.divisorsAntidiagonal, d k x.2 := by
  classical
  unfold d
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun f _ => ⟨(f 0, ∏ i, Fin.tail f i), Fin.tail f⟩)
    (fun y _ => (Fin.cons y.1.1 y.2 : Fin (k + 1) → ℕ)) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Nat.mem_finMulAntidiag, Fin.prod_univ_succ] at hf
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Nat.mem_finMulAntidiag]
    refine ⟨⟨hf.1, hn⟩, trivial, ?_⟩
    intro h
    apply hn
    rw [← hf.1]
    change f 0 * ∏ i, Fin.tail f i = 0
    rw [h, mul_zero]
  · rintro ⟨⟨a, b⟩, g⟩ hy
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Nat.mem_finMulAntidiag] at hy
    rw [Nat.mem_finMulAntidiag, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hy.2.1]
    exact ⟨hy.1.1, hn⟩
  · intro f hf
    simp
  · rintro ⟨⟨a, b⟩, g⟩ hy
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Nat.mem_finMulAntidiag] at hy
    simp [hy.2.1]

lemma d_eq (k : ℕ) : ∀ n : ℕ, n ≠ 0 → d k n = D k n := by
  induction k with
  | zero =>
    intro n hn
    by_cases h : n = 1
    · subst h
      simp [d, D, Nat.finMulAntidiag_one]
    · simp [d, D, Nat.finMulAntidiag_zero_left h, ArithmeticFunction.one_apply_ne h]
  | succ k ih =>
    intro n hn
    rw [d_succ k n hn, D, pow_succ', ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 : x.1 ≠ 0 := fun h => hn (by rw [← hx.1, h, zero_mul])
    have h2 : x.2 ≠ 0 := fun h => hn (by rw [← hx.1, h, mul_zero])
    rw [ih _ h2, ArithmeticFunction.zeta_apply_ne h1, one_mul, D]

lemma D_mult (k : ℕ) : (D k).IsMultiplicative := by
  induction k with
  | zero => simp [D, ArithmeticFunction.isMultiplicative_one]
  | succ k ih =>
    rw [D, pow_succ']
    exact ArithmeticFunction.isMultiplicative_zeta.mul ih

lemma D_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) : ∀ e : ℕ, D (k + 1) (p ^ e) = (e + k).choose k := by
  induction k with
  | zero =>
    intro e
    simp [D, ArithmeticFunction.zeta_apply, hp.ne_zero]
  | succ k ih =>
    intro e
    rw [D, pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    rw [show e + (k + 1) = e + k + 1 by ring, ← Nat.sum_range_add_choose]
    exact Finset.sum_congr rfl fun i _ => ih i

lemma D_hasSum (k : ℕ) {p : ℕ} (hp : p.Prime) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ => (D k (p ^ e) : ℂ) * x ^ e) (1 / (1 - x) ^ k) := by
  cases k with
  | zero =>
    have : (fun e : ℕ => (D 0 (p ^ e) : ℂ) * x ^ e) = fun e => if e = 0 then 1 else 0 := by
      ext e
      by_cases h : e = 0
      · simp [h, D]
      · have : p ^ e ≠ 1 := (Nat.one_lt_pow h hp.one_lt).ne'
        simp [h, D, ArithmeticFunction.one_apply_ne this]
    rw [this]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  | succ k =>
    simpa [D_prime_pow k hp] using hasSum_choose_mul_geometric_of_norm_lt_one k hx

lemma D_sq_hasSum (k : ℕ) {p : ℕ} (hp : p.Prime) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ => (D k (p ^ (2 * e)) : ℂ) * (x ^ 2) ^ e)
      (1 / 2 * (1 / (1 - x) ^ k + 1 / (1 + x) ^ k)) := by
  have h1 := D_hasSum k hp hx
  have h2 := D_hasSum k hp (x := -x) (by simpa using hx)
  have h3 := (h1.add h2).mul_left (1 / 2)
  rw [sub_neg_eq_add] at h3
  have hi : Function.Injective (fun e : ℕ => 2 * e) := fun a b h => by simpa using h
  rw [← hi.hasSum_iff] at h3
  · have hf : (fun e : ℕ => (D k (p ^ (2 * e)) : ℂ) * (x ^ 2) ^ e) =
        (fun i : ℕ => 1 / 2 * ((D k (p ^ i) : ℂ) * x ^ i + (D k (p ^ i) : ℂ) * (-x) ^ i)) ∘
          fun e : ℕ => 2 * e := by
      funext e
      simp only [Function.comp]
      rw [pow_mul (-x), neg_sq, ← pow_mul]
      ring
    rw [hf]
    exact h3
  · intro e he
    have : Odd e := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨r, hr⟩
      exact he ⟨r, by simp; omega⟩
    rw [this.neg_pow]
    ring

/-- The pair of polynomials with `(1 + x)^k = P(x^2) + x Q(x^2)`. -/
noncomputable def PQ : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | k + 1 => ((PQ k).1 + X * (PQ k).2, (PQ k).1 + (PQ k).2)

noncomputable def P (k : ℕ) : ℤ[X] := (PQ k).1

lemma PQ_spec (k : ℕ) (x : ℂ) :
    (1 + x) ^ k = aeval (x ^ 2) (PQ k).1 + x * aeval (x ^ 2) (PQ k).2 ∧
    (1 - x) ^ k = aeval (x ^ 2) (PQ k).1 - x * aeval (x ^ 2) (PQ k).2 := by
  induction k with
  | zero => simp [PQ]
  | succ k ih =>
    rw [pow_succ (1 + x), pow_succ (1 - x), ih.1, ih.2]
    simp only [PQ, map_add, map_mul, aeval_X]
    constructor <;> ring

lemma P_spec (k : ℕ) (x : ℂ) : aeval (x ^ 2) (P k) = 1 / 2 * ((1 - x) ^ k + (1 + x) ^ k) := by
  rw [(PQ_spec k x).1, (PQ_spec k x).2, P]
  ring

lemma P_zero (k : ℕ) : aeval (0 : ℂ) (P k) = 1 := by
  have := P_spec k 0
  norm_num at this
  exact this

lemma X_dvd (k : ℕ) : (X : ℤ[X]) ∣ P k - 1 := by
  rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero]
  have := P_zero k
  rw [aeval_def, eval₂_at_zero] at this
  rw [← coeff_zero_eq_eval_zero]
  have h : (P k).coeff 0 = 1 := by
    rw [eq_intCast] at this
    exact_mod_cast this
  simp [h]

lemma D_sq_hasSum' (k : ℕ) {p : ℕ} (hp : p.Prime) {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun e : ℕ => (D k (p ^ (2 * e)) : ℂ) * y ^ e) (aeval y (P k) / (1 - y) ^ k) := by
  obtain ⟨x, rfl⟩ : ∃ x : ℂ, y = x ^ 2 := ⟨y ^ (1 / 2 : ℂ), by
    rw [← Complex.cpow_nat_mul]; simp⟩
  have hx : ‖x‖ < 1 := by
    rw [norm_pow] at hy
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hy
  convert D_sq_hasSum k hp hx using 1
  rw [P_spec]
  have h1 : 1 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h] at hx
    simp at hx
  have h2 : 1 + x ≠ 0 := by
    intro h
    rw [← neg_eq_of_add_eq_zero_right h] at hx
    simp at hx
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_pow]
  field_simp
  ring

/-- `p ^ (-s)`. -/
noncomputable def y (s : ℂ) (p : Nat.Primes) : ℂ := (p : ℂ) ^ (-s)

lemma norm_y (s : ℂ) (p : Nat.Primes) : ‖y s p‖ = (p : ℝ) ^ (-s.re) := by
  rw [y, Complex.norm_natCast_cpow_of_pos p.2.pos]; simp

lemma norm_y_lt (s : ℂ) (hs : 0 < s.re) (p : Nat.Primes) : ‖y s p‖ < 1 := by
  rw [norm_y]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)

lemma factor_eq (k : ℕ) (s : ℂ) (p : Nat.Primes) : factor k s p = aeval (y s p) (P k) := by
  have : y s p = ((p : ℂ) ^ (-s / 2)) ^ 2 := by
    rw [← Complex.cpow_nat_mul, y]; congr 1; push_cast; ring
  rw [this, P_spec]
  rfl

lemma summable_y {s : ℂ} (hs : 1 < s.re) : Summable fun p => ‖y s p‖ := by
  simp_rw [norm_y]
  exact Nat.Primes.summable_rpow.2 (by linarith)

/-- Sums over primes of a function vanishing at `0`. -/
lemma summable_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p => ‖F (y s p) - F 0‖ := by
  have h0 : Tendsto (y s) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (summable_y hs).tendsto_cofinite_zero
  have h1 := hF.isBigO_sub.comp_tendsto h0
  have h2 := h1.norm_left.norm_right
  exact summable_of_isBigO (summable_y hs) (by simpa [Function.comp_def] using h2)

lemma term_pow (k : ℕ) (s : ℂ) (p : Nat.Primes) (e : ℕ) :
    LSeries.term (dsq k) s ((p : ℕ) ^ e) = (D k ((p : ℕ) ^ (2 * e)) : ℂ) * (y s p) ^ e := by
  have hp : (p : ℕ) ^ e ≠ 0 := pow_ne_zero _ p.2.ne_zero
  rw [LSeries.term_of_ne_zero hp, dsq, d_eq _ _ (pow_ne_zero _ hp), ← pow_mul, mul_comm e 2, y,
    Complex.cpow_neg, inv_pow, div_eq_mul_inv]
  congr 2
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul]

lemma term_mul (k : ℕ) (s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    LSeries.term (dsq k) s (m * n) = LSeries.term (dsq k) s m * LSeries.term (dsq k) s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn]
  simp only [dsq]
  rw [d_eq _ _ (pow_ne_zero _ (mul_ne_zero hm hn)), d_eq _ _ (pow_ne_zero _ hm),
    d_eq _ _ (pow_ne_zero _ hn), mul_pow, (D_mult k).map_mul_of_coprime (h.pow 2 2)]
  push_cast
  rw [Complex.natCast_mul_natCast_cpow]
  ring

lemma term_one (k : ℕ) (s : ℂ) : LSeries.term (dsq k) s 1 = 1 := by
  rw [LSeries.term_of_ne_zero one_ne_zero]
  simp [dsq, d, Nat.finMulAntidiag_one]

lemma term_hasSum (k : ℕ) {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    HasSum (fun e : ℕ => LSeries.term (dsq k) s ((p : ℕ) ^ e))
      (aeval (y s p) (P k) / (1 - y s p) ^ k) := by
  simp_rw [term_pow]
  exact D_sq_hasSum' k p.2 (norm_y_lt s hs p)

lemma norm_term (k : ℕ) (s : ℂ) (n : ℕ) :
    (‖LSeries.term (dsq k) s n‖ : ℂ) = LSeries.term (dsq k) (s.re : ℂ) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp [dsq, Complex.ofReal_cpow]

lemma diffAt (k : ℕ) : DifferentiableAt ℂ (fun z : ℂ => aeval z (P k) / (1 - z) ^ k) 0 := by
  refine DifferentiableAt.div (Polynomial.differentiable_aeval _ _) (by fun_prop) (by simp)

lemma summable_term (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => ‖LSeries.term (dsq k) s n‖ := by
  set g : ℕ → ℝ := fun n => ‖LSeries.term (dsq k) s n‖ with hg
  have hσ : 1 < ((s.re : ℂ)).re := by simpa using hs
  set h : Nat.Primes → ℝ := fun p =>
    ‖aeval (y (s.re : ℂ) p) (P k) / (1 - y (s.re : ℂ) p) ^ k - 1‖ with hh
  have hsum : Summable h := by
    have := summable_comp (diffAt k) hσ
    simpa [P_zero, hh] using this
  have hgs : ∀ p : Nat.Primes, Summable fun e => ‖g ((p : ℕ) ^ e)‖ := by
    intro p
    simp only [hg, norm_norm]
    exact (term_hasSum k (by linarith) p).summable.norm
  have hgt : ∀ p : Nat.Primes, ∑' e, g ((p : ℕ) ^ e) ≤ Real.exp (h p) := by
    intro p
    have h1 : ((∑' e, g ((p : ℕ) ^ e) : ℝ) : ℂ) =
        aeval (y (s.re : ℂ) p) (P k) / (1 - y (s.re : ℂ) p) ^ k := by
      rw [Complex.ofReal_tsum]
      simp only [hg, norm_term]
      exact (term_hasSum k (by linarith) p).tsum_eq
    have h2 : ∑' e, g ((p : ℕ) ^ e) - 1 ≤ h p := by
      rw [hh]
      simp only
      rw [← h1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact le_abs_self _
    linarith [Real.add_one_le_exp (h p)]
  refine summable_of_sum_range_le (c := Real.exp (∑' p, h p)) (fun n => norm_nonneg _) fun N => ?_
  have key := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (f := g)
    (by simp only [hg, term_one, norm_one]) (fun {m n} hc => by simp [hg, term_mul k s hc])
    (fun {p} hp => hgs ⟨p, hp⟩) N
  have h1 : ∑ i ∈ Finset.range N, g i ≤ ∏ p ∈ N.primesBelow, ∑' n, g (p ^ n) := by
    rw [← key.2.tsum_eq, tsum_subtype N.smoothNumbers g]
    have hs' : Summable (N.smoothNumbers.indicator g) := by
      rw [← summable_subtype_iff_indicator]; exact key.2.summable
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (hs'.sum_le_tsum (Finset.range N) fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) i)
    by_cases h0 : i = 0
    · subst h0
      simp [hg, Set.indicator_apply]
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h0)
        (Finset.mem_range.1 hi))]
  refine h1.trans ?_
  have h2 : ∏ p ∈ N.primesBelow, ∑' n, g (p ^ n)
      = ∏ p ∈ N.primesBelow.subtype Nat.Prime, ∑' n, g ((p : ℕ) ^ n) := by
    rw [Finset.prod_subtype_of_mem (f := fun p => ∑' n, g (p ^ n))]
    intro p hp
    exact Nat.prime_of_mem_primesBelow hp
  have h5 : ∀ t : Finset Nat.Primes, ∑ p ∈ t, h p ≤ ∑' p, h p :=
    fun t => hsum.sum_le_tsum t fun _ _ => norm_nonneg _
  rw [h2]
  calc _ ≤ ∏ p ∈ N.primesBelow.subtype Nat.Prime, Real.exp (h p) :=
        Finset.prod_le_prod (fun p _ => tsum_nonneg fun _ => norm_nonneg _) fun p _ => hgt p
    _ = Real.exp (∑ p ∈ N.primesBelow.subtype Nat.Prime, h p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (h5 _)

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h] at hz
  simp at hz

lemma hasProd_P (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p => aeval (y s p) (P k)) (LSeries (dsq k) s / riemannZeta s ^ k) := by
  have h1 := EulerProduct.eulerProduct_hasProd (f := LSeries.term (dsq k) s) (term_one k s)
    (fun {m n} h => term_mul k s h) (summable_term k hs) (by simp)
  have h2 := (riemannZeta_eulerProduct_hasProd hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  have h3 := h1.mul (h2.pow k)
  convert h3 using 1
  · ext p
    rw [(term_hasSum k (by linarith) p).tsum_eq, inv_inv]
    have := one_sub_ne (norm_y_lt s (by linarith) p)
    rw [show ((p : ℕ) : ℂ) ^ (-s) = y s p from rfl]
    field_simp
  · rw [LSeries, inv_pow, div_eq_mul_inv]

/-- The Euler product of the rational function `A / B`. -/
noncomputable def E (A B : ℤ[X]) (s : ℂ) : ℂ := ∏' p, (aeval (y s p) A / aeval (y s p) B)

lemma E_main {A B : ℤ[X]} {m : ℕ} (hAB : X ^ m ∣ A - B)
    (hB : ∀ z : ℂ, ‖z‖ < 1 → aeval z B ≠ 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ : 1 < m * σ) :
    DifferentiableOn ℂ (E A B) {s | σ < s.re} ∧
      ∀ s : ℂ, σ < s.re → Multipliable fun p => aeval (y s p) A / aeval (y s p) B := by
  obtain ⟨C, hC⟩ := hAB
  set ρ : ℝ := (2 : ℝ) ^ (-σ) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcont : ContinuousOn (fun z : ℂ => aeval z C / aeval z B) (Metric.closedBall 0 ρ) := by
    refine ContinuousOn.div (Polynomial.differentiable_aeval C).continuous.continuousOn
      (Polynomial.differentiable_aeval B).continuous.continuousOn fun z hz => hB z ?_
    rw [mem_closedBall_zero_iff] at hz
    linarith
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hcont
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hy : ∀ p : Nat.Primes, Differentiable ℂ fun s => y s p := by
    intro p
    have : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    intro s
    unfold y
    exact (differentiable_id.neg s).const_cpow (Or.inl this)
  have hd : ∀ p : Nat.Primes, DifferentiableOn ℂ
      (fun s => aeval (y s p) A / aeval (y s p) B) {s | σ < s.re} := by
    intro p
    have h1 : ∀ R : ℤ[X], Differentiable ℂ fun s => aeval (y s p) R := fun R =>
      (Polynomial.differentiable_aeval R).fun_comp (hy p)
    refine DifferentiableOn.fun_div (h1 A).differentiableOn (h1 B).differentiableOn fun s hs => ?_
    exact hB _ (norm_y_lt s (hσ0.trans hs) p)
  have hu : Summable fun p : Nat.Primes => K * (p : ℝ) ^ (-(m * σ)) :=
    (Nat.Primes.summable_rpow.2 (by linarith)).mul_left K
  have hbd : ∀ p : Nat.Primes, ∀ s ∈ {s : ℂ | σ < s.re},
      ‖aeval (y s p) A / aeval (y s p) B - 1‖ ≤ K * (p : ℝ) ^ (-(m * σ)) := by
    intro p s hs
    have hs' : σ < s.re := hs
    have hz := norm_y_lt s (hσ0.trans hs') p
    have hBz := hB _ hz
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.2.one_lt.le
    have hle : ‖y s p‖ ≤ (p : ℝ) ^ (-σ) := by
      rw [norm_y]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hle2 : ‖y s p‖ ≤ ρ := by
      refine hle.trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.2.two_le) (by linarith)
    have h1 : aeval (y s p) A / aeval (y s p) B - 1
        = (y s p) ^ m * (aeval (y s p) C / aeval (y s p) B) := by
      have : aeval (y s p) A - aeval (y s p) B = (y s p) ^ m * aeval (y s p) C := by
        rw [← map_sub, hC]; simp
      field_simp
      exact this
    have h2 := hK _ (mem_closedBall_zero_iff.2 hle2)
    have h3 : ‖y s p‖ ^ m ≤ (p : ℝ) ^ (-(m * σ)) := by
      calc _ ≤ ((p : ℝ) ^ (-σ)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hle m
        _ = _ := by rw [← Real.rpow_mul_natCast (by linarith)]; congr 1; ring
    rw [h1, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul h2 h3 (by positivity) ((norm_nonneg _).trans h2)
  have key := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (p : Nat.Primes) (s : ℂ) => aeval (y s p) A / aeval (y s p) B - 1) hU hu
    (Filter.Eventually.of_forall hbd)
    (fun p => (hd p).continuousOn.sub continuousOn_const)
  simp only [add_sub_cancel] at key
  constructor
  · refine TendstoLocallyUniformlyOn.differentiableOn
      (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 key)
      (Filter.Eventually.of_forall fun t => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun p _ => hd p
  · intro s hs
    exact (key.hasProd hs).multipliable

lemma zeta_mer (w : ℂ) : MeromorphicAt riemannZeta w := by
  by_cases hw : w = 1
  · subst hw
    have h1 : MeromorphicAt (fun s => (s - 1) * riemannZeta s) 1 := by
      have : AnalyticAt ℂ (Function.update (fun s => (s - 1) * riemannZeta s) 1 1) 1 := by
        refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z ≠ 1 := hz
          have : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) z :=
            (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s - 1) z).mul
              (differentiableAt_riemannZeta hz')
          refine this.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ne.mem_nhds hz'] with u hu
          exact Function.update_of_ne hu _ _
        · exact continuousAt_update_same.2 riemannZeta_residue_one
      refine this.meromorphicAt.congr ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Function.update_of_ne hu _ _
    have h2 : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹) 1 :=
      (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) 1).meromorphicAt.inv
    refine (h2.mul h1).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have : u - 1 ≠ 0 := sub_ne_zero.2 hu
    simp only [Pi.mul_apply]
    field_simp
  · exact (analyticOn_riemannZeta w hw).meromorphicAt

lemma zeta_mul_mer {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    MeromorphicAt (fun s : ℂ => riemannZeta (m * s)) w := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine (zeta_mer (m * w)).comp_analyticAt (g := fun s : ℂ => (m : ℂ) * s) ?_
  fun_prop

lemma zeta_mul_an {m : ℕ} {w : ℂ} (h : (m : ℂ) * w ≠ 1) :
    AnalyticAt ℂ (fun s : ℂ => riemannZeta (m * s)) w := by
  refine AnalyticAt.fun_comp (g := riemannZeta) (f := fun s : ℂ => (m : ℂ) * s)
    (analyticOn_riemannZeta _ h) ?_
  fun_prop

lemma zeta_mul_prod {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    1 < ((m : ℂ) * s).re ∧ HasProd (fun p => (1 - y s p ^ m)⁻¹) (riemannZeta (m * s)) := by
  have h1 : 1 < ((m : ℂ) * s).re := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  refine ⟨h1, ?_⟩
  convert riemannZeta_eulerProduct_hasProd h1 using 4 with p
  rw [y, ← Complex.cpow_nat_mul]
  congr 1
  ring

lemma binom_dvd (Y : ℤ[X]) (n : ℕ) : Y ^ 2 ∣ (1 - Y) ^ n - 1 + (n : ℤ[X]) * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (1 - Y) + n, ?_⟩
    have : (1 - Y) ^ n = Y ^ 2 * c + 1 - n * Y := by linear_combination hc
    rw [pow_succ, this]
    push_cast
    ring

/-- The series is a product of zeta values and an Euler product converging for `Re s > 1/m`. -/
def Cl (k m : ℕ) : Prop := ∃ (A B : ℤ[X]) (Φ : ℂ → ℂ), P k ∣ A ∧
  (∀ z : ℂ, ‖z‖ < 1 → aeval z B ≠ 0) ∧ X ^ m ∣ A - B ∧ B.coeff 0 = 1 ∧
  (∀ w, MeromorphicAt Φ w) ∧
  (∀ w : ℂ, (∀ j : ℕ, 1 ≤ j → riemannZeta (j * w) ≠ 0 ∧ (j : ℂ) * w ≠ 1) → AnalyticAt ℂ Φ w) ∧
  ∀ s : ℂ, 1 < s.re → LSeries (dsq k) s = Φ s * E A B s

lemma Cl_one (k : ℕ) : Cl k 1 := by
  refine ⟨P k, 1, fun s => riemannZeta s ^ k, dvd_rfl, by simp, by simpa using X_dvd k, by simp,
    fun w => (zeta_mer w).pow k, fun w hw => ?_, fun s hs => ?_⟩
  · have := (hw 1 le_rfl).2
    simp only [Nat.cast_one, one_mul] at this
    exact (analyticOn_riemannZeta w this).pow k
  · have := (hasProd_P k hs).tprod_eq
    simp only [E, map_one, div_one]
    rw [this]
    have := riemannZeta_ne_zero_of_one_lt_re hs
    field_simp

lemma Cl_succ (k m : ℕ) (hm : 1 ≤ m) (h : Cl k m) : Cl k (m + 1) := by
  obtain ⟨A, B, Φ, hPA, hB, hAB, hB0, hΦ, hΦa, hL⟩ := h
  have hmul : ∀ s : ℂ, 1 < s.re → Multipliable fun p => aeval (y s p) A / aeval (y s p) B := by
    intro s hs
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine (E_main hAB hB (σ := (1 + s.re) / 2) (by linarith) (by nlinarith)).2 s (by linarith)
  obtain ⟨C, hC⟩ := hAB
  have hA0 : A.coeff 0 = 1 := by
    have : A = B + X ^ m * C := by rw [← hC]; ring
    rw [this, coeff_add, hB0, mul_coeff_zero, coeff_X_pow]
    simp [show ¬ (0 = m) by omega]
  have hY : ∀ n : ℕ, X ^ (m + 1) ∣ (1 - (X : ℤ[X]) ^ m) ^ n - 1 + (n : ℤ[X]) * X ^ m := fun n =>
    (pow_dvd_pow X (by omega : m + 1 ≤ m * 2)).trans (by rw [pow_mul]; exact binom_dvd _ n)
  have hball : ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 → aeval z ((1 - (X : ℤ[X]) ^ m) ^ n) ≠ 0 := by
    intro n z hz
    simp only [map_pow, map_sub, map_one, aeval_X]
    refine pow_ne_zero _ (one_sub_ne ?_)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  rcases le_total 0 (C.coeff 0) with hc | hc
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
    refine ⟨A * (1 - X ^ m) ^ n, B, fun s => Φ s * riemannZeta (m * s) ^ n,
      hPA.mul_right _, hB, ?_, hB0, fun w => (hΦ w).mul ((zeta_mul_mer hm w).pow n),
      fun w hw => (hΦa w hw).mul ((zeta_mul_an (hw m hm).2).pow n), fun s hs => ?_⟩
    · have h1 : (X : ℤ[X]) ∣ C - (n : ℤ[X]) * A := by
        rw [X_dvd_iff, coeff_sub, mul_coeff_zero, hA0, hn]
        simp
      have h2 : X ^ (m + 1) ∣ X ^ m * (C - (n : ℤ[X]) * A) := by
        rw [pow_succ]; exact mul_dvd_mul_left _ h1
      convert dvd_add h2 ((hY n).mul_left A) using 1
      linear_combination hC
    · obtain ⟨h1, h2⟩ := zeta_mul_prod hm hs
      have h0 := riemannZeta_ne_zero_of_one_lt_re h1
      have h3 := (hmul s hs).hasProd.mul ((h2.inv₀ h0).pow n)
      have h4 : E (A * (1 - X ^ m) ^ n) B s = E A B s * ((riemannZeta (m * s))⁻¹) ^ n := by
        rw [← E] at h3
        rw [← h3.tprod_eq, E]
        congr 1
        ext p
        simp only [map_mul, map_pow, map_sub, map_one, aeval_X, inv_inv]
        ring
      rw [hL s hs, h4, inv_pow]
      field_simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hc)
    refine ⟨A, B * (1 - X ^ m) ^ n, fun s => Φ s * (riemannZeta (m * s) ^ n)⁻¹,
      hPA, fun z hz => ?_, ?_, ?_, fun w => (hΦ w).mul ((zeta_mul_mer hm w).pow n).inv,
      fun w hw => (hΦa w hw).mul (((zeta_mul_an (hw m hm).2).pow n).inv
        (pow_ne_zero _ (hw m hm).1)), fun s hs => ?_⟩
    · rw [map_mul]
      exact mul_ne_zero (hB z hz) (hball n z hz)
    · have h1 : (X : ℤ[X]) ∣ C + (n : ℤ[X]) * B := by
        rw [X_dvd_iff, coeff_add, mul_coeff_zero, hB0]
        simp
        omega
      have h2 : X ^ (m + 1) ∣ X ^ m * (C + (n : ℤ[X]) * B) := by
        rw [pow_succ]; exact mul_dvd_mul_left _ h1
      convert dvd_sub h2 ((hY n).mul_left B) using 1
      linear_combination hC
    · rw [mul_coeff_zero, hB0, coeff_zero_eq_eval_zero]
      simp [show m ≠ 0 by omega]
    · obtain ⟨h1, h2⟩ := zeta_mul_prod hm hs
      have h0 := riemannZeta_ne_zero_of_one_lt_re h1
      have h3 := (hmul s hs).hasProd.mul (h2.pow n)
      have h4 : E A (B * (1 - X ^ m) ^ n) s = E A B s * riemannZeta (m * s) ^ n := by
        rw [← E] at h3
        rw [← h3.tprod_eq, E]
        congr 1
        ext p
        simp only [map_mul, map_pow, map_sub, map_one, aeval_X]
        rw [inv_pow, ← div_eq_mul_inv, div_div]
      rw [hL s hs, h4]
      field_simp

lemma Cl_all (k m : ℕ) (hm : 1 ≤ m) : Cl k m := by
  induction m, hm using Nat.le_induction with
  | base => exact Cl_one k
  | succ m hm ih => exact Cl_succ k m hm ih

/-- A root of `P k` in the unit disc, written as `exp (-w₀)` with `w₀` not real. -/
lemma exists_root (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ aeval (Complex.exp (-(c + Real.pi * Complex.I))) (P k) = 0 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set θ : ℝ := Real.pi / (2 * k) with hθ
  have hpi := Real.pi_pos
  have h0 : 0 < θ := by positivity
  have h1 : θ < Real.pi / 4 := by
    rw [hθ]
    exact div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht0 : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)
  have ht1 : Real.tan θ < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h1
  set t := Real.tan θ with ht
  refine ⟨-Real.log (t ^ 2), ?_, ?_⟩
  · have : Real.log (t ^ 2) < 0 := Real.log_neg (by positivity) (by nlinarith)
    linarith
  · have hx : Complex.exp (-(((-Real.log (t ^ 2) : ℝ) : ℂ) + Real.pi * Complex.I))
        = ((t : ℂ) * Complex.I) ^ 2 := by
      rw [neg_add, Complex.exp_add, Complex.exp_neg (Real.pi * Complex.I), Complex.exp_pi_mul_I]
      rw [← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
      rw [mul_pow, Complex.I_sq]
      push_cast
      norm_num
    rw [hx, P_spec]
    have hc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos.ne'
    have htc : (t : ℂ) * Real.cos θ = Real.sin θ := by
      rw [← Complex.ofReal_mul, ht, Real.tan_mul_cos hcos.ne']
    have hp : (1 + (t : ℂ) * Complex.I) * Real.cos θ = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      linear_combination Complex.I * htc
    have hm : (1 - (t : ℂ) * Complex.I) * Real.cos θ = Complex.exp (-(θ * Complex.I)) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      linear_combination -Complex.I * htc
    have hkθ : (k : ℂ) * (θ * Complex.I) = Real.pi / 2 * Complex.I := by
      have : (k : ℝ) * θ = Real.pi / 2 := by rw [hθ]; field_simp
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, this]
      push_cast
      ring
    have hsum : ((1 - (t : ℂ) * Complex.I) ^ k + (1 + (t : ℂ) * Complex.I) ^ k)
        * (Real.cos θ : ℂ) ^ k = 0 := by
      rw [add_mul, ← mul_pow, ← mul_pow, hp, hm, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        mul_neg, hkθ, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    rcases mul_eq_zero.1 hsum with h | h
    · rw [h, mul_zero]
    · exact absurd h (pow_ne_zero _ hc)

lemma good_infinite (c : ℝ) (hc : 0 < c) :
    {p : Nat.Primes | ∀ j : ℕ, 1 ≤ j → riemannZeta (j * ((c + Real.pi * Complex.I) /
      (Real.log p : ℂ))) ≠ 0}.Infinite := by
  intro hfin
  set w : ℂ := c + Real.pi * Complex.I with hw
  have hwre : w.re = c := by simp [hw]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hwre
    simp at hwre
    linarith
  set Z : Set ℝ := {r : ℝ | r ∈ Set.Icc 0 (1 / c) ∧ riemannZeta (r * w) = 0} with hZ
  have hZf : Z.Finite := by
    have hcomp : IsCompact ((fun r : ℝ => (r : ℂ) * w) '' Set.Icc 0 (1 / c)) :=
      isCompact_Icc.image (by fun_prop)
    have h1 := hcomp.inter_riemannZetaZeros_finite
    refine Set.Finite.of_finite_image (f := fun r : ℝ => (r : ℂ) * w) (h1.subset ?_) ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr.1, rfl⟩, hr.2⟩
    · intro a _ b _ hab
      have := mul_right_cancel₀ hw0 hab
      exact_mod_cast this
  have : Finite Z := hZf
  have hlog : ∀ p : Nat.Primes, 0 < Real.log p := fun p =>
    Real.log_pos (by exact_mod_cast p.2.one_lt)
  refine Nat.Primes.not_summable_one_div (hfin.summable_compl_iff.1 ?_)
  set T : Set Nat.Primes := {p : Nat.Primes | ∀ j : ℕ, 1 ≤ j → riemannZeta (j * (w /
      (Real.log p : ℂ))) ≠ 0}ᶜ with hT
  have hbad : ∀ p : T, ∃ x : Z × ℕ, 0 < (x.1 : ℝ) ∧
        Real.log (p : Nat.Primes) = x.2 * (1 / (x.1 : ℝ)) := by
    rintro ⟨p, hp⟩
    simp only [hT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨j, hj, hz⟩ := hp
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hl := hlog p
    have hr : (((j / Real.log p : ℝ) : ℂ)) * w = j * (w / (Real.log p : ℂ)) := by
      push_cast
      ring
    refine ⟨(⟨j / Real.log p, ⟨by positivity, ?_⟩, by rw [hr]; exact hz⟩, j), by
      simp only; positivity, ?_⟩
    · by_contra hcon
      push Not at hcon
      refine riemannZeta_ne_zero_of_one_le_re ?_ (hr ▸ hz)
      rw [Complex.re_ofReal_mul, hwre]
      rw [div_lt_iff₀ hc] at hcon
      exact hcon.le
    · simp only
      field_simp
  choose φ hφ0 hφ using hbad
  have hexp : ∀ p : T, (1 / ((p : Nat.Primes) : ℝ)) = Real.exp (-(1 / ((φ p).1 : ℝ))) ^ (φ p).2 := by
    intro p
    rw [← Real.exp_nat_mul, mul_neg, ← hφ p, Real.exp_neg, Real.exp_log, one_div]
    exact_mod_cast (p : Nat.Primes).2.pos
  have hinj : Function.Injective φ := by
    intro p q hpq
    have h1 := hexp p
    rw [hpq, ← hexp q] at h1
    have h2 : ((p : Nat.Primes) : ℝ) = (q : Nat.Primes) := by
      simpa using h1
    exact Subtype.ext (Subtype.ext (by exact_mod_cast h2))
  let F : Z × ℕ → ℝ := fun x => if 0 < (x.1 : ℝ) then Real.exp (-(1 / (x.1 : ℝ))) ^ x.2 else 0
  have hF : Summable F := by
    refine (summable_prod_of_nonneg fun x => ?_).2 ⟨fun r => ?_, Summable.of_finite⟩
    · simp only [F, Pi.zero_apply]
      split_ifs <;> positivity
    · by_cases hr : 0 < (r : ℝ)
      · simp only [F, hr, if_true]
        refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
        refine (Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero
        have : 0 < 1 / (r : ℝ) := by positivity
        linarith
      · simp only [F, hr, if_false]
        exact summable_zero
  refine (hF.comp_injective hinj).congr fun p => ?_
  simp only [Function.comp, F, hφ0 p, if_true]
  exact (hexp p).symm

lemma LSeries_ne (k : ℕ) {σ : ℝ} (hσ : 1 < σ) : LSeries (dsq k) (σ : ℂ) ≠ 0 := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h1 : LSeries (dsq k) (σ : ℂ) = ((∑' n, ‖LSeries.term (dsq k) (σ : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun n => ?_
    rw [norm_term, Complex.ofReal_re]
  have h2 := (summable_term k hs).le_tsum 1 (fun _ _ => norm_nonneg _)
  rw [term_one, norm_one] at h2
  rw [h1]
  have : (∑' n, ‖LSeries.term (dsq k) (σ : ℂ) n‖) ≠ 0 := by linarith
  exact_mod_cast this

lemma no_ext (k : ℕ) (hk : 3 ≤ k) (G : ℂ → ℂ) (hG : MeromorphicOn G Set.univ)
    (hGL : ∀ s : ℂ, 1 < s.re → G s = LSeries (dsq k) s) : False := by
  have hre1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rcases (hG 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have h2 : meromorphicOrderAt G 2 = ⊤ := by
      by_contra hne
      exact hG.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ 2) (Set.mem_univ 0) hne (meromorphicOrderAt_eq_top_iff.2 h0)
    rw [meromorphicOrderAt_eq_top_iff] at h2
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 2) (𝓝[≠] 2) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 2 2 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : (2 : ℝ) < x := hx
        intro h
        have : (x : ℂ) = ((2 : ℝ) : ℂ) := by simpa using h
        exact hx'.ne' (by exact_mod_cast this)
    obtain ⟨x, hx1, hx2⟩ := ((ht.eventually h2).and self_mem_nhdsWithin).exists
    have hx2' : (2 : ℝ) < x := hx2
    rw [hGL _ (by simp; linarith)] at hx1
    exact LSeries_ne k (by linarith) hx1
  · obtain ⟨c, hc, hroot⟩ := exists_root k hk
    set w : ℂ := c + Real.pi * Complex.I with hw
    have hwre : w.re = c := by simp [hw]
    have hwim : w.im = Real.pi := by simp [hw]
    have hlog : ∀ p : Nat.Primes, 0 < Real.log p := fun p =>
      Real.log_pos (by exact_mod_cast p.2.one_lt)
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hwre
      simp at hwre
      linarith
    have hlim : Tendsto (fun p : Nat.Primes => w / (Real.log p : ℂ)) cofinite (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun p => ?_⟩
      · have h1 : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop := by
          rw [← Nat.cofinite_eq_atTop]
          exact Subtype.val_injective.tendsto_cofinite
        have h2 : Tendsto (fun p : Nat.Primes => (Real.log p)⁻¹) cofinite (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h1))
        have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).const_mul w
        simpa [div_eq_mul_inv, Function.comp_def] using h3
      · have : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast (hlog p).ne'
        exact div_ne_zero hw0 this
    have hev := hlim.eventually (h0.and (hG 0 trivial).eventually_analyticAt)
    obtain ⟨p, hgood, hGne, hGan⟩ : ∃ p : Nat.Primes,
        (∀ j : ℕ, 1 ≤ j → riemannZeta (j * (w / (Real.log p : ℂ))) ≠ 0) ∧
        G (w / (Real.log p : ℂ)) ≠ 0 ∧ AnalyticAt ℂ G (w / (Real.log p : ℂ)) := by
      have := (Set.Infinite.frequently_cofinite (good_infinite c hc)).and_eventually hev
      obtain ⟨p, hp1, hp2⟩ := this.exists
      exact ⟨p, hp1, hp2.1, hp2.2⟩
    set s := w / (Real.log p : ℂ) with hs
    have hl := hlog p
    have hsre : s.re = c / Real.log p := by rw [hs, Complex.div_ofReal_re, hwre]
    have hsim : s.im = Real.pi / Real.log p := by rw [hs, Complex.div_ofReal_im, hwim]
    have hspos : 0 < s.re := by rw [hsre]; positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / s.re)
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    obtain ⟨A, B, Φ, hPA, hB, hAB, -, hΦ, hΦa, hL⟩ := Cl_all k m hm1
    set σ : ℝ := min (s.re / 2) 1 with hσ
    have hσ0 : 0 < σ := lt_min (by linarith) one_pos
    have hmσ : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have hσs : σ < s.re := (min_le_left _ _).trans_lt (by linarith)
    have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hEm : ∃ τ : ℝ, 0 < τ ∧ τ < s.re ∧ τ < 2 ∧ 1 < m * τ := by
      rw [div_lt_iff₀ hspos] at hm
      rcases le_total (s.re) 2 with h | h
      · exact ⟨3 / 4 * s.re, by linarith, by linarith, by linarith, by linarith⟩
      · exact ⟨3 / 2, by norm_num, by linarith, by norm_num, by linarith⟩
    obtain ⟨τ, hτ0, hτs, hτ2, hmτ⟩ := hEm
    have hEd := (E_main hAB hB hτ0 hmτ).1
    set U : Set ℂ := {s | τ < s.re} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hEa : ∀ z ∈ U, AnalyticAt ℂ (E A B) z := fun z hz =>
      hEd.analyticAt (hUo.mem_nhds hz)
    have hfm : MeromorphicOn (fun z => G z - Φ z * E A B z) U := fun z hz =>
      (hG z trivial).sub ((hΦ z).mul (hEa z hz).meromorphicAt)
    have hord2 : meromorphicOrderAt (fun z => G z - Φ z * E A B z) 2 = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hre1.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with z hz
      rw [hGL z hz, hL z hz, sub_self]
    have hUc : IsPreconnected U := (convex_halfSpace_re_gt τ).isPreconnected
    have hords : meromorphicOrderAt (fun z => G z - Φ z * E A B z) s = ⊤ := by
      by_contra hne
      exact hfm.meromorphicOrderAt_ne_top_of_isPreconnected hUc
        (show s ∈ U from hτs) (show (2 : ℂ) ∈ U by simpa [hU] using hτ2) hne hord2
    rw [meromorphicOrderAt_eq_top_iff] at hords
    have hΦs : AnalyticAt ℂ Φ s := by
      refine hΦa s fun j hj => ⟨hgood j hj, fun h => ?_⟩
      have h1 := congrArg Complex.im h
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        Complex.one_im, hsim] at h1
      have : (0 : ℝ) < j := by exact_mod_cast hj
      have : 0 < (j : ℝ) * (Real.pi / Real.log p) := by
        have := Real.pi_pos
        positivity
      linarith
    have hEs : E A B s = 0 := by
      refine tprod_of_exists_eq_zero ⟨p, ?_⟩
      have hy : y s p = Complex.exp (-w) := by
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
        rw [y, Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
        congr 1
        have : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
        rw [hs]
        field_simp
      obtain ⟨R, hR⟩ := hPA
      rw [hy, hR, map_mul, hroot, zero_mul, zero_div]
    have hcont : ContinuousAt (fun z => G z - Φ z * E A B z) s :=
      hGan.continuousAt.sub (hΦs.continuousAt.mul (hEa s hτs).continuousAt)
    have hzero : G s - Φ s * E A B s = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by filter_upwards [hords] with z hz using hz.symm))
    rw [hEs, mul_zero, sub_zero] at hzero
    exact hGne hzero

lemma k_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (dsq 2) s = riemannZeta s ^ 3 / riemannZeta (2 * s) := by
  have h1 := hasProd_P 2 hs
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  obtain ⟨h2, h3⟩ := zeta_mul_prod (m := 2) (by norm_num) hs
  have hz2 := riemannZeta_ne_zero_of_one_lt_re h2
  have h4 := (riemannZeta_eulerProduct_hasProd hs).mul (h3.inv₀ hz2)
  have h5 : (fun p => aeval (y s p) (P 2)) =
      fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * ((1 - y s p ^ 2)⁻¹)⁻¹ := by
    ext p
    have := one_sub_ne (norm_y_lt s (by linarith) p)
    rw [show ((p : ℕ) : ℂ) ^ (-s) = y s p from rfl]
    simp only [P, PQ, map_add, map_mul, map_one, map_zero, aeval_X]
    field_simp
    ring
  rw [h5] at h1
  have h6 := h1.unique h4
  push_cast at h6 hz2
  rw [div_eq_iff (pow_ne_zero _ hz)] at h6
  rw [h6]
  field_simp

end OMA.P_mo_294998_c2


open OMA.S_mo_294998_c2 OMA.P_mo_294998_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_294998_c2.main := by
  refine ⟨fun k s hs => ?_, fun s hs => k_two hs, fun k hk ⟨G, hG, hGL⟩ => no_ext k hk G hG hGL⟩
  have h1 := hasProd_P k hs
  have h2 : factor k s = fun p => Polynomial.aeval (y s p) (P k) := funext fun p => factor_eq k s p
  refine ⟨(summable_term k hs).of_norm, h2 ▸ h1.multipliable, ?_⟩
  rw [h2, h1.tprod_eq]
  have := riemannZeta_ne_zero_of_one_lt_re hs
  field_simp
