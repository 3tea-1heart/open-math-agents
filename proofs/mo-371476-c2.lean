import OMAStatements.S_mo_371476_c2

namespace OMA.P_mo_371476_c2
open OMA.S_mo_371476_c2 Filter Topology MeasureTheory
open scoped NNReal ContDiff

/-- the character `e^{inx}` -/
noncomputable def e (n : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * n * x)

lemma e_norm (n : ℤ) (x : ℝ) : ‖e n x‖ = 1 := by
  have : Complex.I * n * x = ((n * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, this, Complex.norm_exp_ofReal_mul_I]

lemma e_cont (n : ℤ) : Continuous (e n) := by unfold e; fun_prop

lemma e_add (m n : ℤ) (x : ℝ) : e (m + n) x = e m x * e n x := by
  simp only [e]; rw [← Complex.exp_add]; push_cast; ring_nf

lemma e_sub_arg (n : ℤ) (x y : ℝ) : e n (x - y) = e n x * e (-n) y := by
  simp only [e]; rw [← Complex.exp_add]; push_cast; ring_nf

lemma e_conj (n : ℤ) (x : ℝ) : (starRingEnd ℂ) (e n x) = e (-n) x := by
  simp only [e]; rw [← Complex.exp_conj]; simp

lemma e_zero (x : ℝ) : e 0 x = 1 := by simp [e]

lemma e_pi (n : ℤ) : e n Real.pi = e n (-Real.pi) := by
  simp only [e]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

lemma e_int (n : ℤ) : ∫ y in (-Real.pi)..Real.pi, e n y = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [e_zero]
    rw [intervalIntegral.integral_const]
    simp; ring
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    have h2 := e_pi n
    simp only [e] at *
    rw [this, h2]; simp

/-- number of pairs with given difference -/
def r (N : ℕ) (m : ℤ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - p.2 = m)).card

lemma r_eq (N : ℕ) (m : ℤ) : (r N m : ℤ) = max (N - |m|) 0 := by
  have : r N m = (Finset.Ico (max m 0).toNat (min (N + m) N).toNat).card := by
    unfold r
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp; simp at hp ⊢; omega
    · intro p hp q hq h
      simp at hp hq
      ext <;> omega
    · intro k hk
      simp at hk
      exact ⟨(k, ((k : ℤ) - m).toNat), by simp; omega, rfl⟩
  rw [this, Nat.card_Ico]
  rcases abs_cases m with h | h <;> omega

lemma fejer (T : Finset ℤ) (b : ℤ → ℂ) (M : ℝ) (hM : ∀ x, ‖∑ n ∈ T, b n * e n x‖ ≤ M)
    (N : ℕ) (c : ℤ) (x : ℝ) : ‖∑ n ∈ T, (r N (n - c) : ℂ) * (b n * e n x)‖ ≤ N * M := by
  set D : ℝ → ℂ := fun y => ∑ k ∈ Finset.range N, e k y with hD
  have hDc : Continuous D := continuous_finsetSum _ fun k _ => e_cont k
  have hDD : ∀ y, D y * (starRingEnd ℂ) (D y) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, e ((p.1 : ℤ) - p.2) y := by
    intro y
    simp only [hD, map_sum, e_conj]
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← e_add]; rfl
  have h1 : ∫ y in (-Real.pi)..Real.pi, ‖D y‖ ^ 2 = 2 * Real.pi * N := by
    have : ((∫ y in (-Real.pi)..Real.pi, ‖D y‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi * N : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have : ∀ y, ((‖D y‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, e ((p.1 : ℤ) - p.2) y := by
        intro y; rw [← hDD, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [this]
      rw [intervalIntegral.integral_finsetSum fun p _ => (e_cont _).intervalIntegrable _ _]
      simp_rw [e_int]
      rw [← Finset.sum_filter, Finset.sum_const]
      have h := r_eq N 0
      simp at h
      unfold r at h
      rw [h]; simp; ring
    exact_mod_cast this
  have h2 : ∫ y in (-Real.pi)..Real.pi,
      (D y * (starRingEnd ℂ) (D y)) * e c y * (∑ n ∈ T, b n * e n (x - y)) =
      2 * Real.pi * ∑ n ∈ T, (r N (n - c) : ℂ) * (b n * e n x) := by
    have : ∀ y, (D y * (starRingEnd ℂ) (D y)) * e c y * (∑ n ∈ T, b n * e n (x - y)) =
        ∑ n ∈ T, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (b n * e n x) * e ((p.1 : ℤ) - p.2 + c + -n) y := by
      intro y
      rw [hDD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [e_sub_arg, e_add, e_add]; ring
    simp_rw [this]
    have ci : ∀ n (p : ℕ × ℕ), Continuous fun y =>
        (b n * e n x) * e ((p.1 : ℤ) - p.2 + c + -n) y :=
      fun n p => continuous_const.mul (e_cont _)
    rw [intervalIntegral.integral_finsetSum fun n _ => Continuous.intervalIntegrable
      (continuous_finsetSum _ fun p _ => ci n p) _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finsetSum fun p _ => Continuous.intervalIntegrable
      (ci n p) _ _]
    simp_rw [intervalIntegral.integral_const_mul, e_int]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const]
    have : (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - p.2 + c + -n = 0) =
        (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - p.2 = n - c) :=
      Finset.filter_congr fun p _ => by constructor <;> intro h <;> linarith
    rw [this]; unfold r; simp; ring
  have h3 : ‖∫ y in (-Real.pi)..Real.pi,
      (D y * (starRingEnd ℂ) (D y)) * e c y * (∑ n ∈ T, b n * e n (x - y))‖ ≤
      ∫ y in (-Real.pi)..Real.pi, ‖D y‖ ^ 2 * M := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
    · refine Eventually.of_forall fun y _ => ?_
      rw [norm_mul, norm_mul, norm_mul, e_norm, RCLike.norm_conj, mul_one, ← sq]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h2, intervalIntegral.integral_mul_const, h1, norm_mul] at h3
  have hp : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    exact abs_of_pos (by positivity)
  rw [hp, mul_assoc (2 * Real.pi) (N : ℝ) M] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- one-sided projection of a dyadic piece; `σ = 1` or `-1` -/
lemma proj (T : Finset ℤ) (b : ℤ → ℂ) (M : ℝ) (hM : ∀ x, ‖∑ n ∈ T, b n * e n x‖ ≤ M)
    (m : ℕ) (hm : 0 < m) (hb : ∀ n, b n ≠ 0 → (m : ℤ) ≤ |n| ∧ |n| ≤ 4 * m)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    ‖∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0)‖ ≤ 5 * M := by
  have h3 := fejer T b M hM (3 * m) (2 * m * σ) x
  have h2 := fejer T b M hM (2 * m) (2 * m * σ) x
  have key : (m : ℂ) * ∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0) =
      ∑ n ∈ T, (r (3 * m) (n - 2 * m * σ) : ℂ) * (b n * e n x) -
      ∑ n ∈ T, (r (2 * m) (n - 2 * m * σ) : ℂ) * (b n * e n x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : b n = 0
    · simp [h0]
    obtain ⟨h4, h5⟩ := hb n h0
    have e3 := r_eq (3 * m) (n - 2 * m * σ)
    have e2 := r_eq (2 * m) (n - 2 * m * σ)
    push_cast at e3 e2
    have : (r (3 * m) (n - 2 * m * σ) : ℤ) = r (2 * m) (n - 2 * m * σ) +
        if 0 < σ * n then (m : ℤ) else 0 := by
      rw [e3, e2]
      rcases hσ with rfl | rfl <;> split_ifs with h <;>
      rcases abs_cases n with h6 | h6 <;>
      [rcases abs_cases (n - 2 * m * 1) with h7 | h7; rcases abs_cases (n - 2 * m * 1) with h7 | h7;
       rcases abs_cases (n - 2 * m * 1) with h7 | h7; rcases abs_cases (n - 2 * m * 1) with h7 | h7;
       rcases abs_cases (n - 2 * m * -1) with h7 | h7; rcases abs_cases (n - 2 * m * -1) with h7 | h7;
       rcases abs_cases (n - 2 * m * -1) with h7 | h7; rcases abs_cases (n - 2 * m * -1) with h7 | h7] <;>
      omega
    have : (r (3 * m) (n - 2 * m * σ) : ℂ) = r (2 * m) (n - 2 * m * σ) +
        if 0 < σ * n then (m : ℂ) else 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    rw [this]; split_ifs <;> ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * ‖∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0)‖ ≤ m * (5 * M) := by
    calc _ = ‖(m : ℂ) * ∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0)‖ := by
            rw [norm_mul]; simp
      _ ≤ _ := by
        rw [key]; refine (norm_sub_le _ _).trans ?_
        push_cast at h3 h2; linarith
  exact le_of_mul_le_mul_left this hm'

lemma single (T : Finset ℤ) (b : ℤ → ℂ) (M : ℝ) (hM : ∀ x, ‖∑ n ∈ T, b n * e n x‖ ≤ M)
    (hb : ∀ n, b n ≠ 0 → |n| ≤ 1)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    ‖∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0)‖ ≤ 5 * M := by
  have h1 := fejer T b M hM 1 σ x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have : ∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0) =
      ∑ n ∈ T, (r 1 (n - σ) : ℂ) * (b n * e n x) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : b n = 0
    · simp [h0]
    have h4 := abs_le.1 (hb n h0)
    have e1 := r_eq 1 (n - σ)
    have : (r 1 (n - σ) : ℤ) = if 0 < σ * n then 1 else 0 := by
      rw [e1]
      rcases hσ with rfl | rfl <;> split_ifs with h
      · have : n = 1 := by omega
        subst this; simp
      · have := neg_le_abs (n - 1); push_cast; omega
      · have : n = -1 := by omega
        subst this; simp
      · have := le_abs_self (n - -1); push_cast; omega
    have : (r 1 (n - σ) : ℂ) = if 0 < σ * n then 1 else 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    rw [this]; split_ifs <;> ring
  rw [this]; push_cast at h1; linarith

lemma dyadic_supp {χ : ℝ → ℝ} (h : IsCutoff χ) (j : ℕ) (n : ℤ) (hn : dyadic χ (j + 1) n ≠ 0) :
    ((2 ^ j : ℕ) : ℤ) ≤ |n| ∧ |n| ≤ 4 * (2 ^ j : ℕ) := by
  obtain ⟨-, h1, h2⟩ := h
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hp' : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  constructor
  · by_contra hlt
    push Not at hlt
    have hl : |(n : ℝ)| < 2 ^ j := by exact_mod_cast hlt
    apply hn
    simp only [dyadic]
    rw [h1, h1, sub_self]
    · rw [abs_div, abs_of_pos hp, div_le_one hp]; exact hl.le
    · rw [abs_div, abs_of_pos hp', div_le_one hp', pow_succ]; linarith
  · by_contra hlt
    push Not at hlt
    have hl : 4 * 2 ^ j < |(n : ℝ)| := by exact_mod_cast hlt
    apply hn
    simp only [dyadic]
    rw [h2, h2, sub_self]
    · rw [abs_div, abs_of_pos hp, le_div_iff₀ hp]; linarith
    · rw [abs_div, abs_of_pos hp', le_div_iff₀ hp', pow_succ]; linarith

lemma dyadic_zero_supp {χ : ℝ → ℝ} (h : IsCutoff χ) (n : ℤ) (hn : dyadic χ 0 n ≠ 0) :
    |n| ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have : (2 : ℤ) ≤ |n| := by omega
  exact hn (h.2.2 _ (by exact_mod_cast this))

lemma block_eq {χ : ℝ → ℝ} (h : IsCutoff χ) (j : ℕ) : ∃ T : Finset ℤ, ∀ a x,
    block χ a j x = ∑ n ∈ T, ((dyadic χ j n : ℂ) * a n) * e n x := by
  refine ⟨Finset.Icc (-(4 * 2 ^ j)) (4 * 2 ^ j), fun a x => ?_⟩
  unfold block
  rw [tsum_eq_sum]
  · rfl
  intro n hn
  have : dyadic χ j n = 0 := by
    by_contra h0
    apply hn
    rw [Finset.mem_Icc, ← abs_le]
    cases j with
    | zero => have := dyadic_zero_supp h n h0; simp; omega
    | succ j =>
      have := (dyadic_supp h j n h0).2
      push_cast at this
      rw [pow_succ]; have : (0 : ℤ) < 2 ^ j := by positivity
      omega
  simp [this]

lemma block_bound {χ : ℝ → ℝ} (h : IsCutoff χ) (a : ℤ → ℂ) (j : ℕ) (M : ℝ)
    (hM : ∀ x, ‖block χ a j x‖ ≤ M) (x : ℝ) : ‖block χ (hilbert a) j x‖ ≤ 10 * M := by
  obtain ⟨T, hT⟩ := block_eq h j
  simp_rw [hT] at hM ⊢
  set b : ℤ → ℂ := fun n => (dyadic χ j n : ℂ) * a n with hb
  have hs : ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ‖∑ n ∈ T, (if 0 < σ * n then b n * e n x else 0)‖ ≤ 5 * M := by
    intro σ hσ
    have hne : ∀ n, b n ≠ 0 → dyadic χ j n ≠ 0 := fun n hn h0 => hn (by simp [hb, h0])
    cases j with
    | zero => exact single T b M hM (fun n hn => dyadic_zero_supp h n (hne n hn)) σ hσ x
    | succ j =>
      have hb' := fun n hn => dyadic_supp h j n (hne n hn)
      exact proj T b M hM (2 ^ j) (by positivity) hb' σ hσ x
  have : ∑ n ∈ T, ((dyadic χ j n : ℂ) * hilbert a n) * e n x =
      -Complex.I * ∑ n ∈ T, (if 0 < 1 * n then b n * e n x else 0) +
      Complex.I * ∑ n ∈ T, (if 0 < -1 * n then b n * e n x else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hilbert, hb]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [Int.sign_eq_neg_one_of_neg hn, if_neg (by omega), if_pos (by omega)]; push_cast; ring
    · subst hn; simp
    · rw [Int.sign_eq_one_of_pos hn, if_pos (by omega), if_neg (by omega)]; push_cast; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul]
  linarith [hs 1 (Or.inl rfl), hs (-1) (Or.inr rfl)]

lemma partB (χ : ℝ → ℝ) (h : IsCutoff χ) : ∃ C : ℝ≥0, ∀ a : ℤ → ℂ, MemBesov χ a →
      MemBesov χ (hilbert a) ∧ besovNorm χ (hilbert a) ≤ C * besovNorm χ a := by
  refine ⟨10, fun a ha => ?_⟩
  have key : besovNorm χ (hilbert a) ≤ ((10 : ℝ≥0) : ENNReal) * besovNorm χ a := by
    have hfin : besovNorm χ a ≠ ⊤ := ne_of_lt ha
    refine iSup_le fun j => iSup_le fun x => ?_
    have hM : ∀ x, ‖block χ a j x‖ ≤ (besovNorm χ a).toReal := by
      intro x
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hfin
        (le_iSup₂ (f := fun (j : ℕ) (x : ℝ) => ‖block χ a j x‖ₑ) j x)
    have := block_bound h a j _ hM x
    rw [← ENNReal.ofReal_toReal hfin, ← ofReal_norm,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using this)
  exact ⟨key.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha), key⟩

end OMA.P_mo_371476_c2

namespace OMA.P_mo_371476_c2
open OMA.S_mo_371476_c2 Filter Topology MeasureTheory
open scoped NNReal ContDiff

/-- the symmetrised integrand -/
noncomputable def F (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (Real.cot (t / 2) : ℂ) * (f (x - t) - f (x + t))

lemma lip (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖f x - f y‖ ≤ L * |x - y| := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdp : Function.Periodic (deriv f) (2 * Real.pi) := by
    intro x
    have : (fun y => f (y + 2 * Real.pi)) = f := funext hp
    rw [← deriv_comp_add_const, this]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 (2 * Real.pi))
    hd.continuousOn
  have hC' : ∀ x, ‖deriv f x‖ ≤ C := by
    intro x
    obtain ⟨y, hy, h⟩ := hdp.exists_mem_Ico₀ (by positivity) x
    rw [h]; exact hC y ⟨hy.1, hy.2.le⟩
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  refine ⟨C, h0, fun x y => ?_⟩
  have := lipschitzWith_of_nnnorm_deriv_le (C := ⟨C, h0⟩) (hf.differentiable one_ne_zero)
    (fun x => hC' x)
  have := this.dist_le_mul x y
  rwa [dist_eq_norm, Real.dist_eq] at this

lemma cot_bound {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.pi) : |Real.cot (t / 2)| ≤ Real.pi / t := by
  have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
  have hp := Real.pi_pos
  have h2 : 0 < 2 / Real.pi * (t / 2) := by positivity
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos (h2.trans_le h)]
  calc _ ≤ 1 / Real.sin (t / 2) := by
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (h2.trans_le h).le
    _ ≤ 1 / (2 / Real.pi * (t / 2)) := by gcongr
    _ = _ := by field_simp

lemma F_bound {f : ℝ → ℂ} {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) (x : ℝ)
    {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.pi) : ‖F f x t‖ ≤ 2 * Real.pi * L := by
  have h := hL (x - t) (x + t)
  have : |x - t - (x + t)| = 2 * t := by
    rw [show x - t - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [this] at h
  rw [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ (Real.pi / t) * (L * (2 * t)) :=
        mul_le_mul (cot_bound h0 h1) h (norm_nonneg _) (by have := Real.pi_pos; positivity)
    _ = _ := by field_simp

lemma cot_meas : Measurable (fun t : ℝ => (Real.cot (t / 2) : ℂ)) := by
  simp_rw [Real.cot_eq_cos_div_sin]
  exact Complex.measurable_ofReal.comp (by fun_prop)

lemma F_meas {f : ℝ → ℂ} (hf : Continuous f) : Measurable (Function.uncurry (F f)) := by
  unfold F Function.uncurry
  exact (cot_meas.comp measurable_snd).mul (by fun_prop)

lemma F_int {f : ℝ → ℂ} (hf : Continuous f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) : IntervalIntegrable (F f x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := 2 * Real.pi * L) (by simp)
    ((F_meas hf).comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact F_bound hL0 hL x (ha.trans_lt ht.1) (ht.2.trans hb)

lemma cot_cont {ε : ℝ} (h : 0 < ε) :
    ContinuousOn (fun t : ℝ => (Real.cot (t / 2) : ℂ)) (Set.Icc ε Real.pi) := by
  simp_rw [Real.cot_eq_cos_div_sin]
  refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro t ht
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, ht.1])).ne'

lemma trunc_eq {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < Real.pi) :
    truncated f ε x = (1 / (2 * Real.pi) : ℝ) * ∫ t in ε..Real.pi, F f x t := by
  set G : ℝ → ℂ := fun y => (Real.cot ((x - y) / 2) : ℂ) * f y with hG
  have hset : {y : ℝ | ε < |x - y| ∧ |x - y| < Real.pi} =
      Set.Ioo (x - Real.pi) (x - ε) ∪ Set.Ioo (x + ε) (x + Real.pi) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨h2, h3⟩
      rcases abs_cases (x - y) with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
      · rw [abs_of_pos (by linarith)]; constructor <;> linarith
      · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have i1 : IntervalIntegrable (fun t => G (x - t)) volume ε Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h1.le]
    simp only [hG, sub_sub_cancel]
    exact (cot_cont h0).mul (by fun_prop)
  have i2 : IntervalIntegrable (fun t => G (x + t)) volume ε Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h1.le]
    have : (fun t => G (x + t)) = fun t => -(Real.cot (t / 2) : ℂ) * f (x + t) := by
      funext t
      simp only [hG]
      rw [show (x - (x + t)) / 2 = -(t / 2) by ring]
      simp [Real.cot_eq_cos_div_sin, div_neg]
    rw [this]
    exact (cot_cont h0).neg.mul (by fun_prop)
  have j1 : IntervalIntegrable G volume (x - Real.pi) (x - ε) := by
    have := (i1.comp_sub_left x).symm
    simpa using this
  have j2 : IntervalIntegrable G volume (x + ε) (x + Real.pi) := by
    have := i2.comp_sub_right x
    simpa [add_comm] using this
  have k1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 j1
  have k2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 j2
  unfold truncated
  congr 1
  rw [hset, setIntegral_union _ measurableSet_Ioo k1 k2]
  · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_sub_left G x, ← intervalIntegral.integral_comp_add_left G x,
      ← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hG, F]
    rw [show (x - (x + t)) / 2 = -(t / 2) by ring, sub_sub_cancel]
    simp [Real.cot_eq_cos_div_sin, div_neg]; ring
  · rw [Set.disjoint_left]
    intro y hy hy'
    linarith [hy.2, hy'.1]

lemma cot_sin (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun t => Real.cot (t / 2) * Real.sin (n * t)) volume 0 Real.pi ∧
    ∫ t in (0 : ℝ)..Real.pi, Real.cot (t / 2) * Real.sin (n * t) = Real.pi := by
  have step : ∀ m : ℕ, ∀ t ∈ Set.uIoc 0 Real.pi,
      Real.cot (t / 2) * Real.sin ((m + 1 : ℕ) * t) =
      Real.cot (t / 2) * Real.sin (m * t) + (Real.cos ((m + 1 : ℕ) * t) + Real.cos (m * t)) := by
    intro m t ht
    rw [Set.uIoc_of_le Real.pi_pos.le] at ht
    have hs : Real.sin (t / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, ht.1])).ne'
    have h1 := Real.sin_sub_sin ((m + 1 : ℕ) * t) (m * t)
    have h2 := Real.cos_add_cos ((m + 1 : ℕ) * t) (m * t)
    have h3 : (((m + 1 : ℕ) : ℝ) * t - m * t) / 2 = t / 2 := by push_cast; ring
    rw [h3] at h1 h2
    generalize (((m + 1 : ℕ) : ℝ) * t + m * t) / 2 = w at h1 h2
    have h4 : Real.sin ((m + 1 : ℕ) * t) =
        Real.sin (m * t) + 2 * Real.sin (t / 2) * Real.cos w := by linarith
    rw [h2, h4, Real.cot_eq_cos_div_sin]
    generalize Real.sin (m * t) = u
    field_simp
  have hcos : ∀ m : ℕ, ∫ t in (0 : ℝ)..Real.pi, Real.cos (m * t) = if m = 0 then Real.pi else 0 := by
    intro m
    split_ifs with h
    · subst h; simp
    · have : (m : ℝ) ≠ 0 := by exact_mod_cast h
      rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) this]
      simp [Real.sin_nat_mul_pi]
  have ci : ∀ m : ℕ, IntervalIntegrable (fun t => Real.cos (m * t)) volume 0 Real.pi :=
    fun m => Continuous.intervalIntegrable (by fun_prop) _ _
  induction n with
  | zero => omega
  | succ m ih =>
    have hi : IntervalIntegrable (fun t => Real.cot (t / 2) * Real.sin (m * t)) volume 0 Real.pi ∧
        ∫ t in (0 : ℝ)..Real.pi, Real.cot (t / 2) * Real.sin (m * t) =
          if m = 0 then 0 else Real.pi := by
      by_cases h : m = 0
      · subst h; simp
      · simpa [h] using ih (by omega)
    constructor
    · exact (hi.1.add ((ci (m + 1)).add (ci m))).congr fun t ht => (step m t ht).symm
    · rw [intervalIntegral.integral_congr_ae (Eventually.of_forall (step m)),
        intervalIntegral.integral_add hi.1 ((ci (m + 1)).add (ci m)),
        intervalIntegral.integral_add (ci (m + 1)) (ci m), hi.2, hcos, hcos]
      by_cases h : m = 0 <;> simp [h]

lemma cot_sin_int (n : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cot (t / 2) * Real.sin (n * t) = Real.pi * n.sign := by
  rcases lt_trichotomy n 0 with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
    have := (cot_sin k (by omega)).2
    rw [Int.sign_eq_neg_one_of_neg h]
    simp [neg_mul, Real.sin_neg, this]
  · subst h; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.natAbs, by omega⟩
    have := (cot_sin k (by omega)).2
    rw [Int.sign_eq_one_of_pos h]
    simpa using this

/-- shifting a periodic function multiplies its coefficients by a character -/
lemma shift {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi)) (n : ℤ) (s : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, f (x + s) * Complex.exp (-(Complex.I * n * x)) =
      Complex.exp (Complex.I * n * s) *
        ∫ x in (-Real.pi)..Real.pi, f x * Complex.exp (-(Complex.I * n * x)) := by
  set h : ℝ → ℂ := fun x => f x * Complex.exp (-(Complex.I * n * x)) with hh
  have hper : Function.Periodic h (2 * Real.pi) := by
    intro x
    simp only [hh, hp x]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
  have h1 : ∀ x : ℝ, f (x + s) * Complex.exp (-(Complex.I * n * x)) =
      Complex.exp (Complex.I * n * s) * h (x + s) := by
    intro x
    simp only [hh]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  congr 1
  have := hper.intervalIntegral_add_eq (-Real.pi + s) (-Real.pi)
  rw [show -Real.pi + s + 2 * Real.pi = Real.pi + s by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
  exact this

lemma partA (f : ℝ → ℂ) (hf1 : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
      ∃ g : ℝ → ℂ, Continuous g ∧ Function.Periodic g (2 * Real.pi) ∧ IsHilbertTransform f g ∧
        ∀ n, coeff g n = hilbert (coeff f) n := by
  have hf := hf1.continuous
  have hpi := Real.pi_pos
  obtain ⟨L, hL0, hL⟩ := lip f hf1 hp
  refine ⟨fun x => (1 / (2 * Real.pi) : ℝ) * ∫ t in (0 : ℝ)..Real.pi, F f x t, ?_, ?_, ?_, ?_⟩
  · refine continuous_const.mul ?_
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 2 * Real.pi * L)
      (fun x => ((F_meas hf).comp measurable_prodMk_left).aestronglyMeasurable) ?_ (by simp) ?_
    · intro x
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hpi.le] at ht
      exact F_bound hL0 hL x ht.1 ht.2
    · refine Eventually.of_forall fun t _ => ?_
      unfold F; fun_prop
  · intro x
    have : ∀ t, F f (x + 2 * Real.pi) t = F f x t := by
      intro t
      unfold F
      rw [show x + 2 * Real.pi - t = x - t + 2 * Real.pi by ring,
        show x + 2 * Real.pi + t = x + t + 2 * Real.pi by ring, hp, hp]
    simp_rw [this]
  · intro x
    have h1 : (fun ε => (1 / (2 * Real.pi) : ℝ) * ∫ t in ε..Real.pi, F f x t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => truncated f ε x := by
      filter_upwards [Ioo_mem_nhdsGT hpi] with ε hε
      exact (trunc_eq hf x hε.1 hε.2).symm
    refine Tendsto.congr' h1 (Tendsto.const_mul _ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun ε : ℝ => 2 * Real.pi * L * ε) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => 2 * Real.pi * L * ε := by fun_prop
      have := this.tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [Ioo_mem_nhdsGT hpi] with ε hε
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (F_int hf hL0 hL x le_rfl hε.1.le hε.2.le) (F_int hf hL0 hL x hε.1.le hε.2.le le_rfl)
    rw [← h3, sub_add_cancel_right, norm_neg]
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε)
      (f := F f x) (C := 2 * Real.pi * L) (fun t ht => by
        rw [Set.uIoc_of_le hε.1.le] at ht
        exact F_bound hL0 hL x ht.1 (ht.2.trans hε.2.le))
    rwa [sub_zero, abs_of_pos hε.1] at h4
  · intro n
    set I : ℂ := ∫ x in (-Real.pi)..Real.pi, f x * Complex.exp (-(Complex.I * n * x)) with hI
    have hswap : ∫ x in (-Real.pi)..Real.pi, ∫ t in Set.Ioc 0 Real.pi,
          F f x t * Complex.exp (-(Complex.I * n * x)) =
        ∫ t in Set.Ioc 0 Real.pi, ∫ x in (-Real.pi)..Real.pi,
          F f x t * Complex.exp (-(Complex.I * n * x)) := by
      apply intervalIntegral_integral_swap
      rw [Measure.prod_restrict]
      refine Measure.integrableOn_of_bounded (M := 2 * Real.pi * L) ?_ ?_ ?_
      · rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top (by simp [Set.uIoc]) (by simp)).ne
      · refine Measurable.aestronglyMeasurable ?_
        exact (F_meas hf).mul (by fun_prop)
      · filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioc)] with p hp'
        have : ‖Complex.exp (-(Complex.I * n * (p.1 : ℂ)))‖ = 1 := by
          rw [show -(Complex.I * n * (p.1 : ℂ)) = ((-(n * p.1) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        simp only [Function.uncurry]
        rw [norm_mul, this, mul_one]
        exact F_bound hL0 hL _ hp'.2.1 hp'.2.2
    have hinner : ∀ t : ℝ, ∫ x in (-Real.pi)..Real.pi,
        F f x t * Complex.exp (-(Complex.I * n * x)) =
        (-2 * Complex.I * I) * ((Real.cot (t / 2) * Real.sin (n * t) : ℝ) : ℂ) := by
      intro t
      have e1 := shift hp n (-t)
      have e2 := shift hp n t
      have : ∀ x : ℝ, F f x t * Complex.exp (-(Complex.I * n * x)) =
          (Real.cot (t / 2) : ℂ) * (f (x + -t) * Complex.exp (-(Complex.I * n * x)) -
            f (x + t) * Complex.exp (-(Complex.I * n * x))) := by
        intro x; unfold F; rw [← sub_eq_add_neg]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), e1, e2, ← hI]
      have a1 : Complex.exp (Complex.I * n * t) =
          Complex.cos (n * t) + Complex.sin (n * t) * Complex.I := by
        rw [← Complex.exp_mul_I]; ring_nf
      have a2 : Complex.exp (Complex.I * n * ((-t : ℝ) : ℂ)) =
          Complex.cos (n * t) - Complex.sin (n * t) * Complex.I := by
        rw [show Complex.I * n * ((-t : ℝ) : ℂ) = (-(n * t)) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      rw [a1, a2]; push_cast; ring
    have hout : ∫ x in (-Real.pi)..Real.pi, (∫ t in (0 : ℝ)..Real.pi, F f x t) *
        Complex.exp (-(Complex.I * n * x)) = (-2 * Complex.I * I) * (Real.pi * n.sign) := by
      simp_rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hpi.le]
      rw [hswap]
      simp_rw [hinner]
      rw [← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, cot_sin_int]
      push_cast; ring
    simp only [coeff, hilbert]
    simp_rw [mul_assoc ((1 / (2 * Real.pi) : ℝ) : ℂ)]
    rw [intervalIntegral.integral_const_mul, hout, ← hI]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast; field_simp

end OMA.P_mo_371476_c2

theorem OMA.solution : type_of% @OMA.S_mo_371476_c2.main := by
  exact ⟨OMA.P_mo_371476_c2.partA, OMA.P_mo_371476_c2.partB⟩
