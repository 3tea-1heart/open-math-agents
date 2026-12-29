import OMAReductions.R_oeis_a211200_R1_H1_R1_H2_R1

-- Step oeis-a211200.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a211200.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →     ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

-- Credit: @tarnhold, @Pampasgras, @survexman, @justinehler
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d72260b917098d0e812ca4d8a59c98c5503dc7/reductions/oeis-a211200.R1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/84f09ca9/proofs/oeis-a343087.R1.H2.R1.H1.R1.H1.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9aee5bc201f7163b2b24dc76dd95a0a17a27d232/proofs/oeis-a211200.R1.H1.R1.H1.lean
/-!
This extends the earlier small-divisor comparison and order test cited
above. For any 1 < p ≤ 600 dividing k with p² ≤ k and k ≥ 55, it finds
a prime q < k with p(k − q) ≤ (q − p) H(q) log H(q). It is enough
to use the two divisors k and k/p. The 693 intervals cover 55 to 2^227.
The kernel verifies all endpoints and prime witnesses. Above that range
Bertrand works uniformly because H(q) log H(q) ≥ 2 · 226 · 4 / 3.
The proof places no upper bound on the exponent.
-/

namespace RecordPrimeCover

/-- The following harmonic estimates and witness comparison are adapted from @tarnhold’s R1. -/
lemma H_one : OMA.S_oeis_a211200.H 1 = 1 := by
  unfold OMA.S_oeis_a211200.H
  norm_num

lemma H_succ (n : ℕ) :
    OMA.S_oeis_a211200.H (n + 1) = OMA.S_oeis_a211200.H n + 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold OMA.S_oeis_a211200.H
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]
    omega

lemma H_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 1 + d := ⟨n - 1, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, H_one]
  | succ d ih =>
    have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((1 + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma H_pos {n : ℕ} (hn : 1 ≤ n) : 0 < OMA.S_oeis_a211200.H n := by
  linarith [H_ge_one hn]

lemma H_mono {m n : ℕ} (hmn : m ≤ n) :
    OMA.S_oeis_a211200.H m ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((m + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hHp_ge1 : 1 ≤ OMA.S_oeis_a211200.H p := H_ge_one hp
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hle_den : (p : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le hp_pos hle_den
    have hinv_Hp : 1 / (p : ℝ) ≤ (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      have hpos_inv : 0 ≤ 1 / (p : ℝ) := by positivity
      nlinarith
    have hcast : ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p =
        (((p + d : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p +
          (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      push_cast
      ring
    linarith

lemma exp_inv_succ_le {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 ≤ Real.exp (- (1 / ((m + 1 : ℕ) : ℝ))) :=
    Real.add_one_le_exp (- (1 / ((m + 1 : ℕ) : ℝ)))
  have hsub : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hsub, Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
  rw [le_inv_comm₀ (by positivity) hexp_pos] at h1
  have hinv_eq : ((m : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
    inv_div (m : ℝ) ((m + 1 : ℕ) : ℝ)
  linarith

lemma exp_H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ, Real.exp_add]
    have hstep := exp_inv_succ_le (m := p + d) (by omega)
    have hexp_pos : 0 ≤ Real.exp (OMA.S_oeis_a211200.H (p + d)) := le_of_lt (Real.exp_pos _)
    have hexp_step_pos : 0 ≤ Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) := le_of_lt (Real.exp_pos _)
    have hmul : Real.exp (OMA.S_oeis_a211200.H (p + d)) *
          Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) ≤
        ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) :=
      mul_le_mul ihd hstep hexp_step_pos (by positivity)
    have hpd_pos : (0 : ℝ) < ((p + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + d by omega)
    have hsimp : ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) =
        ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
      field_simp
    linarith

lemma H_sub_le {p k : ℕ} (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤
      ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hsub1 : p + d - p = d := by omega
    have hsub2 : (p + d) + 1 - p = d + 1 := by omega
    rw [hsub1] at ihd
    rw [hsub2]
    have hden : ((p + 1 : ℕ) : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p + 1 ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hp1_pos hden
    have hadd : ((d : ℝ) / ((p + 1 : ℕ) : ℝ)) + 1 / ((p + 1 : ℕ) : ℝ) =
        ((d + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    linarith

lemma log_H_le {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.log (OMA.S_oeis_a211200.H k) ≤
      Real.log (OMA.S_oeis_a211200.H p) +
        (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
  have hHp : 0 < OMA.S_oeis_a211200.H p := H_pos hp
  have hHk : 0 < OMA.S_oeis_a211200.H k := H_pos (by omega)
  have hdiv : 0 < OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p := div_pos hHk hHp
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt hHk) (ne_of_gt hHp)] at hlog
  have hsub : OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p - 1 =
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
    field_simp
  linarith

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair (by exact ne_of_lt hp.one_lt)]
  ring

lemma sigma_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hle : 1 ^ 1 ≤ ∑ d ∈ n.divisors, d ^ 1 :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (d ^ 1)) hmem
  omega

lemma f_le_of_witness {p k : ℕ} {A L C : ℝ}
    (hp2 : 2 ≤ p) (hpk : p ≤ k)
    (hA1 : 1 < A) (hA_le : A ≤ OMA.S_oeis_a211200.H p)
    (hL_pos : 0 < L) (hL_le : L ≤ Real.log (OMA.S_oeis_a211200.H p))
    (hC1 : 1 ≤ C)
    (hC_log : 1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A * L) ≤ C)
    (hC_sig : C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ)) :
    OMA.S_oeis_a211200.f k ≤ OMA.S_oeis_a211200.f p := by
  unfold OMA.S_oeis_a211200.f
  apply Nat.floor_mono
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hHp_pos : 0 < OMA.S_oeis_a211200.H p := by linarith
  have hlogHp_pos : 0 < Real.log (OMA.S_oeis_a211200.H p) := lt_of_lt_of_le hL_pos hL_le
  have hHk_le1 : OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p :=
    H_le_mul hp1 hpk
  have hHk_le : OMA.S_oeis_a211200.H k ≤ C * ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
    have hprod_nonneg : 0 ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by positivity
    nlinarith
  set δ : ℝ := ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hdiff_le : OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤ δ := H_sub_le hpk
  have hdiff_nonneg : 0 ≤ OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p :=
    sub_nonneg.mpr (H_mono hpk)
  have hAL_le : A * L ≤ OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p) :=
    mul_le_mul hA_le hL_le (le_of_lt hL_pos) (le_of_lt hHp_pos)
  have hquot_le : (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
        (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ δ / (A * L) := by
    calc
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))
        ≤ δ / (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) :=
          div_le_div_of_nonneg_right hdiff_le (by positivity)
      _ ≤ δ / (A * L) :=
          div_le_div_of_nonneg_left hδ_nonneg (by positivity) hAL_le
  have hlog_le : Real.log (OMA.S_oeis_a211200.H k) ≤ C * Real.log (OMA.S_oeis_a211200.H p) := by
    have hbase := log_H_le hp1 hpk
    have hrew : Real.log (OMA.S_oeis_a211200.H p) +
          (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p =
        Real.log (OMA.S_oeis_a211200.H p) *
          (1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
            (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))) := by
      field_simp
    rw [hrew] at hbase
    have h1_le_C : 1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ C := by
      linarith
    exact le_trans hbase (by nlinarith)
  have hexp_le : Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := exp_H_le_mul hp1 hpk
  have hlogHk_nonneg : 0 ≤ Real.log (OMA.S_oeis_a211200.H k) :=
    Real.log_nonneg (H_ge_one (by omega))
  have hprod_le : Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k) ≤
      C * ((k : ℝ) / (p : ℝ)) *
        (Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)) := by
    have hm := mul_le_mul hexp_le hlog_le hlogHk_nonneg (by positivity)
    linarith
  set Np : ℝ := OMA.S_oeis_a211200.H p +
    Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)
  set Nk : ℝ := OMA.S_oeis_a211200.H k +
    Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k)
  have hNk_le : Nk ≤ C * ((k : ℝ) / (p : ℝ)) * Np := by
    dsimp [Nk, Np]
    linarith
  have hNp_pos : 0 ≤ Np := by
    dsimp [Np]
    positivity
  have hsig_p_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos hp1
  have hsig_k_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos (by omega)
  rw [div_le_div_iff₀ hsig_k_pos hsig_p_pos]
  have h1 : Nk * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hNk_le (le_of_lt hsig_p_pos)
  have h2 : (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) ≤
      ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    rw [div_eq_mul_inv]
    have hmul_p : (C * ((k : ℝ) * (p : ℝ)⁻¹) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) * (p : ℝ) =
        C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
      field_simp
    nlinarith
  have h3 : (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) =
      Np * (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) := by ring
  nlinarith

end RecordPrimeCover

namespace RecordPrimeCover

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp


/-- The order of w^s modulo any prime divisor of q is 2^(a+1). -/
theorem byOrder {q a w s : ℕ} (hq : 3 ≤ q) (hodd : q % 2 ≠ 0)
    (hsq : q < 2^(a+1) * 2^(a+1))
    (hpow : w^(s*2^a) % q = q - 1) : q.Prime := by
  by_contra hn
  let r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ q := Nat.minFac_dvd q
  have hr2 : r * r ≤ q := by
    simpa [r, sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! h
    rw [show r = 2 by omega] at hd
    exact hodd (Nat.mod_eq_zero_of_dvd hd)
  have : Fact r.Prime := ⟨hr⟩
  let x := (w : ZMod r)^s
  have hpow' : w^(s*2^a) + 1 ≡ 0 [MOD q] := by
    show (w^(s*2^a) + 1) % q = 0 % q
    rw [Nat.add_mod, hpow, Nat.mod_eq_of_lt (by omega : 1 < q),
      show q - 1 + 1 = q by omega, Nat.mod_self, Nat.zero_mod]
  have hx : x^(2^a) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := (ZMod.natCast_eq_natCast_iff _ _ r).mpr (hpow'.of_dvd hd)
    simpa [x, pow_mul] using h
  have hne : x^(2^a) ≠ 1 := by
    intro he
    have h : ((2 : ℕ) : ZMod r) = 0 := by
      calc
        _ = 1 + 1 := by norm_num
        _ = x^(2^a) + 1 := by rw [he]
        _ = 0 := by rw [hx, neg_add_cancel]
    have hrd := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hrd
    omega
  have he : x^(2^(a+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hx]
    norm_num
  have horder : orderOf x = 2^(a+1) := orderOf_eq_prime_pow hne he
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : 2^(a+1) ≠ 0)] at he
    exact zero_ne_one he
  have hxord := ZMod.orderOf_dvd_card_sub_one hx0
  rw [horder] at hxord
  have hl := Nat.le_of_dvd (by omega : 0 < r-1) hxord
  have := Nat.mul_le_mul (show 2^(a+1) ≤ r by omega) (show 2^(a+1) ≤ r by omega)
  omega

def primeTest (q t w : ℕ) : Bool :=
  if t == 0 then smallOK q else
  let a := t - 1
  let e := (q / 2^t) * 2^a
  decide (3 ≤ q) && (q % 2 != 0) && decide (q < 2^(a+1) * 2^(a+1)) &&
    decide (e < 2^228) && (powMod q 228 w e 1 == q - 1)

theorem primeTest_sound {q t w : ℕ} (h : primeTest q t w = true) : q.Prime := by
  unfold primeTest at h
  split at h
  · exact small_sound q h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hq, ho⟩, hs⟩, he⟩, hp⟩ := h
    rw [powMod_eq _ _ _ _ _ he, one_mul] at hp
    exact byOrder hq ho hs hp

end RecordPrimeCover

open OMA.S_oeis_a211200

namespace RecordPrimeCover

/-- Two divisors already give the required lower bound. -/
theorem sig {p k : ℕ} (hp : 1 < p) (hk : 0 < k) (hd : p ∣ k) :
    (p+1)*k ≤ p * ArithmeticFunction.sigma 1 k := by
  obtain ⟨d,rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hk
  have hd' : d < p*d := by nlinarith
  have hsub : ({p*d,d} : Finset ℕ) ⊆ (p*d).divisors := by
    intro x hx
    rw [Nat.mem_divisors]
    refine ⟨?_, hk.ne'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact dvd_refl _
    · exact dvd_mul_left _ _
  have hsum : p*d+d ≤ ArithmeticFunction.sigma 1 (p*d) := by
    rw [ArithmeticFunction.sigma_apply]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => m^1) hsub
      (fun _ _ _ => Nat.zero_le _)
    simpa [Finset.sum_pair hd'.ne'] using h
  convert Nat.mul_le_mul_left p hsum using 1
  ring

theorem harmonic_bounds {q b j : ℕ} (hb : 5 ≤ b) (hbq : 2^b ≤ q)
    (hj : 3 * 11^j ≤ 2*b * 4^j) :
    (2 * (b:ℝ) / 3 ≤ H q) ∧ (j:ℝ) ≤ Real.log (H q) := by
  have hH : (2 * (b:ℝ) / 3 ≤ H q) := by
    have hc : (2:ℝ)^b ≤ ((q+1:ℕ) : ℝ) := by exact_mod_cast hbq.trans (Nat.le_succ q)
    calc
      _ ≤ (b:ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left (show 2/3 ≤ Real.log 2 by
          linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) b)
        linarith
      _ = Real.log ((2:ℝ)^b) := (Real.log_pow _ _).symm
      _ ≤ Real.log ((q+1:ℕ) : ℝ) := Real.log_le_log (by positivity) hc
      _ ≤ H q := by
        simpa only [H, harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv,
          Rat.cast_natCast] using log_add_one_le_harmonic q
  refine ⟨hH, ?_⟩
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast hb
  apply (Real.le_log_iff_exp_le (by linarith : 0 < H q)).mpr
  calc
    _ = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ ((11:ℝ)/4)^j := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 2*(b:ℝ)/3 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_comm _ (3:ℝ)]
      exact_mod_cast hj
    _ ≤ H q := hH

def Good (p k : ℕ) : Prop :=
  ∃ q b j : ℕ, q.Prime ∧ q < k ∧ p ≤ q ∧ 5 ≤ b ∧ 2^b ≤ q ∧
    0 < j ∧ 3 * 11^j ≤ 2*b * 4^j ∧ 3*p*(k-q) ≤ 2*b*j*(q-p)

theorem noRecord {p k : ℕ} (hp : 1 < p) (hd : p ∣ k) (hg : Good p k) :
    ¬ IsRecordIndex k := by
  obtain ⟨q,b,j,hq,hk,hpq,hb,hbq,hj,hbj,hgap⟩ := hg
  obtain ⟨hH,hlog⟩ := harmonic_bounds hb hbq hbj
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : (5:ℝ) ≤ b := by exact_mod_cast hb
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hS : ((p:ℝ)+1)*k ≤ p * (ArithmeticFunction.sigma 1 k : ℝ) := by
    exact_mod_cast sig hp (by omega) hd
  have hg' : 3*(p:ℝ)*((k-q:ℕ):ℝ) ≤ 2*(b:ℝ)*j*((q-p:ℕ):ℝ) := by
    exact_mod_cast hgap
  let C := 1 + ((q:ℝ)-p)/(p*((q:ℝ)+1))
  intro hr
  apply (hr.2 q (by omega) hk).not_ge
  refine f_le_of_witness hq.two_le hk.le (by linarith) hH hj0 hlog
    (C := C) ?_ ?_ ?_
  · exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  · dsimp [C]
    rw [add_le_add_iff_left]
    push_cast
    rw [Nat.cast_sub hpq] at hg'
    field_simp
    nlinarith only [hg']
  · rw [sigma_one_prime hq, Nat.cast_add, Nat.cast_one]
    dsimp [C]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℝ) q)]

end RecordPrimeCover

namespace RecordPrimeCover

/-- Each row covers all k from the previous endpoint, exclusive, to hi.
The prime q is no larger than the previous endpoint. -/
structure Row where
  q : ℕ
  t : ℕ
  w : ℕ
  b : ℕ
  j : ℕ
  limit : ℕ
  hi : ℕ

def covers : ℕ → List Row → Bool
  | lo, [] => decide (2^227 ≤ lo)
  | lo, ⟨q,t,w,b,j,m,hi⟩ :: rest =>
    primeTest q t w && decide (q ≤ lo) && decide (m ≤ q) &&
    decide (5 ≤ b) && decide (2^b ≤ q) && decide (0 < j) &&
    decide (3 * 11^j ≤ 2*b * 4^j) && decide (600 ≤ m ∨ hi < (m+1)*(m+1)) &&
    decide (3*m*(hi-q) ≤ 2*b*j*(q-m)) && covers hi rest

theorem finite {p k : ℕ} (hp : p ≤ 600) (hs : p^2 ≤ k) (hk : k ≤ 2^227)
    {lo : ℕ} {rows : List Row} (hl : lo < k) (hc : covers lo rows = true) : Good p k := by
  induction rows generalizing lo with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    omega
  | cons r rs ih =>
    obtain ⟨q,t,w,b,j,m,hi⟩ := r
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hq⟩,hm⟩,hb⟩,hbq⟩,hj⟩,hbj⟩,hu⟩,hg⟩,hr⟩ := hc
    by_cases h : k ≤ hi
    · have hpm : p ≤ m := by
        rcases hu with hu | hu
        · omega
        · by_contra! hgt
          rw [sq] at hs
          have := Nat.mul_le_mul (show m+1 ≤ p from hgt) (show m+1 ≤ p from hgt)
          omega
      refine ⟨q,b,j,primeTest_sound ht,by omega,hpm.trans hm,hb,hbq,hj,hbj,?_⟩
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hpm) (Nat.sub_le_sub_right h q)).trans
        (hg.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hpm q)))
    · exact ih (by omega) hr

/-- Past the cover the factor of two in Bertrand's theorem is sufficient. -/
theorem beyond {p k : ℕ} (hp : p ≤ 600) (hk : 2^227 < k) : Good p k := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ((k-1)/2) (by omega)
  have he : 2^226 ≤ q := by omega
  refine ⟨q,226,4,hq,by omega,by omega,by decide,he,by decide,by decide,?_⟩
  have h : 3*p*(k-q) ≤ 3*600*q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) (by omega)
  omega

end RecordPrimeCover

namespace RecordPrimeCover

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def certificate : List Row := [
  ⟨53, 0, 0, 5, 1, 8, 71⟩,
  ⟨71, 0, 0, 6, 1, 9, 98⟩,
  ⟨97, 0, 0, 6, 1, 11, 128⟩,
  ⟨127, 0, 0, 6, 1, 12, 165⟩,
  ⟨163, 0, 0, 7, 1, 14, 212⟩,
  ⟨211, 0, 0, 7, 1, 16, 267⟩,
  ⟨263, 0, 0, 8, 1, 18, 335⟩,
  ⟨331, 0, 0, 8, 1, 20, 413⟩,
  ⟨409, 0, 0, 8, 1, 22, 502⟩,
  ⟨499, 0, 0, 8, 1, 24, 604⟩,
  ⟨601, 0, 0, 9, 1, 27, 728⟩,
  ⟨727, 0, 0, 9, 1, 29, 871⟩,
  ⟨863, 0, 0, 9, 1, 31, 1023⟩,
  ⟨1021, 0, 0, 9, 1, 34, 1195⟩,
  ⟨1193, 0, 0, 10, 1, 37, 1401⟩,
  ⟨1399, 0, 0, 10, 1, 40, 1625⟩,
  ⟨1621, 0, 0, 10, 1, 43, 1865⟩,
  ⟨1861, 0, 0, 10, 1, 46, 2124⟩,
  ⟨2113, 0, 0, 11, 1, 49, 2421⟩,
  ⟨2417, 0, 0, 11, 1, 52, 2750⟩,
  ⟨2749, 0, 0, 11, 1, 55, 3108⟩,
  ⟨3089, 0, 0, 11, 1, 58, 3472⟩,
  ⟨3469, 0, 0, 11, 1, 62, 3871⟩,
  ⟨3863, 0, 0, 11, 1, 65, 4291⟩,
  ⟨4289, 0, 0, 12, 2, 72, 5226⟩,
  ⟨5209, 0, 0, 12, 2, 79, 6247⟩,
  ⟨6247, 0, 0, 12, 2, 85, 7395⟩,
  ⟨7393, 0, 0, 12, 2, 93, 8648⟩,
  ⟨8647, 0, 0, 13, 2, 100, 10128⟩,
  ⟨10111, 0, 0, 13, 2, 108, 11716⟩,
  ⟨11701, 0, 0, 13, 2, 115, 13447⟩,
  ⟨13441, 0, 0, 13, 2, 123, 15317⟩,
  ⟨15313, 0, 0, 13, 2, 131, 17321⟩,
  ⟨17321, 0, 0, 14, 2, 140, 19611⟩,
  ⟨19609, 0, 0, 14, 2, 148, 22063⟩,
  ⟨22063, 0, 0, 14, 2, 157, 24667⟩,
  ⟨24659, 0, 0, 14, 2, 165, 27430⟩,
  ⟨27427, 0, 0, 14, 2, 174, 30350⟩,
  ⟨30347, 0, 0, 14, 2, 182, 33440⟩,
  ⟨33427, 0, 0, 15, 2, 192, 36888⟩,
  ⟨36887, 0, 0, 15, 2, 201, 40537⟩,
  ⟨40531, 0, 0, 15, 2, 210, 44371⟩,
  ⟨44371, 0, 0, 15, 2, 219, 48399⟩,
  ⟨48397, 0, 0, 15, 2, 229, 52603⟩,
  ⟨52583, 0, 0, 15, 2, 238, 56981⟩,
  ⟨56963, 0, 0, 15, 2, 248, 61536⟩,
  ⟨61519, 0, 0, 15, 2, 257, 66286⟩,
  ⟨66271, 0, 0, 16, 2, 267, 71544⟩,
  ⟨71537, 0, 0, 16, 2, 277, 77025⟩,
  ⟨77023, 0, 0, 16, 2, 287, 82726⟩,
  ⟨82723, 0, 0, 16, 2, 297, 88643⟩,
  ⟨88643, 0, 0, 16, 2, 307, 94781⟩,
  ⟨94781, 0, 0, 16, 2, 317, 101123⟩,
  ⟨101119, 0, 0, 16, 2, 328, 107674⟩,
  ⟨107671, 0, 0, 16, 2, 338, 114445⟩,
  ⟨114419, 0, 0, 16, 2, 348, 121411⟩,
  ⟨121403, 0, 0, 16, 2, 358, 128616⟩,
  ⟨128603, 0, 0, 16, 2, 368, 136036⟩,
  ⟨136033, 0, 0, 17, 2, 379, 144145⟩,
  ⟨144139, 0, 0, 17, 2, 390, 152493⟩,
  ⟨152461, 0, 0, 17, 2, 401, 161056⟩,
  ⟨161053, 0, 0, 17, 2, 412, 169890⟩,
  ⟨169889, 0, 0, 17, 2, 423, 178969⟩,
  ⟨178951, 0, 0, 17, 2, 433, 188296⟩,
  ⟨188291, 0, 0, 17, 2, 444, 197880⟩,
  ⟨197837, 0, 0, 17, 2, 455, 207669⟩,
  ⟨207661, 0, 0, 17, 2, 466, 217739⟩,
  ⟨217739, 0, 0, 17, 2, 477, 228063⟩,
  ⟨228061, 0, 0, 17, 2, 488, 238631⟩,
  ⟨238627, 0, 0, 17, 2, 499, 249443⟩,
  ⟨249439, 0, 0, 17, 2, 510, 260502⟩,
  ⟨260489, 0, 0, 17, 2, 521, 271799⟩,
  ⟨271787, 0, 0, 18, 2, 532, 284024⟩,
  ⟨284023, 0, 0, 18, 2, 544, 296529⟩,
  ⟨296519, 0, 0, 18, 2, 556, 309294⟩,
  ⟨309293, 0, 0, 18, 2, 567, 322360⟩,
  ⟨322351, 0, 0, 18, 2, 579, 335688⟩,
  ⟨335681, 0, 0, 18, 2, 591, 349288⟩,
  ⟨349241, 0, 0, 18, 2, 600, 363186⟩,
  ⟨363179, 0, 0, 18, 2, 600, 377682⟩,
  ⟨377681, 0, 0, 18, 2, 600, 392764⟩,
  ⟨392761, 0, 0, 18, 2, 600, 408447⟩,
  ⟨408437, 0, 0, 18, 2, 600, 424750⟩,
  ⟨424729, 0, 0, 18, 2, 600, 441694⟩,
  ⟨441667, 0, 0, 18, 2, 600, 459309⟩,
  ⟨459301, 0, 0, 18, 2, 600, 477649⟩,
  ⟨477637, 0, 0, 18, 2, 600, 496718⟩,
  ⟨496711, 0, 0, 18, 2, 600, 516555⟩,
  ⟨516541, 0, 0, 18, 2, 600, 537178⟩,
  ⟨537169, 0, 0, 19, 2, 600, 559824⟩,
  ⟨559813, 0, 0, 19, 2, 600, 583424⟩,
  ⟨583421, 0, 0, 19, 2, 600, 608028⟩,
  ⟨608011, 0, 0, 19, 2, 600, 633657⟩,
  ⟨633653, 0, 0, 19, 2, 600, 660381⟩,
  ⟨660379, 0, 0, 19, 2, 600, 688236⟩,
  ⟨688223, 0, 0, 19, 2, 600, 717255⟩,
  ⟨717229, 0, 0, 19, 2, 600, 747486⟩,
  ⟨747463, 0, 0, 19, 2, 600, 778997⟩,
  ⟨778993, 0, 0, 19, 2, 600, 811858⟩,
  ⟨811819, 0, 0, 19, 2, 600, 846070⟩,
  ⟨846067, 0, 0, 19, 2, 600, 881764⟩,
  ⟨881743, 0, 0, 19, 2, 600, 918946⟩,
  ⟨918943, 0, 0, 19, 2, 600, 957717⟩,
  ⟨957709, 0, 0, 19, 2, 600, 998120⟩,
  ⟨998117, 0, 0, 19, 2, 600, 1040234⟩,
  ⟨1038337, 10, 5, 19, 2, 600, 1082152⟩,
  ⟨1079297, 11, 3, 20, 2, 600, 1127239⟩,
  ⟨1124353, 11, 5, 20, 2, 600, 1174297⟩,
  ⟨1161217, 11, 5, 20, 2, 600, 1212799⟩,
  ⟨1210369, 11, 7, 20, 2, 600, 1264136⟩,
  ⟨1253377, 11, 5, 20, 2, 600, 1309055⟩,
  ⟨1288193, 11, 3, 20, 2, 600, 1345419⟩,
  ⟨1320961, 11, 7, 20, 2, 600, 1379643⟩,
  ⟨1376257, 11, 5, 20, 2, 600, 1437397⟩,
  ⟨1423361, 11, 3, 20, 2, 600, 1486594⟩,
  ⟨1454081, 11, 3, 20, 2, 600, 1518680⟩,
  ⟨1517569, 11, 31, 20, 2, 600, 1584989⟩,
  ⟨1579009, 11, 7, 20, 2, 600, 1649160⟩,
  ⟨1628161, 11, 7, 20, 2, 600, 1700497⟩,
  ⟨1689601, 11, 17, 20, 2, 600, 1764667⟩,
  ⟨1751041, 11, 7, 20, 2, 600, 1828838⟩,
  ⟨1810433, 11, 3, 20, 2, 600, 1890870⟩,
  ⟨1865729, 11, 3, 20, 2, 600, 1948623⟩,
  ⟨1923073, 11, 5, 20, 2, 600, 2008516⟩,
  ⟨1990657, 11, 5, 20, 2, 600, 2079103⟩,
  ⟨2056193, 11, 3, 20, 2, 600, 2147552⟩,
  ⟨2123777, 11, 3, 21, 2, 600, 2222858⟩,
  ⟨2209793, 11, 3, 21, 2, 600, 2312888⟩,
  ⟨2297857, 11, 5, 21, 2, 600, 2405062⟩,
  ⟨2387969, 11, 3, 21, 2, 600, 2499379⟩,
  ⟨2492417, 11, 3, 21, 2, 600, 2608701⟩,
  ⟨2598913, 11, 5, 21, 2, 600, 2720167⟩,
  ⟨2715649, 11, 7, 21, 2, 600, 2842351⟩,
  ⟨2836481, 11, 3, 21, 2, 600, 2968822⟩,
  ⟨2942977, 11, 5, 21, 2, 600, 3080287⟩,
  ⟨3076097, 11, 3, 21, 2, 600, 3219620⟩,
  ⟨3219457, 11, 5, 21, 2, 600, 3369670⟩,
  ⟨3360769, 11, 7, 21, 2, 600, 3517576⟩,
  ⟨3500033, 11, 3, 21, 2, 600, 3663339⟩,
  ⟨3655681, 11, 11, 21, 2, 600, 3826251⟩,
  ⟨3819521, 11, 3, 21, 2, 600, 3997737⟩,
  ⟨3993601, 11, 7, 21, 2, 600, 4179941⟩,
  ⟨4171777, 11, 5, 21, 2, 600, 4366431⟩,
  ⟨4366337, 12, 3, 22, 2, 600, 4579773⟩,
  ⟨4550657, 12, 3, 22, 2, 600, 4773104⟩,
  ⟨4771841, 12, 3, 22, 2, 600, 5005101⟩,
  ⟨4907009, 12, 3, 22, 2, 600, 5146877⟩,
  ⟨5140481, 12, 3, 22, 2, 600, 5391764⟩,
  ⟨5369857, 12, 5, 22, 2, 600, 5632354⟩,
  ⟨5632001, 12, 3, 22, 2, 600, 5907313⟩,
  ⟨5865473, 12, 3, 22, 2, 600, 6152200⟩,
  ⟨6144001, 12, 7, 22, 2, 600, 6444345⟩,
  ⟨6402049, 12, 7, 22, 2, 600, 6715008⟩,
  ⟨6684673, 12, 5, 22, 2, 600, 7011449⟩,
  ⟨6955009, 12, 7, 22, 2, 600, 7295002⟩,
  ⟨7229441, 12, 3, 22, 2, 600, 7582851⟩,
  ⟨7569409, 12, 17, 22, 2, 600, 7939439⟩,
  ⟨7925761, 12, 11, 22, 2, 600, 8313213⟩,
  ⟨8286209, 12, 3, 22, 2, 600, 8691283⟩,
  ⟨8667137, 12, 3, 23, 2, 600, 9110093⟩,
  ⟨9093121, 12, 13, 23, 2, 600, 9557849⟩,
  ⟨9547777, 12, 5, 23, 2, 600, 10035743⟩,
  ⟨10027009, 12, 7, 23, 2, 600, 10539469⟩,
  ⟨10534913, 12, 3, 23, 2, 600, 11073333⟩,
  ⟨11059201, 12, 7, 23, 2, 600, 11624418⟩,
  ⟨11599873, 12, 5, 23, 2, 600, 12192724⟩,
  ⟨12177409, 12, 7, 23, 2, 600, 12799779⟩,
  ⟨12771329, 12, 3, 23, 2, 600, 13424055⟩,
  ⟨13381633, 12, 5, 23, 2, 600, 14065552⟩,
  ⟨14036993, 12, 3, 23, 2, 600, 14754408⟩,
  ⟨14749697, 12, 3, 23, 2, 600, 15503539⟩,
  ⟨15474689, 12, 3, 23, 2, 600, 16265586⟩,
  ⟨16261121, 12, 3, 23, 2, 600, 17092214⟩,
  ⟨17006593, 13, 5, 24, 2, 600, 17913579⟩,
  ⟨17907713, 13, 3, 24, 2, 600, 18862759⟩,
  ⟨18841601, 13, 3, 24, 2, 600, 19846454⟩,
  ⟨19824641, 13, 3, 24, 2, 600, 20881923⟩,
  ⟨20717569, 13, 7, 24, 2, 600, 21822474⟩,
  ⟨21741569, 13, 3, 24, 2, 600, 22901087⟩,
  ⟨22896641, 13, 3, 24, 2, 600, 24117763⟩,
  ⟨24035329, 13, 7, 24, 2, 600, 25317181⟩,
  ⟨25231361, 13, 3, 24, 2, 600, 26577001⟩,
  ⟨26484737, 13, 3, 24, 2, 600, 27897224⟩,
  ⟨27795457, 13, 5, 24, 2, 600, 29277849⟩,
  ⟨29245441, 13, 19, 24, 2, 600, 30805165⟩,
  ⟨30785537, 13, 3, 24, 2, 600, 32427400⟩,
  ⟨32284673, 13, 3, 24, 2, 600, 34006490⟩,
  ⟨33939457, 13, 5, 25, 2, 600, 35824949⟩,
  ⟨35799041, 13, 3, 25, 2, 600, 37787843⟩,
  ⟨37773313, 13, 5, 25, 2, 600, 39871797⟩,
  ⟨39854081, 13, 3, 25, 2, 600, 42068163⟩,
  ⟨42016769, 13, 3, 25, 2, 600, 44351000⟩,
  ⟨44326913, 13, 3, 25, 2, 600, 46789485⟩,
  ⟨46735361, 13, 3, 25, 2, 600, 49331736⟩,
  ⟨49274881, 13, 7, 25, 2, 600, 52012341⟩,
  ⟨51970049, 13, 3, 25, 2, 600, 54857240⟩,
  ⟨54853633, 13, 5, 25, 2, 600, 57901023⟩,
  ⟨57802753, 13, 5, 25, 2, 600, 61013983⟩,
  ⟨60940289, 13, 3, 25, 2, 600, 64325827⟩,
  ⟨64258049, 13, 3, 25, 2, 600, 67827907⟩,
  ⟨67731457, 14, 5, 26, 2, 600, 71644795⟩,
  ⟨71434241, 14, 3, 26, 2, 600, 75561518⟩,
  ⟨75513857, 14, 3, 26, 2, 600, 79876845⟩,
  ⟨79544321, 14, 3, 26, 2, 600, 84140180⟩,
  ⟨84000769, 14, 7, 26, 2, 600, 88854112⟩,
  ⟨88686593, 14, 3, 26, 2, 600, 93810672⟩,
  ⟨93700097, 14, 3, 26, 2, 600, 99113845⟩,
  ⟨99106817, 14, 3, 26, 2, 600, 104832953⟩,
  ⟨104759297, 14, 3, 26, 2, 600, 110812021⟩,
  ⟨110395393, 14, 5, 26, 2, 600, 116773758⟩,
  ⟨116736001, 14, 11, 26, 2, 600, 123480713⟩,
  ⟨123240449, 14, 3, 26, 2, 600, 130360973⟩,
  ⟨130301953, 14, 5, 26, 2, 600, 137830475⟩,
  ⟨137740289, 14, 3, 27, 2, 600, 146004670⟩,
  ⟨145981441, 14, 13, 27, 2, 600, 154740291⟩,
  ⟨154583041, 14, 11, 27, 2, 600, 163857987⟩,
  ⟨163577857, 14, 5, 27, 2, 600, 173392492⟩,
  ⟨172769281, 14, 7, 27, 2, 600, 183135401⟩,
  ⟨183058433, 14, 3, 27, 2, 600, 194041902⟩,
  ⟨193970177, 14, 3, 27, 2, 600, 205608351⟩,
  ⟨205078529, 14, 3, 27, 2, 600, 217383204⟩,
  ⟨217317377, 14, 3, 27, 2, 600, 230356383⟩,
  ⟨229851137, 14, 3, 27, 2, 600, 243642169⟩,
  ⟨243613697, 14, 3, 27, 2, 600, 258230482⟩,
  ⟨257966081, 14, 3, 27, 2, 600, 273444009⟩,
  ⟨273186817, 15, 5, 28, 2, 600, 290185070⟩,
  ⟨289964033, 15, 3, 28, 2, 600, 308006202⟩,
  ⟨307888129, 15, 7, 28, 2, 600, 327045575⟩,
  ⟨326860801, 15, 13, 28, 2, 600, 347198769⟩,
  ⟨347078657, 15, 3, 28, 2, 600, 368674624⟩,
  ⟨368541697, 15, 5, 28, 2, 600, 391473143⟩,
  ⟨391413761, 15, 3, 28, 2, 600, 415768357⟩,
  ⟨415694849, 15, 3, 28, 2, 600, 441560268⟩,
  ⟨441548801, 15, 3, 28, 2, 600, 469022911⟩,
  ⟨468910081, 15, 7, 28, 2, 600, 498086670⟩,
  ⟨497975297, 15, 3, 28, 2, 600, 528960389⟩,
  ⟨528777217, 15, 5, 28, 2, 600, 561678873⟩,
  ⟨561184769, 15, 3, 29, 2, 600, 597349971⟩,
  ⟨596082689, 15, 3, 29, 2, 600, 634496868⟩,
  ⟨633929729, 15, 3, 29, 2, 600, 674782939⟩,
  ⟨674267137, 15, 5, 29, 2, 600, 717719869⟩,
  ⟨717488129, 15, 3, 29, 2, 600, 763726214⟩,
  ⟨763691009, 15, 3, 29, 2, 600, 812906613⟩,
  ⟨812548097, 15, 3, 29, 2, 600, 864912269⟩,
  ⟨864550913, 15, 3, 29, 2, 600, 920266377⟩,
  ⟨919699457, 15, 3, 29, 2, 600, 978968938⟩,
  ⟨978780161, 15, 3, 29, 2, 600, 1041857066⟩,
  ⟨1041694721, 15, 3, 29, 2, 600, 1108826119⟩,
  ⟨1108738049, 16, 3, 30, 2, 600, 1182653878⟩,
  ⟨1180827649, 16, 19, 30, 2, 600, 1259549452⟩,
  ⟨1255997441, 16, 3, 30, 2, 600, 1339730563⟩,
  ⟨1339359233, 16, 3, 30, 2, 600, 1428649808⟩,
  ⟨1428553729, 16, 13, 30, 2, 600, 1523790604⟩,
  ⟨1523515393, 16, 5, 30, 2, 600, 1625083045⟩,
  ⟨1624834049, 16, 3, 30, 2, 600, 1733156278⟩,
  ⟨1733099521, 16, 7, 30, 2, 600, 1848639449⟩,
  ⟨1847787521, 16, 3, 30, 2, 600, 1970973315⟩,
  ⟨1969487873, 16, 3, 30, 2, 600, 2100787024⟩,
  ⟨2099838977, 16, 3, 30, 2, 600, 2239828202⟩,
  ⟨2239430657, 16, 3, 31, 2, 600, 2393702505⟩,
  ⟨2393374721, 16, 3, 31, 2, 600, 2558251604⟩,
  ⟨2556559361, 16, 3, 31, 2, 600, 2732677853⟩,
  ⟨2732261377, 16, 5, 31, 2, 600, 2920483786⟩,
  ⟨2920087553, 16, 3, 31, 2, 600, 3121249098⟩,
  ⟨3120955393, 16, 5, 31, 2, 600, 3335954500⟩,
  ⟨3335520257, 16, 3, 31, 2, 600, 3565300500⟩,
  ⟨3565289473, 16, 5, 31, 2, 600, 3810898262⟩,
  ⟨3808690177, 16, 5, 31, 2, 600, 4071066570⟩,
  ⟨4070768641, 16, 19, 31, 2, 600, 4351199328⟩,
  ⟨4350935041, 17, 7, 32, 3, 600, 4815034714⟩,
  ⟨4814143489, 17, 19, 32, 3, 600, 5327652063⟩,
  ⟨5327159297, 17, 3, 32, 3, 600, 5895389558⟩,
  ⟨5893521409, 17, 7, 32, 3, 600, 6522163628⟩,
  ⟨6520963073, 17, 3, 32, 3, 600, 7216532403⟩,
  ⟨7213940737, 17, 5, 32, 3, 600, 7983427684⟩,
  ⟨7983333377, 17, 3, 32, 3, 600, 8834888873⟩,
  ⟨8832679937, 17, 3, 33, 3, 600, 9804274664⟩,
  ⟨9802874881, 17, 11, 33, 3, 600, 10881191051⟩,
  ⟨10880679937, 17, 5, 33, 3, 600, 12077554664⟩,
  ⟨12076711937, 17, 3, 33, 3, 600, 13405150184⟩,
  ⟨13401456641, 17, 3, 33, 3, 600, 14875616805⟩,
  ⟨14874574849, 17, 11, 33, 3, 600, 16510778016⟩,
  ⟨16510615553, 17, 3, 33, 3, 600, 18326783197⟩,
  ⟨18325700609, 18, 3, 34, 3, 600, 20402613276⟩,
  ⟨20402405377, 18, 5, 34, 3, 600, 22714677918⟩,
  ⟨22713991169, 18, 3, 34, 3, 600, 25288243433⟩,
  ⟨25284837377, 18, 3, 34, 3, 600, 28150452211⟩,
  ⟨28148236289, 18, 3, 34, 3, 600, 31338369667⟩,
  ⟨31335383041, 18, 11, 34, 3, 600, 34886726384⟩,
  ⟨34882191361, 18, 7, 35, 3, 600, 38951780283⟩,
  ⟨38950666241, 18, 3, 35, 3, 600, 43494910565⟩,
  ⟨43494670337, 18, 3, 35, 3, 600, 48569048472⟩,
  ⟨48565583873, 18, 3, 35, 3, 600, 54231568588⟩,
  ⟨54230777857, 18, 5, 35, 3, 600, 60557701870⟩,
  ⟨60553691137, 18, 5, 35, 3, 600, 67618288366⟩,
  ⟨67613491201, 18, 17, 35, 3, 600, 75501731771⟩,
  ⟨75500617729, 19, 7, 36, 3, 600, 84560691784⟩,
  ⟨84544585729, 19, 11, 36, 3, 600, 94689935944⟩,
  ⟨94689558529, 19, 7, 36, 3, 600, 106052305480⟩,
  ⟨106043539457, 19, 3, 36, 3, 600, 118768764119⟩,
  ⟨118764863489, 19, 3, 36, 3, 600, 133016647035⟩,
  ⟨133011865601, 19, 3, 36, 3, 600, 148973289401⟩,
  ⟨148966998017, 19, 3, 37, 3, 600, 167339594365⟩,
  ⟨167314456577, 19, 3, 37, 3, 600, 187949906147⟩,
  ⟨187942567937, 19, 3, 37, 3, 600, 211122151241⟩,
  ⟨211118718977, 19, 3, 37, 3, 600, 237156694243⟩,
  ⟨237155909633, 19, 3, 37, 3, 600, 266405138413⟩,
  ⟨266388111361, 19, 13, 37, 3, 600, 299242645021⟩,
  ⟨299219550209, 20, 3, 38, 3, 600, 337120693159⟩,
  ⟨337119281153, 20, 3, 38, 3, 600, 379821056689⟩,
  ⟨379802615809, 20, 13, 38, 3, 600, 427910947068⟩,
  ⟨427910234113, 20, 5, 38, 3, 600, 482112197024⟩,
  ⟨482095398913, 20, 5, 38, 3, 600, 543160816032⟩,
  ⟨543136153601, 20, 3, 38, 3, 600, 611933399647⟩,
  ⟨611894427649, 20, 11, 39, 3, 600, 691440703165⟩,
  ⟨691434160129, 20, 7, 39, 3, 600, 781320600867⟩,
  ⟨781318094849, 20, 3, 39, 3, 600, 882889447101⟩,
  ⟨882870583297, 20, 5, 39, 3, 600, 997643759047⟩,
  ⟨997642469377, 20, 5, 39, 3, 600, 1127335990318⟩,
  ⟨1127290503169, 21, 7, 40, 3, 600, 1277595903511⟩,
  ⟨1277587095553, 21, 5, 40, 3, 600, 1447932041546⟩,
  ⟨1447926169601, 21, 3, 40, 3, 600, 1640982992134⟩,
  ⟨1640937553921, 21, 11, 40, 3, 600, 1859729227697⟩,
  ⟨1859720839169, 21, 3, 40, 3, 600, 2107683617644⟩,
  ⟨2107625177089, 21, 7, 40, 3, 600, 2388641867287⟩,
  ⟨2388595310593, 21, 5, 41, 3, 600, 2715036669625⟩,
  ⟨2715025408001, 21, 3, 41, 3, 600, 3086078880345⟩,
  ⟨3086053539841, 21, 7, 41, 3, 600, 3507814190203⟩,
  ⟨3507811778561, 21, 3, 41, 3, 600, 3987212721549⟩,
  ⟨3987197657089, 21, 7, 41, 3, 600, 4532114670142⟩,
  ⟨4532079689729, 22, 3, 42, 3, 600, 5166570846207⟩,
  ⟨5166560444417, 22, 3, 42, 3, 600, 5889878906551⟩,
  ⟨5889796866049, 22, 7, 42, 3, 600, 6714368427211⟩,
  ⟨6714279591937, 22, 5, 42, 3, 600, 7654278734724⟩,
  ⟨7654277644289, 22, 3, 42, 3, 600, 8725876514405⟩,
  ⟨8725863596033, 22, 3, 42, 3, 600, 9947484499393⟩,
  ⟨9947374944257, 22, 3, 43, 3, 600, 11373165352847⟩,
  ⟨11373002096641, 22, 7, 43, 3, 600, 13003132397073⟩,
  ⟨13003118346241, 22, 19, 43, 3, 600, 14866898642449⟩,
  ⟨14866890883073, 22, 3, 43, 3, 600, 16997811909560⟩,
  ⟨16997781864449, 22, 3, 43, 3, 600, 19434130598267⟩,
  ⟨19433854599169, 23, 7, 44, 3, 600, 22284153273625⟩,
  ⟨22284051939329, 23, 3, 44, 3, 600, 25552379557009⟩,
  ⟨25552362668033, 23, 3, 44, 3, 600, 29300042525923⟩,
  ⟨29299990069249, 23, 19, 44, 3, 600, 33597321945984⟩,
  ⟨33597222289409, 23, 3, 44, 3, 600, 38524814891767⟩,
  ⟨38524489302017, 23, 3, 45, 3, 600, 44303162697229⟩,
  ⟨44303040643073, 23, 3, 45, 3, 600, 50948496739443⟩,
  ⟨50948462346241, 23, 7, 45, 3, 600, 58590731698087⟩,
  ⟨58590710726657, 23, 3, 45, 3, 600, 67379317335565⟩,
  ⟨67379220447233, 23, 3, 45, 3, 600, 77486103514227⟩,
  ⟨77485924417537, 24, 5, 46, 3, 600, 89367099494800⟩,
  ⟨89367028695041, 24, 3, 46, 3, 600, 103069973094855⟩,
  ⟨103069903749121, 24, 17, 46, 3, 600, 118873955657227⟩,
  ⟨118873403686913, 24, 3, 46, 3, 600, 137100658918814⟩,
  ⟨137100238258177, 24, 5, 46, 3, 600, 158122274791005⟩,
  ⟨158122022797313, 24, 3, 47, 3, 600, 182894473035464⟩,
  ⟨182894337196033, 24, 5, 47, 3, 600, 211547783356650⟩,
  ⟨211547741749249, 24, 7, 47, 3, 600, 244690221289870⟩,
  ⟨244690192433153, 24, 3, 47, 3, 600, 283024989247586⟩,
  ⟨283024621043713, 25, 5, 48, 3, 600, 328308560410611⟩,
  ⟨328308474511361, 25, 3, 48, 3, 600, 380837830433082⟩,
  ⟨380837400936449, 25, 3, 48, 3, 600, 441771385086184⟩,
  ⟨441771041488897, 25, 5, 48, 3, 600, 512454408127024⟩,
  ⟨512453687377921, 25, 17, 48, 3, 600, 594446277358292⟩,
  ⟨594445821018113, 25, 3, 49, 3, 600, 691538638450973⟩,
  ⟨691537818157057, 25, 5, 49, 3, 600, 804488995122611⟩,
  ⟨804488646492161, 25, 3, 49, 3, 600, 935888458752449⟩,
  ⟨935887902867457, 25, 5, 49, 3, 600, 1088749593669043⟩,
  ⟨1088749144375297, 25, 5, 49, 3, 600, 1266578171289830⟩,
  ⟨1266578003853313, 26, 5, 50, 3, 600, 1477674337828765⟩,
  ⟨1477672760770561, 26, 7, 50, 3, 600, 1723951554232221⟩,
  ⟨1723951352905729, 26, 7, 50, 3, 600, 2011276578389917⟩,
  ⟨2011276276400129, 26, 3, 50, 3, 600, 2346488989133383⟩,
  ⟨2346485387624449, 26, 13, 51, 3, 600, 2745387903520503⟩,
  ⟨2745385843949569, 26, 11, 51, 3, 600, 3212101437420893⟩,
  ⟨3212101015306241, 26, 3, 51, 3, 600, 3758158187908199⟩,
  ⟨3758156110888961, 26, 3, 51, 3, 600, 4397042649739982⟩,
  ⟨4397042226954241, 26, 11, 51, 3, 600, 5144539405536359⟩,
  ⟨5144538536476673, 27, 3, 52, 3, 600, 6036258549465858⟩,
  ⟨6036257901641729, 27, 3, 52, 3, 600, 7082542604592858⟩,
  ⟨7082542536589313, 27, 3, 52, 3, 600, 8310183242931356⟩,
  ⟨8310178139078657, 27, 3, 52, 3, 600, 9750609016518853⟩,
  ⟨9750608835772417, 27, 5, 53, 3, 600, 11473216396758771⟩,
  ⟨11473213380886529, 27, 3, 53, 3, 600, 13500147744843043⟩,
  ⟨13500147094781953, 27, 5, 53, 3, 600, 15885173081526658⟩,
  ⟨15885170217320449, 27, 7, 53, 3, 600, 18691550289046955⟩,
  ⟨18691536879353857, 28, 5, 54, 3, 600, 22056013517637443⟩,
  ⟨22056010516529153, 28, 3, 54, 3, 600, 26026092409504292⟩,
  ⟨26026091722309633, 28, 5, 54, 3, 600, 30710788232325258⟩,
  ⟨30710787035103233, 28, 3, 54, 3, 600, 36238728701421706⟩,
  ⟨36238718108958721, 28, 7, 55, 3, 600, 42882483095601043⟩,
  ⟨42882478196654081, 28, 3, 55, 3, 600, 50744265866040552⟩,
  ⟨50744262018465793, 28, 5, 55, 3, 600, 60047376721851078⟩,
  ⟨60047361166016513, 28, 3, 55, 3, 600, 71056044046452763⟩,
  ⟨71056032897433601, 28, 3, 55, 3, 600, 84082972261962984⟩,
  ⟨84082960763977729, 29, 13, 56, 3, 600, 99778446773253459⟩,
  ⟨99778444690194433, 29, 5, 56, 3, 600, 118403754365697281⟩,
  ⟨118403743778603009, 29, 3, 56, 3, 600, 140505775950608792⟩,
  ⟨140505773795966977, 29, 5, 56, 3, 600, 166733518237880700⟩,
  ⟨166733500542615553, 29, 5, 57, 3, 600, 198412865645712394⟩,
  ⟨198412843236720641, 29, 3, 57, 3, 600, 236111283451697448⟩,
  ⟨236111266916073473, 29, 3, 57, 3, 600, 280972407630127318⟩,
  ⟨280972401112514561, 29, 3, 57, 3, 600, 334357157323892213⟩,
  ⟨334357151310938113, 30, 5, 58, 3, 600, 398999533897719365⟩,
  ⟨398999528335736833, 30, 5, 58, 3, 600, 476139437147312504⟩,
  ⟨476139435558174721, 30, 13, 58, 3, 600, 568193059766088384⟩,
  ⟨568193049780289537, 30, 5, 58, 3, 600, 678043706071145398⟩,
  ⟨678043702806970369, 30, 31, 59, 3, 600, 811392297692341090⟩,
  ⟨811392271160180737, 30, 5, 59, 3, 600, 970966084488349497⟩,
  ⟨970966053704171521, 30, 7, 59, 3, 600, 1161922710932658468⟩,
  ⟨1161922703792275457, 31, 3, 60, 3, 600, 1394307244550730428⟩,
  ⟨1394307142760005633, 31, 5, 60, 3, 600, 1673168571312006639⟩,
  ⟨1673168552414150657, 31, 3, 60, 3, 600, 2007802262896980668⟩,
  ⟨2007802184728576001, 31, 3, 60, 3, 600, 2409362621674291081⟩,
  ⟨2409362441285664769, 31, 13, 61, 3, 600, 2899266137680416483⟩,
  ⟨2899266131409764353, 31, 5, 61, 3, 600, 3488783578129749649⟩,
  ⟨3488783549933289473, 31, 3, 61, 3, 600, 4198169538419724877⟩,
  ⟨4198169489893752833, 31, 3, 61, 3, 600, 5051797286172149120⟩,
  ⟨5051797270073180161, 32, 7, 62, 3, 600, 6095835372554970603⟩,
  ⟨6095835357952081921, 32, 19, 62, 3, 600, 7355641331928845394⟩,
  ⟨7355641272658296833, 32, 3, 62, 3, 600, 8875807135674344721⟩,
  ⟨8875807005336403969, 32, 13, 62, 3, 600, 10710140453105927331⟩,
  ⟨10710140258458009601, 32, 3, 63, 3, 600, 12959269712734191491⟩,
  ⟨12959269701996773377, 32, 5, 63, 3, 600, 15680716339416095660⟩,
  ⟨15680716179385614337, 32, 5, 63, 3, 600, 18973666577056593221⟩,
  ⟨18973666037565751297, 33, 5, 64, 3, 600, 23021381458913111445⟩,
  ⟨23021381343464390657, 33, 3, 64, 3, 600, 27932609363403460535⟩,
  ⟨27932609161482731521, 33, 11, 64, 3, 600, 33891565782599047450⟩,
  ⟨33891565672647884801, 33, 3, 64, 3, 600, 41121766349479433430⟩,
  ⟨41121766223493726209, 33, 3, 65, 3, 600, 50031482238584033424⟩,
  ⟨50031482150250872833, 33, 5, 65, 3, 600, 60871636616138561816⟩,
  ⟨60871636377338380289, 33, 3, 65, 3, 600, 74060490925761695888⟩,
  ⟨74060490858903371777, 34, 3, 66, 3, 600, 90353798847862113435⟩,
  ⟨90353798356861452289, 34, 11, 66, 3, 600, 110231633995370971660⟩,
  ⟨110231633230179598337, 34, 3, 66, 3, 600, 134482592540819109839⟩,
  ⟨134482592276592721921, 34, 13, 66, 3, 600, 164068762577443120611⟩,
  ⟨164068761484803440641, 34, 7, 67, 3, 600, 200710784883076208916⟩,
  ⟨200710784554081714177, 34, 5, 67, 3, 600, 245536193104493296875⟩,
  ⟨245536192568309579777, 34, 3, 67, 3, 600, 300372608908565385793⟩,
  ⟨300372607997287858177, 35, 5, 68, 3, 600, 368457065810006439227⟩,
  ⟨368457065640956526593, 35, 3, 68, 3, 600, 451974000519573339151⟩,
  ⟨451974000314331168769, 35, 11, 68, 3, 600, 554421440385579566887⟩,
  ⟨554421438785790148609, 35, 23, 68, 3, 600, 680090298243902582157⟩,
  ⟨680090296032509820929, 35, 3, 69, 3, 600, 836511064119987079604⟩,
  ⟨836511063661971767297, 35, 3, 69, 3, 600, 1028908608304225273637⟩,
  ⟨1028908608250624081921, 35, 7, 69, 3, 600, 1265557588148267620624⟩,
  ⟨1265557587024704176129, 36, 7, 70, 3, 600, 1560854357330468483752⟩,
  ⟨1560854355701816885249, 36, 3, 70, 3, 600, 1925053705365574158333⟩,
  ⟨1925053702580144701441, 36, 11, 70, 3, 600, 2374232899848845131637⟩,
  ⟨2374232887754217226241, 36, 3, 71, 3, 600, 2936134671189381969642⟩,
  ⟨2936134670349859028993, 36, 3, 71, 3, 600, 3631019875665992332379⟩,
  ⟨3631019874139961819137, 36, 5, 71, 3, 600, 4490361244353086116190⟩,
  ⟨4490361243351843340289, 36, 3, 71, 3, 600, 5553080070945112930682⟩,
  ⟨5553080069383348289537, 37, 3, 72, 3, 600, 6885819286035351878881⟩,
  ⟨6885819283957274902529, 37, 3, 72, 3, 600, 8538415912107020878991⟩,
  ⟨8538415911315372507137, 37, 3, 72, 3, 600, 10587635730031061908705⟩,
  ⟨10587635730014569234433, 37, 3, 73, 3, 600, 13163960424318114414665⟩,
  ⟨13163960424163266527233, 37, 5, 73, 3, 600, 16367190794042994715380⟩,
  ⟨16367190793120779337729, 37, 7, 73, 3, 600, 20349873886113502309763⟩,
  ⟨20349873884005188763649, 38, 3, 74, 3, 600, 25369509442059801991867⟩,
  ⟨25369509437242108542977, 38, 3, 74, 3, 600, 31627321765095161983429⟩,
  ⟨31627321760563341557761, 38, 29, 74, 3, 600, 39428727794835632475194⟩,
  ⟨39428727793956023173121, 38, 3, 75, 3, 600, 49285909742445028966251⟩,
  ⟨49285909737428507164673, 38, 3, 75, 3, 600, 61607387171785633955691⟩,
  ⟨61607387150826193551361, 38, 13, 75, 3, 600, 77009233938532741939051⟩,
  ⟨77009233932829025370113, 39, 3, 76, 3, 600, 96518239862479045130389⟩,
  ⟨96518239861518804975617, 39, 3, 76, 3, 600, 120969527293103568902621⟩,
  ⟨120969527288097125957633, 39, 3, 76, 3, 600, 151615140867748397866748⟩,
  ⟨151615140863049818177537, 39, 3, 77, 3, 600, 190529693684565938176284⟩,
  ⟨190529693664739911008257, 39, 5, 77, 3, 600, 239432315038689821500222⟩,
  ⟨239432315023390117199873, 39, 3, 77, 3, 600, 300886609212726913947686⟩,
  ⟨300886609208992239452161, 39, 11, 77, 3, 600, 378114172239300247578061⟩,
  ⟨378114172216320454557697, 40, 5, 78, 3, 600, 476423856992563772742542⟩,
  ⟨476423856935433148563457, 40, 5, 78, 3, 600, 600294059738645767189799⟩,
  ⟨600294059738579796492289, 40, 11, 78, 3, 600, 756370515270610543580128⟩,
  ⟨756370515248752252420097, 40, 3, 79, 3, 600, 955548084264257012223897⟩,
  ⟨955548084262483133464577, 40, 3, 79, 3, 600, 1207175746451603691943424⟩,
  ⟨1207175746435646113185793, 40, 5, 79, 3, 600, 1525065359663699589657893⟩,
  ⟨1525065359613605839896577, 41, 5, 80, 3, 600, 1931749455510567397202170⟩,
  ⟨1931749455506609155342337, 41, 3, 80, 3, 600, 2446882643641704930100133⟩,
  ⟨2446882643641411726999553, 41, 3, 81, 3, 600, 3107540957424592893289270⟩,
  ⟨3107540957376170401202177, 41, 3, 81, 3, 600, 3946577015867736409526602⟩,
  ⟨3946577015798994942558209, 41, 3, 81, 3, 600, 5012152810064723577048763⟩,
  ⟨5012152810031562306355201, 42, 7, 82, 3, 600, 6382141244773522670092125⟩,
  ⟨6382141244492047693381633, 42, 5, 82, 3, 600, 8126593184653207396239115⟩,
  ⟨8126593184444212226031617, 42, 3, 82, 3, 600, 10347861988192296901146761⟩,
  ⟨10347861988141308881928193, 42, 5, 83, 3, 600, 13210770471527071005928160⟩,
  ⟨13210770471469764459888641, 42, 3, 83, 3, 600, 16865750301909732627124332⟩,
  ⟨16865750301892067140304897, 42, 3, 83, 3, 600, 21531941218748872382455752⟩,
  ⟨21531941218429764787765249, 43, 11, 84, 3, 600, 27560884759590098928339350⟩,
  ⟨27560884759232273864196097, 43, 5, 84, 3, 600, 35277932491817310546170836⟩,
  ⟨35277932491682202557349889, 43, 7, 84, 3, 600, 45155753589353219273407689⟩,
  ⟨45155753588710400795344897, 43, 5, 85, 3, 600, 57949883772178347687359114⟩,
  ⟨57949883771077516645629953, 43, 3, 85, 3, 600, 74369017506216146361891603⟩,
  ⟨74369017506205444448714753, 43, 3, 85, 3, 600, 95440239132963653709183763⟩,
  ⟨95440239132704462168129537, 44, 3, 86, 4, 600, 131919619423427056596836597⟩,
  ⟨131919619422930096887955457, 44, 5, 86, 4, 600, 182342229513472267254018202⟩,
  ⟨182342229512453796963287041, 44, 11, 87, 4, 600, 252847891590602598455757798⟩,
  ⟨252847891590236680986034177, 44, 5, 87, 4, 600, 350615743005128197633967160⟩,
  ⟨350615743004496286311251969, 45, 3, 88, 4, 600, 487745455824032611624096948⟩,
  ⟨487745455823342685181181953, 45, 5, 88, 4, 600, 678508122989805602052043993⟩,
  ⟨678508122989380574837211137, 45, 3, 89, 4, 600, 946895780527402224439485527⟩,
  ⟨946895780526859290484408321, 45, 11, 89, 4, 600, 1321445667046372520942685152⟩,
  ⟨1321445667045936234728783873, 46, 3, 90, 4, 600, 1850023933864310728620297182⟩,
  ⟨1850023933862889279987908609, 46, 3, 90, 4, 600, 2590033507408044991983071812⟩,
  ⟨2590033507405455422197334017, 46, 5, 91, 4, 600, 3637558170400550726286033310⟩,
  ⟨3637558170399126462903877633, 46, 5, 91, 4, 600, 5108748363760550943456112344⟩,
  ⟨5108748363756107391823773697, 47, 5, 92, 4, 600, 7197658805825271303147272029⟩,
  ⟨7197658805825040493666369537, 47, 5, 92, 4, 600, 10140701517540168162187729280⟩,
  ⟨10140701517530892623455191041, 47, 3, 93, 4, 600, 14332191478110328241150003089⟩,
  ⟨14332191478109474433720647681, 47, 3, 93, 4, 600, 20256163955728057199658515141⟩,
  ⟨20256163955721658335187959809, 48, 3, 94, 4, 600, 28718739119445373372999818322⟩,
  ⟨28718739119420144458087268353, 48, 5, 94, 4, 600, 40716790129311227031688171325⟩,
  ⟨40716790129311166983693139969, 48, 13, 95, 4, 600, 57908323739464770821252465480⟩,
  ⟨57908323739461036586561437697, 48, 3, 95, 4, 600, 82358504873900140923109600026⟩,
  ⟨82358504873826744759182426113, 49, 5, 96, 4, 600, 117498133619992822523100260998⟩,
  ⟨117498133619949047534722220033, 49, 3, 96, 4, 600, 167630670631127307816203700324⟩,
  ⟨167630670631125228654375731201, 49, 3, 97, 4, 600, 239898115303210327229817712837⟩,
  ⟨239898115303186370581799895041, 49, 3, 97, 4, 600, 343320858345004494788175849533⟩,
  ⟨343320858344971118110937448449, 50, 3, 98, 4, 600, 492856165535225205110367981289⟩,
  ⟨492856165535216593227080531969, 50, 3, 98, 4, 600, 707522406523888709388208941187⟩,
  ⟨707522406523846996047660318721, 50, 7, 99, 4, 600, 1018832265394339674308630858694⟩,
  ⟨1018832265394322560630046851073, 50, 3, 99, 4, 600, 1467118462167824487307267465281⟩,
  ⟨1467118462167763328424327774209, 51, 3, 100, 4, 600, 2119171112020102585501806784701⟩,
  ⟨2119171112020057799705512378369, 51, 7, 100, 4, 600, 3061024939584527932907962324044⟩,
  ⟨3061024939584508417309577052161, 51, 3, 101, 4, 600, 4435085023575776640190764973083⟩,
  ⟨4435085023575655093040821829633, 51, 3, 101, 4, 600, 6425945411936282490361368517332⟩,
  ⟨6425945411936046461708897615873, 52, 3, 102, 4, 600, 9339040665347054191016931201463⟩,
  ⟨9339040665346958834800821010433, 52, 3, 102, 4, 600, 13572739100304246839910526534890⟩,
  ⟨13572739100304019978585297125377, 52, 3, 103, 4, 600, 19786037443998749124337677586941⟩,
  ⟨19786037443998584632863287672833, 52, 5, 103, 4, 600, 28843645696140158931462926029455⟩,
  ⟨28843645696140018299058562007041, 53, 13, 104, 4, 600, 42175819706800293423956741778907⟩,
  ⟨42175819706799784817438824071169, 53, 17, 105, 4, 600, 61857868903306351065576941970767⟩,
  ⟨61857868903306259192144543612929, 53, 7, 105, 4, 600, 90724874391515846815145330632015⟩,
  ⟨90724874391515439689739016339457, 54, 3, 106, 4, 600, 133466370771518269054682730703540⟩,
  ⟨133466370771518232705629738237953, 54, 5, 106, 4, 600, 196343861001655711224726414918661⟩,
  ⟨196343861001654845092446079025153, 54, 3, 107, 4, 600, 289716274900219593647520436605718⟩,
  ⟨289716274900219125593415163576321, 54, 11, 107, 4, 600, 427492458963878887542283708032330⟩,
  ⟨427492458963878678575260998041601, 55, 3, 108, 4, 600, 632688839266540444291386277101281⟩,
  ⟨632688839266539939888228011606017, 55, 5, 108, 4, 600, 936379482114479111034577457176617⟩,
  ⟨936379482114469355877496602492929, 55, 3, 109, 4, 600, 1390003320116590066058150512144768⟩,
  ⟨1390003320116584443324023739252737, 56, 3, 110, 4, 600, 2069560498840247948949102011776003⟩,
  ⟨2069560498840247000991420446146561, 56, 11, 110, 4, 600, 3081345631606589979253892664262364⟩,
  ⟨3081345631606587457238101336784897, 56, 3, 111, 4, 600, 4601476143199170602808897996265150⟩,
  ⟨4601476143199170019622770249302017, 56, 3, 111, 4, 600, 6871537707177427229303336905624049⟩,
  ⟨6871537707177422596480424227110913, 57, 5, 112, 4, 600, 10292036476972406288950679842383602⟩,
  ⟨10292036476972398009052740924211201, 57, 11, 112, 4, 600, 15415183523287547240225660850929366⟩,
  ⟨15415183523287540322696633209847809, 57, 13, 113, 4, 600, 23157031248316393906984275666348851⟩,
  ⟨23157031248316388634289927931035649, 58, 3, 114, 4, 600, 34889927080796692208996824749426740⟩,
  ⟨34889927080796691647908359174094849, 58, 7, 114, 4, 600, 52567490135067015416181927822302601⟩,
  ⟨52567490135067002365110495672795137, 58, 3, 115, 4, 600, 79435318426323470240611415683334567⟩,
  ⟨79435318426323466865113454973288449, 58, 3, 115, 4, 600, 120035592288666572151726998626302238⟩,
  ⟨120035592288666565644125617067655169, 59, 7, 116, 4, 600, 181920608757490217265097046311423746⟩,
  ⟨181920608757490215981511104515801089, 59, 7, 117, 4, 600, 276519325311385128291896878864017343⟩,
  ⟨276519325311385106086628700136144897, 59, 5, 117, 4, 600, 420309374473305361251675624206939931⟩,
  ⟨420309374473305317532892169515302913, 60, 5, 118, 4, 600, 640738290863749884061253396194439237⟩,
  ⟨640738290863749850288339454577868801, 60, 3, 118, 4, 600, 976769927850071993995113035200928568⟩,
  ⟨976769927850071982722102767933980673, 60, 5, 119, 4, 600, 1493372689690776720250681565196841244⟩,
  ⟨1493372689690776578733409946388398081, 61, 3, 120, 4, 600, 2289838124192524087391228584462210070⟩,
  ⟨2289838124192523887551501119275401217, 61, 3, 120, 4, 600, 3511085123761869960912301716222281546⟩,
  ⟨3511085123761869907263021035183669249, 61, 3, 121, 4, 600, 5399268679207142168502245680771331055⟩,
  ⟨5399268679207142010639109174425812993, 62, 3, 122, 4, 600, 8326872140821681234185648371225586823⟩,
  ⟨8326872140821681045495952879480995841, 62, 3, 122, 4, 600, 12841887257178325879053758440799579927⟩,
  ⟨12841887257178325612703270398737776641, 62, 13, 123, 4, 600, 19862118957769143614314391550047760876⟩,
  ⟨19862118957769143573731554587886747649, 62, 3, 123, 4, 600, 30720077321349608727371471095931502702⟩,
  ⟨30720077321349608555693772916607942657, 63, 3, 124, 4, 600, 47650253267337837270831674435094097390⟩,
  ⟨47650253267337836994417462681708527617, 63, 5, 125, 4, 600, 74122616193636635324649386393768820404⟩,
  ⟨74122616193636635020278109177561219073, 63, 3, 125, 4, 600, 115301847412323654475988169831761896002⟩,
  ⟨115301847412323654404250831767335862273, 64, 3, 126, 4, 600, 179870881963224900870631297557043944809⟩,
  ⟨179870881963224900436763876943395291137, 64, 5, 127, 4, 600, 281398002004689622016626154151445077351⟩,
  ⟨281398002004689621490525013169248665601, 64, 3, 127, 4, 600, 440231540914003318954065798380335689846⟩,
  ⟨440231540914003315883707729222901432321, 65, 3, 128, 4, 600, 690674373078414091141994792958596469033⟩,
  ⟨690674373078414090960806773390160429057, 65, 3, 129, 4, 600, 1086661013643371503111669323467185741372⟩,
  ⟨1086661013643371501872540034889202794497, 65, 3, 129, 4, 600, 1709679994798904496279462988225679062997⟩,
  ⟨1709679994798904493350611942495901188097, 66, 3, 130, 4, 600, 2697495102904938200619854398160199651984⟩,
  ⟨2697495102904938193710113995794684051457, 66, 5, 130, 4, 600, 4256047829027791372298179860031612614174⟩,
  ⟨4256047829027791371717722313178885390337, 66, 3, 131, 4, 600, 6734013453928416570362262859963036439472⟩,
  ⟨6734013453928416569609963643872552681473, 67, 5, 132, 4, 600, 10684634680233087623781142314944450254251⟩,
  ⟨10684634680233087622146022920250835599361, 67, 3, 132, 4, 600, 16952953692636499027138356366797992483967⟩,
  ⟨16952953692636499015076645308468440334337, 67, 3, 133, 4, 600, 26974032986506073988433062313029785064945⟩,
  ⟨26974032986506073985090676257932047286273, 68, 3, 134, 4, 600, 43038568187358580269544679007100466558629⟩,
  ⟨43038568187358580249759275212344116903937, 68, 5, 134, 4, 600, 68670426574496579154060354672140168748591⟩,
  ⟨68670426574496579131459895746206525030401, 68, 3, 135, 4, 600, 109872682519194526610335833193930440048281⟩,
  ⟨109872682519194526485193121397884841885697, 69, 5, 136, 4, 600, 176284615064129884716243185887273012980688⟩,
  ⟨176284615064129884709387883876307244679169, 69, 7, 137, 4, 600, 283622358458733414510215173169880989216786⟩,
  ⟨283622358458733414459599275084323175268353, 69, 5, 137, 4, 600, 456316861164717760152777500357888841986940⟩,
  ⟨456316861164717760067507302898872614912001, 70, 11, 138, 4, 600, 736191202679077986242245115343514485390993⟩,
  ⟨736191202679077986173770801341904629792769, 70, 17, 139, 4, 600, 1190993767889708386521122540837570156642153⟩,
  ⟨1190993767889708386504342398601773350649857, 70, 3, 139, 4, 600, 1926763251163794900833691702626868887273175⟩,
  ⟨1926763251163794900821801833237777091657729, 71, 3, 140, 4, 600, 3125638162999045061333145196141282837577720⟩,
  ⟨3125638162999045061323280697265955134242817, 71, 5, 141, 4, 600, 5084371411811779966419203267552620351701272⟩,
  ⟨5084371411811779966319277992775098658979841, 71, 3, 141, 4, 600, 8270577496547162078546025534914160485273498⟩,
  ⟨8270577496547162078252923988544051172343809, 72, 11, 142, 4, 600, 13490230849923593256528102683536296801111523⟩,
  ⟨13490230849923593256169391725497518550679553, 72, 3, 143, 4, 600, 22064022012319476970090382911035941451777732⟩,
  ⟨22064022012319476970059614069863110785630209, 72, 11, 143, 4, 600, 36086933780149188999919724345376110084941471⟩,
  ⟨36086933780149188998991747849049005669482497, 73, 5, 144, 4, 600, 59182571399444669958346466472440369297950911⟩,
  ⟨59182571399444669958305665226028375563304961, 73, 11, 145, 4, 600, 97322450745753457264769316149468884259656660⟩,
  ⟨97322450745753457264744130194893579485184001, 74, 11, 146, 4, 600, 160473907674109033978755876899135635506680785⟩,
  ⟨160473907674109033978296233228136323372548097, 74, 3, 146, 4, 600, 264603643320419784915324011233949226538734472⟩,
  ⟨264603643320419784915147793505104010800005121, 74, 7, 147, 4, 600, 437478023623094044393044351928438631189341408⟩,
  ⟨437478023623094044392787455191770522489716737, 75, 3, 148, 4, 600, 725241345828507015815598759051246243949618907⟩,
  ⟨725241345828507015812262291695473702792593409, 75, 7, 149, 4, 600, 1205512281510496106283493764862698510419688202⟩,
  ⟨1205512281510496106281983615026363236142284801, 75, 13, 149, 4, 600, 2003829303488557972219830542310488223632064116⟩,
  ⟨2003829303488557972214012586803592820728791041, 76, 17, 150, 4, 600, 3339715505814263287023354311339321367881318001⟩,
  ⟨3339715505814263287008620527912768074814586881, 76, 7, 151, 4, 600, 5581035689716279981845516971089781316134598118⟩,
  ⟨5581035689716279981835659188469007027405848577, 76, 3, 151, 4, 600, 9326530752592538991867590466063762854687106552⟩,
  ⟨9326530752592538991852523892224087867867004929, 77, 7, 152, 4, 600, 15627120416566165333015117810526582783048270075⟩,
  ⟨15627120416566165333011660282682484943608610817, 77, 5, 153, 4, 600, 26253562299831157759459589274906574705262465764⟩,
  ⟨26253562299831157759457920957275506517001371649, 78, 7, 154, 4, 600, 44222667162826705737042453523588519866415643389⟩,
  ⟨44222667162826705737039507774341392219993276417, 78, 5, 154, 4, 600, 74490626020939206552613215317668389561677562976⟩,
  ⟨74490626020939206552599405355055658447738503169, 78, 3, 155, 4, 600, 125806390613141771066612329044094000933958360494⟩,
  ⟨125806390613141771066602308392300306341021351937, 79, 3, 156, 4, 600, 213032154771586732339446575544295185404129488863⟩,
  ⟨213032154771586732339443803074415535854555496449, 79, 3, 157, 4, 600, 361681258323316141127411256775229931984178664663⟩,
  ⟨361681258323316141127403675467090037576331952129, 79, 3, 157, 4, 600, 614054403020030070714080906793015086018483580529⟩,
  ⟨614054403020030070714071391203563808203957338113, 80, 3, 158, 4, 600, 1045257050474095631482174857026510837964958490677⟩,
  ⟨1045257050474095631482151102977406321184596819969, 80, 3, 159, 4, 600, 1783905366142456544396204549081440121488378572323⟩,
  ⟨1783905366142456544396043294496114458151528431617, 81, 3, 160, 4, 600, 3052460293177092309299896303915573628392615315895⟩,
  ⟨3052460293177092309299863206213134401211654471681, 81, 3, 161, 4, 600, 5236665214072700583954431989325643906078660559876⟩,
  ⟨5236665214072700583954393679809671229163035426817, 81, 5, 161, 4, 600, 8983790100586944112917315379584591530919696331798⟩,
  ⟨8983790100586944112916654629088622959197968924673, 82, 5, 162, 4, 600, 15452118973009543874216645962032431489820506550005⟩,
  ⟨15452118973009543874216351177560576658642546196481, 82, 7, 163, 4, 600, 26646320717900902325315307808415572193570257440608⟩,
  ⟨26646320717900902325314813277160295169262524301313, 83, 5, 164, 4, 600, 46068527818948671131322054954734910314858319791610⟩,
  ⟨46068527818948671131321999247433142472745949331457, 83, 5, 164, 4, 600, 79647365873649035867041145365562188541769663510392⟩,
  ⟨79647365873649035867041111064306933342691213180929, 83, 3, 165, 4, 600, 138055434180991662169537925844798684460664769513170⟩,
  ⟨138055434180991662169537644729248096738894011170817, 84, 5, 166, 4, 600, 239909665621189955147952084840604470332922481634177⟩,
  ⟨239909665621189955147949035897449380381753761333249, 84, 3, 167, 4, 600, 417975950771139832968871209208000698265099886411259⟩,
  ⟨417975950771139832968867325514999673519315244548097, 85, 5, 168, 4, 600, 730064660680257574918954928566199429747070627143561⟩,
  ⟨730064660680257574918954764539144224434184203010049, 85, 3, 168, 4, 600, 1275179607321516564191774322061705245345041741257104⟩,
  ⟨1275179607321516564191772215500405061389607287914497, 85, 3, 169, 4, 600, 2232981179043011227962481124031820418611134539725379⟩,
  ⟨2232981179043011227962479596895233066840634310000641, 86, 3, 170, 4, 600, 3920122514319953044645241958993853606231335788667338⟩,
  ⟨3920122514319953044645239053273483616935968317112321, 86, 17, 171, 4, 600, 6899415625203117358575620733761331165807304238117228⟩,
  ⟨6899415625203117358575611542056539471858763112120321, 87, 7, 172, 4, 600, 12173635569802833739353412365317538534790795357829618⟩,
  ⟨12173635569802833739353411828876854844459342901542913, 87, 5, 173, 4, 600, 21533808696806790347834035146191058791532526554728780⟩,
  ⟨21533808696806790347834034034108256833499246270349313, 87, 5, 173, 4, 600, 38090914939240455815279757980333716532145333402661878⟩,
  ⟨38090914939240455815279753412334971569092119024893953, 88, 5, 174, 4, 600, 67547889158919741645762762717874016249190024404144812⟩,
  ⟨67547889158919741645762758546016083857458497994096641, 88, 3, 175, 4, 600, 120085136282523985148022681859584149079926218656171339⟩,
  ⟨120085136282523985148022647266037495716244092308422657, 89, 3, 176, 4, 600, 214018398441298302419364806905249047920950582291899466⟩,
  ⟨214018398441298302419364782317008889848219699962183681, 89, 3, 177, 4, 600, 382379538548452966989265077739722549862152530599101038⟩,
  ⟨382379538548452966989265071467493017482892471110205441, 89, 3, 177, 4, 600, 683184775539902634354153594355254191236101215050233249⟩,
  ⟨683184775539902634354153570999452116718593361953423361, 90, 3, 178, 4, 600, 1223659842411470051754328396056796457944858332743242256⟩,
  ⟨1223659842411470051754328233088867730687241699356311553, 90, 3, 179, 4, 600, 2197149228152150670705549360746233614211758429066443377⟩,
  ⟨2197149228152150670705549303294811879909799182414643201, 91, 3, 180, 4, 600, 3954868610673871207269988745930661383837638528346357281⟩,
  ⟨3954868610673871207269988698888939890993188082179637249, 91, 3, 181, 4, 600, 7136340693038185378451624052217375981081041606066367175⟩,
  ⟨7136340693038185378451624040047049905973214192391421953, 92, 3, 182, 4, 600, 12908847386962406440132493263551774718804880783570260558⟩,
  ⟨12908847386962406440132493240795685818874512708091248641, 92, 17, 183, 4, 600, 23408043261691830344773587743309510284892449710672130381⟩,
  ⟨23408043261691830344773587098590337825066402543208235009, 92, 7, 183, 4, 600, 42446585114534519025189437938777145922787076611684265661⟩,
  ⟨42446585114534519025189437190863291788131729728629374977, 93, 3, 184, 4, 600, 77158459163753859028011021382502605961537233151152952245⟩,
  ⟨77158459163753859028011021233861769955609084232598552577, 93, 5, 185, 4, 600, 140599858920618143117708972026148114141332109046068473091⟩,
  ⟨140599858920618143117708971773938463470923967706620231681, 94, 3, 186, 4, 600, 256829075628329141428348388440394259940221114344092956041⟩,
  ⟨256829075628329141428348386799050826519711587197840785409, 94, 3, 187, 4, 600, 470282574039429361193242379383150846782760773002268459894⟩,
  ⟨470282574039429361193242378833483461517131301964392431617, 95, 5, 188, 4, 600, 863229791459041449656929344258794087140334345383529218422⟩,
  ⟨863229791459041449656929343901210980325954635044667523073, 95, 5, 189, 4, 600, 1588342816284636267368749992778228203799756528482188241950⟩,
  ⟨1588342816284636267368749986306871889634645433841518379009, 96, 3, 190, 4, 600, 2929610083369440226480138863632674818659457133529911676332⟩,
  ⟨2929610083369440226480138857850779580951810807814393167873, 96, 5, 190, 4, 600, 5403503042659189751063367226702549004866673267746547398014⟩,
  ⟨5403503042659189751063367222783395899161064034785906655233, 96, 5, 191, 4, 600, 9990476736649879717521603398568411973560011726537498526499⟩,
  ⟨9990476736649879717521603384503828564027806516931576463361, 97, 7, 192, 4, 600, 18515683551924443743140038272613762271998201411379855044917⟩,
  ⟨18515683551924443743140038261902114700069662968732712960001, 97, 3, 193, 4, 600, 34398025443130744376144604415444817531684973870801217854064⟩,
  ⟨34398025443130744376144604391218606060656589753308667707393, 98, 3, 194, 4, 600, 64056767380763475082687063288535981952956049362828141196805⟩,
  ⟨64056767380763475082687063279955395890077856569586012389377, 98, 5, 195, 4, 600, 119572632444091820154349184789250072328145332263227223126317⟩,
  ⟨119572632444091820154349184612793108776375799574886136938497, 99, 5, 196, 4, 600, 223733681150945139044360029875492883532685384982342505115509⟩,
  ⟨223733681150945139044360029845965075551369161456812631785473, 99, 5, 197, 4, 600, 419624948647550438563199700422210052811901271710110802726006⟩,
  ⟨419624948647550438563199700327508101970851013888963761930241, 100, 13, 198, 4, 600, 788894903457394824498815436615715231705199906111251872428325⟩,
  ⟨788894903457394824498815436519120255967808825717203088179201, 100, 7, 198, 4, 600, 1483122418499902270057773020655946081219480592348341805776369⟩,
  ⟨1483122418499902270057773020579887045205786828258539613454337, 100, 5, 199, 4, 600, 2794861801973149166686647825448320476298904956362759093797864⟩,
  ⟨2794861801973149166686647825307391533569531933033698942779393, 101, 5, 200, 4, 600, 5279183403727059537074779225580628452298004762396986891916097⟩,
  ⟨5279183403727059537074779225515555721486288986453489460707329, 101, 3, 201, 4, 600, 9995253911056566056861582000309452166014040481018606712272006⟩,
  ⟨9995253911056566056861582000181402553382986268408753065820161, 102, 7, 202, 4, 600, 18968770755649572027910646729233150623531267273824611373800389⟩,
  ⟨18968770755649572027910646728414417355863861511044607330222081, 102, 3, 203, 4, 600, 36082817259635630346425585776717202792487701007675964165933017⟩,
  ⟨36082817259635630346425585775795254595948378966516317443588097, 103, 3, 204, 4, 600, 68797904908371935193851450212516285429608242562824445259107427⟩,
  ⟨68797904908371935193851450211946214503681606279442034516295681, 103, 7, 205, 4, 600, 131480440491555253926027215960608321051480403111822554853364532⟩,
  ⟨131480440491555253926027215960013370369773287446053435482308609, 104, 7, 206, 4, 600, 251858088230490286409412133683403389463876830618884580857221719⟩,
  ⟨251858088230490286409412133682963666823669662404093404449341441, 104, 13, 207, 4, 600, 483567529402541349906071296671290240301445751815859336542735014⟩,
  ⟨483567529402541349906071296670787236543275190389345444710842369, 105, 3, 208, 4, 600, 930598845472446242263683873148670548547725144171495900265753871⟩,
  ⟨930598845472446242263683873145895554337774864072247935005360129, 105, 7, 209, 4, 600, 1795021773044629640633061337534749647033752404477136016854782980⟩,
  ⟨1795021773044629640633061337532823088553533544475800013945962497, 106, 5, 210, 4, 600, 3470375427886283971890585252563457971203498185986546693628860267⟩,
  ⟨3470375427886283971890585252561640667303010996316561019913633793, 106, 5, 211, 4, 600, 6724816384704088052196867422741668137529390197306758243032640920⟩,
  ⟨6724816384704088052196867422741412849600512234948355493629788161, 107, 7, 212, 4, 600, 13061087822736384350266804727724432956779661540766361558738743551⟩,
  ⟨13061087822736384350266804727723719015961613001967438615493476353, 107, 5, 212, 4, 600, 25367535015714666493629305182290067599889888363821202999869551284⟩,
  ⟨25367535015714666493629305182286041406367499482897579977507602433, 107, 3, 213, 4, 600, 49382134830591217440931714088183493937728732326707289022881465501⟩,
  ⟨49382134830591217440931714088130978181918701324267726827925012481, 108, 7, 214, 4, 600, 96350031958353530918084544376397775208276932806015698122040357114⟩,
  ⟨96350031958353530918084544376397710304566201120670341490836242433, 108, 5, 215, 4, 600, 188417840274113571573143109002733300151151682191533112248746429073⟩,
  ⟨188417840274113571573143109002660348380289267863352258775320887297, 109, 5, 216, 4, 600, 369298966937262600283360493645214282825366965012170427199628938526⟩,
  ⟨369298966937262600283360493645208649183275454724193471611111735297, 109, 3, 217, 4, 600, 725467303938978085889979280849698768617812226613748953120495052760⟩,
  ⟨725467303938978085889979280849679482119592135581790978176907739137, 110, 5, 218, 4, 600, 1428364513977632409107825872961813380351019182501037348143867236919⟩,
  ⟨1428364513977632409107825872961722359387089066972709208543216009217, 110, 3, 219, 4, 600, 2818639307582527953972776389311132122523855758826146171525279590937⟩,
  ⟨2818639307582527953972776389310699742656789368613426341994291003393, 111, 3, 220, 4, 600, 5574642186107666397857268858858939491032316751257665431944264428346⟩,
  ⟨5574642186107666397857268858858793183645280703225821505958809960449, 111, 3, 221, 4, 600, 11050179622240085393085964049115652266247978638394295074033907743234⟩,
  ⟨11050179622240085393085964049115530581886489508856138446002156732417, 112, 3, 222, 4, 600, 21953023516183636314264115244242854089347825824260861712724284707809⟩,
  ⟨21953023516183636314264115244242743043425677959413979540509457121281, 112, 7, 223, 4, 600, 43710909045556751416845882797425550593132016559188723707325496845333⟩,
  ⟨43710909045556751416845882797425081209496005010771104550457335349249, 113, 3, 224, 4, 600, 87227547384244361716283561671306050946949805554827670858468193651904⟩,
  ⟨87227547384244361716283561671305606440184965119939756394378000596993, 113, 5, 225, 4, 600, 174455094768488723432567123342611212880369930239879512788756001193386⟩,
  ⟨174455094768488723432567123342609156730813950448138614712209630035969, 114, 11, 226, 4, 600, 215679573337205118357336120696157045389097155380324579848828881993728⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verified : covers 54 certificate = true := by decide +kernel

/-- This also excludes composite indices other than prime powers. -/
theorem smallDivisor {p k : ℕ} (hp : 1 < p) (hu : p ≤ 600) (hd : p ∣ k)
    (hs : p^2 ≤ k) (hk : 55 ≤ k) : ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  apply noRecord hp hd
  rcases le_or_gt k (2^227) with h | h
  · exact finite hu hs h hk verified
  · exact beyond hu h

end RecordPrimeCover

theorem OMA.solution : OMA.R_oeis_a211200_R1_H1_R1_H2_R1.H1 := by
  intro p a _ hu hp _ ha hk
  exact RecordPrimeCover.smallDivisor hp.one_lt hu (dvd_pow_self p (by omega : a ≠ 0))
    (Nat.pow_le_pow_right hp.pos ha) hk
