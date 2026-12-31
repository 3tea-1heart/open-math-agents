import OMAStatements.S_oeis_a177356

-- Reduction of: A177356 (Rumor Sequence Conjecture)
-- Credit: @lee-pedri
-- Formalizes the all-base real-strip / base-b shift reduction:
-- Any non-terminating rumor sequence (b > 1, n > 0) produces a real seed A ∈ (0, 1)
-- whose base-b shift orbit A_t = fract(b^t * A) satisfies the exact integrality identity
--   z_t = (t + 1 + n') * A_t + ∑_{j=0}^∞ A_{t+j+1} / b^(j+1) ∈ {1, ..., t + n' - 1}
-- for every t : ℕ (where n' = n + 1 ≥ 2).
-- Splits the remaining Diophantine shift exclusion into:
--   H1: binary base (b = 2)
--   H2: higher bases (3 ≤ b)

namespace OMA.R_oeis_a177356_R7

open OMA.S_oeis_a177356

private lemma fract_nat_mul_fract (b : ℕ) (x : ℝ) :
    Int.fract ((b : ℝ) * Int.fract x) = Int.fract ((b : ℝ) * x) := by
  have h : (b : ℝ) * x = (b : ℝ) * Int.fract x + ((b : ℤ) * ⌊x⌋ : ℤ) := by
    unfold Int.fract
    push_cast
    ring
  rw [h, Int.fract_add_intCast]

private lemma tsum_inv_pow_succ {b : ℕ} (hb : 1 < b) :
    (∑' j : ℕ, ((b : ℝ) ^ (j + 1))⁻¹) = ((b : ℝ) - 1)⁻¹ := by
  have hb1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hinv_nn : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hrew : (fun j : ℕ => ((b : ℝ) ^ (j + 1))⁻¹) =
      (fun j : ℕ => (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := by
    ext j
    rw [pow_succ', mul_inv, inv_pow]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
  have hne : (b : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hb0.ne', hne]

private lemma summable_inv_pow_succ {b : ℕ} (hb : 1 < b) :
    Summable (fun j : ℕ => ((b : ℝ) ^ (j + 1))⁻¹) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hinv_nn : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hrew : (fun j : ℕ => ((b : ℝ) ^ (j + 1))⁻¹) =
      (fun j : ℕ => (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := by
    ext j
    rw [pow_succ', mul_inv, inv_pow]
  rw [hrew]
  exact (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _

private lemma nat_linear_div_pow_tendsto {b : ℕ} (hb : 1 < b) (C : ℝ) :
    Filter.Tendsto (fun m : ℕ => (2 * (m : ℝ) + C) / (b : ℝ) ^ m) Filter.atTop (nhds 0) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (b : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hb1
    simpa only [pow_one] using h
  have h2 : Filter.Tendsto (fun m : ℕ => C / (b : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 0 hb1
    simpa only [pow_zero, one_div, mul_zero, ← div_eq_mul_inv] using h.const_mul C
  have h3 : Filter.Tendsto (fun m : ℕ => 2 * ((m : ℝ) / (b : ℝ) ^ m) + C / (b : ℝ) ^ m)
      Filter.atTop (nhds (2 * 0 + 0)) :=
    (h1.const_mul 2).add h2
  refine h3.congr' ?_ |>.trans (by simp)
  exact Filter.Eventually.of_forall fun m => by ring

private lemma rumorSeq_nonterminating_real_seed
    {b n z0 : ℕ} (hb : 1 < b) (hn : 0 < n) (hno : ∀ m : ℕ, rumorSeq b n z0 m ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧
      ∀ t : ℕ, 0 < Int.fract ((b : ℝ) ^ t * A) ∧
        ∃ z : ℕ, 0 < z ∧ z < t + (n + 1) ∧
          (z : ℝ) = ((t + 1 + (n + 1) : ℕ) : ℝ) * Int.fract ((b : ℝ) ^ t * A) +
            ∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * A) / (b : ℝ) ^ (j + 1) := by
  let n' : ℕ := n + 1
  let z : ℕ → ℕ := fun t => rumorSeq b n z0 (t + 1)
  have hz_pos : ∀ t, 0 < z t := fun t => Nat.pos_of_ne_zero (hno (t + 1))
  have hz_lt : ∀ t, z t < t + n' := by
    intro t
    change (b * rumorSeq b n z0 t) % (t + 1 + n) < t + (n + 1)
    have heq : t + 1 + n = t + (n + 1) := by omega
    rw [heq]
    exact Nat.mod_lt _ (by omega)
  have hz_step : ∀ t, z (t + 1) = (b * z t) % (t + 1 + n') := by
    intro t
    change (b * rumorSeq b n z0 (t + 1)) % (t + 1 + 1 + n) = (b * z t) % (t + 1 + n')
    have heq : t + 1 + 1 + n = t + 1 + n' := by omega
    rw [heq]
  let q : ℕ → ℕ := fun t => (b * z t) / (t + 1 + n')
  have hq_lt : ∀ t, q t < b := by
    intro t
    have hlt : z t < t + 1 + n' := by have := hz_lt t; omega
    have hmul : b * z t < b * (t + 1 + n') := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul
  have hq_le : ∀ t, (q t : ℝ) ≤ (b : ℝ) - 1 := by
    intro t
    have hle : q t + 1 ≤ b := hq_lt t
    have hleR : (q t : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hle
    linarith
  have hz_rec : ∀ t, (z (t + 1) : ℝ) =
      (b : ℝ) * (z t : ℝ) - ((t + 1 + n' : ℕ) : ℝ) * (q t : ℝ) := by
    intro t
    have hdm : (t + 1 + n') * q t + z (t + 1) = b * z t := by
      rw [hz_step t]
      exact Nat.div_add_mod (b * z t) (t + 1 + n')
    have hdmR : ((t + 1 + n' : ℕ) : ℝ) * (q t : ℝ) + (z (t + 1) : ℝ) = (b : ℝ) * (z t : ℝ) := by
      exact_mod_cast hdm
    linarith
  have hb1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hsum_q : ∀ t, Summable (fun j : ℕ => (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1)) := by
    intro t
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((summable_inv_pow_succ hb).mul_left ((b : ℝ) - 1))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hq_le (t + j)) (by positivity)
  let A : ℕ → ℝ := fun t => ∑' j : ℕ, (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1)
  have hA_nonneg : ∀ t, 0 ≤ A t := fun t => tsum_nonneg fun j => by positivity
  have hA_le_one : ∀ t, A t ≤ 1 := by
    intro t
    have hle : A t ≤ ∑' j : ℕ, ((b : ℝ) - 1) * ((b : ℝ) ^ (j + 1))⁻¹ := by
      refine (hsum_q t).tsum_le_tsum (fun j => ?_)
        ((summable_inv_pow_succ hb).mul_left ((b : ℝ) - 1))
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hq_le (t + j)) (by positivity)
    rw [tsum_mul_left, tsum_inv_pow_succ hb, mul_inv_cancel₀ (by linarith)] at hle
    exact hle
  have hA_shift : ∀ t, A (t + 1) = (b : ℝ) * A t - (q t : ℝ) := by
    intro t
    have hsplit : A t = (q t : ℝ) / (b : ℝ) +
        ∑' j : ℕ, (q (t + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 2) := by
      simpa [A, pow_one] using (hsum_q t).tsum_eq_zero_add
    have htail : (∑' j : ℕ, (q (t + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 2)) =
        (b : ℝ)⁻¹ * A (t + 1) := by
      rw [← tsum_mul_left]
      congr 1; ext j
      have hidx : t + (j + 1) = t + 1 + j := by omega
      rw [hidx, pow_succ', div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    rw [htail] at hsplit
    have hmul : (b : ℝ) * A t = (q t : ℝ) + A (t + 1) := by
      calc (b : ℝ) * A t = (b : ℝ) * ((q t : ℝ) / (b : ℝ) + (b : ℝ)⁻¹ * A (t + 1)) := by rw [hsplit]
        _ = (q t : ℝ) + A (t + 1) := by field_simp [hb0.ne']
    linarith
  let V : ℕ → ℝ := fun t => (z t : ℝ) - ((t + 1 + n' : ℕ) : ℝ) * A t
  have hV_step : ∀ t, V (t + 1) = (b : ℝ) * V t - A (t + 1) := by
    intro t
    dsimp only [V]
    rw [hz_rec t, hA_shift t]
    push_cast
    ring
  have hV_tele : ∀ t m : ℕ,
      V t = (∑ j ∈ Finset.range m, A (t + j + 1) / (b : ℝ) ^ (j + 1)) +
        V (t + m) / (b : ℝ) ^ m := by
    intro t m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hs := hV_step (t + m)
      have hidx : t + m + 1 = t + (m + 1) := by omega
      rw [hidx] at hs ⊢
      have hdiv : V (t + m) / (b : ℝ) ^ m =
          A (t + (m + 1)) / (b : ℝ) ^ (m + 1) + V (t + (m + 1)) / (b : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        have hbm : (b : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hb0.ne', hbm]
        linarith [hs]
      linarith
  have hsum_A : ∀ t, Summable (fun j : ℕ => A (t + j + 1) / (b : ℝ) ^ (j + 1)) := by
    intro t
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (hA_nonneg _) (by positivity))
      (fun j => ?_) (summable_inv_pow_succ hb)
    rw [div_eq_mul_inv]
    calc A (t + j + 1) * ((b : ℝ) ^ (j + 1))⁻¹
        ≤ 1 * ((b : ℝ) ^ (j + 1))⁻¹ := mul_le_mul_of_nonneg_right (hA_le_one _) (by positivity)
      _ = ((b : ℝ) ^ (j + 1))⁻¹ := one_mul _
  have hV_eq : ∀ t, V t = ∑' j : ℕ, A (t + j + 1) / (b : ℝ) ^ (j + 1) := by
    intro t
    have hlim_sum : Filter.Tendsto
        (fun m : ℕ => ∑ j ∈ Finset.range m, A (t + j + 1) / (b : ℝ) ^ (j + 1))
        Filter.atTop (nhds (∑' j : ℕ, A (t + j + 1) / (b : ℝ) ^ (j + 1))) :=
      (hsum_A t).hasSum.tendsto_sum_nat
    have hlim_rem : Filter.Tendsto (fun m : ℕ => V (t + m) / (b : ℝ) ^ m) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun m : ℕ => (2 * (m : ℝ) + (2 * (t : ℝ) + 2 * (n' : ℝ) + 1)) / (b : ℝ) ^ m) ?_
        (nat_linear_div_pow_tendsto hb _)
      intro m
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < (b : ℝ) ^ m by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hzm : (z (t + m) : ℝ) ≤ ((t + m + n' : ℕ) : ℝ) := by exact_mod_cast (hz_lt (t + m)).le
      have hAm : ((t + m + 1 + n' : ℕ) : ℝ) * A (t + m) ≤ ((t + m + 1 + n' : ℕ) : ℝ) := by
        calc ((t + m + 1 + n' : ℕ) : ℝ) * A (t + m)
            ≤ ((t + m + 1 + n' : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left (hA_le_one _) (by positivity)
          _ = ((t + m + 1 + n' : ℕ) : ℝ) := mul_one _
      have hVm_le : V (t + m) ≤ 2 * (m : ℝ) + (2 * (t : ℝ) + 2 * (n' : ℝ) + 1) := by
        dsimp only [V]
        have hnn : 0 ≤ ((t + m + 1 + n' : ℕ) : ℝ) * A (t + m) := mul_nonneg (by positivity) (hA_nonneg _)
        push_cast at hzm hnn ⊢
        linarith
      have hVm_ge : -(2 * (m : ℝ) + (2 * (t : ℝ) + 2 * (n' : ℝ) + 1)) ≤ V (t + m) := by
        dsimp only [V]
        have hznn : (0 : ℝ) ≤ (z (t + m) : ℝ) := Nat.cast_nonneg _
        push_cast at hAm ⊢
        linarith
      exact abs_le.mpr ⟨hVm_ge, hVm_le⟩
    have hlim_const : Filter.Tendsto (fun _ : ℕ => V t) Filter.atTop
        (nhds ((∑' j : ℕ, A (t + j + 1) / (b : ℝ) ^ (j + 1)) + 0)) := by
      have hadd := hlim_sum.add hlim_rem
      exact hadd.congr (fun m => (hV_tele t m).symm)
    rw [add_zero] at hlim_const
    exact tendsto_nhds_unique tendsto_const_nhds hlim_const
  have hV_nonneg : ∀ t, 0 ≤ V t := by
    intro t; rw [hV_eq t]
    exact tsum_nonneg fun j => div_nonneg (hA_nonneg _) (by positivity)
  have hA_lt_one : ∀ t, A t < 1 := by
    intro t
    by_contra h
    push Not at h
    have hA1 : A t = 1 := le_antisymm (hA_le_one t) h
    have hVt := hV_nonneg t
    dsimp only [V] at hVt
    rw [hA1, mul_one] at hVt
    have hzl : (z t : ℝ) < ((t + n' : ℕ) : ℝ) := by exact_mod_cast hz_lt t
    push_cast at hVt hzl
    linarith
  have hA_pos : ∀ t, 0 < A t := by
    intro t
    by_contra h
    push Not at h
    have hA0 : A t = 0 := le_antisymm h (hA_nonneg t)
    have hq0 : ∀ j : ℕ, q (t + j) = 0 := by
      intro j
      have hterm0 : (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) = 0 := by
        have hle := (hsum_q t).le_tsum j (fun k _ => by positivity)
        have hnn : 0 ≤ (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) := by positivity
        linarith [hA0]
      have hqR : (q (t + j) : ℝ) = 0 := by
        have hpow : (b : ℝ) ^ (j + 1) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hterm0).resolve_right hpow
      exact_mod_cast hqR
    have hgrow : ∀ j : ℕ, z (t + j) = b ^ j * z t := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hdm : (t + j + 1 + n') * q (t + j) + z (t + j + 1) = b * z (t + j) := by
          rw [hz_step (t + j)]
          exact Nat.div_add_mod (b * z (t + j)) (t + j + 1 + n')
        rw [hq0 j, mul_zero, zero_add, ih] at hdm
        have hidx : t + (j + 1) = t + j + 1 := by omega
        rw [hidx, hdm, pow_succ']
        ring
    have hge : ∀ j : ℕ, b ^ j ≤ t + j + n' := by
      intro j
      have h1 : b ^ j ≤ b ^ j * z t := Nat.le_mul_of_pos_right _ (hz_pos t)
      have h2 := hz_lt (t + j)
      rw [hgrow j] at h2
      omega
    -- Contradiction with b^j > t + j + n' for large j
    have hlim : Filter.Tendsto (fun j : ℕ => ((t + j + n' : ℕ) : ℝ) / (b : ℝ) ^ j)
        Filter.atTop (nhds 0) := by
      have h := nat_linear_div_pow_tendsto hb ((t : ℝ) + (n' : ℝ))
      refine squeeze_zero (fun j => by positivity) (fun j => ?_) h
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast; linarith
    have hge1 : ∀ j : ℕ, (1 : ℝ) ≤ ((t + j + n' : ℕ) : ℝ) / (b : ℝ) ^ j := by
      intro j
      rw [one_le_div (by positivity)]
      exact_mod_cast hge j
    have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge1)
    linarith
  have hA_fract : ∀ t, A t = Int.fract ((b : ℝ) ^ t * A 0) := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, one_mul]
      exact (Int.fract_eq_self.mpr ⟨hA_nonneg 0, hA_lt_one 0⟩).symm
    | succ t ih =>
      have hstep : A (t + 1) = Int.fract ((b : ℝ) * A t) := by
        have h1 : Int.fract ((b : ℝ) * A t) = Int.fract (A (t + 1) + (q t : ℤ)) := by
          congr 1; push_cast; linarith [hA_shift t]
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hA_nonneg (t + 1), hA_lt_one (t + 1)⟩]
      rw [hstep, ih, fract_nat_mul_fract, pow_succ', mul_assoc]
  refine ⟨A 0, hA_pos 0, hA_lt_one 0, fun t => ?_⟩
  refine ⟨by rw [← hA_fract t]; exact hA_pos t, z t, hz_pos t, hz_lt t, ?_⟩
  have hVt := hV_eq t
  dsimp only [V] at hVt
  have hsum_eq : (∑' j : ℕ, A (t + j + 1) / (b : ℝ) ^ (j + 1)) =
      ∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * A 0) / (b : ℝ) ^ (j + 1) := by
    congr 1; ext j; rw [hA_fract (t + j + 1)]
  rw [← hA_fract t, ← hsum_eq]
  linarith

/-- Base-2 real-strip exclusion: no seed `A ∈ (0, 1)` produces an all-positive integer orbit. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : ℝ, 0 < A → A < 1 →
    ¬ (∀ t : ℕ, 0 < Int.fract ((2 : ℝ) ^ t * A) ∧
      ∃ z : ℕ, 0 < z ∧ z < t + n ∧
        (z : ℝ) = ((t + 1 + n : ℕ) : ℝ) * Int.fract ((2 : ℝ) ^ t * A) +
          ∑' j : ℕ, Int.fract ((2 : ℝ) ^ (t + j + 1) * A) / (2 : ℝ) ^ (j + 1))

/-- Higher-base (`b ≥ 3`) real-strip exclusion: no seed `A ∈ (0, 1)` produces an all-positive integer orbit. -/
def H2 : Prop :=
  ∀ b n : ℕ, 3 ≤ b → 2 ≤ n → ∀ A : ℝ, 0 < A → A < 1 →
    ¬ (∀ t : ℕ, 0 < Int.fract ((b : ℝ) ^ t * A) ∧
      ∃ z : ℕ, 0 < z ∧ z < t + n ∧
        (z : ℝ) = ((t + 1 + n : ℕ) : ℝ) * Int.fract ((b : ℝ) ^ t * A) +
          ∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * A) / (b : ℝ) ^ (j + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z0 hb hn
  by_contra hno
  push Not at hno
  obtain ⟨A, hA0, hA1, horbit⟩ := rumorSeq_nonterminating_real_seed hb hn hno
  have hn2 : 2 ≤ n + 1 := by omega
  rcases eq_or_lt_of_le (show 2 ≤ b by omega) with rfl | hb3
  · exact h1 (n + 1) hn2 A hA0 hA1 (by simpa using horbit)
  · exact h2 b (n + 1) hb3 hn2 A hA0 hA1 horbit

end OMA.R_oeis_a177356_R7
