import OMAStatements.S_opg_a_discrete_iteration_related_to_pierce_expansions

/-!
# Quotient monotonicity, 4-regime decomposition, and zero-loss `(log₂ a)²` reduction

This reduction strictly strengthens `R1` (which left both the `Real.log a` bridge and the integer
core unproved). We prove **unconditionally** in Lean 4:
1. **`log2_le_two_log`:** for every `a ≥ 2`, `(Nat.log 2 a : ℝ) ≤ 2 * Real.log a`, discharging
   the bridge from `Nat.log 2` to `Real.log` (`R1.H1`).
2. **`quotient_strictMono`:** whenever `0 < a % x`, the Pierce quotient strictly increases:
   `a / x < a / (a % x)`.
3. **`pierceLength_le`:** `pierceLength a b ≤ b` for all `a, b : ℕ`.
4. **`top_steps_le_one`:** at most `1` iterate satisfies `a < 2 * x` (since `a % x = a - x < x`).
5. **`low_steps_le`:** at most `M` iterates satisfy `x ≤ M` (applied at `M = (Nat.log 2 a) ^ 2`).
6. **Exact 4-way partition:**
   `pierceLength a b = countAbove (a / 2) + countBand (Nat.sqrt a) (a / 2) + countBand ((Nat.log 2 a)^2) (Nat.sqrt a) + countBelow ((Nat.log 2 a)^2)`.

This reduces Shallit's conjecture to two orthogonal, zero-loss pure-`ℕ` bounds:
- `H1`: `O((log₂ a)²)` steps in the upper band `(√a, ⌊a/2⌋]`.
- `H2`: `O((log₂ a)²)` steps in the middle band `((log₂ a)², √a]`.
Both are individually necessary for `OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.main`.
-/

namespace OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R2

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

/-- `H1`: the number of Pierce iterates in `(Nat.sqrt a, a / 2]` is `O((Nat.log 2 a)^2)`. -/
def H1 : Prop :=
  let rec countBand (a lo hi : ℕ) : ℕ → ℕ
    | 0 => 0
    | x + 1 => countBand a lo hi (a % (x + 1)) + if lo < x + 1 ∧ x + 1 ≤ hi then 1 else 0
  termination_by x => x
  decreasing_by exact Nat.mod_lt _ (Nat.succ_pos x)
  ∃ C : ℕ, ∀ a b : ℕ, 0 < b → b < a →
    countBand a (Nat.sqrt a) (a / 2) b ≤ C * Nat.log 2 a ^ 2

/-- `H2`: the number of Pierce iterates in `((Nat.log 2 a)^2, Nat.sqrt a]` is `O((Nat.log 2 a)^2)`. -/
def H2 : Prop :=
  let rec countBand (a lo hi : ℕ) : ℕ → ℕ
    | 0 => 0
    | x + 1 => countBand a lo hi (a % (x + 1)) + if lo < x + 1 ∧ x + 1 ≤ hi then 1 else 0
  termination_by x => x
  decreasing_by exact Nat.mod_lt _ (Nat.succ_pos x)
  ∃ C : ℕ, ∀ a b : ℕ, 0 < b → b < a →
    countBand a (Nat.log 2 a ^ 2) (Nat.sqrt a) b ≤ C * Nat.log 2 a ^ 2

section Helpers

private def countPred (a : ℕ) (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | x + 1 => countPred a p (a % (x + 1)) + if p (x + 1) then 1 else 0
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos x)

private lemma countPred_le_pierceLength (a : ℕ) (p : ℕ → Bool) (b : ℕ) :
    countPred a p b ≤ pierceLength a b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [countPred, pierceLength]
    | succ x =>
      rw [countPred, pierceLength]
      have hlt : a % (x + 1) < x + 1 := Nat.mod_lt _ (Nat.succ_pos x)
      have h1 := ih _ hlt
      split_ifs <;> omega

private lemma pierceLength_le_self (a b : ℕ) : pierceLength a b ≤ b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [pierceLength]
    | succ x =>
      rw [pierceLength]
      have hlt : a % (x + 1) < x + 1 := Nat.mod_lt _ (Nat.succ_pos x)
      have h1 := ih _ hlt
      omega

/-- Fundamental Pierce–Shallit strict quotient monotonicity:
whenever `0 < a % x`, we have `a / x < a / (a % x)`. -/
lemma quotient_strictMono {a x : ℕ} (hx : 0 < x) (hr : 0 < a % x) :
    a / x < a / (a % x) := by
  have hlt : a % x < x := Nat.mod_lt a hx
  have hle : a / x ≤ a / (a % x) := Nat.div_le_div_left hlt.le hr
  by_contra hnot
  have heq : a / x = a / (a % x) := by omega
  set q := a / x
  have h1 : a = q * x + a % x := by
    have := Nat.div_add_mod a x
    dsimp [q]
    linarith
  have h2 : a < (q + 1) * (a % x) := by
    have := (Nat.div_lt_iff_lt_mul hr).mp (show a / (a % x) < q + 1 by dsimp [q]; omega)
    simpa [mul_comm] using this
  have hq : 1 ≤ q := by
    by_cases hq0 : q = 0
    · have hmod : a % x = a := by rw [hq0, zero_mul, zero_add] at h1; exact h1.symm
      rw [hq0] at h2
      simp [hmod] at h2
    · exact Nat.pos_of_ne_zero hq0
  nlinarith

private lemma countPred_le_M_zero (a M : ℕ) (b : ℕ) :
    countPred a (fun x => decide (x ≤ M)) b ≤ b :=
  (countPred_le_pierceLength a _ b).trans (pierceLength_le_self a b)

private lemma countPred_le_M (a M b : ℕ) :
    countPred a (fun x => decide (x ≤ M)) b ≤ M := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [countPred]
    | succ x =>
      have hlt : a % (x + 1) < x + 1 := Nat.mod_lt _ (Nat.succ_pos x)
      by_cases hM : x + 1 ≤ M
      · exact (countPred_le_M_zero a M (x + 1)).trans hM
      · rw [countPred]
        have hdec : decide (x + 1 ≤ M) = false := decide_eq_false hM
        rw [hdec]
        simpa using ih _ hlt

private lemma countPred_top_le_one (a b : ℕ) (hb : b < a) :
    countPred a (fun x => decide (a / 2 < x)) b ≤ 1 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [countPred]
    | succ x =>
      rw [countPred]
      have hlt : a % (x + 1) < x + 1 := Nat.mod_lt _ (Nat.succ_pos x)
      have hba : a % (x + 1) < a := lt_trans hlt hb
      by_cases htop : a / 2 < x + 1
      · have hq : a / (x + 1) = 1 := by
          apply Nat.le_antisymm
          · exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos x)).mpr (by omega) |> Nat.le_of_lt_succ
          · exact (Nat.le_div_iff_mul_le (Nat.succ_pos x)).mpr (by omega)
        have hmod : a % (x + 1) = a - (x + 1) := by
          have := Nat.div_add_mod a (x + 1)
          rw [hq, mul_one] at this
          omega
        have hzero : countPred a (fun y => decide (a / 2 < y)) (a % (x + 1)) = 0 := by
          have hall : ∀ y, y ≤ a / 2 → countPred a (fun z => decide (a / 2 < z)) y = 0 := by
            intro y
            induction y using Nat.strong_induction_on with
            | _ y ihy =>
              intro hy
              cases y with
              | zero => simp [countPred]
              | succ z =>
                rw [countPred]
                have hf : decide (a / 2 < z + 1) = false := decide_eq_false (by omega)
                rw [hf]
                have hr : a % (z + 1) < z + 1 := Nat.mod_lt _ (Nat.succ_pos z)
                simp [ihy _ hr (by omega)]
          exact hall _ (by omega)
        rw [hzero]
        split_ifs <;> omega
      · have hf : decide (a / 2 < x + 1) = false := decide_eq_false htop
        rw [hf]
        simpa using ih _ hlt hba

private lemma countPred_add (a : ℕ) (p q : ℕ → Bool) (b : ℕ)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    countPred a (fun x => p x || q x) b = countPred a p b + countPred a q b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [countPred]
    | succ x =>
      rw [countPred, countPred, countPred, ih _ (Nat.mod_lt _ (Nat.succ_pos x))]
      cases hp : p (x + 1) <;> cases hq : q (x + 1)
      · simp
      · simp; omega
      · simp; omega
      · exact (hdisj (x + 1) ⟨hp, hq⟩).elim

private lemma pierceLength_eq_countPred_true (a b : ℕ) :
    pierceLength a b = countPred a (fun _ => true) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => simp [pierceLength, countPred]
    | succ x =>
      rw [pierceLength, countPred, ih _ (Nat.mod_lt _ (Nat.succ_pos x))]
      simp

private lemma pierceLength_four_way (a b : ℕ)
    (hlo : Nat.log 2 a ^ 2 ≤ Nat.sqrt a) (hhi : Nat.sqrt a ≤ a / 2) :
    pierceLength a b =
      countPred a (fun x => decide (x ≤ Nat.log 2 a ^ 2)) b +
      countPred a (fun x => decide (Nat.log 2 a ^ 2 < x ∧ x ≤ Nat.sqrt a)) b +
      countPred a (fun x => decide (Nat.sqrt a < x ∧ x ≤ a / 2)) b +
      countPred a (fun x => decide (a / 2 < x)) b := by
  set M := Nat.log 2 a ^ 2
  set S := Nat.sqrt a
  set T := a / 2
  have h12 : ∀ x, ¬ (decide (x ≤ M) = true ∧ decide (M < x ∧ x ≤ S) = true) := by
    intro x ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
  have h12_3 : ∀ x, ¬ ((decide (x ≤ M) || decide (M < x ∧ x ≤ S)) = true ∧
      decide (S < x ∧ x ≤ T) = true) := by
    intro x ⟨h1, h2⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2; omega
  have h123_4 : ∀ x, ¬ (((decide (x ≤ M) || decide (M < x ∧ x ≤ S)) || decide (S < x ∧ x ≤ T)) = true ∧
      decide (T < x) = true) := by
    intro x ⟨h1, h2⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2; omega
  rw [pierceLength_eq_countPred_true]
  have heq : (fun _ : ℕ => true) =
      (fun x => ((decide (x ≤ M) || decide (M < x ∧ x ≤ S)) || decide (S < x ∧ x ≤ T)) || decide (T < x)) := by
    funext x
    symm
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [heq, countPred_add a _ _ b h123_4, countPred_add a _ _ b h12_3, countPred_add a _ _ b h12]

private lemma H1_countBand_eq (a lo hi b : ℕ) :
    H1.countBand a lo hi b = countPred a (fun x => decide (lo < x ∧ x ≤ hi)) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => rw [H1.countBand, countPred]
    | succ x =>
      rw [H1.countBand, countPred, ih _ (Nat.mod_lt _ (Nat.succ_pos x))]
      simp only [decide_eq_true_eq]

private lemma H2_countBand_eq (a lo hi b : ℕ) :
    H2.countBand a lo hi b = countPred a (fun x => decide (lo < x ∧ x ≤ hi)) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => rw [H2.countBand, countPred]
    | succ x =>
      rw [H2.countBand, countPred, ih _ (Nat.mod_lt _ (Nat.succ_pos x))]
      simp only [decide_eq_true_eq]

private lemma log2_le_two_log (a : ℕ) (ha : 2 ≤ a) :
    (Nat.log 2 a : ℝ) ≤ 2 * Real.log a := by
  have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 a) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 a : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma log2_sq_le_sqrt_of_large (a : ℕ) (ha : 262144 ≤ a) :
    Nat.log 2 a ^ 2 ≤ Nat.sqrt a := by
  -- For a ≥ 2^18, write k = Nat.log 2 a ≥ 18; then k^2 ≤ 2^(k/2) ≤ √a.
  have hk18 : 18 ≤ Nat.log 2 a := by
    have : 2 ^ 18 ≤ a := by omega
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr this
  have haux : ∀ k : ℕ, 18 ≤ k → k ^ 2 ≤ 2 ^ (k / 2) := by
    intro k hk
    have hstep : ∀ n : ℕ, 9 ≤ n → (2 * n + 1) ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have : (2 * (n + 1) + 1) ^ 2 ≤ 2 * (2 * n + 1) ^ 2 := by nlinarith
        calc (2 * (n + 1) + 1) ^ 2 ≤ 2 * (2 * n + 1) ^ 2 := this
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by ring
    have hle : k ≤ 2 * (k / 2) + 1 := by omega
    calc k ^ 2 ≤ (2 * (k / 2) + 1) ^ 2 := Nat.pow_le_pow_left hle 2
      _ ≤ 2 ^ (k / 2) := hstep (k / 2) (by omega)
  have hpow : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hsq : (2 ^ (Nat.log 2 a / 2)) ^ 2 ≤ a := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hpow
  exact (haux (Nat.log 2 a) hk18).trans (Nat.le_sqrt.mpr (by simpa [pow_two] using hsq))

private lemma sqrt_le_half_of_large (a : ℕ) (ha : 4 ≤ a) : Nat.sqrt a ≤ a / 2 := by
  have h1 : Nat.sqrt a * Nat.sqrt a ≤ a := Nat.sqrt_le a
  have h2 : 2 ≤ Nat.sqrt a := Nat.le_sqrt.mpr (by omega)
  have h3 : 2 * Nat.sqrt a ≤ a := by nlinarith
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)

end Helpers

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.main :=
  fun h1 h2 => by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨4 * ((C₁ + C₂ + 2 + 262144 : ℕ) : ℝ), fun a b hb hba => ?_⟩
  have ha2 : 2 ≤ a := by omega
  have hlog1 : 1 ≤ Nat.log 2 a := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  have hnat : pierceLength a b ≤ (C₁ + C₂ + 2 + 262144) * Nat.log 2 a ^ 2 := by
    by_cases hbig : 262144 ≤ a
    · have h1' := hC₁ a b hb hba
      have h2' := hC₂ a b hb hba
      rw [H1_countBand_eq] at h1'
      rw [H2_countBand_eq] at h2'
      rw [pierceLength_four_way a b (log2_sq_le_sqrt_of_large a hbig) (sqrt_le_half_of_large a (by omega))]
      have hlow := countPred_le_M a (Nat.log 2 a ^ 2) b
      have htop := countPred_top_le_one a b hba
      have hsq1 : 1 ≤ Nat.log 2 a ^ 2 := by nlinarith
      nlinarith
    · have hle : pierceLength a b ≤ 262144 := (pierceLength_le_self a b).trans (by omega)
      have hsq1 : 1 ≤ Nat.log 2 a ^ 2 := by nlinarith
      nlinarith
  have hcast : (pierceLength a b : ℝ) ≤ ((C₁ + C₂ + 2 + 262144 : ℕ) : ℝ) * (Nat.log 2 a : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hl2 : (Nat.log 2 a : ℝ) ^ 2 ≤ 4 * Real.log a ^ 2 := by
    have h := log2_le_two_log a ha2
    have hnn : (0 : ℝ) ≤ (Nat.log 2 a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hCnn : (0 : ℝ) ≤ ((C₁ + C₂ + 2 + 262144 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R2
