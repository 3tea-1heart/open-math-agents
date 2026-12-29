import OMAReductions.R_oeis_a286341_R1
import Mathlib

/-!
# Asymptotic density of 1s in the {1101 -> 1}-transform of Thue-Morse (OEIS A286341, H2)

We prove `OMA.R_oeis_a286341_R1.H2`: `a n / n → 9 / 4`.

1. `tm n = (tm (n / 2) + n % 2) % 2` shows that the pattern `1101` starts exactly at the positions
   `4 * r + 1` with `tm r = 0` and `tm (r + 1) = 1`, so occurrences never overlap.
2. Hence with `M = pos k` and `c` the number of occurrences below `M`, we have `k = M - 3 * c` and
   the number of ones among the first `k` output letters is `T M - 2 * c`, `T` counting ones of `tm`.
3. `c` is `F ((M + 2) / 4)` and `F (4 * L) = L + F L`, so `c / M → 1 / 12`, while `T M / M → 1 / 2`.
4. Evaluate at `k = Nat.nth (fun i => w i = 1) (n - 1)`, where `M → ∞` as `n → ∞`.
-/

section
open OMA.S_oeis_a286341 Filter Topology

namespace A286341H2Proof

lemma tm_01 (n : ℕ) : tm n = 0 ∨ tm n = 1 := Nat.mod_two_eq_zero_or_one _

lemma tm_rec (n : ℕ) : tm n = (tm (n / 2) + n % 2) % 2 := by
  rcases n.eq_zero_or_pos with rfl | h
  · rfl
  · unfold tm
    rw [Nat.digits_def' one_lt_two h, List.count_cons]
    rcases n.mod_two_eq_zero_or_one with h | h <;> simp [h]

lemma tm4 (r j : ℕ) : tm (4 * r + j) = (tm (r + j / 4) + j / 2 + j) % 2 := by
  rw [tm_rec, tm_rec ((4 * r + j) / 2), show (4 * r + j) / 2 / 2 = r + j / 4 by omega]
  omega

abbrev P (k : ℕ) : Prop := tm k = 1 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧ tm (k + 3) = 1

lemma P_iff (k : ℕ) : P k ↔ k % 4 = 1 ∧ tm (k / 4) = 0 ∧ tm (k / 4 + 1) = 1 := by
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 4 ∧ k = 4 * r + j := ⟨k / 4, k % 4, by omega, by omega⟩
  have := tm_01 r
  have := tm_01 (r + 1)
  rw [show (4 * r + j) % 4 = j by omega, show (4 * r + j) / 4 = r by omega]
  simp only [P, add_assoc, tm4]
  interval_cases j <;> norm_num <;> omega

def F := Nat.count fun r => tm r = 0 ∧ tm (r + 1) = 1

def T := Nat.count fun j => tm j = 1

lemma pos_relations (k : ℕ) :
    pos k = k + 3 * Nat.count P (pos k) ∧
    Nat.count (fun i => w i = 1) k + 2 * Nat.count P (pos k) = T (pos k) := by
  unfold T
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    have h1 : pos (k + 1) = if P (pos k) then pos k + 4 else pos k + 1 := rfl
    have h2 : w k = if P (pos k) then 1 else tm (pos k) := rfl
    by_cases h : P (pos k)
    · have h' (i) (hi : 0 < i) (hi' : i < 4) : ¬ P (pos k + i) := fun hj => by
        have := ((P_iff _).1 h).1
        have := ((P_iff _).1 hj).1
        omega
      simp [h1, h2, if_pos h, Nat.count_succ, h', h]
      omega
    · simp [h1, h2, h, Nat.count_succ]
      split_ifs <;> omega

lemma countP_eq_F (M : ℕ) : Nat.count P M = F ((M + 2) / 4) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Nat.count_succ, ih]
    by_cases h : M % 4 = 1
    · simp [P_iff, h, F, Nat.count_succ, show (M + 1 + 2) / 4 = M / 4 + 1 by omega,
        show (M + 2) / 4 = M / 4 by omega]
    · rw [if_neg fun hp => h ((P_iff M).1 hp).1, show (M + 1 + 2) / 4 = (M + 2) / 4 by omega, add_zero]

lemma T_two_mul (q : ℕ) : T (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold T at ih ⊢
    rw [Nat.mul_succ, Nat.count_succ, Nat.count_succ, ih, tm_rec (2 * q), tm_rec (2 * q + 1),
      show (2 * q + 1) / 2 = q by omega, show 2 * q / 2 = q by omega]
    rcases tm_01 q with h | h <;> simp [h, Nat.add_mod]

lemma F_four_mul (L : ℕ) : F (4 * L) = L + F L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold F at ih ⊢
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.count_succ _ L]
    rcases tm_01 L with a | a <;> rcases tm_01 (L + 1) with b | b <;>
      simp [Nat.count_succ, add_assoc, tm4, a, b] <;> omega

lemma F_bound (k : ℕ) : ∀ M < 4 ^ k, 3 * F M ≤ M + 9 * k ∧ M ≤ 3 * F M + 9 * k := by
  induction k with
  | zero =>
    intro M hM
    obtain rfl : M = 0 := by omega
    decide
  | succ k ih =>
    intro M hM
    rw [pow_succ] at hM
    have := ih (M / 4) (by omega)
    have h1 : F (4 * (M / 4)) ≤ F M := Nat.count_monotone _ (by omega)
    have h2 : F M ≤ F (4 * (M / 4)) + M % 4 := by
      conv_lhs => rw [← Nat.div_add_mod M 4, F, Nat.count_add]
      exact Nat.add_le_add_left (Nat.count_le _) _
    rw [F_four_mul] at h1 h2
    omega

lemma step (k : ℕ) (h : w k ≠ 1) : tm (pos k) = 0 ∧ pos (k + 1) = pos k + 1 := by
  unfold w at h
  split_ifs at h with hp
  · contradiction
  · exact ⟨(tm_01 _).resolve_right h, if_neg hp⟩

lemma infinite_w1 : {k | w k = 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  by_contra! h
  have key (j) := step (n + 1 + j) fun hj => by have := h _ hj; omega
  have h3 : ∀ j, pos (n + 1 + j) = pos (n + 1) + j :=
    Nat.rec rfl fun j ih => (key j).2.trans (congrArg (· + 1) ih)
  set m := pos (n + 1)
  have h1 : tm m = 0 := (key 0).1
  have h2 : tm (m + (m + 1)) = 0 := h3 (m + 1) ▸ (key (m + 1)).1
  rw [tm_rec, show (m + (m + 1)) / 2 = m by omega] at h2
  omega

lemma lim (x e : ℕ → ℝ) (l : ℝ) (h : ∀ M : ℕ, 1 ≤ M → |x M - M * l| ≤ e M)
    (he : Tendsto (fun M : ℕ => e M / M) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => x M / M) atTop (𝓝 l) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ he)
  filter_upwards [eventually_gt_atTop 0] with M hM
  have : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [Real.norm_eq_abs, div_sub' this.ne', abs_div, abs_of_pos this]
  gcongr
  exact h M hM

end A286341H2Proof

open A286341H2Proof in
theorem OMA.solution : OMA.R_oeis_a286341_R1.H2 := by
  have hc := lim (fun M => F ((M + 2) / 4)) _ (1 / 12) (fun M hM => by
      have := F_bound (Nat.log 4 ((M + 2) / 4) + 1) _ (Nat.lt_pow_succ_log_self (by omega) _)
      have := Nat.log_mono_right (b := 4) (show (M + 2) / 4 ≤ M by omega)
      have h1 : 12 * F ((M + 2) / 4) ≤ M + 36 * Nat.log 4 M + 38 := by omega
      have h2 : M ≤ 12 * F ((M + 2) / 4) + 36 * Nat.log 4 M + 37 := by omega
      have : (Nat.log 4 M : ℝ) ≤ Real.logb 4 M := mod_cast Real.natLog_le_logb M 4
      rify at h1 h2
      rw [abs_le]
      constructor <;> linarith)
    (((Real.isLittleO_logb_id_atTop (b := 4)).const_mul_left 3).add
      (Asymptotics.isLittleO_const_id_atTop 4)).natCast_atTop.tendsto_div_nhds_zero
  have ht := lim (fun M => T M) (fun _ => 1) (1 / 2) (fun M _ => by
      have h1 : T (2 * (M / 2)) ≤ T M := Nat.count_monotone _ (by omega)
      have h2 : T M ≤ T (2 * (M / 2 + 1)) := Nat.count_monotone _ (by omega)
      rw [T_two_mul] at h1 h2
      have h3 : M ≤ 2 * T M + 1 := by omega
      have h4 : 2 * T M ≤ M + 2 := by omega
      rify at h3 h4
      rw [abs_le]
      constructor <;> linarith)
    tendsto_one_div_atTop_nhds_zero_nat
  have hM : Tendsto (fun n => pos (Nat.nth (fun i => w i = 1) (n - 1))) atTop atTop :=
    tendsto_atTop_mono (fun n => ((Nat.nth_strictMono infinite_w1).id_le _).trans
      (Nat.le.intro (pos_relations _).1.symm)) (tendsto_sub_atTop_nat 1)
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := ((((hc.const_mul 3).const_sub 1).add h0).div ((ht.sub (hc.const_mul 2)).add h0)
    (by norm_num)).comp hM
  norm_num at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hM.eventually_gt_atTop 0] with n hn hm
  obtain ⟨h1, h2⟩ := pos_relations (Nat.nth (fun i => w i = 1) (n - 1))
  rw [Nat.count_nth_of_infinite infinite_w1, countP_eq_F] at h2
  rw [countP_eq_F] at h1
  set M := pos (Nat.nth (fun i => w i = 1) (n - 1)) with hMdef
  have ha : a n + 3 * F ((M + 2) / 4) = M + 1 := by unfold a; omega
  have hb : n + 2 * F ((M + 2) / 4) = T M + 1 := by omega
  rify at ha hb
  simp [← hMdef]
  rw [eq_sub_of_add_eq ha, eq_sub_of_add_eq hb]
  field_simp
  ring

end
