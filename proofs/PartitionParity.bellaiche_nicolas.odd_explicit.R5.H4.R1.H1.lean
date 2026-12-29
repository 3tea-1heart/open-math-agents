import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R5_H4_R1
import Mathlib

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Licensed under Apache-2.0. See LICENSE and NOTICE.
-- Adapted for R5 from lefttosolve2/open-math-agents at cdebf15c1181655de010ca6aef6ea326b82de276
--   PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H1.lean
--   PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H4.lean

-- 有限区间的素数证书以及高斯平滑、矩形积分所用的引理。
-- Adapted from @justusklocke-cloud's work for R4.

section Checkpoints
noncomputable section
open PowerSeries PowerSeries.WithPiTopology Finset
open scoped Polynomial Classical

namespace B5Step3

private def P_small : ℕ :=
  46233484754766374300038180246820330303744283543533866322864401428061530345324711089724595078122199831458146520509196233667256289953263427975218730668258478978692633608205250393799

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

private lemma dvd_gcdFuel {fuel a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ gcdFuel fuel a b := by
  induction fuel generalizing a b with
  | zero => exact ha
  | succ f ih =>
    unfold gcdFuel
    split
    · exact ha
    · exact ih hb ((Nat.dvd_mod_iff hb).mpr ha)

private def isPrime5 (n : ℕ) : Bool :=
  if n < 449 then
    n == 5 || n == 13 || n == 17 || n == 19 ||
      (n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
       n % 13 != 0 && n % 17 != 0 && n % 19 != 0)
  else
    n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
      gcdFuel 28 P_small n == 1

private def checkPsmallDiv : ℕ → Bool
  | 0 => true
  | q + 1 =>
    let ok :=
      if q < 13 then true
      else if q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || q % 7 == 0 ||
              q % 11 == 0 || q % 13 == 0 || q % 17 == 0 || q % 19 == 0 then
        if q == 13 || q == 17 || q == 19 then P_small % q == 0 else true
      else P_small % q == 0
    ok && checkPsmallDiv q

private lemma checkPsmallDiv_ok : checkPsmallDiv 449 = true := by decide +kernel

private lemma checkPsmallDiv_sound {m q : ℕ} (hm : checkPsmallDiv m = true)
    (hq_lt : q < m) (hq_ge : 13 ≤ q) (hq : q.Prime) : q ∣ P_small := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold checkPsmallDiv at hm
    simp only [Bool.and_eq_true] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hlt | rfl
    · exact ih hm.2 hlt
    · have h1 := hm.1
      have hnot : ¬ q < 13 := by omega
      simp only [hnot, ite_false] at h1
      by_cases hsmall : q = 13 ∨ q = 17 ∨ q = 19
      · rcases hsmall with rfl | rfl | rfl <;>
          exact Nat.dvd_of_mod_eq_zero (by simpa using h1)
      · have hnd : ∀ d ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), q % d ≠ 0 := by
          intro d hd hmod
          have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
          have hd_gt : 1 < d := by fin_cases hd <;> omega
          rcases (Nat.dvd_prime hq).mp hdvd with h | h
          · omega
          · fin_cases hd <;> simp_all <;> omega
        have hcond : (q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || q % 7 == 0 ||
            q % 11 == 0 || q % 13 == 0 || q % 17 == 0 || q % 19 == 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨⟨⟨⟨⟨⟨⟨hnd 2 (by simp), hnd 3 (by simp)⟩, hnd 5 (by simp)⟩,
            hnd 7 (by simp)⟩, hnd 11 (by simp)⟩, hnd 13 (by simp)⟩,
            hnd 17 (by simp)⟩, hnd 19 (by simp)⟩
        rw [hcond] at h1
        exact Nat.dvd_of_mod_eq_zero (by simpa using h1)

private lemma isPrime5_sound {n : ℕ} (hn5 : n % 8 = 5) (hn_lt : n < 201601)
    (h : isPrime5 n = true) : n.Prime := by
  have hn_ge5 : 5 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by omega
  unfold isPrime5 at h
  by_cases hlt : n < 449
  · rw [if_pos hlt] at h
    by_cases hmem : n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 19
    · rcases hmem with rfl | rfl | rfl | rfl <;> decide
    · have hnd : n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0 ∧
          n % 13 ≠ 0 ∧ n % 17 ≠ 0 ∧ n % 19 ≠ 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
        rcases h with (((rfl | rfl) | rfl) | rfl) | h'
        · exact absurd (Or.inl rfl) hmem
        · exact absurd (Or.inr (Or.inl rfl)) hmem
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hmem
        · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hmem
        · exact ⟨h'.1.1.1.1.1.1, h'.1.1.1.1.1.2, h'.1.1.1.1.2, h'.1.1.1.2,
            h'.1.1.2, h'.1.2, h'.2⟩
      by_contra hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac ^ 2 ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_le : n.minFac ≤ 21 := by nlinarith
      have hmf_mod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
      have hmf_odd : n.minFac ≠ 2 := by
        intro h2; rw [h2] at hmf_mod; omega
      have hmf_cases : n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 ∨ n.minFac = 11 ∨
          n.minFac = 13 ∨ n.minFac = 17 ∨ n.minFac = 19 := by
        have h2 := hmf_p.two_le
        have : n.minFac < 22 := by omega
        interval_cases hq : n.minFac <;> omega
      rcases hmf_cases with hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hmf_mod <;> omega
  · rw [if_neg hlt] at h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h3, h5⟩, h7⟩, h11⟩, hgcd⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 449 := by nlinarith
    have hmf_mod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
    have hmf_ge13 : 13 ≤ n.minFac := by
      by_contra hlt13
      have : n.minFac < 13 := by omega
      interval_cases hq : n.minFac <;>
        first | omega | (revert hmf_p; decide)
    have hdvdP : n.minFac ∣ P_small := checkPsmallDiv_sound checkPsmallDiv_ok hmf_lt hmf_ge13 hmf_p
    have hdvd1 : n.minFac ∣ 1 := by
      rw [← hgcd]; exact dvd_gcdFuel hdvdP hmf_dvd
    have : n.minFac ≤ 1 := Nat.le_of_dvd (by omega) hdvd1
    have := hmf_p.two_le
    omega

private def pi5 (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card

private lemma card_isPrime5_le_pi5 {m N : ℕ} (hm : 8 * m ≤ N + 3) (hN : N < 201601) :
    ((Finset.range m).filter fun j => isPrime5 (8 * j + 5) = true).card ≤ pi5 N := by
  unfold pi5
  refine Finset.card_le_card_of_injOn (fun j => 8 * j + 5) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hlt : 8 * j + 5 < N + 1 := by omega
    refine ⟨hlt, isPrime5_sound (by omega) (by omega) hj.2, by omega⟩
  · intro a _ b _ h; dsimp at h; omega

private def checkCpsGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, cps => cps.isEmpty
  | fuel + 1, k, acc, cps =>
    let acc' := if isPrime5 (8 * k + 5) then acc + 1 else acc
    match cps with
    | [] => true
    | (k_lim, req) :: rest =>
      if k == k_lim then
        (req ≤ acc) && checkCpsGo fuel (k + 1) acc' rest
      else
        checkCpsGo fuel (k + 1) acc' cps

private lemma checkCpsGo_sound (fuel k acc : ℕ) (cps : List (ℕ × ℕ))
    (h : checkCpsGo fuel k acc cps = true)
    (hacc : acc = ((Finset.range k).filter fun j => isPrime5 (8 * j + 5) = true).card) :
    ∀ p ∈ cps, p.2 ≤ ((Finset.range p.1).filter fun j => isPrime5 (8 * j + 5) = true).card := by
  induction fuel generalizing k acc cps with
  | zero =>
    unfold checkCpsGo at h
    intro p hp
    cases cps with
    | nil => simp at hp
    | cons _ _ => simp at h
  | succ f ih =>
    unfold checkCpsGo at h
    have hacc' : (if isPrime5 (8 * k + 5) = true then acc + 1 else acc) =
        ((Finset.range (k + 1)).filter fun j => isPrime5 (8 * j + 5) = true).card := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (by simp), hacc]
      · exact hacc
    cases cps with
    | nil => intro p hp; simp at hp
    | cons hd tl =>
      rcases hd with ⟨k_lim, req⟩
      dsimp at h
      by_cases hk : k = k_lim
      · subst hk
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · dsimp; omega
        · exact ih (k + 1) _ tl h.2 hacc' p htl
      · have hne : (k == k_lim) = false := beq_false_of_ne hk
        simp only [hne, Bool.false_eq_true, ite_false] at h
        exact ih (k + 1) _ ((k_lim, req) :: tl) h hacc'

private def step3Cps : List (ℕ × ℕ) :=
  [ (4, 3), (8, 6), (19, 9), (31, 14), (53, 23), (95, 35), (155, 54), (257, 81),
    (409, 117), (621, 167), (930, 238), (1381, 343), (2080, 482), (3038, 680),
    (4448, 953), (6461, 1329), (9298, 1847), (13362, 2548), (18986, 3517) ]

private lemma step3Cps_ok : checkCpsGo 18987 0 0 step3Cps = true := by decide +kernel

private lemma step3Cps_le {k_lim req N : ℕ} (hmem : (k_lim, req) ∈ step3Cps)
    (hm : 8 * k_lim ≤ N + 3) (hN : N < 201601) : req ≤ pi5 N := by
  have h1 := checkCpsGo_sound 18987 0 0 step3Cps step3Cps_ok (by simp) (k_lim, req) hmem
  exact h1.trans (card_isPrime5_le_pi5 hm hN)

private lemma x_div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogy : 1 ≤ Real.log y := le_trans hlogx (Real.log_le_log hx0 hxy)
  have hd : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun u => u / Real.log u) ((Real.log t - 1) / (Real.log t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hlogt : 1 ≤ Real.log t := le_trans hlogx (Real.log_le_log hx0 ht.1)
    simpa [Pi.div_def, one_mul, mul_inv_cancel₀ ht0.ne'] using
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') (by linarith)
  have hmono : MonotoneOn (fun u => u / Real.log u) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have hlogt : 1 ≤ Real.log t := le_trans hlogx (Real.log_le_log hx0 ht'.1)
      positivity
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

private lemma step3_interval {a b k_lim req p : ℕ} (ha : 3 ≤ a) (hb : b < 201601)
    (hmem : (k_lim, req) ∈ step3Cps) (hk : 8 * k_lim ≤ a + 3)
    (hpow : 2 ^ p ≤ b ^ 20)
    (hnum : b * 20 * 10000000000 ≤ 5 * req * p * 6931471803)
    {y : ℝ} (hy1 : (a : ℝ) ≤ y) (hy2 : y ≤ (b : ℝ)) :
    y / (5 * Real.log y) ≤ (pi5 ⌊y⌋₊ : ℝ) := by
  have ha_ge_e : Real.exp 1 ≤ (a : ℝ) := by
    have he := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hy_ge_e : Real.exp 1 ≤ y := le_trans ha_ge_e hy1
  have hmono : y / Real.log y ≤ (b : ℝ) / Real.log (b : ℝ) := x_div_log_mono hy_ge_e hy2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := le_trans hy1 hy2
    linarith [Real.exp_pos 1]
  have hlogb : ((p : ℝ) / 20) * (6931471803 / 10000000000 : ℝ) ≤ Real.log (b : ℝ) := by
    have hpowR : (2 : ℝ) ^ p ≤ (b : ℝ) ^ 20 := by exact_mod_cast hpow
    have hlog1 : Real.log ((2 : ℝ) ^ p) ≤ Real.log ((b : ℝ) ^ 20) :=
      Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog1
    push_cast at hlog1
    have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    nlinarith
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0; simp at hnum; have : 0 < b := by exact_mod_cast hb_pos
    omega
  have hlogb_pos : 0 < Real.log (b : ℝ) := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    nlinarith
  have hpi_le : req ≤ pi5 ⌊y⌋₊ := by
    have hle : a ≤ ⌊y⌋₊ := Nat.le_floor hy1
    have hpi_a : req ≤ pi5 a := step3Cps_le hmem hk (by
      have : a ≤ b := by exact_mod_cast (le_trans hy1 hy2)
      omega)
    have hpi_mono : pi5 a ≤ pi5 ⌊y⌋₊ := by
      unfold pi5
      refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
      exact Finset.range_mono (by omega)
    exact hpi_a.trans hpi_mono
  have hpi_R : (req : ℝ) ≤ (pi5 ⌊y⌋₊ : ℝ) := by exact_mod_cast hpi_le
  have hnumR : (b : ℝ) ≤ 5 * (req : ℝ) * ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) := by
    have h1 : ((b * 20 * 10000000000 : ℕ) : ℝ) ≤ ((5 * req * p * 6931471803 : ℕ) : ℝ) := by
      exact_mod_cast hnum
    push_cast at h1
    linarith
  have hreq_nn : (0 : ℝ) ≤ (req : ℝ) := by positivity
  have hbound : (b : ℝ) / (5 * Real.log (b : ℝ)) ≤ (req : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc y / (5 * Real.log y) = (y / Real.log y) / 5 := by ring
    _ ≤ ((b : ℝ) / Real.log (b : ℝ)) / 5 := by linarith
    _ = (b : ℝ) / (5 * Real.log (b : ℝ)) := by ring
    _ ≤ (req : ℝ) := hbound
    _ ≤ (pi5 ⌊y⌋₊ : ℝ) := hpi_R

theorem pi5_small_range (y : ℝ) (hy1 : 32 ≤ y) (hy2 : y ≤ 200000) :
    y / (5 * Real.log y) ≤ (pi5 ⌊y⌋₊ : ℝ) := by
  by_cases h1 : y ≤ 61
  · exact step3_interval (a := 32) (b := 61) (k_lim := 4) (req := 3) (p := 118)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : y ≤ 149
  · exact step3_interval (a := 61) (b := 149) (k_lim := 8) (req := 6) (p := 144)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : y ≤ 246
  · exact step3_interval (a := 149) (b := 246) (k_lim := 19) (req := 9) (p := 158)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h4 : y ≤ 422
  · exact step3_interval (a := 246) (b := 422) (k_lim := 31) (req := 14) (p := 174)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h5 : y ≤ 761
  · exact step3_interval (a := 422) (b := 761) (k_lim := 53) (req := 23) (p := 191)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h6 : y ≤ 1243
  · exact step3_interval (a := 761) (b := 1243) (k_lim := 95) (req := 35) (p := 205)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h7 : y ≤ 2058
  · exact step3_interval (a := 1243) (b := 2058) (k_lim := 155) (req := 54) (p := 220)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h8 : y ≤ 3270
  · exact step3_interval (a := 2058) (b := 3270) (k_lim := 257) (req := 81) (p := 233)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h9 : y ≤ 4967
  · exact step3_interval (a := 3270) (b := 4967) (k_lim := 409) (req := 117) (p := 245)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h10 : y ≤ 7437
  · exact step3_interval (a := 4967) (b := 7437) (k_lim := 621) (req := 167) (p := 257)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h11 : y ≤ 11052
  · exact step3_interval (a := 7437) (b := 11052) (k_lim := 930) (req := 238) (p := 268)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h12 : y ≤ 16642
  · exact step3_interval (a := 11052) (b := 16642) (k_lim := 1381) (req := 343) (p := 280)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h13 : y ≤ 24305
  · exact step3_interval (a := 16642) (b := 24305) (k_lim := 2080) (req := 482) (p := 291)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h14 : y ≤ 35586
  · exact step3_interval (a := 24305) (b := 35586) (k_lim := 3038) (req := 680) (p := 302)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h15 : y ≤ 51689
  · exact step3_interval (a := 35586) (b := 51689) (k_lim := 4448) (req := 953) (p := 313)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h16 : y ≤ 74386
  · exact step3_interval (a := 51689) (b := 74386) (k_lim := 6461) (req := 1329) (p := 323)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h17 : y ≤ 106900
  · exact step3_interval (a := 74386) (b := 106900) (k_lim := 9298) (req := 1847) (p := 334)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h18 : y ≤ 151887
  · exact step3_interval (a := 106900) (b := 151887) (k_lim := 13362) (req := 2548) (p := 344)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)
  · exact step3_interval (a := 151887) (b := 200000) (k_lim := 18986) (req := 3517) (p := 352)
      (by omega) (by omega) (by decide) (by omega) (by decide +kernel) (by omega)
      (by norm_num; linarith) (by norm_num; linarith)

end B5Step3

end
end Checkpoints

open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4A

-- ## 1. Elementary Chebyshev upper bound `psi N ≤ (2 * log 2) * N`

noncomputable def psi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

noncomputable def psi5 (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5), ArithmeticFunction.vonMangoldt n

noncomputable def theta5 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ)

private lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, ← hsymm] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  omega

private lemma minFac_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p ^ r).minFac = p := by
  have hge2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow hr.ne' p)
  have h1 : (p ^ r).minFac.Prime := Nat.minFac_prime (by omega)
  have h2 : (p ^ r).minFac ∣ p := h1.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ r))
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · exact absurd h h1.ne_one
  · exact h

private lemma psi_interval_le_log_choose {n k : ℕ} (hk : 2 * k ≤ n)
    (hpos : 0 < Nat.choose n k) :
    psi n - psi (n - k) ≤ Real.log (Nat.choose n k : ℝ) := by
  have hk_le : k ≤ n := by omega
  have hsub : Finset.Icc 1 (n - k) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hdiff : psi n - psi (n - k) =
      ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m := by
    unfold psi
    have hunion : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Ioc (n - k) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Ioc (n - k) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hdiff]
  have hlog_prod : Real.log (Nat.choose n k : ℝ) =
      ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hne : Nat.choose n k ≠ 0 := hpos.ne'
    have hfac := Nat.prod_factorization_pow_eq_self hne
    have hcast : ((Nat.choose n k : ℕ) : ℝ) =
        ∏ p ∈ (Nat.choose n k).primeFactors, ((p : ℝ) ^ ((Nat.choose n k).factorization p)) := by
      conv_lhs => rw [← hfac]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  rw [hlog_prod]
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hle_P : ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) ≥
      ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
        Real.log (p : ℝ) := by
    have hsub_pf : ∀ p ∈ P,
        (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
          Real.log (p : ℝ) ≤
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      gcongr
      have hnb : Nat.log p n < n + 1 := lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n)
      rw [Nat.factorization_choose hp_prime hk_le hnb]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hk_lt : k < p ^ i := by omega
      have hnk_lt : n - k < p ^ i := hi.2.1
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hnk_lt]
      omega
    calc ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
            Real.log (p : ℝ)
        = ∑ p ∈ P,
            (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
              Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum hsub_pf
      _ = ∑ p ∈ (Nat.choose n k).primeFactors,
            ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_Icc]
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hdvd : p ∣ Nat.choose n k := Nat.dvd_of_mem_primeFactors hp
            have hch_dvd : Nat.choose n k ∣ n.factorial :=
              ⟨k.factorial * (n - k).factorial, by
                rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk_le]⟩
            have hle_n : p ≤ n := by
              by_contra hgt
              have hnd : ¬ p ∣ n.factorial := by
                rw [hp_pr.dvd_factorial]; omega
              exact hnd (hdvd.trans hch_dvd)
            exact ⟨⟨hp_pr.one_lt.le, hle_n⟩, hp_pr⟩
          · intro p hp hpnot
            simp only [P, Finset.mem_filter] at hp
            have h0 : (Nat.choose n k).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hpos.ne'⟩)
            simp [h0]
  refine le_trans ?_ hle_P
  rw [Finset.sum_sigma']
  have hvm_sum : ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (Finset.Ioc (n - k) n).filter IsPrimePow, Real.log (m.minFac : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by rw [ArithmeticFunction.vonMangoldt_apply]
  rw [hvm_sum]
  refine le_of_eq (Finset.sum_nbij'
    (fun m => ⟨m.minFac, Nat.log m.minFac m⟩)
    (fun pi => pi.1 ^ pi.2)
    ?_ ?_ ?_ ?_ ?_)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm with ⟨⟨h1, h2⟩, hpp⟩
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    have hlog : Nat.log p (p ^ r) = r := Nat.log_pow hp_p.one_lt r
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    rw [hmf, hlog]
    have hp_le : p ≤ n := le_trans (Nat.le_self_pow hr_pos.ne' p) h2
    have hr_le : r < n + 1 := by
      have : r < p ^ r := Nat.lt_pow_self hp_p.one_lt
      omega
    exact ⟨⟨⟨hp_p.one_lt.le, hp_le⟩, hp_p⟩, ⟨⟨hr_pos, hr_le⟩, h1, h2⟩⟩
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, h1, h2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨h1, h2⟩, hp_p.isPrimePow.pow (by omega)⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hm.2
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    rw [hmf, Nat.log_pow hp_p.one_lt r]
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, _, _⟩⟩
    have hmf : (pi.1 ^ pi.2).minFac = pi.1 := minFac_prime_pow hp_p (by omega)
    ext
    · exact hmf
    · dsimp; rw [hmf, Nat.log_pow hp_p.one_lt pi.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rfl

theorem psi_le_cheb (N : ℕ) : psi N ≤ (2 * Real.log 2) * (N : ℝ) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [psi]
    by_cases h1 : n = 1
    · subst h1; simp [psi, ArithmeticFunction.vonMangoldt_apply_one]
      exact Real.log_nonneg (by norm_num)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : n = 2 * m := by omega
      have hm_lt : m < n := by omega
      have hih := ih m hm_lt
      have hcb : Nat.choose (2 * m) m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m) (k := m) (by omega) hpos
      have hsub_m : 2 * m - m = m := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast; linarith
    · have hm_eq : n = 2 * m + 1 := by omega
      have hm_lt : m + 1 < n := by omega
      have hih := ih (m + 1) hm_lt
      have hcb : Nat.choose (2 * m + 1) m ≤ 4 ^ m := choose_two_mul_add_one_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m + 1) (k := m) (by omega) hpos
      have hsub_m : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m + 1) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m + 1) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m + 1) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast at hih ⊢; linarith

-- ## 2. Prime-power difference `psi5 N - theta5 N ≤ N^(1/3) * log N`

theorem psi5_sub_theta5_le (N : ℕ) (hN : 1 ≤ N) :
    psi5 N - theta5 N ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
  have hdiff : psi5 N - theta5 N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    unfold psi5 theta5
    have h1 : (Finset.Icc 1 N).filter (fun n => n % 8 = 5) =
        (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5) ∪
        (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5))
        ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.1
    rw [h1, Finset.sum_union hdisj]
    have hpr : ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5),
        ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      exact ArithmeticFunction.vonMangoldt_apply_prime hp.2.1
    rw [hpr]; ring
  rw [hdiff]
  let S := (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime ∧ IsPrimePow n)
  have hsum_S : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    have hEq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)).filter IsPrimePow,
          Real.log (n.minFac : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => by rw [ArithmeticFunction.vonMangoldt_apply]
    rw [hEq]
    congr 1; ext x; simp only [S, Finset.mem_filter]; tauto
  rw [hsum_S]
  let M := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  let P3 := (Finset.Icc 2 M).filter Nat.Prime
  have hgroup : ∑ n ∈ S, Real.log (n.minFac : ℝ) ≤
      ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := P3)]
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n hn => ?_)
      simp only [Finset.mem_filter] at hn; rw [hn.2]
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnN⟩, hn8, hnp, hpp⟩
      obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
      rw [hmf]
      have hr_ne1 : r ≠ 1 := by intro h1; subst h1; simp at hnp; exact hnp hp_p
      have hp_odd : p % 2 = 1 := by
        by_contra he
        have hp2 : p = 2 := by
          have := hp_p.eq_two_or_odd; omega
        subst hp2
        have : 2 ^ r % 8 = 0 ∨ 2 ^ r % 8 = 4 := by
          rcases r with _ | _ | _ | r'
          · omega
          · omega
          · right; norm_num
          · left; rw [show r' + 3 = 3 + r' by omega, pow_add]; norm_num
        omega
      have hr_ne2 : r ≠ 2 := by
        intro h2; subst h2
        have hsq : p ^ 2 % 8 = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
          rw [hq]
          obtain ⟨k, hk⟩ := Nat.even_mul_succ_self q
          have : (2 * q + 1) ^ 2 = 8 * k + 1 := by linarith
          omega
        omega
      have hr_ge3 : 3 ≤ r := by omega
      have hp3_le : p ^ 3 ≤ N := le_trans (Nat.pow_le_pow_right hp_p.pos hr_ge3) hnN
      have hp_le_M : p ≤ M := by
        refine Nat.le_floor ?_
        have h1 : ((p : ℝ) ^ (3 : ℝ)) ≤ (N : ℝ) := by
          have : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hp3_le
          simpa [Real.rpow_natCast] using this
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_mul hp0, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      simp only [P3, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_p.two_le, hp_le_M⟩, hp_p⟩
  refine le_trans hgroup ?_
  have heach : ∀ p ∈ P3,
      ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    intro p hp
    simp only [P3, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p N := by
      have hinj : (S.filter (fun n => n.minFac = p)).card ≤ (Finset.Icc 1 (Nat.log p N)).card := by
        refine Finset.card_le_card_of_injOn (fun n => Nat.log p n) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨⟨_, hnN⟩, _, _, hpp⟩, hmf⟩
          obtain ⟨q, r, hq_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
          have hqp : q = p := by
            rw [minFac_prime_pow hq_p hr_pos] at hmf; exact hmf
          subst hqp
          rw [Nat.log_pow hp.2.one_lt r]
          exact ⟨hr_pos, Nat.le_log_of_pow_le hp.2.one_lt hnN⟩
        · intro n1 hn1 n2 hn2 hEq
          simp only [Finset.mem_coe, Finset.mem_filter, S] at hn1 hn2
          obtain ⟨q1, r1, hq1, hr1, rfl⟩ := (isPrimePow_nat_iff _).mp hn1.1.2.2.2
          obtain ⟨q2, r2, hq2, hr2, rfl⟩ := (isPrimePow_nat_iff _).mp hn2.1.2.2.2
          have h1 : q1 = p := by rw [minFac_prime_pow hq1 hr1] at hn1; exact hn1.2
          have h2 : q2 = p := by rw [minFac_prime_pow hq2 hr2] at hn2; exact hn2.2
          subst h1; subst h2
          dsimp at hEq
          rw [Nat.log_pow hp.2.one_lt r1, Nat.log_pow hp.2.one_lt r2] at hEq
          rw [hEq]
      simpa using hinj
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have hlog_le : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have h1 : ((p : ℝ) ^ Nat.log p N) ≤ (N : ℝ) := by exact_mod_cast hpow
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    calc ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by gcongr
      _ ≤ Real.log (N : ℝ) := hlog_le
  calc ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ)
      ≤ ∑ _p ∈ P3, Real.log (N : ℝ) := Finset.sum_le_sum heach
    _ = (P3.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hP3_le : P3.card ≤ M := by
          have : P3.card ≤ (Finset.Icc 2 M).card := Finset.card_filter_le _ _
          simp only [Nat.card_Icc] at this; omega
        have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
        have hcardR : (P3.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          le_trans (by exact_mod_cast hP3_le) hM_le
        gcongr

-- ## 3. Gaussian-Mellin inverse transform and elementary tail bound

noncomputable def wGauss (lam y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * lam))) *
    ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))

lemma wGauss_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ wGauss lam y := by
  unfold wGauss
  have h1 : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h2 : 0 ≤ ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_nonneg measurableSet_Iic fun v _ => (Real.exp_pos _).le
  exact mul_nonneg h1 h2

lemma wGauss_le_one {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : wGauss lam y ≤ 1 := by
  unfold wGauss
  have hint : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using integrable_exp_neg_mul_sq hb
  have hle : ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) ≤
      ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)
  have htot : ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) = 2 * Real.sqrt (Real.pi * lam) := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have hg := integral_gaussian (1 / (4 * lam))
    have heq : (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) =
        (fun v : ℝ => Real.exp (-(1 / (4 * lam)) * v ^ 2)) := by
      ext v; congr 1; ring
    rw [heq, hg]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show Real.pi / (1 / (4 * lam)) = 4 * (Real.pi * lam) by field_simp,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hpos : 0 < 2 * Real.sqrt (Real.pi * lam) := by positivity
  calc (1 / (2 * Real.sqrt (Real.pi * lam))) * ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))
      ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) * (2 * Real.sqrt (Real.pi * lam)) := by
        rw [← htot]; gcongr
    _ = 1 := by field_simp

lemma integral_exp_neg_sq_Ici_le {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) := by
  have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa using h.integrableOn
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
        ((y / z) * Real.exp (-(y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).fun_neg
    have h2 := ((h1.exp).fun_neg).div_const (2 * z)
    have heq : -(Real.exp (-(y ^ 2)) * -(2 * y)) / (2 * z) = (y / z) * Real.exp (-(y ^ 2)) := by
      field_simp [hz.ne']
    rwa [heq] at h2
  have htend : Filter.Tendsto (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      exact Filter.tendsto_pow_atTop (by norm_num)
    simpa using (h0.neg).div_const (2 * z)
  have hint2_oi : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ioi z) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv z).continuousAt.continuousWithinAt
      (fun y _ => hderiv y)
      (fun y hy => by
        have hy0 : 0 ≤ y := le_trans hz.le (Set.Ioi_subset_Ici_self hy)
        positivity)
      htend
  have hint2 : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hle : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤
      ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ici fun y hy => ?_
    have hyz : 1 ≤ y / z := (one_le_div hz).mpr hy
    have he : 0 ≤ Real.exp (-(y ^ 2)) := (Real.exp_pos _).le
    nlinarith
  have heval : ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) = Real.exp (-(z ^ 2)) / (2 * z) := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hderiv y) hint2_oi htend]
    ring
  linarith

lemma wGauss_mellin_eq {lam c a : ℝ} (hlam : 0 < lam) (hc : 0 < c) (ha : 0 < a) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      (wGauss lam (Real.log a) : ℂ) := by
  have hinv : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I)⁻¹ =
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s, hc]
    have hs_ne : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re
    have hd : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
          (Complex.exp (-(r : ℂ) * s)) r := by
      intro r
      have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ) * s) (-s) r := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).fun_neg.mul_const s)
      have h2 := ((h1.cexp).fun_neg).div_const s
      have heq : -(Complex.exp (-(r : ℂ) * s) * -s) / s = Complex.exp (-(r : ℂ) * s) := by
        field_simp [hs_ne]
      rwa [heq] at h2
    have hint : IntegrableOn (fun r : ℝ => Complex.exp (-(r : ℂ) * s)) (Set.Ioi (0 : ℝ)) volume := by
      have hnorm : ∀ r : ℝ, ‖Complex.exp (-(r : ℂ) * s)‖ = Real.exp (-c * r) := by
        intro r; rw [Complex.norm_exp]; congr 1; simp [s]; ring
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0) ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by continuity))
      · exact Filter.Eventually.of_forall fun r => le_of_eq (hnorm r)
    have htend : Filter.Tendsto (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun u : ℝ => Complex.exp (-(u : ℂ) * s)) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun u : ℝ => ‖Complex.exp (-(u : ℂ) * s)‖) = fun u => Real.exp (-c * u) := by
          ext u; rw [Complex.norm_exp]; congr 1; simp [s]; ring
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      simpa using (h0.neg).div_const s
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hint htend]
    simp [div_eq_mul_inv]
  -- Rewrite integrand as an integral over r ∈ Ioi 0 and swap via Fubini
  set F : ℝ → ℝ → ℂ := fun t r =>
    Complex.exp ((((Real.log a - r : ℝ) : ℂ)) * ((c : ℂ) + (t : ℂ) * I) +
      (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2)
  have hrewrite : ∀ t : ℝ,
      ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), F t r := by
    intro t
    have ha_cpow : (a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        Complex.exp ((Real.log a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
        mul_comm]
    rw [div_eq_mul_inv, hinv t, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [ha_cpow, ← Complex.exp_add, ← Complex.exp_add]
    dsimp [F]; congr 1; push_cast; ring
  simp_rw [hrewrite]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hnorm : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ =
        Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2) * Real.exp (-c * p.2) := by
      intro ⟨t, r⟩
      dsimp [Function.uncurry, F]
      rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      ring
    have hbound_int : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2)) *
          Real.exp (-c * p.2)) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      ((integrable_exp_neg_mul_sq hlam).const_mul _).mul_prod
        (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0)
    refine hbound_int.mono' (Continuous.aestronglyMeasurable (by
      change Continuous fun p : ℝ × ℝ => F p.1 p.2
      dsimp [F]; continuity)) ?_
    exact Filter.Eventually.of_forall fun p => le_of_eq (hnorm p)
  rw [MeasureTheory.integral_integral_swap hF_int]
  -- Evaluate inner t-integral via fourierIntegral_gaussian!
  have hinner : ∀ r : ℝ,
      ∫ t : ℝ, F t r =
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    intro r
    set v : ℝ := Real.log a - r
    have hsplit : ∀ t : ℝ, F t r =
        Complex.exp (((v * c + lam * c ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (I * ((v + 2 * lam * c : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      dsimp [F]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      change (v : ℂ) * ((c : ℂ) + (t : ℂ) * I) + (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2 = _
      push_cast; ring_nf; simp [I_sq]; ring
    simp_rw [hsplit]
    rw [integral_const_mul, fourierIntegral_gaussian (by simpa using hlam)]
    have hpi_sqrt : ((Real.pi : ℂ) / (lam : ℂ)) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt (Real.pi / lam) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hpi_sqrt, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have hexp_eq : -((v + 2 * lam * c : ℝ) : ℂ) ^ 2 / (4 * (lam : ℂ)) +
        ((v * c + lam * c ^ 2 : ℝ) : ℂ) = ((-(v ^ 2) / (4 * lam) : ℝ) : ℂ) := by
      push_cast; field_simp [hlam.ne']; ring
    rw [hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  simp_rw [hinner]
  have hofReal : ∫ r in Set.Ioi (0 : ℝ),
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) =
      ((∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hofReal]
  -- Substitute v = log a - r on r ∈ Ioi 0 → v ∈ Iio (log a)
  have hsub : ∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) =
      Real.sqrt (Real.pi / lam) * ∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) := by
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
    have hind : (fun r : ℝ => (Set.Ioi (0 : ℝ)).indicator
        (fun x => Real.exp (-((Real.log a - x) ^ 2) / (4 * lam))) r) =
      (fun r : ℝ => (Set.Iio (Real.log a)).indicator
        (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (Real.log a - r)) := by
      ext r
      by_cases hr : 0 < r
      · have h2 : Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr), Set.indicator_of_mem (Set.mem_Iio.mpr h2)]
      · have h2 : ¬ Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hr), Set.indicator_of_notMem (mt Set.mem_Iio.mp h2)]
    rw [hind, MeasureTheory.integral_sub_left_eq_self]
  rw [hsub]
  unfold wGauss
  push_cast
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / lam) / (2 * Real.pi) =
      1 / (2 * Real.sqrt (Real.pi * lam)) := by
    rw [Real.sqrt_div hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hpi_pos.ne', hs1, hs2]
    nlinarith [h1]
  have hsqrtC : ((Real.sqrt (Real.pi / lam) / (2 * Real.pi) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt (Real.pi * lam)) : ℝ) : ℂ) := by rw [hsqrt]
  push_cast at hsqrtC
  calc (1 / (2 * (Real.pi : ℂ))) *
        ((Real.sqrt (Real.pi / lam) : ℂ) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ))
      = ((Real.sqrt (Real.pi / lam) : ℂ) / (2 * (Real.pi : ℂ))) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hsqrtC]

lemma wGauss_eq_Ici {lam y : ℝ} :
    wGauss lam y = (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ∫ s in Set.Ici (-y), Real.exp (-(s ^ 2) / (4 * lam)) := by
  unfold wGauss
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Ici]
  have hind : (fun s : ℝ => (Set.Ici (-y)).indicator (fun u => Real.exp (-(u ^ 2) / (4 * lam))) s) =
      (fun s : ℝ => (Set.Iic y).indicator (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (0 - s)) := by
    ext s
    by_cases hs : -y ≤ s
    · have h2 : 0 - s ≤ y := by linarith
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), Set.indicator_of_mem (Set.mem_Iic.mpr h2)]
      ring_nf
    · have h2 : ¬ 0 - s ≤ y := by linarith
      rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), Set.indicator_of_notMem (mt Set.mem_Iic.mp h2)]
  rw [hind, MeasureTheory.integral_sub_left_eq_self]

lemma sum_vonMangoldt_wGauss_tail_le {lam α x : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x)
    (hz : 0 < (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)) :
    let u := α * x
    let z := (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)
    ∀ M : ℕ, ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) ≤
      (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) / z := by
  intro u z M
  have hu_pos : 0 < u := by positivity
  set s0 : ℝ := Real.log (1 / α)
  have hs0_eq : s0 = Real.log (x / u) := by
    dsimp [s0, u]; congr 1; field_simp [hx, hα0.ne']
  have hterm : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) =
      (1 / (2 * Real.sqrt (Real.pi * lam))) *
        ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by linarith) hn.2
    rw [wGauss_eq_Ici]
    have hneg_log : -Real.log (u / (n : ℝ)) = Real.log ((n : ℝ) / u) := by
      rw [Real.log_div hu_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hu_pos.ne']; ring
    rw [hneg_log]
    have hle_s0 : s0 ≤ Real.log ((n : ℝ) / u) := by
      rw [hs0_eq]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn.2.le hu_pos.le)
    have hsplit : ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) =
        ArithmeticFunction.vonMangoldt n *
          ∫ s in Set.Ici (Real.log ((n : ℝ) / u)), Real.exp (-(s ^ 2) / (4 * lam)) := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      congr 1; ext s
      by_cases hs : Real.log ((n : ℝ) / u) ≤ s
      · have hs1 : s0 ≤ s := le_trans hle_s0 hs
        have hns : (n : ℝ) ≤ u * Real.exp s := by
          have := Real.exp_le_exp.mpr hs
          rw [Real.exp_log (by positivity), div_le_iff₀ hu_pos] at this
          linarith
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1), Set.indicator_of_mem (Set.mem_Ici.mpr hs),
          if_pos hns]
      · by_cases hs1 : s0 ≤ s
        · have hns : ¬ (n : ℝ) ≤ u * Real.exp s := by
            intro hle
            apply hs
            rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hu_pos]
            linarith
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), if_neg hns, zero_mul]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs)]
    rw [hsplit]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h := integrable_exp_neg_mul_sq hb
    have heq : (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) =
        (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * s ^ 2)) := by ext s; congr 1; ring
    rw [heq]; exact h.integrableOn
  have hint_n : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      IntegrableOn (fun s : ℝ =>
        (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
          Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    intro n _
    refine (hint_g.const_mul (ArithmeticFunction.vonMangoldt n)).mono' ?_ ?_
    · have hm1 : Measurable fun s : ℝ => (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) :=
        Measurable.ite (measurableSet_le measurable_const (measurable_const.mul Real.measurable_exp))
          measurable_const measurable_const
      exact (hm1.mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
      split_ifs <;> simp [abs_of_nonneg, mul_nonneg, hvm, he]
  rw [← integral_finsetSum _ hint_n]
  have hint_rhs : IntegrableOn (fun s : ℝ =>
      (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hshift : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
      ext s
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hshift]
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h1 : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hb).comp_sub_right (2 * lam)
    exact (h1.const_mul _).integrableOn
  have hmono_int : ∫ s in Set.Ici s0,
        ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) ≤
      ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) := by
    refine setIntegral_mono_on (integrable_finsetSum _ hint_n) hint_rhs measurableSet_Ici fun s _ => ?_
    rw [← Finset.sum_mul]
    have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
    gcongr
    have hsum_le_psi : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) ≤
        psi ⌊u * Real.exp s⌋₊ := by
      rw [← Finset.sum_filter]
      unfold psi
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      simp only [Finset.mem_filter] at hn
      simp only [Finset.mem_Icc]
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hn.1.2
        exact_mod_cast this.le
      exact ⟨hn1, Nat.le_floor hn.2⟩
    have hcheb := psi_le_cheb ⌊u * Real.exp s⌋₊
    have hfl : (⌊u * Real.exp s⌋₊ : ℝ) ≤ u * Real.exp s := Nat.floor_le (by positivity)
    have hlog2_nn : 0 ≤ 2 * Real.log 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
    nlinarith
  have hconst_nn : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmono_int hconst_nn
  refine le_trans h1 ?_
  have hshift_eq : ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) =
      (2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam) *
        ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
    have hrew : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
      ext s
      have hs2 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
        rw [mul_pow, Real.sq_sqrt hlam.le]; ring
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        rw [div_pow, hs2]; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hrew, integral_const_mul]
    have hsc : ∫ s in Set.Ici s0, Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) =
        (2 * Real.sqrt lam) * ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
      set a : ℝ := (2 * Real.sqrt lam)⁻¹
      have ha_pos : 0 < a := by positivity
      rw [← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      have hind : (fun s : ℝ => (Set.Ici s0).indicator
            (fun r => Real.exp (-(((r - 2 * lam) / (2 * Real.sqrt lam)) ^ 2))) s) =
          (fun s : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2)))
            (a * (s - 2 * lam))) := by
        ext s
        have hlin : a * (s - 2 * lam) = (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [a]; ring
        rw [hlin]
        have hiff : s0 ≤ s ↔ z ≤ (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [z, s0]
          have hpos2 : 0 < 2 * Real.sqrt lam := by positivity
          rw [div_le_div_iff_of_pos_right hpos2]; constructor <;> intro h <;> linarith
        by_cases hs : s0 ≤ s
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs),
            Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.mp hs))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp (mt hiff.mpr hs))]
      rw [hind,
        MeasureTheory.integral_sub_right_eq_self
          (fun r : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) (a * r)) (2 * lam),
        Measure.integral_comp_mul_left (g := fun y => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) y) a]
      simp [a, smul_eq_mul]
    rw [hsc]; ring
  rw [hshift_eq, ← mul_assoc]
  have htail : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) :=
    integral_exp_neg_sq_Ici_le hz
  have hfac_nn : 0 ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ((2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam)) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have h2 := mul_le_mul_of_nonneg_left htail hfac_nn
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hs1, hs2, hz_ne]

end B5Step4A


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4C

-- ## 1. Rectangle boundary integrals and Cauchy pole formula

noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
  I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im] using hf)
  simpa [rectIntegral, Complex.add_re, Complex.add_im, smul_eq_mul] using h

lemma rectIntegral_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_split_x {f : ℂ → ℂ} {a m b c d : ℝ}
    (hfc : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a m)
    (hfc2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume m b)
    (hfd : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a m)
    (hfd2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume m b) :
    rectIntegral f a b c d = rectIntegral f a m c d + rectIntegral f m b c d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfc hfc2,
      ← intervalIntegral.integral_add_adjacent_intervals hfd hfd2]
  ring

lemma rectIntegral_split_y {f : ℂ → ℂ} {a b c m d : ℝ}
    (hfb : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c m)
    (hfb2 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume m d)
    (hfa : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c m)
    (hfa2 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume m d) :
    rectIntegral f a b c d = rectIntegral f a b c m + rectIntegral f a b m d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfb hfb2,
      ← intervalIntegral.integral_add_adjacent_intervals hfa hfa2]
  ring

lemma rectIntegral_shift_inv (z0 : ℂ) (ε : ℝ) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im - ε) (z0.im + ε) =
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε := by
  unfold rectIntegral
  have h1 : ∀ y : ℝ, ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.re
    rw [show -ε + z0.re = z0.re - ε by ring, show ε + z0.re = z0.re + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h2 : ∀ x : ℝ, ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, ((x : ℂ) + (v : ℂ) * I)⁻¹ := by
    intro x
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.im
    rw [show -ε + z0.im = z0.im - ε by ring, show ε + z0.im = z0.im + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h1b : ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im - ε : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h1 (-ε)
  have h2l : ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re - ε : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, (((-ε : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h2 (-ε)
  rw [h1b, h1 ε, h2 ε, h2l]

lemma rectIntegral_inv_square {ε : ℝ} (hε : 0 < ε) :
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  have hcont_h : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun x : ℝ => (((x : ℂ) + (s : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs x _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.im h0; simp at this; exact hs this
  have hcont_v : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun y : ℝ => (((s : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs y _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.re h0; simp at this; exact hs this
  have hhoriz : (∫ x in (-ε)..ε, (((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹)) -
      (∫ x in (-ε)..ε, (((x : ℂ) + (ε : ℂ) * I)⁻¹)) =
      2 * I * ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_h (-ε) (by linarith)).intervalIntegrable
      (hcont_h ε hε.ne').intervalIntegrable, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have h1 : (x : ℂ) - (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (x : ℂ) + (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h3 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : (x : ℂ) + ((-ε : ℝ) : ℂ) * I = (x : ℂ) - (ε : ℂ) * I := by push_cast; ring
    have hprod : ((x : ℂ) - (ε : ℂ) * I) * ((x : ℂ) + (ε : ℂ) * I) = (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      linear_combination -(ε : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have hvert : I * (∫ y in (-ε)..ε, (((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
      I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ∫ y in (-ε)..ε, ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_v ε hε.ne').intervalIntegrable
      (hcont_v (-ε) (by linarith)).intervalIntegrable, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hpos : 0 < y ^ 2 + ε ^ 2 := by positivity
    have h1 : (ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : -(ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h3 : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((y ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : ((-ε : ℝ) : ℂ) + (y : ℂ) * I = -(ε : ℂ) + (y : ℂ) * I := by push_cast; ring
    have hprod : ((ε : ℂ) + (y : ℂ) * I) * (-(ε : ℂ) + (y : ℂ) * I) = -((y : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
      linear_combination (y : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have harctan : ∫ x in (-ε)..ε, (ε / (x ^ 2 + ε ^ 2)) = Real.pi / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-ε) ε,
        HasDerivAt (fun u : ℝ => Real.arctan (u / ε)) (ε / (x ^ 2 + ε ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) x := by
        simpa using (hasDerivAt_id x).div_const ε
      have h2 := (Real.hasDerivAt_arctan (x / ε)).comp x h1
      have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
      have heq : 1 / (1 + (x / ε) ^ 2) * (1 / ε) = ε / (x ^ 2 + ε ^ 2) := by
        field_simp [hε.ne', hpos.ne']; ring
      rwa [heq] at h2
    have hc : ContinuousOn (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) (Set.uIcc (-ε) ε) := by
      intro x _
      exact (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    rw [div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hofReal : ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, harctan]
  calc (((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)
      = ((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          (I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)) := by ring
    _ = 2 * I * ((Real.pi / 2 : ℝ) : ℂ) + 2 * I * ((Real.pi / 2 : ℝ) : ℂ) := by
        rw [hhoriz, hvert, hofReal]
    _ = 2 * (Real.pi : ℂ) * I := by push_cast; ring

lemma rectIntegral_inv_sub {a b c d : ℝ} {z0 : ℂ}
    (hx1 : a < z0.re) (hx2 : z0.re < b) (hy1 : c < z0.im) (hy2 : z0.im < d) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨ε, hε, hxL, hxR, hyB, hyT⟩ :
      ∃ ε : ℝ, 0 < ε ∧ a < z0.re - ε ∧ z0.re + ε < b ∧ c < z0.im - ε ∧ z0.im + ε < d := by
    refine ⟨min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 0 < min (z0.re - a) (b - z0.re) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min (z0.im - c) (d - z0.im) := lt_min (by linarith) (by linarith)
      have h3 := lt_min h1 h2; linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.re - a :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ b - z0.re :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.im - c :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ d - z0.im :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  have hdiff_avoid : ∀ x1 x2 y1 y2 : ℝ, z0 ∉ Set.uIcc x1 x2 ×ℂ Set.uIcc y1 y2 →
      rectIntegral (fun z : ℂ => (z - z0)⁻¹) x1 x2 y1 y2 = 0 := by
    intro x1 x2 y1 y2 hnot
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    have hne : z - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hnot (h ▸ hz))
    exact ((differentiableAt_id.sub (differentiableAt_const z0)).inv hne).differentiableWithinAt
  have hint_h : ∀ y : ℝ, y ≠ z0.im → ∀ x1 x2 : ℝ,
      IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume x1 x2 := by
    intro y hy x1 x2
    refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.im h0; simp at this; exact hy (by linarith)
  have hint_v : ∀ x : ℝ, x ≠ z0.re → ∀ y1 y2 : ℝ,
      IntervalIntegrable (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume y1 y2 := by
    intro x hx y1 y2
    refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.re h0; simp at this; exact hx (by linarith)
  have hleft : rectIntegral (fun z : ℂ => (z - z0)⁻¹) a (z0.re - ε) c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxL.le] at hre; linarith [hre.2])
  have hright : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re + ε) b c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxR.le] at hre; linarith [hre.1])
  have hbot : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) c (z0.im - ε) = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyB.le] at him; linarith [him.2])
  have htop : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im + ε) d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyT.le] at him; linarith [him.1])
  have hs1 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := a) (m := z0.re - ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs2 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (m := z0.re + ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs3 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := c) (m := z0.im - ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  have hs4 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := z0.im - ε) (m := z0.im + ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  rw [hs1, hleft, zero_add, hs2, hright, add_zero, hs3, hbot, zero_add, hs4, htop, add_zero,
      rectIntegral_shift_inv z0 ε, rectIntegral_inv_square hε]

end B5Step4C

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R5_H4_R1.H1 := by
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R5_H4_R1.H1]
  refine ⟨B5Step3.pi5_small_range, fun N => B5Step4A.psi_le_cheb N,
    fun N hN => B5Step4A.psi5_sub_theta5_le N hN,
    fun l c a hl hc ha => by simpa [B5Step4A.wGauss] using B5Step4A.wGauss_mellin_eq hl hc ha,
    fun l α x hl hα0 hα1 hx hz M => by
      simpa [B5Step4A.wGauss] using B5Step4A.sum_vonMangoldt_wGauss_tail_le hl hα0 hα1 hx hz M,
    fun a b c d z0 h1 h2 h3 h4 => by
      simpa [B5Step4C.rectIntegral] using B5Step4C.rectIntegral_inv_sub h1 h2 h3 h4⟩
