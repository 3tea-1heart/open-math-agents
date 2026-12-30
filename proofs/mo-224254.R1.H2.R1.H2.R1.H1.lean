import OMAReductions.R_mo_224254_R1_H2_R1_H2_R1

-- Credit: @sturdy4days
-- Step of @walterreade's reduction https://lefttosolve.com/r/163706
-- Original question https://mathoverflow.net/questions/224254

open OMA.S_mo_224254 MeasureTheory

/- For p > 5, neither p nor p + 2 is divisible by 2, 3 or 5.
   The three possible residues occupy different shifted bins of width ten. -/
private lemma twin_residues (p : ℕ) (hp : p.Prime) (hq : (p+2).Prime) :
    p = 3 ∨ p = 5 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29 := by
  by_cases h : p ≤ 5
  · interval_cases p <;> first | decide | contradiction
  have ex (d i : ℕ) (hd : 1 < d) (hd' : d ≤ 5) (h30 : d ∣ 30)
      (hi : (p+i).Prime) : ¬ d ∣ p % 30 + i := by
    intro he
    have hc : d ∣ p+i := by
      have hdvd := dvd_add he (dvd_mul_of_dvd_left h30 (p/30))
      rwa [add_right_comm, Nat.mod_add_div] at hdvd
    rcases (Nat.dvd_prime hi).mp hc with h1 | h2 <;> omega
  have check : ∀ r : Fin 30, ¬ 2 ∣ r.val + 0 → ¬ 3 ∣ r.val + 0 → ¬ 5 ∣ r.val + 0 →
      ¬ 3 ∣ r.val + 2 → ¬ 5 ∣ r.val + 2 → r.val = 11 ∨ r.val = 17 ∨ r.val = 29 := by
    intro r
    fin_cases r <;> decide
  right; right
  exact check ⟨p%30, Nat.mod_lt p (by decide)⟩
    (ex 2 0 (by decide) (by decide) (by decide) hp)
    (ex 3 0 (by decide) (by decide) (by decide) hp)
    (ex 5 0 (by decide) (by decide) (by decide) hp)
    (ex 3 2 (by decide) (by decide) (by decide) hq)
    (ex 5 2 (by decide) (by decide) (by decide) hq)

private lemma count_bound (n : ℕ) : 10 * (pi2 n : ℝ) ≤ n + 50 := by
  let f := fun p : ℕ => if p = 3 then 0 else (p + 4) / 10 + 1
  have h : pi2 n ≤ (n + 4) / 10 + 2 := by
    unfold pi2
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range ((n+4)/10+2)) f ?_ ?_)
      (Finset.card_range _).le
    · intro p hp
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_range.mpr
      have := Finset.mem_range.mp hp
      dsimp only [f]
      split <;> omega
    · intro p hp q hq he
      obtain ⟨_, hp, hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hq, hq'⟩ := Finset.mem_filter.mp hq
      have a := twin_residues p hp hp'
      have b := twin_residues q hq hq'
      dsimp only [f] at he
      split_ifs at he <;> omega
  exact_mod_cast (show 10 * pi2 n ≤ n + 50 by omega)

-- Product comparison adapted from @vavo in PR 358927. The upper sign also needs nonnegativity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/mo-224254.R1.H2.R1.H1.lean#L7-L20 (via LTS Wiki)
private lemma const_bounds : 0 ≤ twinConst ∧ twinConst ≤ 1 := by
  let f := fun p : {p : ℕ // p.Prime ∧ 3 ≤ p} => (1 - 1 / ((p : ℝ) - 1) ^ 2)
  have pos (p : {p : ℕ // p.Prime ∧ 3 ≤ p}) : 0 ≤ f p := by
    have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.2
    have hsq : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith
    exact sub_nonneg.mpr (div_le_self (by norm_num) hsq)
  refine ⟨tprod_nonneg pos, ?_⟩
  change ∏' p, f p ≤ 1
  by_cases h : Multipliable f
  · apply le_of_tendsto' h.hasProd
    intro s
    exact (Finset.prod_le_prod (fun p _ => pos p)
      (fun p _ => show f p ≤ (1 : ℝ) from sub_le_self _ (by positivity))).trans
      (by simp)
  · rw [tprod_eq_one_of_not_multipliable h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/mo-224254.R1.H2.R1.H1.lean#L22-L41 (via LTS Wiki)
private lemma piece (a b c : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : 1 / Real.log a ^ 2 ≤ c) :
    IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b ∧
    (∫ x in a..b, 1 / Real.log x ^ 2) ≤ (b-a)*c := by
  have pos : 0 < Real.log a := Real.log_pos (by linarith)
  have mono (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log a ≤ Real.log x :=
    Real.log_le_log (by linarith) hx.1
  have hi : IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div ((continuousOn_id.log ?_).pow 2) ?_
    · intro x hx
      exact ne_of_gt (show 0 < x by linarith [hx.1])
    · intro x hx
      exact pow_ne_zero _ (pos.trans_le (mono x hx)).ne'
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const (c := c)) (fun x hx =>
      (one_div_le_one_div_of_le (pow_pos pos 2)
        (pow_le_pow_left₀ pos.le (mono x hx) 2)).trans hc)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma log_lower (n : ℝ) (k : ℕ) (hk : 2^k ≤ n) :
    k * (11/16 : ℝ) ≤ Real.log n := by
  have h := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg k)) h

private lemma integral_bounds (n : ℝ) (hn : 100 < n) :
    let P := 2 * twinConst * ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2
    0 ≤ P ∧ P ≤ 32 + n/2 ∧ (256 ≤ n → P ≤ 160 + n/15) := by
  dsimp only
  obtain ⟨hc, hu⟩ := const_bounds
  have hI : 0 ≤ ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  have h := mul_le_mul_of_nonneg_right hu hI
  have l8 := log_lower 8 3 (by norm_num)
  have l256 := log_lower 256 8 (by norm_num)
  norm_num at l8 l256
  have u : 1 / Real.log 8 ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨i, f⟩ := piece 2 8 3 (by norm_num) (by norm_num)
    (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [Real.log_two_gt_d9])
  refine ⟨mul_nonneg (by positivity) hI, ?_, ?_⟩
  · obtain ⟨j, g⟩ := piece 8 n (1/4) (by norm_num) (by linarith) u
    have eq := intervalIntegral.integral_add_adjacent_intervals i j
    linarith
  · intro h256
    obtain ⟨j, g⟩ := piece 8 256 (1/4) (by norm_num) (by norm_num) u
    obtain ⟨k, a⟩ := piece 256 n (1/30) (by norm_num) h256
      (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith)
    have eq := intervalIntegral.integral_add_adjacent_intervals i j
    have eq' := intervalIntegral.integral_add_adjacent_intervals (i.trans j) k
    linarith

/-- Uniform two-sided estimate on the initial segment, including the requested lower sign. -/
private theorem two_sided (n : ℕ) (lo : 100 < n) (hi : n ≤ 5000000) :
    |(pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2| <
      Real.log (n + 2) ^ 2 * Real.sqrt (n + 2) := by
  have hn : (100 : ℝ) < n := by exact_mod_cast lo
  have hn' : (n : ℝ) ≤ 5000000 := by exact_mod_cast hi
  let r := Real.sqrt ((n : ℝ)+2)
  have sr : r^2 = (n : ℝ)+2 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have cnt := count_bound n
  have cnt' : (0:ℝ) ≤ pi2 n := Nat.cast_nonneg _
  obtain ⟨pos, small, large⟩ := integral_bounds n hn
  have cost (k : ℕ) (h : 2^k ≤ (n : ℝ)+2) :
      (k * (11/16 : ℝ))^2 * r ≤ Real.log (n + 2)^2 * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (log_lower _ k h) 2) hr
  have scale (b : ℝ) (hb : 0 ≤ b) (h : (n : ℝ)+2 ≤ b^2) : (n : ℝ) ≤ b * r := by
    have hrb : r ≤ b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hrb hr]
  by_cases h : (n:ℝ) ≤ 400
  · have a : 10 ≤ r := by nlinarith
    have b := scale 21 (by norm_num) (by linarith)
    apply lt_of_lt_of_le _ (cost 6 (by linarith))
    rw [abs_lt]
    constructor <;> linarith
  have a : 20 ≤ r := by nlinarith
  have big := large (by linarith)
  -- On each remaining band n ≤ b r and r ≥ 20. These two affine comparisons suffice.
  suffices ∃ k : ℕ, ∃ b : ℝ, 2^k ≤ (n:ℝ)+2 ∧ 0 ≤ b ∧ (n:ℝ)+2 ≤ b^2 ∧
      b/10 + 5/20 < (k * (11/16 : ℝ))^2 ∧
      b/15 + 160/20 < (k * (11/16 : ℝ))^2 by
    obtain ⟨k, b, hk, hb, hub, h₁, h₂⟩ := this
    have s := scale b hb hub
    have p := mul_lt_mul_of_pos_right h₁ (show 0 < r by linarith)
    have q := mul_lt_mul_of_pos_right h₂ (show 0 < r by linarith)
    apply lt_of_lt_of_le _ (cost k hk)
    rw [abs_lt]
    constructor <;> linarith
  by_cases h₁ : (n:ℝ)+2 ≤ 65536
  · exact ⟨8, 256, by norm_num; constructor <;> linarith⟩
  by_cases h₂ : (n:ℝ)+2 ≤ 1048576
  · exact ⟨16, 1024, by norm_num; constructor <;> linarith⟩
  by_cases h₃ : (n:ℝ)+2 ≤ 3145728
  · exact ⟨20, 1800, by norm_num; constructor <;> linarith⟩
  by_cases h₄ : (n:ℝ)+2 ≤ 4194304
  · exact ⟨21, 2048, by norm_num; constructor <;> linarith⟩
  exact ⟨22, 2237, by norm_num; constructor <;> linarith⟩

theorem OMA.solution : OMA.R_mo_224254_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact (abs_lt.mp (two_sided n (by omega) (by omega))).1
