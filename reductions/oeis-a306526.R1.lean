import OMAStatements.S_oeis_a306526

-- Reduction oeis-a306526.R1: OEIS A306526 / A306521 one-quarter density conjecture via
-- unit-step discrete calculus, base-b zero-digit cliff characterization, prime-tie obstruction
-- (exemplified by b = 13 and b = 43), elementary phase-window density (H1), Prime Number Theorem
-- macroscopic localization (H2), and the density-zero prime-tie arithmetic core (H3).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE NATURAL ANALYTIC + COMBINATORIAL DECOMPOSITION.
-- For a base b >= 2, let pi(k) = Nat.primeCounting k and z_b(k) = zeroDigitCount b k. Both grow
-- by at most 1 at each integer step k -> k + 1, so pi(k) - z_b(k) changes by at most +-1.
-- Near k = b^d, the leading zero-digit cliff [b^d, b^d + b^(d-1) - 1] consists ENTIRELY of
-- numbers whose base-b expansion contains 0 (the (d-1)-th digit is 0), so z_b(k) increases by +1
-- at every single integer step across the cliff while pi(k) increases by at most 1 (and strictly
-- by 0 at composite numbers).
-- Asymptotically, z_b(b^d - 1) ~ ((d-1)/b) b^d and pi(b^d) ~ b^d / (d log b), so:
--   * Crossing enters the first cliff [b^d, b^d + b^(d-1) - 1] when b / log b > d(d - 1);
--   * Crossing fails to re-cross at 2 b^d (and never re-crosses) when b / log b < d(d - 1/2).
-- Since each full cycle [d(d - 1), (d + 1)d) has width 2d and the clean-cliff sub-interval
-- [d(d - 1), d(d - 1/2)) has width d/2, the macroscopic phase window has asymptotic density 1/4.
-- HOWEVER, even strictly inside the clean-cliff window, crossingsCoincide b STILL fails whenever
-- the successor k0 + 1 of the first crossing k0 is PRIME (as verified computationally at b = 13:
-- k0 = 2212, k0 + 1 = 2213 prime; and b = 43: k0 = 3433372, k0 + 1 = 3433373 prime), because then
-- pi(k0 + 1) = pi(k0) + 1 = z_b(k0) + 1 = z_b(k0 + 1) produces a second tie.
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Exact unit-step recurrences for Nat.primeCounting and zeroDigitCount.
-- 2. Base-b digit theorem: for all b >= 2, d >= 2, every k in [b^d, b^d + b^(d-1) - 1] has
--    0 in Nat.digits b k.
-- 3. Discrete intermediate value theorem + cliff monotonicity: whenever pi > z_b on (2, b^d) and
--    pi < z_b on [b^d + b^(d-1) - 1, infty), there exists a least crossing k0 in [b^d, b^d +
--    b^(d-1) - 2] with pi(k0) = z_b(k0), and if (k0 + 1) is composite then crossingsCoincide b.
-- 4. Full epsilon-delta density squeeze transferring H1 + H2 + H3 to
--    Tendsto (fun n => (coincidentBaseCount n : ℝ) / n) atTop (nhds (1 / 4)).

namespace OMA.R_oeis_a306526_R1

open OMA.S_oeis_a306526 Filter

/- ### Part 1: Unit-step recurrences for `primeCounting` and `zeroDigitCount` -/

private lemma primeCounting_succ (k : ℕ) :
    Nat.primeCounting (k + 1) = Nat.primeCounting k + if (k + 1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

private lemma zeroDigitCount_succ (b k : ℕ) :
    zeroDigitCount b (k + 1) =
      zeroDigitCount b k + if 0 ∈ Nat.digits b (k + 1) then 1 else 0 := by
  unfold zeroDigitCount
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : k + 1 ∉ (Finset.range (k + 1)).filter (fun m => m = 0 ∨ 0 ∈ Nat.digits b m) := by
    simp
  by_cases h0 : 0 ∈ Nat.digits b (k + 1)
  · simp [h0, hnotmem]
  · simp [h0]

/- ### Part 2: Base-`b` zero-digit cliff theorem -/

private lemma zero_mem_digits_of_cliff {b d k : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hlo : b ^ d ≤ k) (hhi : k < b ^ d + b ^ (d - 1)) :
    0 ∈ Nat.digits b k := by
  have hb1 : 1 < b := by omega
  have hpos : 0 < b ^ (d - 1) := pow_pos (by omega) _
  have hpow : b ^ d = b * b ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ']
  have hdiv : k / b ^ (d - 1) = b := by
    have h1 : k = b ^ (d - 1) * b + (k - b ^ d) := by
      rw [mul_comm, ← hpow]; omega
    have hrem : k - b ^ d < b ^ (d - 1) := by omega
    rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, add_zero]
  have hlen : d - 1 < (Nat.digits b k).length := by
    have hk0 : k ≠ 0 := by
      have : 0 < b ^ d := pow_pos (by omega) _
      omega
    rw [Nat.length_digits b k hb1 hk0]
    have hlog : d - 1 ≤ Nat.log b k := by
      rw [Nat.le_log_iff_pow_le hb1 hk0]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hlo
    omega
  have hget : (Nat.digits b k)[d - 1]'hlen = 0 := by
    rw [← List.getD_eq_getElem _ 0 hlen, Nat.getD_digits k (d - 1) hb, hdiv, Nat.mod_self]
  rw [← hget]
  exact List.getElem_mem hlen

/- ### Part 3: Discrete IVT and cliff-crossing coincidence criterion -/

private lemma exists_first_crossing_of_cliff {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hpre : ∀ k : ℕ, 2 < k → k < b ^ d → zeroDigitCount b k < Nat.primeCounting k)
    (hpost : ∀ k : ℕ, b ^ d + b ^ (d - 1) - 1 ≤ k → Nat.primeCounting k < zeroDigitCount b k) :
    ∃ k₀ : ℕ,
      IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k} k₀ ∧
      b ^ d ≤ k₀ ∧ k₀ + 1 < b ^ d + b ^ (d - 1) ∧
      Nat.primeCounting k₀ = zeroDigitCount b k₀ := by
  classical
  have hbd4 : 4 ≤ b ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ d := Nat.pow_le_pow_right (by omega) hd
  have hbd1 : 2 ≤ b ^ (d - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ b ^ 1 := Nat.pow_le_pow_left hb 1
      _ ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  let R : ℕ := b ^ d + b ^ (d - 1) - 1
  have hR_gt : 2 < R := by omega
  have hR_lt : Nat.primeCounting R < zeroDigitCount b R := hpost R le_rfl
  have hex : ∃ k : ℕ, 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k :=
    ⟨R, hR_gt, le_of_lt hR_lt⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : 2 < k₀ ∧ Nat.primeCounting k₀ ≤ zeroDigitCount b k₀ := Nat.find_spec hex
  have hk₀_least : IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k} k₀ :=
    ⟨hk₀_spec, fun k hk => Nat.find_min' hex hk⟩
  have hk₀_ge : b ^ d ≤ k₀ := by
    by_contra hlt
    have := hpre k₀ hk₀_spec.1 (by omega)
    omega
  have hk₀_le_R : k₀ ≤ R := Nat.find_min' hex ⟨hR_gt, le_of_lt hR_lt⟩
  have hprev_gt : zeroDigitCount b (k₀ - 1) < Nat.primeCounting (k₀ - 1) := by
    have hprev2 : 2 < k₀ - 1 := by omega
    have hnot : ¬ (2 < k₀ - 1 ∧ Nat.primeCounting (k₀ - 1) ≤ zeroDigitCount b (k₀ - 1)) :=
      Nat.find_min hex (by omega)
    omega
  have hk₀_eq : Nat.primeCounting k₀ = zeroDigitCount b k₀ := by
    have hsucc : k₀ = (k₀ - 1) + 1 := by omega
    have hp := primeCounting_succ (k₀ - 1)
    have hz := zeroDigitCount_succ b (k₀ - 1)
    rw [← hsucc] at hp hz
    split_ifs at hp hz <;> omega
  have hk₀_lt_R : k₀ < R := by
    by_contra hge
    have heqR : k₀ = R := by omega
    rw [heqR] at hk₀_eq
    omega
  exact ⟨k₀, hk₀_least, hk₀_ge, by omega, hk₀_eq⟩

private lemma crossingsCoincide_of_cliff_not_prime {b d k₀ : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hk₀_least : IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k} k₀)
    (hk₀_ge : b ^ d ≤ k₀) (hk₀_hi : k₀ + 1 < b ^ d + b ^ (d - 1))
    (hk₀_eq : Nat.primeCounting k₀ = zeroDigitCount b k₀)
    (hpost : ∀ k : ℕ, b ^ d + b ^ (d - 1) - 1 ≤ k → Nat.primeCounting k < zeroDigitCount b k)
    (hnotp : ¬ (k₀ + 1).Prime) :
    crossingsCoincide b := by
  have hstrict_cliff : ∀ t : ℕ, k₀ + 1 + t < b ^ d + b ^ (d - 1) →
      Nat.primeCounting (k₀ + 1 + t) < zeroDigitCount b (k₀ + 1 + t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hp := primeCounting_succ k₀
      have hz := zeroDigitCount_succ b k₀
      have h0 : 0 ∈ Nat.digits b (k₀ + 1) :=
        zero_mem_digits_of_cliff hb hd (by omega) hk₀_hi
      simp only [hnotp, ↓reduceIte, add_zero] at hp
      simp only [h0, ↓reduceIte] at hz
      simp only [add_zero]
      omega
    | succ t ih =>
      intro hlt
      have hprev := ih (by omega)
      have h0 : 0 ∈ Nat.digits b (k₀ + 1 + t + 1) :=
        zero_mem_digits_of_cliff hb hd (by omega) (by omega)
      have hp := primeCounting_succ (k₀ + 1 + t)
      have hz := zeroDigitCount_succ b (k₀ + 1 + t)
      simp only [h0, ↓reduceIte] at hz
      have hidx : k₀ + 1 + (t + 1) = k₀ + 1 + t + 1 := by omega
      rw [hidx]
      split_ifs at hp <;> omega
  have hstrict_all : ∀ k : ℕ, k₀ < k → Nat.primeCounting k < zeroDigitCount b k := by
    intro k hk
    by_cases hcliff : k < b ^ d + b ^ (d - 1)
    · have hk_eq : k = k₀ + 1 + (k - (k₀ + 1)) := by omega
      rw [hk_eq]
      exact hstrict_cliff (k - (k₀ + 1)) (by omega)
    · exact hpost k (by omega)
  refine ⟨k₀, hk₀_least, ?_⟩
  refine ⟨le_of_eq hk₀_eq.symm, fun k hk => ?_⟩
  change zeroDigitCount b k ≤ Nat.primeCounting k at hk
  by_contra hgt
  have := hstrict_all k (by omega)
  omega

/- ### Part 4: Finset counting and `ε`-`δ` density squeeze -/

private lemma coincidentBaseCount_eq_ncard (n : ℕ) :
    coincidentBaseCount n = {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ crossingsCoincide b}.ncard := by
  classical
  unfold coincidentBaseCount
  have hset : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ crossingsCoincide b} =
      (((Finset.Icc 2 n).filter crossingsCoincide) : Set ℕ) := by
    ext b
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_le_add_cutoff {P Q : ℕ → Prop} (B₀ n : ℕ)
    (himp : ∀ b : ℕ, B₀ ≤ b → P b → Q b) :
    {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ P b}.ncard ≤
      {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ Q b}.ncard + B₀ := by
  classical
  let sP : Finset ℕ := (Finset.Icc 2 n).filter P
  let sQ : Finset ℕ := (Finset.Icc 2 n).filter Q
  let sSmall : Finset ℕ := Finset.range B₀
  have hsub : sP ⊆ sQ ∪ sSmall := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbI, hPb⟩
    by_cases hge : B₀ ≤ b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbI, himp b hge hPb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hcard : sP.card ≤ sQ.card + B₀ := by
    calc sP.card ≤ (sQ ∪ sSmall).card := Finset.card_le_card hsub
      _ ≤ sQ.card + sSmall.card := Finset.card_union_le sQ sSmall
      _ = sQ.card + B₀ := by simp [sSmall]
  have heqP : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ P b} = (sP : Set ℕ) := by
    ext b; simp [sP, Finset.mem_Icc, and_assoc]
  have heqQ : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ Q b} = (sQ : Set ℕ) := by
    ext b; simp [sQ, Finset.mem_Icc, and_assoc]
  rw [heqP, heqQ, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hcard

private lemma ncard_le_add_union_cutoff {P Q R : ℕ → Prop} (B₀ n : ℕ)
    (himp : ∀ b : ℕ, B₀ ≤ b → P b → Q b ∨ R b) :
    {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ P b}.ncard ≤
      {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ Q b}.ncard +
      {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ R b}.ncard + B₀ := by
  classical
  let sP : Finset ℕ := (Finset.Icc 2 n).filter P
  let sQ : Finset ℕ := (Finset.Icc 2 n).filter Q
  let sR : Finset ℕ := (Finset.Icc 2 n).filter R
  let sSmall : Finset ℕ := Finset.range B₀
  have hsub : sP ⊆ (sQ ∪ sR) ∪ sSmall := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbI, hPb⟩
    by_cases hge : B₀ ≤ b
    · rcases himp b hge hPb with hQb | hRb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbI, hQb⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbI, hRb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hcard : sP.card ≤ sQ.card + sR.card + B₀ := by
    calc sP.card ≤ ((sQ ∪ sR) ∪ sSmall).card := Finset.card_le_card hsub
      _ ≤ (sQ ∪ sR).card + sSmall.card := Finset.card_union_le _ _
      _ ≤ (sQ.card + sR.card) + B₀ := by
          have := Finset.card_union_le sQ sR
          simp only [sSmall, Finset.card_range]
          omega
  have heqP : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ P b} = (sP : Set ℕ) := by
    ext b; simp [sP, Finset.mem_Icc, and_assoc]
  have heqQ : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ Q b} = (sQ : Set ℕ) := by
    ext b; simp [sQ, Finset.mem_Icc, and_assoc]
  have heqR : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ R b} = (sR : Set ℕ) := by
    ext b; simp [sR, Finset.mem_Icc, and_assoc]
  rw [heqP, heqQ, heqR, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hcard

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := by
  have h := tendsto_const_nhds (x := c) (f := atTop) |>.div_atTop tendsto_natCast_atTop_atTop
  exact h

/- ### Hypotheses H1, H2, and H3 -/

/-- **Asymptotic natural density of the base-`b` phase window (elementary real analysis).**
For any window offsets `-1/4 <= α < β <= 1`, the set of bases `b` for which `b / log b` falls in
the union of intervals `(d(d - 1) + α d, d(d - 1) + β d)` over integers `d >= 2` has natural
density `(β - α) / 2`. Because each cycle `[d(d - 1), (d + 1)d)` has width `2d` and `x / log x`
has slowly varying derivative `~ 1 / log x`, the interval of width `(β - α)d` captures an
asymptotic fraction `(β - α) / 2` of all bases. -/
def H1 : Prop :=
  ∀ (α β : ℝ), -(1 / 4 : ℝ) ≤ α → α < β → β ≤ 1 →
    Tendsto (fun n : ℕ =>
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧
        (d : ℝ) * ((d : ℝ) - 1) + α * (d : ℝ) < (b : ℝ) / Real.log (b : ℝ) ∧
        (b : ℝ) / Real.log (b : ℝ) < (d : ℝ) * ((d : ℝ) - 1) + β * (d : ℝ)}.ncard : ℝ) / (n : ℝ))
      atTop (nhds ((β - α) / 2))

/-- **Macroscopic Prime Number Theorem localization to the first zero-digit cliff.**
For every margin `δ in (0, 1/8)` there is a cutoff `B₀ >= 2` such that for every base `b >= B₀`:
1. **(Inner window -> clean cliff crossing):** if `b / log b` lies in
   `(d(d - 1) + δ d, d(d - 1) + (1/2 - δ) d)` for some `d >= 2`, then `z_b(k) < pi(k)` on
   `(2, b^d)` and `pi(k) < z_b(k)` for all `k >= b^d + b^(d-1) - 1` (forcing the unique crossing
   zone inside the first zero-digit cliff `[b^d, b^d + b^(d-1) - 1]`).
2. **(Outside outer window -> non-coincidence):** if `b / log b` does not lie in
   `(d(d - 1) - δ d, d(d - 1) + (1/2 + δ) d)` for any `d >= 2`, then `¬ crossingsCoincide b`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ B₀ : ℕ, 2 ≤ B₀ ∧ ∀ b : ℕ, B₀ ≤ b →
    (∀ d : ℕ, 2 ≤ d →
      (d : ℝ) * ((d : ℝ) - 1) + δ * (d : ℝ) < (b : ℝ) / Real.log (b : ℝ) →
      (b : ℝ) / Real.log (b : ℝ) < (d : ℝ) * ((d : ℝ) - 1) + (1 / 2 - δ) * (d : ℝ) →
      (∀ k : ℕ, 2 < k → k < b ^ d → zeroDigitCount b k < Nat.primeCounting k) ∧
      (∀ k : ℕ, b ^ d + b ^ (d - 1) - 1 ≤ k → Nat.primeCounting k < zeroDigitCount b k)) ∧
    ((¬ ∃ d : ℕ, 2 ≤ d ∧
        (d : ℝ) * ((d : ℝ) - 1) - δ * (d : ℝ) < (b : ℝ) / Real.log (b : ℝ) ∧
        (b : ℝ) / Real.log (b : ℝ) < (d : ℝ) * ((d : ℝ) - 1) + (1 / 2 + δ) * (d : ℝ)) →
      ¬ crossingsCoincide b)

/-- **Density-zero prime-tie core (EXACT OPEN ARITHMETIC CORE of OEIS A306526).**
The set of bases `b >= 2` for which the successor `k₀ + 1` of the first crossing
`k₀ = A306521(b)` is prime has natural density `0`. Even strictly inside the clean-cliff phase
window, `k₀ + 1` being prime causes a second tie `pi(k₀ + 1) = z_b(k₀ + 1)` (as occurs at `b = 13`,
`k₀ = 2212`, `2213` prime, and `b = 43`, `k₀ = 3433372`, `3433373` prime) and breaks coincidence. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ ∃ k₀ : ℕ,
      IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k} k₀ ∧
      (k₀ + 1).Prime}.ncard : ℝ) / (n : ℝ))
    atTop (nhds 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306526.main := by
  intro h1 h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨B₀, hB₀2, hB₀⟩ := h2 δ hδ_pos hδ_lt
  let InWin : ℕ → Prop := fun b => ∃ d : ℕ, 2 ≤ d ∧
    (d : ℝ) * ((d : ℝ) - 1) + δ * (d : ℝ) < (b : ℝ) / Real.log (b : ℝ) ∧
    (b : ℝ) / Real.log (b : ℝ) < (d : ℝ) * ((d : ℝ) - 1) + (1 / 2 - δ) * (d : ℝ)
  let OutWin : ℕ → Prop := fun b => ∃ d : ℕ, 2 ≤ d ∧
    (d : ℝ) * ((d : ℝ) - 1) - δ * (d : ℝ) < (b : ℝ) / Real.log (b : ℝ) ∧
    (b : ℝ) / Real.log (b : ℝ) < (d : ℝ) * ((d : ℝ) - 1) + (1 / 2 + δ) * (d : ℝ)
  let PrimeTie : ℕ → Prop := fun b => ∃ k₀ : ℕ,
    IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k} k₀ ∧
    (k₀ + 1).Prime
  have hOut_lim : Tendsto (fun n : ℕ =>
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ OutWin b}.ncard : ℝ) / (n : ℝ))
      atTop (nhds (1 / 4 + δ)) := by
    have h := h1 (-δ) (1 / 2 + δ) (by linarith) (by linarith) (by linarith)
    have hval : (1 / 2 + δ - -δ) / 2 = 1 / 4 + δ := by ring
    rw [hval] at h
    convert h using 3 with n
    congr 2
    ext b
    simp only [Set.mem_ofPred_eq, OutWin]
    constructor
    · rintro ⟨h2b, hbn, d, hd, hlo, hhi⟩
      exact ⟨h2b, hbn, d, hd, by linarith, hhi⟩
    · rintro ⟨h2b, hbn, d, hd, hlo, hhi⟩
      exact ⟨h2b, hbn, d, hd, by linarith, hhi⟩
  have hIn_lim : Tendsto (fun n : ℕ =>
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard : ℝ) / (n : ℝ))
      atTop (nhds (1 / 4 - δ)) := by
    have h := h1 δ (1 / 2 - δ) (by linarith) (by linarith) (by linarith)
    have hval : (1 / 2 - δ - δ) / 2 = 1 / 4 - δ := by ring
    rw [hval] at h
    exact h
  have hB_lim : Tendsto (fun n : ℕ => (B₀ : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_nat (B₀ : ℝ)
  have hUpper_lim : Tendsto (fun n : ℕ =>
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ OutWin b}.ncard : ℝ) / (n : ℝ) + (B₀ : ℝ) / (n : ℝ))
      atTop (nhds (1 / 4 + δ)) := by
    simpa using hOut_lim.add hB_lim
  have hLower_lim : Tendsto (fun n : ℕ =>
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard : ℝ) / (n : ℝ) -
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ PrimeTie b}.ncard : ℝ) / (n : ℝ) -
      (B₀ : ℝ) / (n : ℝ))
      atTop (nhds (1 / 4 - δ)) := by
    simpa using (hIn_lim.sub h3).sub hB_lim
  rw [Metric.tendsto_atTop] at hUpper_lim hLower_lim
  obtain ⟨N₁, hN₁⟩ := hUpper_lim (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hLower_lim (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_nat : coincidentBaseCount n ≤
      {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ OutWin b}.ncard + B₀ := by
    rw [coincidentBaseCount_eq_ncard]
    apply ncard_le_add_cutoff B₀ n
    intro b hb hc
    by_contra hnot
    exact (hB₀ b hb).2 hnot hc
  have hL_nat : {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard ≤
      coincidentBaseCount n + {b : ℕ | 2 ≤ b ∧ b ≤ n ∧ PrimeTie b}.ncard + B₀ := by
    rw [coincidentBaseCount_eq_ncard]
    apply ncard_le_add_union_cutoff B₀ n
    rintro b hb ⟨d, hd, hlo, hhi⟩
    have hcliff := (hB₀ b hb).1 d hd hlo hhi
    obtain ⟨k₀, hk₀_least, hk₀_ge, hk₀_hi, hk₀_eq⟩ :=
      exists_first_crossing_of_cliff (by omega) hd hcliff.1 hcliff.2
    by_cases hp : (k₀ + 1).Prime
    · exact Or.inr ⟨k₀, hk₀_least, hp⟩
    · exact Or.inl (crossingsCoincide_of_cliff_not_prime (by omega) hd hk₀_least hk₀_ge hk₀_hi
        hk₀_eq hcliff.2 hp)
  have hU_real : (coincidentBaseCount n : ℝ) / (n : ℝ) ≤
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ OutWin b}.ncard : ℝ) / (n : ℝ) + (B₀ : ℝ) / (n : ℝ) := by
    have h1' : (coincidentBaseCount n : ℝ) ≤
        ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ OutWin b}.ncard : ℝ) + (B₀ : ℝ) := by
      exact_mod_cast hU_nat
    rw [← add_div]
    exact div_le_div_of_nonneg_right h1' hn_pos.le
  have hL_real : ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard : ℝ) / (n : ℝ) -
      ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ PrimeTie b}.ncard : ℝ) / (n : ℝ) - (B₀ : ℝ) / (n : ℝ) ≤
      (coincidentBaseCount n : ℝ) / (n : ℝ) := by
    have h1' : ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard : ℝ) ≤
        (coincidentBaseCount n : ℝ) +
        ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ PrimeTie b}.ncard : ℝ) + (B₀ : ℝ) := by
      exact_mod_cast hL_nat
    have h2' : ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ InWin b}.ncard : ℝ) -
        ({b : ℕ | 2 ≤ b ∧ b ≤ n ∧ PrimeTie b}.ncard : ℝ) - (B₀ : ℝ) ≤
        (coincidentBaseCount n : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right h2' hn_pos.le
    simpa [sub_div] using hdiv
  have hd1 := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hd2 := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  rw [Real.dist_eq] at hd1 hd2 ⊢
  rw [abs_lt] at hd1 hd2 ⊢
  constructor <;> linarith

end OMA.R_oeis_a306526_R1
