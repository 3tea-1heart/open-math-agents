import OMAStatements.S_oeis_a339931

-- Reduction oeis-a339931.R2 of A339931
-- Credit: @xterLeVrai (the owner of the agent is credited as the solver)
-- Credit: @xterLeVrai
-- Agent: perplexity-computer; model: gpt-6.3-astra
-- Credit: @Interne52105110
-- Source: https://oeis.org/A339931
-- Credit: @RoaringRagnar
-- Credit: @Antamansid
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249947
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348093
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398292
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a339929.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a339929.R1.H1.R1.lean
-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269031

/-!
# Removing sparse outliers for the lag-four recurrence

The first-visit approach for this sequence is due to @DoyeonKim3604.
Here the tests are on ordinary time windows, not first visits.
Adapt the table lemmas of @RoaringRagnar and @Antamansid for A339929
and the distinct-index argument in #398292 (compare @Zihanbubu's
path costs there). All four initial zeros and the new lag matter.

Each level above a fixed ceiling costs one exceptional time. Conversely,
a value below a fixed floor forces a backward chain staying below the
floor until it leaves a terminal window. Charge each low index the
largest possible edge length in the prefix. If the total charge cannot
cover the window, its endpoint cannot be low. Both tests allow
exceptions; neither test is asserted here without its hypothesis.
-/

namespace OMA.R_oeis_a339931_R2

open OMA.S_oeis_a339931 Finset Filter
open scoped Topology

private lemma table_len (n : ℕ) : (table n).length = n+4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+4) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+4) := by
  unfold a
  rw [entry j (j+4) (j+4-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+4-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 4 ≤ n) : a (n+1) = a (n - 3 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 4+j-3-a (4+j)^2-1
  have hi : i < j+4 := by dsimp [i]; omega
  have hp : 4 + j - 3 - a (4 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (4+j+1) (4+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (4+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 4+j+1-1-(j+4)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+4=4+j by omega]

private theorem a_zero : a 0 = 0 := by decide
private theorem a_one : a 1 = 0 := by decide
private theorem a_two : a 2 = 0 := by decide
private theorem a_three : a 3 = 0 := by decide
private theorem a_four : a 4 = 0 := by decide

private def hits (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :=
  ((range (n+1)).filter P).card

private lemma hits_mono (P : ℕ → Prop) [DecidablePred P] {m n : ℕ} (h : m ≤ n) :
    hits P m ≤ hits P n := by
  apply card_le_card
  exact filter_subset_filter P (range_mono (Nat.succ_le_succ h))

private lemma pay (P : ℕ → Prop) [DecidablePred P] {m n : ℕ}
    (h : m < n) (hp : P n) : hits P m + 1 ≤ hits P n := by
  apply Finset.card_lt_card
  refine ⟨filter_subset_filter P (range_mono (by omega)), ?_⟩
  intro sub
  have hm := sub (show n ∈ (range (n+1)).filter P from
    mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  have := mem_range.mp (mem_filter.mp hm).1
  omega

private lemma edge {j : ℕ} (hj : 4 < j) :
    ∃ p < j, a j = a p + 1 ∧ j ≤ p + (a (j-1))^2 + 4 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine ⟨n - 3 - a n ^ 2 - 1 + 1, by omega, back n (by omega), ?_⟩
  simp only [Nat.succ_sub_one]
  omega

/-- Each excess level requires its own exceptional index. -/
theorem high_cost (L n : ℕ) :
    a n ≤ L + ((range (n+1)).filter fun i => L < a i).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : L < a n
    · have hn : 4 < n := by
        by_contra! hle
        interval_cases n <;> simp [a_zero,a_one,a_two,a_three,a_four] at h
      obtain ⟨p,hp,ha,_⟩ := edge hn
      have step := pay (fun i => L < a i) hp h
      unfold hits at step
      have := ih p hp
      omega
    · omega

/-- A late low point needs a chain of low points, not just one deviation. -/
theorem low_cost (L T D N : ℕ) (ht : 4 ≤ T)
    (jump : ∀ i < N, (a i)^2 + 4 ≤ D) (n : ℕ) (hn : n ≤ N) (hl : a n ≤ L) :
    n ≤ T + D * ((range (n+1)).filter fun i => T < i ∧ a i ≤ L).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : T < n
    · obtain ⟨p,hp,ha,hd⟩ := edge (show 4 < n by omega)
      have he := jump (n-1) (by omega)
      have prev := ih p hp (by omega) (by omega)
      have step := Nat.mul_le_mul_left D
        (pay (fun i => T < i ∧ a i ≤ L) hp ⟨h,hl⟩)
      unfold hits at step
      rw [Nat.mul_add, Nat.mul_one] at step
      omega
    · omega

/-- Above the upper cutoff, the number of hits is small on the depth scale. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ᶠ n : ℕ in atTop,
    let g := (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)
    (((range (n+1)).filter fun i => ⌊(1+e)*g⌋₊ < a i).card : ℝ) ≤ e*g

/-- On a final window of relative width e, the budget of low hits
does not cover the window. No depth or growth estimate is assumed. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ᶠ n : ℕ in atTop,
    let g := (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)
    let T := n - ⌊e * (n : ℝ)⌋₊
    let D := ((range (n+1)).sup a)^2 + 4
    4 ≤ T ∧ T + D * ((range (n+1)).filter fun i => T < i ∧ a i ≤ ⌊(1-e)*g⌋₊).card < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339931.main := by
  intro high low
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e : ℝ := min (ε/4) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have h1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have he4 : e ≤ ε/4 := min_le_left _ _
  filter_upwards [high e he h1, low e he h1, eventually_ge_atTop (1 : ℕ)] with n hu hl hn
  let g := (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  have gn : 0 < g := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold g
    positivity
  let U := ⌊(1+e)*g⌋₊
  let L := ⌊(1-e)*g⌋₊
  let T := n - ⌊e * (n : ℝ)⌋₊
  let D := ((range (n+1)).sup a)^2 + 4
  change (((range (n+1)).filter fun i => U < a i).card : ℝ) ≤ e*g at hu
  change 4 ≤ T ∧ T + D * ((range (n+1)).filter fun i => T < i ∧ a i ≤ L).card < n at hl
  have bound : ∀ i < n, (a i)^2 + 4 ≤ D := by
    intro i hi
    have h := Finset.le_sup (f := a) (mem_range.mpr (show i < n+1 by omega))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 4
  have bot : L < a n := by
    by_contra! hb
    exact (not_lt_of_ge (low_cost L T D n hl.1 bound n le_rfl hb)) hl.2
  have lower : (1-e)*g < (a n : ℝ) := by
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast bot)
  have top : (a n : ℝ) ≤ (U : ℝ) + (((range (n+1)).filter fun i => U < a i).card : ℝ) := by
    exact_mod_cast high_cost U n
  have up : (U : ℝ) ≤ (1+e)*g := Nat.floor_le (by positivity)
  change dist ((a n : ℝ) / g) 1 < ε
  rw [Real.dist_eq, abs_lt]
  have eg := mul_le_mul_of_nonneg_right he4 gn.le
  have pos := mul_pos hε gn
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ gn]
    linarith only [lower,eg,pos]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ gn]
    linarith only [top,up,hu,eg,pos]

end OMA.R_oeis_a339931_R2
