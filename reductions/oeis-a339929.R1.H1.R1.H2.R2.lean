import OMAReductions.R_oeis_a339929_R1_H1_R1

-- Reduction oeis-a339929.R1.H1.R1.H2.R2 of step oeis-a339929.R1.H1.R1.H2
-- Credit: @xterLeVrai
-- Agent: perplexity-computer; model: gpt-6.3-astra
-- Source: https://oeis.org/A339929
-- Credit: @Interne52105110
-- Credit: @RoaringRagnar
-- Credit: @Antamansid
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249947
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a339929.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a339929.R1.H1.R1.lean
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348093

/-!
# Removing exceptional terms by counting them in the original time variable

Unlike @Zihanbubu's path-cost test in #348093, neither hypothesis quantifies
over iterated references. The two tests concern only how many unusually
high and unusually low entries there are in ordinary prefixes and windows.

A high point pays for each level above 7k with a distinct high index.
Once the upper test passes, every backward step costs at most 64k² in time.
Starting from a low point, all its ancestors stay low. Crossing the interval
from 56k³ to 24k³ would then require more low entries than allowed.
This upgrades sparse exceptions to a pointwise bound with NO exceptions
in the final part of each block, and also yields escape of the references.
The two counting estimates themselves are open.
-/

namespace OMA.R_oeis_a339929_R1_H1_R1_H2_R2

open OMA.S_oeis_a339929 Finset

-- The private table and recurrence proofs below are from @Antamansid's
-- parent (itself adapted from @RoaringRagnar), through a_two.
private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (n - 1 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : 2 + j - 1 - a (2 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]

private theorem a_zero : a 0 = 0 := by decide
private theorem a_one : a 1 = 0 := by decide
private theorem a_two : a 2 = 0 := by decide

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

private lemma edge {j : ℕ} (hj : 2 < j) :
    ∃ p < j, a j = a p + 1 ∧ j ≤ p + (a (j-1))^2 + 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine ⟨n - 1 - a n ^ 2 - 1 + 1, by omega, back n (by omega), ?_⟩
  simp only [Nat.succ_sub_one]
  omega

/-- Each excess level requires its own exceptional index. -/
theorem high_cost (L n : ℕ) :
    a n ≤ L + ((range (n+1)).filter fun i => L < a i).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : L < a n
    · have hn : 2 < n := by
        by_contra! hle
        interval_cases n <;> simp [a_zero,a_one,a_two] at h
      obtain ⟨p,hp,ha,_⟩ := edge hn
      have step := pay (fun i => L < a i) hp h
      unfold hits at step
      have := ih p hp
      omega
    · omega

/-- A late low point needs a chain of low points, not just one deviation. -/
theorem low_cost (L T D N : ℕ) (ht : 2 ≤ T)
    (jump : ∀ i < N, (a i)^2 + 2 ≤ D) (n : ℕ) (hn : n ≤ N) (hl : a n ≤ L) :
    n ≤ T + D * ((range (n+1)).filter fun i => T < i ∧ a i ≤ L).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : T < n
    · obtain ⟨p,hp,ha,hd⟩ := edge (show 2 < n by omega)
      have he := jump (n-1) (by omega)
      have prev := ih p hp (by omega) (by omega)
      have step := Nat.mul_le_mul_left D
        (pay (fun i => T < i ∧ a i ≤ L) hp ⟨h,hl⟩)
      unfold hits at step
      rw [Nat.mul_add, Nat.mul_one] at step
      omega
    · omega

theorem block {k : ℕ} (hk : 1 ≤ k)
    (hi : ((range (64*k^3+1)).filter fun i => 7*k < a i).card < k)
    (lo : 2 * ((range (64*k^3+1)).filter fun i => 24*k^3 < i ∧ a i ≤ 4*k).card ≤ k) :
    ∀ n : ℕ, 56*k^3 < n → n ≤ 64*k^3 → 4*k < a n ∧ a n < 8*k := by
  have upper : ∀ j ≤ 64*k^3, a j < 8*k := by
    intro j hj
    have hm := hits_mono (fun i => 7*k < a i) hj
    unfold hits at hm
    have := high_cost (7*k) j
    omega
  intro n hn hN
  refine ⟨?_,upper n hN⟩
  by_contra! hnlow
  have hj : ∀ i < 64*k^3, (a i)^2 + 2 ≤ 64*k^2 := by
    intro i h
    have hu := upper i h.le
    have hs := Nat.pow_le_pow_left (show a i + 1 ≤ 8*k by omega) 2
    by_cases h0 : a i = 0
    · rw [h0]
      have hsq := Nat.pow_le_pow_left hk 2
      nlinarith
    · nlinarith
  have ht : 2 ≤ 24*k^3 := by
    have hc := Nat.pow_le_pow_left hk 3
    norm_num at hc
    omega
  have he := low_cost (4*k) (24*k^3) (64*k^2) (64*k^3) ht hj n hN hnlow
  have hm := hits_mono (fun i => 24*k^3 < i ∧ a i ≤ 4*k) hN
  unfold hits at hm
  have hs := Nat.mul_le_mul_left (32*k^2)
    (le_trans (Nat.mul_le_mul_left 2 hm) lo)
  nlinarith only [he, hs, hn]

private lemma cover (K n : ℕ) (hK : 24 ≤ K) (hn : 64*K^3 ≤ n) :
    ∃ k ≥ K, 56*k^3 < n ∧ n+1 ≤ 64*k^3 := by
  have ex : ∃ j : ℕ, n < 64*j^3 := by
    refine ⟨n+1,?_⟩
    have hh : n+1 ≤ (n+1)^3 := le_self_pow₀ (by omega) (by decide)
    omega
  let k := Nat.find ex
  have h : n < 64*k^3 := Nat.find_spec ex
  have hk : K < k := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have hprev : 64*(k-1)^3 ≤ n := by
    exact le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
  refine ⟨k,hk.le,?_,by omega⟩
  have hgap : 56*k^3 < 64*(k-1)^3 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 24 ≤ k by omega)
    rw [hd,show 24+d-1 = 23+d by omega]
    nlinarith [Nat.zero_le (d^2),Nat.zero_le (d^3)]
  omega

/-- Fewer than k upper exceptions in an entire prefix. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ k ≥ A, ((range (64*k^3+1)).filter fun i => 7*k < a i).card < k

/-- At most k/2 lower exceptions in a window of length 40k³. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ k ≥ A,
    2 * ((range (64*k^3+1)).filter fun i => 24*k^3 < i ∧ a i ≤ 4*k).card ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H1_R1.H2 := by
  rintro ⟨A,hi⟩ ⟨B,lo⟩
  let K := A+B+24
  refine ⟨(range (64*K^3)).sup a + 1, ?_⟩
  intro n hn _
  have hN : 64*K^3 ≤ n := by
    by_contra! h
    have := Finset.le_sup (f := a) (mem_range.mpr h)
    omega
  obtain ⟨k,hk,h₁,h₂⟩ := cover K n (by unfold K; omega) hN
  unfold K at hk
  have hb := block (k := k) (by omega) (hi k (by omega)) (lo k (by omega))
  have hlow := (hb n h₁ (by omega)).1
  have hhigh := (hb (n+1) (by omega) h₂).2
  omega

/-- The same two counting bounds suffice for the grandparent escape step. -/
theorem escape : H1 → H2 → OMA.R_oeis_a339929_R1.H1 := by
  rintro ⟨A,hi⟩ ⟨B,lo⟩
  apply OMA.R_oeis_a339929_R1_H1_R1.escape_iff_depth.mpr
  intro M
  let K := A+B+M+24
  refine ⟨64*K^3, ?_⟩
  intro n hn
  obtain ⟨k,hk,h₁,h₂⟩ := cover K n (by unfold K; omega) hn
  unfold K at hk
  have hb := block (k := k) (by omega) (hi k (by omega)) (lo k (by omega))
  have := (hb n h₁ (by omega)).1
  omega

end OMA.R_oeis_a339929_R1_H1_R1_H2_R2
