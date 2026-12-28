import OMAReductions.R_oeis_a085108_R1_H2_R1

/-!
OEIS A085108, binary words of lengths 2 through 300.
Expand the indicator of a word in products of digit signs. Its empty
product contributes the uniform term. The remaining averages split into
single digits and correlations on sets of at least two coordinates.
Both cancellation estimates are left open.
-/

namespace OMA.R_oeis_a085108_R1_H2_R1_H1_R1

open Filter Topology Finset OMA.S_oeis_a085108

/-- Balance of individual binary digits at fixed offsets. -/
def H1 : Prop :=
  let x := fun i => if fracDigit 2 artinConstant i = 0 then (1 : ℝ) else -1
  ∀ r : ℕ, r < 300 → Tendsto (fun N : ℕ => (∑ i ∈ range N, x (i+r)) / N) atTop (𝓝 0)

/-- Cancellation of the higher order sign correlations. -/
def H2 : Prop :=
  let x := fun i => if fracDigit 2 artinConstant i = 0 then (1 : ℝ) else -1
  ∀ k : ℕ, k ≤ 300 → ∀ S : Finset (Fin k), 2 ≤ S.card →
    Tendsto (fun N : ℕ => (∑ i ∈ range N, ∏ t ∈ S, x (i+t.val)) / N) atTop (𝓝 0)

theorem indicator {k : ℕ} (a : ℕ → ℕ) (ha : ∀ i, a i < 2)
    (w : Fin k → Fin 2) (i : ℕ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, ∏ t ∈ S,
      (if w t = 0 then (1 : ℝ) else -1) * (if a (i+t.val) = 0 then 1 else -1)) =
    if ∀ t, a (i+t.val) = (w t).val then (2 : ℝ)^k else 0 := by
  rw [← prod_one_add]
  split
  next h =>
    simp only [h]
    have same (t : Fin k) : 1 + (if w t = 0 then (1 : ℝ) else -1) *
        (if (w t).val = 0 then 1 else -1) = 2 := by
      generalize w t = d
      fin_cases d <;> norm_num
    simp only [same, prod_const, card_univ, Fintype.card_fin]
  next h =>
    push Not at h
    obtain ⟨t, ht⟩ := h
    apply prod_eq_zero (mem_univ t)
    have small := ha (i+t.val)
    split_ifs <;> norm_num <;> omega

theorem word_limit {k : ℕ} (a : ℕ → ℕ) (ha : ∀ i, a i < 2)
    (w : Fin k → Fin 2)
    (cancel : ∀ S : Finset (Fin k), S.Nonempty →
      Tendsto (fun N : ℕ => (∑ i ∈ range N, ∏ t ∈ S,
        (if a (i+t.val) = 0 then (1 : ℝ) else -1)) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (2 : ℝ)^k *
      ((range N).filter fun i => ∀ t, a (i+t.val) = (w t).val).card / N) atTop (𝓝 1) := by
  let f := fun (S : Finset (Fin k)) (N : ℕ) =>
    (∑ i ∈ range N, ∏ t ∈ S,
      (if w t = 0 then (1 : ℝ) else -1) * (if a (i+t.val) = 0 then 1 else -1)) / N
  have limit (S : Finset (Fin k)) :
      Tendsto (f S) atTop (𝓝 (if S = ∅ then 1 else 0)) := by
    rcases eq_empty_or_nonempty S with rfl | h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hn
      simp [f, hn.ne']
    · rw [if_neg h.ne_empty]
      have e := (cancel S h).const_mul (∏ t ∈ S, if w t = 0 then (1 : ℝ) else -1)
      simpa only [f, prod_mul_distrib, ← mul_sum, mul_div_assoc, mul_zero] using e
  have total : Tendsto (fun N => ∑ S ∈ (univ : Finset (Fin k)).powerset, f S N) atTop
      (𝓝 (∑ S ∈ (univ : Finset (Fin k)).powerset, if S = ∅ then (1 : ℝ) else 0)) :=
    tendsto_finsetSum _ (fun S _ => limit S)
  simp only [sum_ite_eq', mem_powerset, empty_subset, ↓reduceIte] at total
  refine total.congr' (Eventually.of_forall fun N => ?_)
  dsimp only [f]
  rw [← sum_div, sum_comm]
  simp_rw [indicator a ha w, ← sum_filter]
  simp [mul_comm]

theorem main : H1 → H2 → OMA.R_oeis_a085108_R1_H2_R1.H1 := by
  intro single higher k bound _ w j
  have small (i : ℕ) : fracDigit 2 artinConstant i < 2 := by
    unfold fracDigit
    have e : ⌊(2 : ℝ) ^ (i + 1) * artinConstant⌋ % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    norm_num
    omega
  have lim := word_limit _ small w (by
    intro S h
    by_cases one : S.card = 1
    · obtain ⟨t, rfl⟩ := card_eq_one.mp one
      simpa only [prod_singleton] using single t.val (by omega)
    · exact higher k bound S (by have := card_pos.mpr h; omega))
  have gap : (j : ℝ) / (j + 1 : ℝ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨N₀, h⟩ := eventually_atTop.1
    ((lim.eventually (lt_mem_nhds gap)).and (eventually_gt_atTop 0))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨gt, pos⟩ := h N hN
  have e := ((div_lt_div_iff₀ (by positivity) (show (0 : ℝ) < N by positivity)).mp gt).le
  rw [mul_comm _ ((j : ℝ) + 1), ← mul_assoc] at e
  exact_mod_cast e

end OMA.R_oeis_a085108_R1_H2_R1_H1_R1
