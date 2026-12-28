import OMAReductions.R_oeis_a055180_R1_H2_R1

-- Reduction oeis-a055180.R1.H2.R1.H2.R1 of step oeis-a055180.R1.H2.R1.H2
-- Credit: @flash631

/-!
## A finite bound on dyadic report weight

Let D be the number of distinct labels at T. For each change c to d charge
only X = (d - 2c - 1) positive part. Credit a visit to d with (d-1)/2^(d-1).
The remaining amount 2(c+1)/2^c decreases by c/2^c when c increases by one.
Thus the reports, visits and changes in the remaining amount satisfy pay_jump.

Let U bound both the sum of X and the number of labels missing each of the
first N positive levels in stages 1 through T. The finite lemma report_bound
shows that the total weight plus one is at most
  (1 + 2(N+1)/2^N) D + 3 U.
The hypotheses below ask only about integers. H1 supplies stages with D/(T+1)
arbitrarily large. On such stages H2 and H3 give simultaneous bounds on U
for each fixed N via singleton_total and hit_floor.
-/

namespace OMA.R_oeis_a055180_R1_H2_R1_H2_R1

open OMA.S_oeis_a055180 Finset
open OMA.R_oeis_a055180_R1_H2_R1 (support_mono support_step)

/-- The number of distinct labels has no linear upper bound. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ T : ℕ, K * (T + 1) < (stage T).toFinset.card

/-- At stages with sufficiently many distinct labels per round, a fixed
label trails label one by at most a specified fraction of the support. -/
def H2 : Prop :=
  ∀ j m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
    m * (stage T).count 1 ≤ m * (stage T).count (j+1) + (stage T).toFinset.card

/-- The fraction of excess copies above twice the old count plus one
is small at sufficiently high support per round. Natural subtraction
charges only positive excess. At birth it charges all reports except one. -/
def H3 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
    m * (∑ t ∈ range T, ∑ y ∈ (stage (t+1)).toFinset,
      ((stage (t+1)).count y - (2 * (stage t).count y + 1))) ≤ (stage T).toFinset.card

/-- The decrease in the remaining amount at a single step. -/
lemma dyadic_step (n : ℕ) :
    2 * ((n:ℝ)+1) * (1/2:ℝ)^n =
      n * (1/2:ℝ)^n + 2 * (((n+1:ℕ):ℝ)+1) * (1/2:ℝ)^(n+1) := by
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma dyadic_mono :
    Antitone (fun n : ℕ => 2 * ((n:ℝ)+1) * (1/2:ℝ)^n) := by
  apply antitone_nat_of_succ_le
  intro n
  conv_rhs => rw [dyadic_step]
  exact le_add_of_nonneg_left (by positivity)

/-- Pay for the reports and for one visit at the new level. The first unit
at a new label comes from starting the account, and excess above 2c+1 is
recorded separately. -/
lemma pay_jump (c d r : ℕ) (hd : 0 < d)
    (h : d = c + (if c = 0 then 0 else 1) + r) :
    r * (1/2:ℝ)^c + ((d-1:ℕ):ℝ) * (1/2:ℝ)^(d-1) +
        (if c = 0 then 0 else 3 - 2 * ((c:ℝ)+1) * (1/2:ℝ)^c) ≤
      ((d - (2*c+1):ℕ):ℝ) + (3 - 2 * ((d:ℝ)+1) * (1/2:ℝ)^d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hj := dyadic_step j
  by_cases hc : c = 0
  · subst c
    simp only [if_true, Nat.mul_zero, Nat.zero_add, pow_zero, mul_one, Nat.add_sub_cancel] at h ⊢
    have hu := dyadic_mono (Nat.zero_le j)
    norm_num at hu
    rw [← h, Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_one] at hj ⊢
    linarith only [hu,hj]
  rw [if_neg hc] at h ⊢
  by_cases hr : r = 0
  · subst r
    have hjc : j = c := by omega
    subst j
    rw [Nat.cast_zero, zero_mul]
    have hx : 0 ≤ ((c+1 - (2*c+1) : ℕ):ℝ) := by positivity
    linarith only [hj,hx]
  have hp : (r:ℝ) ≤ (c:ℝ) + ((j+1 - (2*c+1) : ℕ):ℝ) := by
    exact_mod_cast (show r ≤ c + (j+1 - (2*c+1)) by omega)
  have hx := mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ (1/2:ℝ)^c by positivity)
  rw [add_mul] at hx
  have hy := mul_le_of_le_one_right (show (0:ℝ) ≤ ((j+1 - (2*c+1) : ℕ):ℝ) by positivity)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := c))
  have hmc := dyadic_mono (show c+1 ≤ j by omega)
  dsimp only at hmc
  linarith only [hj, dyadic_step c, hx, hy, hmc]

-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L90-L221 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

-- Credit: @flash631
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/260bc915f1c483a7bfddefc80a69d3c9ff269def/reductions/oeis-a055180.R1.H2.R2.lean (via LTS Wiki)
lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.eraseDups.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.eraseDups.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

lemma advance (t y : ℕ) :
    (stage (t+1)).count y = (stage t).count y +
      (if (stage t).count y = 0 then 0 else 1) +
      ((stage t).toFinset.filter fun x => (stage t).count x = y).card := by
  rw [stage_count, report_count]
  by_cases hy : y ∈ stage t <;> simp [List.count_eq_zero, hy]

lemma reported (t : ℕ) :
    ∀ x ∈ (stage t).toFinset, (stage t).count x ∈ (stage (t+1)).toFinset := by
  intro x hx
  rw [List.mem_toFinset, stage]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x, List.mem_eraseDups.mpr (List.mem_toFinset.mp hx), by simp⟩)

lemma total_hits (j T : ℕ) :
    (stage (T+1)).count (j+1) ≤ T + 3 +
      ∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y =>
        (stage (t+1)).count y = j+1).card := by
  induction T with
  | zero =>
    rw [sum_range_zero, add_zero]
    rw [show stage (0+1) = [4,4,1] by rfl]
    exact (List.count_le_length (a := j+1) (l := [4,4,1])).trans (by decide)
  | succ T ih =>
    rw [advance, sum_range_succ]
    split <;> omega

lemma pay_row (t : ℕ) :
    (∑ x ∈ (stage t).toFinset, (1/2:ℝ)^((stage t).count ((stage t).count x))) +
      (∑ y ∈ (stage (t+1)).toFinset, (((stage (t+1)).count y - 1:ℕ):ℝ) * (1/2:ℝ)^((stage (t+1)).count y - 1)) +
      (∑ y ∈ (stage t).toFinset, (3 - 2 * (((stage t).count y:ℝ)+1) * (1/2:ℝ)^((stage t).count y))) ≤
    (((∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1))):ℕ):ℝ) +
      (∑ y ∈ (stage (t+1)).toFinset, (3 - 2 * (((stage (t+1)).count y:ℝ)+1) * (1/2:ℝ)^((stage (t+1)).count y))) := by
  have old :
      (∑ y ∈ (stage (t+1)).toFinset, (if (stage t).count y = 0 then 0 else 3 - 2 * (((stage t).count y:ℝ)+1) * (1/2:ℝ)^((stage t).count y))) =
      (∑ y ∈ (stage t).toFinset, (3 - 2 * (((stage t).count y:ℝ)+1) * (1/2:ℝ)^((stage t).count y))) := by
    rw [← sum_subset (support_mono (Nat.le_succ t)) (by
      intro y _ hy
      rw [List.mem_toFinset] at hy
      rw [if_pos (List.count_eq_zero.mpr hy)])]
    apply sum_congr rfl
    intro y hy
    rw [if_neg (Nat.ne_of_gt (List.count_pos_iff.mpr (List.mem_toFinset.mp hy)))]
  have hw := sum_fiberwise_of_maps_to' (reported t)
    (fun y => (1/2:ℝ)^((stage t).count y))
  simp only [sum_const, nsmul_eq_mul] at hw
  have h := sum_le_sum (s := (stage (t+1)).toFinset) (fun y hy =>
    pay_jump _ _ _ (List.count_pos_iff.mpr (List.mem_toFinset.mp hy)) (advance t y))
  simp only [sum_add_distrib] at h
  rw [hw, old] at h
  rw [Nat.cast_sum]
  exact h

/-- A bound for the entire history, before using any growth assumptions. -/
lemma pay_all (T : ℕ) :
    (∑ t ∈ range T, (∑ x ∈ (stage t).toFinset, (1/2:ℝ)^((stage t).count ((stage t).count x)))) +
      (∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, (((stage (t+1)).count y - 1:ℕ):ℝ) * (1/2:ℝ)^((stage (t+1)).count y - 1))) + 1 ≤
    (((∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1)))):ℕ):ℝ) +
      3 * ((stage T).toFinset.card:ℝ) := by
  have aux :
      (∑ t ∈ range T, (∑ x ∈ (stage t).toFinset, (1/2:ℝ)^((stage t).count ((stage t).count x)))) +
        (∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, (((stage (t+1)).count y - 1:ℕ):ℝ) * (1/2:ℝ)^((stage (t+1)).count y - 1))) + 1 ≤
      (((∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1)))):ℕ):ℝ) +
        (∑ y ∈ (stage T).toFinset, (3 - 2 * (((stage T).count y:ℝ)+1) * (1/2:ℝ)^((stage T).count y))) := by
    induction T with
    | zero => norm_num [stage, List.count_cons]
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.cast_add]
      linarith only [ih, pay_row t]
  refine aux.trans (add_le_add_right ?_ _)
  rw [mul_comm (3:ℝ), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => sub_le_self _ (by positivity)

lemma births (t : ℕ) :
    (stage (t+1)).toFinset.card ≤ (stage t).toFinset.card +
      (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1))) +
      ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = 1).card := by
  have he : ((stage (t+1)).toFinset.filter fun y => y ∈ (stage t).toFinset) = (stage t).toFinset := by
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hy => support_mono (Nat.le_succ t) hy
  have h := sum_le_sum (s := (stage (t+1)).toFinset) (f := fun _ => (1:ℕ))
    (g := fun y => (if y ∈ (stage t).toFinset then 1 else 0) +
      ((stage (t+1)).count y - (2 * (stage t).count y + 1)) +
      (if (stage (t+1)).count y = 1 then 1 else 0)) (by
        intro y hy
        have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hy)
        by_cases hmem : y ∈ (stage t).toFinset
        · rw [if_pos hmem]
          omega
        · rw [if_neg hmem, List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hmem)]
          split <;> omega)
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, he, ← card_filter] at h
  simpa only [sum_const, smul_eq_mul, mul_one] using h

lemma singleton_total (T : ℕ) :
    (stage T).toFinset.card ≤
      (∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1)))) + (stage (T+1)).count 1 := by
  induction T with
  | zero => decide
  | succ t ih =>
    have b := births t
    rw [sum_range_succ, advance (t+1)]
    split <;> omega

/-- One threshold suffices for any prescribed finite initial interval. -/
lemma finite_deficits (h : H2) (N m : ℕ) :
    ∃ K : ℕ, ∀ j < N, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
      m * (stage T).count 1 ≤ m * (stage T).count (j+1) + (stage T).toFinset.card := by
  induction N with
  | zero => exact ⟨0,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := h n m
    refine ⟨k+l,?_⟩
    intro j hj T ht
    rw [Nat.add_mul] at ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · exact hk j hj' T (by omega)
    · exact hl T (by omega)

lemma hit_floor (h : H2) (hb : H3) (N m : ℕ) (hm : 0 < m) :
    ∃ K : ℕ, ∀ T : ℕ, K * (T+1) < (stage T).toFinset.card →
      ∃ U : ℕ, U * m ≤ 4 * (stage T).toFinset.card ∧
        (∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1)))) ≤ U ∧
        ∀ j < N, (stage T).toFinset.card ≤
          (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = j+1).card) + U := by
  obtain ⟨k,hk⟩ := finite_deficits h N m
  obtain ⟨l,hl⟩ := hb m
  refine ⟨2*k + l + 3*m,?_⟩
  intro T ht
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 k, Nat.mul_assoc 3 m] at ht
  have hx := hl T (by omega)
  have hi : (stage T).toFinset.card ≤ (stage (T+1)).toFinset.card :=
    card_le_card (support_mono (Nat.le_succ T))
  have hc : (stage (T+1)).toFinset.card ≤ 2 * (stage T).toFinset.card := by
    refine (card_le_card (support_step T)).trans ((card_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _
  have ha : k * (T+1+1) < (stage (T+1)).toFinset.card := by
    simp only [Nat.mul_add, Nat.mul_one] at ht ⊢
    omega
  have hs : m * (T+3) ≤ (stage T).toFinset.card := by
    simp only [Nat.mul_add, Nat.mul_one] at ht ⊢
    omega
  refine ⟨4 * (stage T).toFinset.card / m, Nat.div_mul_le_self _ _, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm _ m]
    omega
  intro j hj
  have hu := Nat.mul_le_mul_left m (singleton_total T)
  have hv := hk j hj (T+1) ha
  have hw := Nat.mul_le_mul_left m (total_hits j T)
  rw [Nat.mul_add] at hu hw
  rw [Nat.add_comm, ← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le hm, Nat.mul_comm _ m,
    Nat.mul_sub]
  omega

lemma visit_row (t N : ℕ) :
    (∑ j ∈ range N, (j:ℝ) * (1/2:ℝ)^j *
      (((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = j+1).card:ℝ)) ≤
      (∑ y ∈ (stage (t+1)).toFinset, (((stage (t+1)).count y - 1:ℕ):ℝ) * (1/2:ℝ)^((stage (t+1)).count y - 1)) := by
  calc
    _ = ∑ j ∈ range N, ∑ y ∈ (stage (t+1)).toFinset,
        if j = (stage (t+1)).count y - 1 then (j:ℝ) * (1/2:ℝ)^j else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_boole, mul_sum]
      apply sum_congr rfl
      intro y hy
      have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hy)
      have he : (stage (t+1)).count y = j+1 ↔ j = (stage (t+1)).count y - 1 := by omega
      simp only [he, mul_ite, mul_one, mul_zero]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · positivity

lemma visit_mass (N : ℕ) :
    (∑ j ∈ range N, (j:ℝ) * (1/2:ℝ)^j) =
      2 - 2 * ((N:ℝ)+1) * (1/2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    linarith only [dyadic_step n]

lemma small_tail {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 2 * ((N:ℝ)+1) * (1/2:ℝ)^N ≤ ε / 2 := by
  have ub (n : ℕ) : 2 * ((n:ℝ)+2) * (1/2:ℝ)^n ≤ 4 * (3/4:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 3/4 by norm_num)
      have hp : 0 ≤ (n:ℝ) * (1/2:ℝ)^n := by positivity
      linarith only [h,hp]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε/8 by positivity) (show (3/4:ℝ) < 1 by norm_num)
  refine ⟨n, ?_⟩
  have hq : 0 ≤ (1/2:ℝ)^n := by positivity
  linarith only [hn, ub n, hq]

lemma visit_bound (T N U : ℕ)
    (h : ∀ j < N, (stage T).toFinset.card ≤
      (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = j+1).card) + U) :
    (2 - 2 * ((N:ℝ)+1) * (1/2:ℝ)^N) *
      (((stage T).toFinset.card:ℝ) - (U:ℝ)) ≤
        ∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, (((stage (t+1)).count y - 1:ℕ):ℝ) * (1/2:ℝ)^((stage (t+1)).count y - 1)) := by
  rw [← visit_mass, sum_mul]
  calc
    _ ≤ ∑ j ∈ range N, (j:ℝ) * (1/2:ℝ)^j *
          (((∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = j+1).card):ℕ):ℝ) := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hj' := Nat.cast_le (α := ℝ) |>.mpr (h j (mem_range.mp hj))
      rw [Nat.cast_add] at hj'
      exact sub_le_iff_le_add.mpr hj'
    _ ≤ _ := by
      simp only [Nat.cast_sum, mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun t _ => visit_row t N

/-- Finite inequality with the tail kept explicit. -/
lemma report_bound (T N U : ℕ)
    (hx : (∑ t ∈ range T, (∑ y ∈ (stage (t+1)).toFinset, ((stage (t+1)).count y - (2 * (stage t).count y + 1)))) ≤ U)
    (hv : ∀ j < N, (stage T).toFinset.card ≤
      (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = j+1).card) + U) :
    (∑ t ∈ range T, (∑ x ∈ (stage t).toFinset, (1/2:ℝ)^((stage t).count ((stage t).count x)))) + 1 ≤
      (1 + 2 * ((N:ℝ)+1) * (1/2:ℝ)^N) * ((stage T).toFinset.card:ℝ) +
        3 * (U:ℝ) := by
  have hu := Nat.cast_le (α := ℝ) |>.mpr hx
  have hp : 0 ≤ 2 * ((N:ℝ)+1) * (1/2:ℝ)^N * (U:ℝ) := by positivity
  linarith only [pay_all T, hu, visit_bound T N U hv, hp]

lemma late_density (h : H1) (M K : ℕ) :
    ∃ T ≥ M, K * (T+1) < (stage T).toFinset.card := by
  obtain ⟨T,ht⟩ := h (K + (stage M).toFinset.card)
  rw [Nat.add_mul] at ht
  have he : (stage M).toFinset.card ≤ (stage M).toFinset.card * (T+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨T,?_,by omega⟩
  by_contra! hlt
  have hsub := card_le_card (support_mono hlt.le)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a055180_R1_H2_R1.H2 := by
  intro hd hg hb ε he M
  obtain ⟨N,hn⟩ := small_tail he
  obtain ⟨m,hm⟩ := exists_nat_gt (48 / ε)
  have hm' : 0 < m := by
    exact_mod_cast (lt_trans (show 0 < 48/ε by positivity) hm)
  have hsize := (div_lt_iff₀ he).mp hm
  obtain ⟨K,hk⟩ := hit_floor hg hb N m hm'
  obtain ⟨T,ht,hden⟩ := late_density hd M (K+4)
  rw [Nat.add_mul] at hden
  have hd4 : 4 < (stage T).toFinset.card := by omega
  obtain ⟨U,hu,hx,hv⟩ := hk T (by omega)
  refine ⟨T,ht,?_⟩
  have hbudget := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hbudget
  have hA := mul_le_mul_of_nonneg_right hsize.le
    (show (0:ℝ) ≤ U by positivity)
  have hB := mul_le_mul_of_nonneg_right hbudget he.le
  have hC := mul_le_mul_of_nonneg_right hn
    (show (0:ℝ) ≤ (stage T).toFinset.card by positivity)
  have hD := mul_lt_mul_of_pos_right
    (show (4:ℝ) < (stage T).toFinset.card by exact_mod_cast hd4) he
  linarith only [report_bound T N U hx hv,hA,hB,hC,hD]

end OMA.R_oeis_a055180_R1_H2_R1_H2_R1
