import OMAReductions.R_oeis_a055180_R1_H2_R2

-- Reduction oeis-a055180.R1.H2.R2.H2.R1
-- Credit: @minimumnz

/-!
# Localizing the competitors of label two in A055180

Source: https://oeis.org/A055180. The target is the cumulative estimate of
@flash631. Use two generations of reports. A large label can collect a large
count only from many different senders with high counts. Senders whose labels exceed
the earlier maximum label must have appeared recently. Incoming reports
to those above 4(t+1) come from a pool with provably linear size.

For a window of length D ending at t, if the count of two exceeds both the
old maximum label plus one and 4(t+1) by at least 2(t+1), every label ahead of it lies in [1,7D].
This estimate is unconditional. The two open tasks concern record growth
and comparison with only the small labels.
-/

namespace OMA.R_oeis_a055180_R1_H2_R2_H2_R1
open Finset OMA.S_oeis_a055180
open OMA.R_oeis_a055180_R1_H2_R2 (support_mono count_growth count_mono origin)

-- Credit: @flash631, @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R1.H2.R2.lean#L95-L111 (via LTS Wiki)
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
-- Credit: @Deldor14 and @istamenkovic for the reporter capacity and square
-- growth bounds. Adapted to the present namespace and its count lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L26-L36 (via LTS Wiki)
private theorem pairs_count (xs ys : List ℕ) (s : Finset ℕ) (hd : ys.Nodup) :
    ∑ x ∈ s, (ys.flatMap (fun y => [y, xs.count y])).count x =
      ∑ y ∈ ys.toFinset, ((if y ∈ s then 1 else 0) + (if xs.count y ∈ s then 1 else 0)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hy)]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
      beq_iff_eq, sum_add_distrib, ih ht]
    simp [eq_comm, add_comm, add_left_comm, add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L45-L57 (via LTS Wiki)
private theorem round_bound (s : Finset ℕ) (i T : ℕ) (hi : i ≤ T) :
    ∑ x ∈ s, (nextSegment (stage i)).count x ≤
      s.card + ((stage T).toFinset.filter (fun y => y ∈ stage i ∧ (stage i).count y ∈ s)).card := by
  unfold nextSegment
  rw [pairs_count _ _ _ (unique_labels _), sum_add_distrib]
  simp only [sum_boole, Nat.cast_id]
  apply Nat.add_le_add
  · exact card_le_card (fun y hy => (mem_filter.mp hy).2)
  · apply card_le_card
    intro y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    have hm' := List.mem_eraseDups.mp (List.mem_toFinset.mp hm)
    exact mem_filter.mpr ⟨support_mono hi (List.mem_toFinset.mpr hm'),hm',hs⟩

private theorem window {a t : ℕ} (ha : a ≤ t) (s : Finset ℕ) :
    ∑ x ∈ s, (stage t).count x ≤ (∑ x ∈ s, (stage a).count x) + s.card * (t-a) +
      ∑ y ∈ (stage t).toFinset, ((Ico a t).filter fun i => y ∈ stage i ∧ (stage i).count y ∈ s).card := by
  have aux (n : ℕ) (hn : n ≤ t) (han : a ≤ n) :
      ∑ x ∈ s, (stage n).count x ≤ (∑ x ∈ s, (stage a).count x) + s.card * (n-a) +
        ∑ i ∈ Ico a n, ((stage t).toFinset.filter fun y => y ∈ stage i ∧ (stage i).count y ∈ s).card := by
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have prev := ih (by omega)
      have now := round_bound s n t (by omega)
      have e : n + 1 - a = n - a + 1 := by omega
      rw [sum_Ico_succ_top h, e, Nat.mul_succ]
      rw [stage]
      simp only [List.count_append, sum_add_distrib]
      omega
  have h := aux t le_rfl ha
  simp only [card_filter] at h ⊢
  rw [sum_comm (s := Ico a t)] at h
  exact h

private theorem filtered_window {a t : ℕ} (ha : a ≤ t) (s f : Finset ℕ)
    (hf : ∀ y ∈ (stage t).toFinset, ∀ i, a ≤ i → i < t → y ∈ stage i → (stage i).count y ∈ s → y ∈ f) :
    ∑ x ∈ s, (stage t).count x ≤ (∑ x ∈ s, (stage a).count x) + s.card * (t-a) +
      f.card * (t-a) := by
  refine (window ha s).trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ y ∈ (stage t).toFinset, (if y ∈ f then t-a else 0) := by
      apply sum_le_sum
      intro y hy
      split
      · exact le_trans (card_filter_le _ _) (Nat.card_Ico _ _).le
      · rename_i no
        apply Nat.le_of_eq
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hiv,hact,hc⟩ := mem_filter.mp hi
        exact no (hf y hy i (mem_Ico.mp hiv).1 (mem_Ico.mp hiv).2 hact hc)
    _ = ((stage t).toFinset.filter (· ∈ f)).card * (t-a) := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card fun y hy => (mem_filter.mp hy).2)


private lemma range_split (s : Finset ℕ) (m : ℕ) :
    s.card ≤ m + (s.filter fun x => m ≤ x).card := by
  have h : s ⊆ range m ∪ (s.filter fun x => m ≤ x) := by
    intro x hx
    by_cases hl : x < m
    · exact mem_union_left _ (mem_range.mpr hl)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (by simp))

private lemma high_window {a t : ℕ} (ha : a ≤ t)
    (s : Finset ℕ) (hs : ∀ x ∈ s, 4*(t+1) ≤ x) :
    ∑ x ∈ s, (stage t).count x ≤ (∑ x ∈ s, (stage a).count x) + s.card * (t-a) +
      ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card * (t-a) := by
  apply filtered_window ha
  intro y hy i _ hit _ hi
  exact mem_filter.mpr ⟨hy, (hs _ hi).trans (count_mono hit.le y)⟩

private lemma fast_bound (t : ℕ) (ht : 0 < t) :
    ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card ≤ 6 * (t+1) := by
  let s := ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).filter fun x => 4*(t+1) ≤ x
  have lo : s.card * (4*(t+1)) ≤ ∑ x ∈ s, (stage t).count x := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
  have hi := high_window (Nat.zero_le t) s (fun x hx => (mem_filter.mp hx).2)
  have z : (∑ x ∈ s, (stage 0).count x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have high : 4*(t+1) ≤ x := (mem_filter.mp hx).2
    have h4 : x ≠ 4 := by omega
    simp [stage, Ne.symm h4]
  rw [z, Nat.sub_zero, zero_add] at hi
  have h : 3*s.card ≤ ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t+1)
    nlinarith [lo.trans hi]
  have cut : ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card ≤ 4*(t+1)+s.card := range_split _ _
  omega

private lemma R_once (t y : ℕ) (s : Finset ℕ) : ((Ico 0 t).filter fun i => y ∈ stage i ∧ (stage i).count y ∈ s).card ≤ s.card := by
  apply card_le_card_of_injOn (fun i => (stage i).count y)
  · intro i hi
    exact (mem_filter.mp hi).2.2
  · intro i hi j hj he
    have hyi : y ∈ stage i := (mem_filter.mp hi).2.1
    have hyj : y ∈ stage j := (mem_filter.mp hj).2.1
    change (stage i).count y = (stage j).count y at he
    rcases le_total i j with hij | hji
    · have := count_growth hyi hij
      omega
    · have := count_growth hyj hji
      omega

/-- Outside the seed and at most t noun contributions, a count is supported
by different senders. Each of them has meanwhile reached at least x. -/
private lemma senders (t x : ℕ) :
    (stage t).count x ≤ t+1 +
      ((stage t).toFinset.filter fun y => x ≤ (stage t).count y).card := by
  have h := window (Nat.zero_le t) {x}
  have z : (stage 0).count x ≤ 1 := by
    simp [stage,List.count_cons]
    split <;> simp
  rw [sum_singleton,sum_singleton,card_singleton,one_mul,Nat.sub_zero] at h
  have r : (∑ y ∈ (stage t).toFinset,
      ((Ico 0 t).filter fun i => y ∈ stage i ∧ (stage i).count y ∈ ({x} : Finset ℕ)).card) ≤
      ∑ y ∈ (stage t).toFinset, if x ≤ (stage t).count y then 1 else 0 := by
    apply sum_le_sum
    intro y _
    split
    · simpa using R_once t y {x}
    · rename_i hn
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi',_,he⟩ := mem_filter.mp hi
      exact hn ((mem_singleton.mp he).symm.le.trans (count_mono (mem_Ico.mp hi').2.le y))
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at r
  omega

/-- A two-generation inequality valid at every cutoff. -/
theorem pressure {t a x b : ℕ} (ha : a < t) (hb : 4*(t+1) ≤ b)
    (early : ∀ y ∈ stage a, y < b) :
    ((stage t).count x - (b + (t+1))) * (x - (t-a)) ≤ 6*(t+1)*(t-a) := by
  let s := ((stage t).toFinset.filter fun y => x ≤ (stage t).count y).filter fun y => b ≤ y
  have r : (stage t).count x - (b + (t+1)) ≤ s.card := by
    have := senders t x
    have cut : ((stage t).toFinset.filter fun y => x ≤ (stage t).count y).card ≤
        b + s.card := range_split _ _
    omega
  have high := high_window ha.le s (fun y hy => hb.trans (mem_filter.mp hy).2)
  have z : (∑ y ∈ s, (stage a).count y) = 0 := by
    apply sum_eq_zero
    intro y hy
    exact List.count_eq_zero.mpr fun h => (early y h).not_ge (mem_filter.mp hy).2
  rw [z,zero_add] at high
  have low : s.card*x ≤ ∑ y ∈ s, (stage t).count y := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2
  apply (Nat.mul_le_mul_right _ r).trans
  apply le_trans _ (Nat.mul_le_mul_right (t-a) (fast_bound t (by omega)))
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact low.trans high)

/-- A label outside the first seven window lengths has count at most
b + 2(t+1) if b strictly bounds the earlier labels. -/
theorem cutoff {t a x b : ℕ} (ha : a < t) (hb : 4*(t+1) ≤ b)
    (early : ∀ y ∈ stage a, y < b) (far : 7*(t-a) < x) :
    (stage t).count x ≤ b + 2*(t+1) := by
  have h := pressure (x := x) ha hb early
  have le : ((stage t).count x - (b+(t+1))) * (6*(t-a)) ≤ (t+1)*(6*(t-a)) := by
    apply (Nat.mul_le_mul_left _ (show 6*(t-a) ≤ x-(t-a) by omega)).trans
    exact h.trans (by apply le_of_eq; ring)
  have := Nat.le_of_mul_le_mul_right le (by omega)
  omega

/-- Compare the count of two with a threshold determined by earlier labels. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ T : ℕ,
    (∑ t ∈ range T,
      (max (4*(t+1)) (((stage (t - 12*(Nat.sqrt t+1))).toFinset.sup id)+1)
        + 2*(t+1) - (stage t).count 2)) ≤ K * ((stage T).count 1 + T + 1)

/-- Sum only the positive excess among labels in a square root range. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ T : ℕ,
    (∑ t ∈ range T, ((((stage t).toFinset.erase 1).filter fun x =>
      x ≤ 84*(Nat.sqrt t+1)).sup (fun x => (stage t).count x) - (stage t).count 2)) ≤
      K * ((stage T).count 1 + T + 1)

lemma separate (t : ℕ) :
    ((stage t).toFinset.erase 1).sup (fun y => (stage t).count y) ≤
    (stage t).count 2 +
    (max (4*(t+1)) (((stage (t - 12*(Nat.sqrt t+1))).toFinset.sup id)+1)
        + 2*(t+1) - (stage t).count 2) +
    ((((stage t).toFinset.erase 1).filter fun x =>
      x ≤ 84*(Nat.sqrt t+1)).sup (fun x => (stage t).count x) - (stage t).count 2) := by
  apply Finset.sup_le
  intro y hy
  change (stage t).count y ≤ _
  by_cases hs : y ≤ 84*(Nat.sqrt t+1)
  · have le : (stage t).count y ≤ (((stage t).toFinset.erase 1).filter fun x =>
      x ≤ 84*(Nat.sqrt t+1)).sup (fun x => (stage t).count x) :=
      Finset.le_sup (f := (stage t).count) (mem_filter.mpr ⟨hy,hs⟩)
    omega
  by_cases ht : t = 0
  · subst t
    have mem : y ∈ stage 0 := List.mem_toFinset.mp (mem_erase.mp hy).2
    simp [stage] at mem
    omega
  let a := t - 12*(Nat.sqrt t+1)
  let b := max (4*(t+1)) (((stage a).toFinset.sup id)+1)
  have early (z : ℕ) (hz : z ∈ stage a) : z < b :=
    lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (List.mem_toFinset.mpr hz))) (le_max_right _ _)
  have le := cutoff (x := y) (show a < t by unfold a; omega)
    (le_max_left _ _) early (by unfold a; omega)
  unfold b a at le
  omega

/-- The localized excess bound is necessary, even without H1. -/
lemma small_necessary (h : OMA.R_oeis_a055180_R1_H2_R2.H2) : H2 := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,fun T => ?_⟩
  apply Nat.le_of_add_le_add_left (a := ∑ t ∈ range T, (stage t).count 2)
  rw [← sum_add_distrib]
  apply le_trans _ (hK T)
  apply sum_le_sum
  intro t _
  let s := (stage t).toFinset.erase 1
  have b : (stage t).count 2 ≤ s.sup (stage t).count := by
    by_cases hm : 2 ∈ stage t
    · exact Finset.le_sup (f := (stage t).count)
        (mem_erase.mpr ⟨by decide,List.mem_toFinset.mpr hm⟩)
    rw [List.count_eq_zero.mpr hm]
    exact Nat.zero_le _
  have c : (s.filter fun x => x ≤ 84*(Nat.sqrt t+1)).sup (stage t).count ≤
      s.sup (stage t).count := by
    apply Finset.sup_le
    intro x hx
    exact Finset.le_sup (f := (stage t).count) (mem_filter.mp hx).1
  change (stage t).count 2 + ((s.filter fun x => x ≤ 84*(Nat.sqrt t+1)).sup
    (stage t).count - (stage t).count 2) ≤ s.sup (stage t).count
  omega

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1_H2_R2.H2 := by
  rintro ⟨K,h⟩ ⟨L,g⟩
  refine ⟨K+L,fun T => ?_⟩
  have r := sum_le_sum (s := range T) fun t _ => separate t
  rw [sum_add_distrib,sum_add_distrib] at r
  rw [add_mul]
  exact r.trans (by rw [← add_assoc]; exact Nat.add_le_add (Nat.add_le_add_left (h T) _) (g T))

end OMA.R_oeis_a055180_R1_H2_R2_H2_R1
