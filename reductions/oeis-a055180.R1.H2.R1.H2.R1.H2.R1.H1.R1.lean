import OMAReductions.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a055180.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a055180.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @minimumnz

/-!
# A055180. Counting jumps by collisions of a short prefix of reporters

Source: https://oeis.org/A055180
Source: https://github.com/lefttosolve2/open-math-agents/pull/390422
Credit: @ckpxgfnksd-max for the jump criterion. We use the support
and count lemmas in the parent imports by @thematthewdunlop-cpu,
@istamenkovic and @flash631.

Write c_t(x) for the count of label x and N_t for the size of the
support at time t. A label of count one that jumps above two has been
reported both in the previous round and in the current one, except
possibly for the seed.

The finite theorem lag_overlap_bound applies to jumps over any level
j+2. Set r = d+j. If the jumping label is at most N_(t-r)+12(T+1),
charge it to d earlier vacancies. At each time slice the charged labels
are distinct and at most 12(T+1)+2 slots are available. If it is larger,
both reports must come from labels at most 2r by delayed_cap. Its
value also exceeds c_(t-r)(1). This gives an unconditional error of
(T+d)(12(T+1)+2)/d for d positive, plus intersections of count images.
For j positive one takes the union of the last j+1 images. This part
of the argument applies to the higher levels in the sibling hypothesis.

For j = 0 take T = L^3 and d = L^2. The error is at most 52 L^4.
Two asymptotic questions remain. The first is growth of one single
count, which would also imply unbounded support per round. The second
uses only the count trajectories of labels up to 2 L^2. Neither asks
whether the repeated value itself is old, new or a singleton. Together
they suffice even without using the allowance for double births.
-/

namespace OMA.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a055180
open OMA.R_oeis_a055180_R1_H2_R1 (support_mono support_step count_rise count_growth)
open OMA.R_oeis_a055180_R1_H2_R1_H2_R1 (advance)

/-- The count of one outgrows the four-thirds power along cubes. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ L ≥ B, q * L^4 ≤ (stage (L^3)).count 1

/-- Count common values from two adjacent rounds, using only labels
up to twice the square of L. Keep values above the delayed count
of label one. Neither first appearances nor singleton tests are used. -/
def H2 : Prop :=
  let V (d t : ℕ) := (range (2*d+1)).image (stage t).count
  ∃ C : ℕ, ∀ L : ℕ, 0 < L →
    (∑ t ∈ range (L^3), ((V (L^2) t ∩ V (L^2) (t-1)).filter fun v =>
       (stage (t-L^2)).count 1 < v).card) ≤ C * L^4

private lemma monotone_count {a b : ℕ} (h : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases hx : x ∈ stage a
  · exact (Nat.le_add_right _ _).trans (count_growth hx h)
  · rw [List.count_eq_zero.mpr hx]
    exact Nat.zero_le _

/-- Charges above the base cost of one per round come from distinct
reporters. Each such reporter now has count strictly above the label. -/
lemma reporter_bound (t x : ℕ) :
    (stage t).count x ≤ t+1 +
      ((stage t).toFinset.filter fun y => x < (stage t).count y).card := by
  induction t with
  | zero =>
    have : (stage 0).count x ≤ 1 := by simpa [stage] using List.count_le_length (l := stage 0) (a := x)
    omega
  | succ t ih =>
    let f := (stage t).toFinset.filter fun y => x < (stage t).count y
    let g := (stage t).toFinset.filter fun y => (stage t).count y = x
    have hj : Disjoint f g := by
      apply disjoint_left.mpr
      intro y hy hz
      exact (mem_filter.mp hy).2.ne (mem_filter.mp hz).2.symm
    have sub : f ∪ g ⊆ ((stage (t+1)).toFinset.filter fun y => x < (stage (t+1)).count y) := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨ha,hb⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨support_mono (Nat.le_succ t) ha, hb.trans (count_rise (List.mem_toFinset.mp ha))⟩
      · obtain ⟨ha,hb⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨support_mono (Nat.le_succ t) ha, hb.symm ▸ count_rise (List.mem_toFinset.mp ha)⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint hj] at h
    rw [advance]
    dsimp [f,g] at h
    split <;> omega

private lemma support_cap (t v : ℕ) (hv : v ∈ (stage t).toFinset) :
    v ≤ (stage t).toFinset.card + t + 4 := by
  induction t generalizing v with
  | zero =>
    have : v = 4 := by simpa [stage] using hv
    omega
  | succ t ih =>
    have h := card_le_card (support_mono (by omega : t ≤ t+1))
    rcases mem_union.mp (support_step t hv) with hold|hnew
    · specialize ih v hold
      omega
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hnew
      have hb := (reporter_bound t x).trans (Nat.add_le_add_left (card_filter_le _ _) _)
      omega

lemma vacancies (i T : ℕ) (hi : i ≤ T) :
    (range ((stage i).toFinset.card + 12*(T+1)+1) \ (stage i).toFinset).card ≤ 12*(T+1)+1 := by
  have h : (stage i).toFinset ⊆ range ((stage i).toFinset.card + 12*(T+1)+1) := by
    intro x hx
    exact mem_range.mpr (by have := support_cap i x hx; omega)
  rw [card_sdiff_of_subset h, card_range]
  omega

-- The next bounds adapt our earlier two-generation argument to
-- the present report rule using a fiber count for the window estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8c05aa9e10701d71cc902b691e0c8bddb06c35/reductions/oeis-a055180.R1.H2.R2.H2.R1.lean
-- Credit: @minimumnz, building on the reporter capacity argument of @Deldor14 and @istamenkovic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L26-L36 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L45-L57 (via LTS Wiki)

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
    ∑ x ∈ s, (stage t).count x ≤ (∑ x ∈ s, (stage a).count x) +
      (s.card + ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card)*(t-a) := by
  let f := (stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x
  have aux (n : ℕ) (hn : n ≤ t) (han : a ≤ n) :
      ∑ x ∈ s, (stage n).count x ≤ (∑ x ∈ s, (stage a).count x) + (s.card + f.card)*(n-a) := by
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have prev := ih (by omega)
      have reps : (∑ y ∈ s, ((stage n).toFinset.filter fun x => (stage n).count x = y).card)
          ≤ f.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        apply card_le_card
        intro x hx
        obtain ⟨hm,hsx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨support_mono (by omega : n ≤ t) hm,
          (hs _ hsx).trans (monotone_count (by omega : n ≤ t) x)⟩
      have nouns : (∑ y ∈ s, if (stage n).count y = 0 then 0 else 1) ≤ s.card := by
        rw [card_eq_sum_ones s]
        exact sum_le_sum fun y _ => by split <;> decide
      have e : n+1-a = n-a+1 := by omega
      simp only [advance n, sum_add_distrib, e, Nat.mul_succ]
      omega
  exact aux t le_rfl ha

private lemma fast_bound (t : ℕ) (ht : 0 < t) :
    ((stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x).card ≤ 6 * (t+1) := by
  let f := (stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x
  let s := f.filter fun x => 4*(t+1) ≤ x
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
  have h : 3*s.card ≤ f.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t+1)
    have h1 : s.card * (4*(t+1)) ≤ (s.card + f.card)*t := lo.trans hi
    nlinarith only [h1, Nat.zero_le s.card, Nat.zero_le f.card]
  have cut : f.card ≤ 4*(t+1)+s.card := range_split _ _
  change f.card ≤ _
  omega

private lemma recent_bound {a t : ℕ} (ha : a < t) :
    ((stage t).toFinset.filter fun x => x ∉ (stage a).toFinset ∧
        2*(t-a) < (stage t).count x).card ≤ 10*(t+1) := by
  let f := (stage t).toFinset.filter fun x => 4*(t+1) ≤ (stage t).count x
  let r := (stage t).toFinset.filter fun x => x ∉ (stage a).toFinset ∧ 2*(t-a) < (stage t).count x
  let s := r.filter fun x => 4*(t+1) ≤ x
  have lo : s.card * (2*(t-a)) ≤ ∑ x ∈ s, (stage t).count x := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2.2.le
  have hi := high_window ha.le s (fun x hx => (mem_filter.mp hx).2)
  have z : (∑ x ∈ s, (stage a).count x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h : x ∉ (stage a).toFinset := (mem_filter.mp (mem_filter.mp hx).1).2.1
    exact List.count_eq_zero.mpr (fun h' => h (List.mem_toFinset.mpr h'))
  rw [z, zero_add] at hi
  have h : s.card ≤ f.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t-a)
    have h1 : s.card * (2*(t-a)) ≤ (s.card + f.card)*(t-a) := lo.trans hi
    nlinarith only [h1]
  have cut : r.card ≤ 4*(t+1)+s.card := range_split _ _
  have cap : f.card ≤ 6*(t+1) := fast_bound t (by omega)
  change r.card ≤ _
  omega

/-- When x is large, every reporter of x became active long ago
or is in a recent group with linear cardinality. -/
lemma delayed_cap (t d x : ℕ) (hx : 2*d < x) :
    (stage t).count x ≤ (stage (t-d)).toFinset.card + 12*(t+1) := by
  have hb := reporter_bound t x
  by_cases h : t-d = t
  · rw [h]
    have hf := card_filter_le (stage t).toFinset (fun y => x < (stage t).count y)
    omega
  let r := (stage t).toFinset.filter fun y =>
    y ∉ (stage (t-d)).toFinset ∧ 2*(t-(t-d)) < (stage t).count y
  have hsub : ((stage t).toFinset.filter fun y => x < (stage t).count y) ⊆
      (stage (t-d)).toFinset ∪ r := by
    intro y hy
    obtain ⟨hmem,hyx⟩ := mem_filter.mp hy
    by_cases hma : y ∈ (stage (t-d)).toFinset
    · exact mem_union_left _ hma
    · exact mem_union_right _ (mem_filter.mpr ⟨hmem,hma,by omega⟩)
  have bound := (card_le_card hsub).trans (card_union_le _ _)
  have hr : r.card ≤ 10*(t+1) := recent_bound (by omega : t-d < t)
  omega

/-- Each event at time t can be charged at d different times.
The disjointness condition ensures that within any one time slice
we cannot charge a position more than once. -/
lemma charge_windows (T d M : ℕ) (E W : ℕ → Finset ℕ)
    (hdis : ∀ s t, s ≠ t → Disjoint (E s) (E t))
    (hsub : ∀ t < T, ∀ i ∈ Ico t (t+d), E t ⊆ W i)
    (hw : ∀ i < T+d, (W i).card ≤ M) :
    d * (∑ t ∈ range T, (E t).card) ≤ (T+d)*M := by
  calc
    _ = ∑ t ∈ range T, ∑ i ∈ range (T+d), if i ∈ Ico t (t+d) then (E t).card else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have he : (range (T+d)).filter (fun i => i ∈ Ico t (t+d)) = Ico t (t+d) := by
        ext i
        simp only [mem_filter, mem_range, mem_Ico]
        have := mem_range.mp ht
        omega
      rw [← sum_filter, he, sum_const, Nat.card_Ico, smul_eq_mul]
      simp
    _ ≤ ∑ _i ∈ range (T+d), M := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      let A := (range T).filter (fun t => i ∈ Ico t (t+d))
      have hd : (A : Set ℕ).PairwiseDisjoint E := fun s _ t _ h => hdis s t h
      rw [← card_biUnion hd]
      apply le_trans _ (hw _ (mem_range.mp hi))
      apply card_le_card
      intro x hx
      obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
      obtain ⟨ht',hit⟩ := mem_filter.mp ht
      exact hsub _ (mem_range.mp ht') _ hit hxt
    _ = _ := by simp

/-- Each label can jump over a fixed level at most once. -/
lemma jump_once (j s t v : ℕ)
    (hs : (stage s).count v ≤ j+1) (hs' : j+2 < (stage (s+1)).count v)
    (ht : (stage t).count v ≤ j+1) (ht' : j+2 < (stage (t+1)).count v) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · have := monotone_count (show s+1 ≤ t by omega) v
    omega
  · exact h
  · have := monotone_count (show t+1 ≤ s by omega) v
    omega

/-- Charge every jump over j+2 below the delayed support threshold
to d vacancies. In a slot i, look at the support at i-d-j. A count
of at most j+1 at t excludes the label from that earlier support,
except that the seed needs a reserved slot near time zero. -/
lemma low_jumps (T d j : ℕ) :
    d * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun v =>
      (stage t).count v ∈ Icc 1 (j+1) ∧ j+2 < (stage (t+1)).count v ∧
      v ≤ (stage (t-(d+j))).toFinset.card + 12*(T+1)).card) ≤
      (T+d)*(12*(T+1)+2) := by
  let W := fun i : ℕ => insert 4
    (range ((stage (i-(d+j))).toFinset.card + 12*(T+1)+1) \ (stage (i-(d+j))).toFinset)
  apply charge_windows T d _ _ W
  · intro s t h
    apply disjoint_left.mpr
    intro v hs ht
    obtain ⟨_,a,b,_⟩ := mem_filter.mp hs
    obtain ⟨_,c,e,_⟩ := mem_filter.mp ht
    exact h (jump_once j s t v (mem_Icc.mp a).2 b (mem_Icc.mp c).2 e)
  · intro t _ i hi v hv
    have h := mem_Ico.mp hi
    obtain ⟨_,hc,_,hb⟩ := mem_filter.mp hv
    by_cases hz : v = 4
    · exact mem_insert.mpr (Or.inl hz)
    apply mem_insert.mpr
    right
    apply mem_sdiff.mpr
    constructor
    · have := card_le_card (support_mono (by omega : t-(d+j) ≤ i-(d+j)))
      exact mem_range.mpr (by omega)
    · intro hv'
      by_cases h0 : i-(d+j) = 0
      · exact hz (by simpa [h0,stage] using hv')
      have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hv')
      have := count_growth (List.mem_toFinset.mp hv') (by omega : i-(d+j) ≤ t)
      have := (mem_Icc.mp hc).2
      omega
  · intro i hi
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (vacancies (i-(d+j)) T (by omega)) 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d70b7492612b24b0aa3d46ef55ae514a5f0859/reductions/oeis-a055180.R1.H2.R1.H2.R1.H2.R1.lean#L64-L103 (via LTS Wiki)
-- Credit: @ckpxgfnksd-max for the recent-birth observation in low_mass.
private lemma previous_report (j t v : ℕ) (hv : v ∈ (stage t).toFinset)
    (hn : v ≠ 4) (hc : (stage t).count v ≤ j) :
    ∃ k < j, v ∈ (stage (t-k-1)).toFinset.image (stage (t-k-1)).count := by
  induction t generalizing j with
  | zero =>
    exact (hn (by simpa [stage] using hv)).elim
  | succ t ih =>
    rcases mem_union.mp (support_step t hv) with h|h
    · have rise := count_rise (List.mem_toFinset.mp h)
      obtain ⟨k,hk,hx⟩ := ih (j-1) h (by omega)
      refine ⟨k+1,by omega,?_⟩
      rwa [show t+1-(k+1)-1 = t-k-1 by omega]
    · have := List.count_pos_iff.mpr (List.mem_toFinset.mp hv)
      exact ⟨0,by omega,by simpa using h⟩

private lemma count_cap (t x : ℕ) :
    (stage t).count x ≤ (stage t).toFinset.card + (t+1) := by
  rw [add_comm]
  exact (reporter_bound t x).trans (Nat.add_le_add_left (card_filter_le _ _) _)

private lemma high_report {s t T d v : ℕ} (hs : s ≤ t) (ht : t < T)
    (hv : (stage (t-d)).toFinset.card + 12*(T+1) < v)
    (h : v ∈ (stage s).toFinset.image (stage s).count) :
    v ∈ (range (2*d+1)).image (stage s).count := by
  obtain ⟨x,_,he⟩ := mem_image.mp h
  refine mem_image.mpr ⟨x,mem_range.mpr ?_,he⟩
  by_contra! hx
  have hc := delayed_cap s d x (by omega)
  have := card_le_card (support_mono (by omega : s-d ≤ t-d))
  omega

private lemma row_bound (T d j t : ℕ) (ht : t < T) :
    let V (i : ℕ) := (range (2*(d+j)+1)).image (stage i).count
    let U := (range (j+1)).biUnion fun k => V (t-k-1)
    ((stage (t+1)).toFinset.filter fun v =>
      (stage t).count v ∈ Icc 1 (j+1) ∧ j+2 < (stage (t+1)).count v).card ≤
    ((stage (t+1)).toFinset.filter fun v =>
      (stage t).count v ∈ Icc 1 (j+1) ∧ j+2 < (stage (t+1)).count v ∧
      v ≤ (stage (t-(d+j))).toFinset.card + 12*(T+1)).card +
    ((V t ∩ U).filter fun v => (stage (t-(d+j))).count 1 < v).card := by
  intro V U
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  obtain ⟨hmem,h1,h3⟩ := mem_filter.mp hv
  obtain ⟨hpos,hsmall⟩ := mem_Icc.mp h1
  have hm : v ∈ (stage t).toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp hpos)
  by_cases hl : v ≤ (stage (t-(d+j))).toFinset.card + 12*(T+1)
  · exact mem_union_left _ (mem_filter.mpr ⟨hmem,h1,h3,hl⟩)
  have high := Nat.lt_of_not_ge hl
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨mem_inter.mpr ⟨?_,?_⟩,?_⟩
  · apply high_report le_rfl ht high
    rw [advance, if_neg (by omega : (stage t).count v ≠ 0)] at h3
    have hp : 0 < ((stage t).toFinset.filter fun x => (stage t).count x = v).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,ha,hb⟩
  · obtain ⟨k,hk,hx⟩ := previous_report (j+1) t v hm (by omega) hsmall
    exact mem_biUnion.mpr ⟨k,mem_range.mpr hk,high_report (by omega : t-k-1 ≤ t) ht high hx⟩
  · have := count_cap (t-(d+j)) 1
    omega

/-- Finite localization for every level j+2. The overlap term uses
only trajectories with label at most 2(d+j), irrespective of how
large the support is. The error needs no growth assumptions. -/
lemma lag_overlap_bound (T d j : ℕ) :
    let V (i : ℕ) := (range (2*(d+j)+1)).image (stage i).count
    let U (t : ℕ) := (range (j+1)).biUnion fun k => V (t-k-1)
    d * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun v =>
      (stage t).count v ∈ Icc 1 (j+1) ∧ j+2 < (stage (t+1)).count v).card) ≤
    (T+d)*(12*(T+1)+2) +
    d * (∑ t ∈ range T, ((V t ∩ U t).filter fun v =>
      (stage (t-(d+j))).count 1 < v).card) := by
  intro V U
  have h := sum_le_sum (s := range T) (fun t ht => row_bound T d j t (mem_range.mp ht))
  rw [sum_add_distrib] at h
  have h' := Nat.mul_le_mul_left d h
  rw [mul_add] at h'
  exact h'.trans (Nat.add_le_add_right (low_jumps T d j) _)

/-- A bound for consecutive intersections along cubes controls
the cumulative number of immediate re-hits along those cubes. -/
lemma cube_hits (h : H2) :
    ∃ C : ℕ, ∀ L : ℕ, 0 < L →
      (∑ t ∈ range (L^3), ((stage (t+1)).toFinset.filter fun v =>
        (stage t).count v = 1 ∧ 2 < (stage (t+1)).count v).card) ≤ C * L^4 := by
  obtain ⟨C,hc⟩ := h
  refine ⟨52+C,?_⟩
  intro L hL
  have hp : 0 < L^3 := by positivity
  have h23 : L^2 ≤ L^3 := Nat.pow_le_pow_right hL (by decide)
  have h0 : (L^3+L^2)*(12*(L^3+1)+2) ≤ L^2*(52*L^4) := by
    calc
      _ ≤ (2*L^3)*(26*L^3) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
  have hh := lag_overlap_bound (L^3) (L^2) 0
  simp only [zero_add, add_zero, Icc_self, mem_singleton, range_one,
    singleton_biUnion, Nat.sub_zero] at hh
  refine hh.trans ?_
  rw [add_mul 52 C, mul_add (L^2)]
  exact Nat.add_le_add h0 (Nat.mul_le_mul_left _ (hc L hL))

private lemma between_cubes (T : ℕ) :
    ∃ L : ℕ, L^3 ≤ T ∧ T < (L+1)^3 := by
  have he : ∃ n : ℕ, T < (n+1)^3 :=
    ⟨T,(Nat.lt_succ_self T).trans_le (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  let L := Nat.find he
  refine ⟨L,?_,Nat.find_spec he⟩
  by_cases h : L = 0
  · simp [h]
  · have hl : 1 ≤ L := by omega
    have ha := Nat.find_min he (show L-1 < Nat.find he from (show L-1 < L by omega))
    rw [Nat.sub_add_cancel hl] at ha
    exact le_of_not_gt ha

lemma support_growth (h : H1) (q : ℕ) :
    ∃ B : ℕ, ∀ L ≥ B, q * L^4 ≤ (stage (L^3)).toFinset.card := by
  obtain ⟨B,hB⟩ := h (q+2)
  refine ⟨B+1,?_⟩
  intro L hL
  have hg := (hB L (by omega)).trans (count_cap (L^3) 1)
  have h34 : L^3 ≤ L^4 := Nat.pow_le_pow_right (by omega : 0 < L) (by decide)
  have hp : 0 < L^4 := pow_pos (by omega : 0 < L) 4
  rw [add_mul] at hg
  omega

/-- The growth hypothesis would also imply the earlier unbounded
support-per-round criterion of @flash631, independently of H2. -/
lemma unbounded_support (h : H1) (K : ℕ) :
    ∃ T : ℕ, K*(T+1) < (stage T).toFinset.card := by
  obtain ⟨B,hB⟩ := support_growth h (2*K+1)
  let L := B+1
  have hL : 0 < L := by omega
  have hp : 0 < L^3 := by positivity
  have h34 : L^3 ≤ L^4 := Nat.pow_le_pow_right hL (by decide)
  refine ⟨L^3,lt_of_lt_of_le ?_ (hB L (by omega))⟩
  calc
    _ ≤ K*(2*L^4) := Nat.mul_le_mul_left _ (by omega)
    _ < _ := by nlinarith only [hp,h34]

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m
  obtain ⟨C,hC⟩ := cube_hits h2
  obtain ⟨B,hB⟩ := support_growth h1 (16*m*C)
  refine ⟨(stage ((B+1)^3)).toFinset.card,?_⟩
  intro T hT
  have ht : (B+1)^3 < T := by
    by_contra! h
    have hc := card_le_card (support_mono h)
    have hK := Nat.mul_le_mul_left (stage ((B+1)^3)).toFinset.card (by omega : 1 ≤ T+1)
    rw [mul_one] at hK
    omega
  obtain ⟨L,hlo,hhi⟩ := between_cubes T
  have hb : B < L := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show L+1 ≤ B+1 by omega) 3
    omega
  have hpow : (L+1)^4 ≤ (2*L)^4 := Nat.pow_le_pow_left (by omega) 4
  apply le_trans _ (Nat.le_add_left _ _)
  calc
    _ ≤ m * (∑ t ∈ range ((L+1)^3), ((stage (t+1)).toFinset.filter fun v =>
        (stage t).count v = 1 ∧ 2 < (stage (t+1)).count v).card) :=
      Nat.mul_le_mul_left m (sum_le_sum_of_subset (range_mono hhi.le))
    _ ≤ m*(C*(L+1)^4) := Nat.mul_le_mul_left m (hC (L+1) (by omega))
    _ ≤ m*(C*(2*L)^4) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left C hpow)
    _ = (16*m*C)*L^4 := by ring
    _ ≤ (stage (L^3)).toFinset.card := hB L hb.le
    _ ≤ (stage T).toFinset.card := card_le_card (support_mono hlo)

end OMA.R_oeis_a055180_R1_H2_R1_H2_R1_H2_R1_H1_R1
