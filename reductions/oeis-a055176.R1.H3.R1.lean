import OMAReductions.R_oeis_a055176_R1

-- Reduction oeis-a055176.R1.H3.R1 of step oeis-a055176.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a055176_R1_H3_R1

open OMA.S_oeis_a055176 Finset

/- The counters are the multiplicities in the list so far. Each active label
is written once in the next segment and reports its own counter once.
A source can report a fixed value at most once.

Let A and B be the larger and smaller of the first two counters, respectively.
The third maximum means the maximum outside those two labels, raised to at
least two to cover the seed. A short-window estimate bounds the population,
and a second use of it reduces the third maximum to a linear range of labels.

Suppose m never appears. If A stays ahead of all other sources except the
second member of the pair, only two sources can report its value. To skip m,
the second report must come exactly m-1 stages after the first. This forces
a block of matches between A and the delayed B. On the remaining stages,
the positive lead is bounded by a telescoping sum of increments.

The stage definition is due to @jsnider3 and the range split to @eltociear.
Public notes by @leendertvang-dot suggested testing isolated reports and
comparing the two smallest labels. Notes by @moopmopper suggested the
timing constraint on a second report and the use of recent sources to
control population growth. The proof below implements the counting argument
and gives a criterion based on two delayed traces.
-/

/- Over k squared stages, the sum of the positive leads grows beyond
arbitrary multiples of k cubed along a subsequence. -/
def H1 : Prop :=
  let A := fun t => max ((stage t).count 1) ((stage t).count 2)
  let E := fun t => max 2 ((Icc 3 (12*(t+1))).sup (fun y => (stage t).count y))
  ∀ C : ℕ, ∃ k ≥ C, C*k^3 < ∑ t ∈ range (k*k), (A t - E t)

/- For each fixed delay, one can choose a block length J+1 so there
are at most J times k starts of matching blocks among the first k squared
stages. The length can depend on the delay. -/
def H2 : Prop :=
  let A := fun t => max ((stage t).count 1) ((stage t).count 2)
  let B := fun t => min ((stage t).count 1) ((stage t).count 2)
  ∀ d : ℕ, 9 ≤ d → ∃ J : ℕ, ∀ k : ℕ,
    ((range (k*k)).filter fun t =>
      ((range (J+1)).filter fun i => B (t+i+d) ≠ A (t+i)) = ∅).card ≤ J*k

theorem first_list {i j : ℕ} (h : i ≤ j) :
    (stage i).eraseDups <+: (stage j).eraseDups := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j hj ih =>
    apply ih.trans
    rw [stage, List.eraseDups_append]
    exact List.prefix_append _ _

/- A stage containing the desired value gives its index. The least sufficiently long stage
has the same entry at that index. -/
private theorem occurs {m t : ℕ} (h : m ∈ stage t) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_eraseDups.mpr h)
  let S := {k : ℕ | i < (stage k).eraseDups.length}
  have ht : t ∈ S := hi
  have hs : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨t,ht⟩
  refine ⟨i+1,by omega,?_⟩
  unfold a
  rw [Nat.add_sub_cancel]
  change (stage (sInf S)).eraseDups.getD i 0 = m
  rw [List.getD_eq_getElem _ _ hs]
  exact ((first_list (Nat.sInf_le ht)).getElem hs).trans he

theorem edge {x t : ℕ} (hx : x ∈ stage t) :
    (stage t).count x ∈ stage (t+1) := by
  rw [stage, List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr hx,by simp⟩)

private theorem distinct (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/- Counter evolution. The last summand counts the sources reporting the value. -/
theorem step_count (t y : ℕ) :
    (stage (t+1)).count y = (stage t).count y + (if y ∈ stage t then 1 else 0) +
      ((stage t).toFinset.filter fun p => (stage t).count p = y).card := by
  let l := stage t
  have he : l.eraseDups.toFinset = l.toFinset := by ext; simp
  rw [stage,List.count_append,nextSegment,List.count_flatMap,
      ← List.sum_toFinset _ (distinct _),he]
  simp only [Function.comp_apply,List.count_cons,List.count_nil,zero_add,
    beq_iff_eq,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id]
  simp [l,add_comm,add_assoc]
  by_cases h : y ∈ stage t
  · have heq : ((stage t).toFinset.filter fun x => x = y) = {y} := by
      ext x; simp; exact fun hxy => hxy.symm ▸ h
    rw [heq,if_pos h,card_singleton]
  · have heq : ((stage t).toFinset.filter fun x => x = y) = ∅ := by
      ext x; simp; exact fun hx he => h (he ▸ hx)
    rw [heq,if_neg h,card_empty]

private theorem step_live {t y : ℕ} (hy : y ∈ stage t) :
    (stage t).count y + 1 ≤ (stage (t+1)).count y := by
  rw [step_count, if_pos hy]
  omega

private theorem still {i j y : ℕ} (h : i ≤ j) (hy : y ∈ stage i) : y ∈ stage j :=
  List.mem_eraseDups.mp ((first_list h).subset (List.mem_eraseDups.mpr hy))

theorem grew {i j y : ℕ} (h : i ≤ j) (hy : y ∈ stage i) :
    (stage i).count y + (j-i) ≤ (stage j).count y := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := step_live (still hj hy)
    omega

private theorem cumulative (u v : ℕ) :
    (stage u).count v = (if v = 2 then 1 else 0) +
      (∑ t ∈ range u, if v ∈ stage t then 1 else 0) +
      ∑ t ∈ range u, ((stage t).toFinset.filter fun y => (stage t).count y = v).card := by
  induction u with
  | zero =>
    by_cases h : v = 2
    · subst v; decide
    simp [stage,h,Ne.symm h]
  | succ u ih =>
    rw [step_count,ih,sum_range_succ,sum_range_succ]
    omega

private theorem unique_time {i j u v : ℕ}
    (hi : u ∈ stage i) (hj : u ∈ stage j)
    (hi' : (stage i).count u = v) (hj' : (stage j).count u = v) : i = j := by
  rcases le_total i j with h|h
  · have := grew h hi; omega
  · have := grew h hj; omega

private theorem visits_once (v x u : ℕ) :
    (∑ t ∈ range u, if x ∈ stage t ∧ (stage t).count x = v then 1 else 0) ≤ 1 := by
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨-,h,h'⟩ := mem_filter.mp hi
  obtain ⟨-,k,k'⟩ := mem_filter.mp hj
  exact unique_time h k h' k'

private theorem by_sources {T : Finset ℕ} {t : ℕ}
    (h : (stage t).toFinset ⊆ T) (v : ℕ) :
    ((stage t).toFinset.filter fun x => (stage t).count x = v).card =
      ∑ x ∈ T, if x ∈ stage t ∧ (stage t).count x = v then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,List.mem_toFinset]
  exact ⟨fun hx => ⟨h (List.mem_toFinset.mpr hx.1),hx⟩,And.right⟩

theorem cost (u v : ℕ) :
    (∑ t ∈ range u, ((stage t).toFinset.filter fun x => (stage t).count x = v).card)
      ≤ (stage u).toFinset.card := by
  let T := (stage u).toFinset
  have hT (t : ℕ) (ht : t ∈ range u) : (stage t).toFinset ⊆ T :=
    fun x hx => List.mem_toFinset.mpr (still (mem_range.mp ht).le (List.mem_toFinset.mp hx))
  calc
    _ = ∑ t ∈ range u, ∑ x ∈ T, if x ∈ stage t ∧ (stage t).count x = v then 1 else 0 :=
      sum_congr rfl (fun t ht => by_sources (hT t ht) v)
    _ ≤ ∑ _x ∈ T, 1 := by
      rw [sum_comm]
      exact sum_le_sum (fun x _ => visits_once v x u)
    _ = _ := by simp [T]
private theorem two_mem (t : ℕ) : 2 ∈ stage t := still (Nat.zero_le t) (by simp [stage])

private theorem horizon_bound {s n : ℕ} (h : s ≤ n) (v : ℕ) :
    (stage s).count v ≤ 1+n+(stage n).toFinset.card := by
  have hsub : (stage s).toFinset ⊆ (stage n).toFinset :=
    fun x hx => List.mem_toFinset.mpr (still h (List.mem_toFinset.mp hx))
  have hcnt := (cost s v).trans (card_le_card hsub)
  have hb : (∑ t ∈ range s, if v ∈ stage t then 1 else 0) ≤ s := by
    rw [sum_boole,Nat.cast_id]
    exact (card_filter_le _ _).trans (card_range _).le
  rw [cumulative]
  split_ifs <;> omega

private theorem summed_lag {L B : ℕ → ℕ} {m n K : ℕ} (h : ∀ t, L t ≤ B (t+m))
    (hc : ∀ i < n+m, B i ≤ K) :
    (∑ i ∈ range n, L i) ≤ (∑ i ∈ range n, B i) + m*K := by
  have h1 : (∑ i ∈ range n, L i) ≤ ∑ i ∈ range n, B (m+i) :=
    sum_le_sum (fun i _ => by simpa only [add_comm m] using h i)
  have h2 : (∑ j ∈ range m, B (n+j)) ≤ m*K := by
    calc
      _ ≤ ∑ _j ∈ range m, K :=
        sum_le_sum (fun j hj => hc _ (Nat.add_lt_add_left (mem_range.mp hj) n))
      _ = _ := by simp
  have he := sum_range_add B m n
  rw [add_comm m n, sum_range_add B n m] at he
  omega

private theorem incl {i j : ℕ} (h : i ≤ j) :
    (stage i).toFinset ⊆ (stage j).toFinset :=
  fun _ hx => List.mem_toFinset.mpr (still h (List.mem_toFinset.mp hx))

/- Each source already present at time l contributes at most one report of a fixed value.
Sum the remaining contributions over a set of high counters. -/
private theorem split_cost {l n : ℕ} (hl : l ≤ n) (v : ℕ) :
    (stage n).count v ≤ 1+n+(stage l).toFinset.card +
      ∑ x ∈ (stage n).toFinset \ (stage l).toFinset,
        ∑ t ∈ range n, if x ∈ stage t ∧ (stage t).count x = v then 1 else 0 := by
  let R := fun x => ∑ t ∈ range n, if x ∈ stage t ∧ (stage t).count x = v then 1 else 0
  have hs : (∑ x ∈ (stage l).toFinset, R x) ≤ (stage l).toFinset.card :=
    (sum_le_sum (s := (stage l).toFinset) (fun x _ => visits_once v x n)).trans (by simp)
  have he : (∑ t ∈ range n, ((stage t).toFinset.filter fun x => (stage t).count x = v).card) =
      (∑ x ∈ (stage n).toFinset \ (stage l).toFinset, R x) +
      ∑ x ∈ (stage l).toFinset, R x := by
    rw [sum_sdiff (incl hl)]
    unfold R
    rw [sum_comm (s := (stage n).toFinset)]
    exact sum_congr rfl (fun t ht => by_sources (incl (mem_range.mp ht).le) v)
  have hb : (∑ t ∈ range n, if v ∈ stage t then 1 else 0) ≤ n := by
    rw [sum_boole,Nat.cast_id]
    exact (card_filter_le _ _).trans (card_range _).le
  rw [cumulative,he]
  unfold R at *
  split_ifs <;> omega

private theorem few_new_reports {l n x : ℕ} (hx : x ∉ (stage l).toFinset)
    (Y : Finset ℕ) :
    (∑ y ∈ Y, ∑ t ∈ range n,
      if x ∈ stage t ∧ (stage t).count x = y then 1 else 0) ≤ n-l := by
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range n, if l ≤ t then 1 else 0 := by
      apply sum_le_sum
      intro t ht
      rw [sum_boole,Nat.cast_id]
      split
      · apply card_le_one.mpr
        intro a ha b hb
        exact (mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2
      · rename_i h
        have hnt : x ∉ stage t := fun he =>
          hx (incl (le_of_not_ge h) (List.mem_toFinset.mpr he))
        simp [hnt]
    _ = n-l := by
      rw [sum_boole,Nat.cast_id]
      have he : ((range n).filter fun t => l ≤ t) = Ico l n := by
        ext t; simp [and_comm]
      rw [he,Nat.card_Ico]

private theorem mass_bound {l n : ℕ} (hl : l ≤ n) (D : ℕ) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, 1+n+(stage l).toFinset.card+D < (stage n).count y) :
    Y.card*D ≤ ((stage n).toFinset \ (stage l).toFinset).card*(n-l) := by
  let X := (stage n).toFinset \ (stage l).toFinset
  let c := fun x y => ∑ t ∈ range n, if x ∈ stage t ∧ (stage t).count x = y then 1 else 0
  have hy (y) (h : y ∈ Y) : D ≤ ∑ x ∈ X, c x y := by
    have h1 := split_cost hl y
    have h2 := hY y h
    unfold X c
    omega
  calc
    _ = ∑ _y ∈ Y, D := by simp
    _ ≤ ∑ y ∈ Y, ∑ x ∈ X, c x y := sum_le_sum hy
    _ ≤ ∑ _x ∈ X, (n-l) := by
      rw [sum_comm]
      exact sum_le_sum (fun x h => few_new_reports (mem_sdiff.mp h).2 Y)
    _ = _ := by simp [X]

private theorem birth {n x : ℕ} (h : x ∈ stage n) (hx : x ≠ 2) :
    ∃ t < n, ∃ y ∈ stage t, (stage t).count y = x := by
  induction n with
  | zero => simp [stage,hx] at h
  | succ n ih =>
    rw [stage,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨t,ht,hy⟩ := ih h
      exact ⟨t,by omega,hy⟩
    obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp h
    have hym := List.mem_eraseDups.mp hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · obtain ⟨t,ht,hz⟩ := ih hym
      exact ⟨t,by omega,hz⟩
    exact ⟨n,by omega,y,hym,rfl⟩

/- High labels can only be reported by a source whose final count is also high. Cover them
by pairs of a recent time and such a source. -/
private theorem front_bound {l n : ℕ} (hl : l ≤ n) (D : ℕ) :
    let J := 1+n+(stage l).toFinset.card+D
    let Y := (stage n).toFinset.filter fun y => J < (stage n).count y
    (stage n).toFinset.card ≤ J+1 + (n-l)*Y.card := by
  intro J Y
  let R := (Ico l n ×ˢ Y).image (fun z => (stage z.1).count z.2)
  have hs : (stage n).toFinset ⊆ range (J+1) ∪ R := by
    intro x hx
    by_cases h : x ≤ J
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have ht : 0 < (stage l).toFinset.card := card_pos.mpr ⟨2,List.mem_toFinset.mpr (two_mem _)⟩
    have hx2 : x ≠ 2 := by unfold J at h; omega
    obtain ⟨t,htn,y,hy,he⟩ := birth (List.mem_toFinset.mp hx) hx2
    have hlt : l ≤ t := by
      by_contra! htl
      have := horizon_bound htl.le y
      unfold J at h
      omega
    have hyY : y ∈ Y := by
      have := grew htn.le hy
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (still htn.le hy),by omega⟩
    exact mem_union_right _ (mem_image.mpr ⟨(t,y),mem_product.mpr ⟨mem_Ico.mpr ⟨hlt,htn⟩,hyY⟩,he⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  have hR : R.card ≤ (Ico l n ×ˢ Y).card := card_image_le
  rw [card_product,Nat.card_Ico] at hR
  omega

/- Choose a threshold that allows at most half the increase to come from above it. -/
theorem window {l n : ℕ} (hl : l ≤ n) :
    (stage n).toFinset.card ≤ (stage l).toFinset.card + 2*(n+2+2*(n-l)^2) := by
  let h := n-l
  by_cases h0 : h = 0
  · have he : l = n := by unfold h at h0; omega
    subst l
    omega
  let D := 2*h^2
  let J := 1+n+(stage l).toFinset.card+D
  let Y := (stage n).toFinset.filter fun y => J < (stage n).count y
  have h1 : (stage n).toFinset.card ≤ J+1+h*Y.card := front_bound hl D
  have h2 := mass_bound hl D Y (fun y hy => (mem_filter.mp hy).2)
  have h3 : 2*(h*Y.card) ≤ ((stage n).toFinset \ (stage l).toFinset).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h0)
    rw [show 2*(h*Y.card)*h = Y.card*D by unfold D; ring]
    exact h2
  have h4 := card_sdiff_add_card_eq_card (incl hl)
  unfold J D h at h1
  unfold h at h3
  omega

theorem square_bound (k : ℕ) :
    (stage (k*k)).toFinset.card ≤ 1+k*(6*k^2+4) := by
  suffices ∀ i ≤ k, (stage (i*k)).toFinset.card ≤ 1+i*(6*k^2+4) from this k le_rfl
  intro i
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    intro hi
    have hlt := ih (by omega)
    have hx : (i+1)*k ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hx ⊢
    have hw := window (Nat.le_add_right (i*k) k)
    rw [Nat.add_sub_cancel_left] at hw
    rw [Nat.succ_mul]
    omega

/- The counter of a new label equals its age plus all reports it has received. -/
theorem age_eq {v b : ℕ} (h0 : v ∉ stage b) (h1 : v ∈ stage (b+1))
    (i : ℕ) :
    (stage (b+1+i)).count v = i +
      ∑ j ∈ range (b+1+i), ((stage j).toFinset.filter fun x => (stage j).count x = v).card := by
  have hv : v ≠ 2 := fun h => h0 (h.symm ▸ two_mem _)
  rw [cumulative,if_neg hv,zero_add]
  congr 1
  rw [sum_boole,Nat.cast_id]
  have he : ((range (b+1+i)).filter fun j => v ∈ stage j) = Ico (b+1) (b+1+i) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨hj,hx⟩
      exact ⟨by by_contra! h; exact h0 (still (by omega) hx),hj⟩
    · exact fun h => ⟨h.2,still h.1 h1⟩
  rw [he,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem delay_rule {m v b : ℕ} (hm : ∀ s, m ∉ stage s) (hp : 0 < m)
    (h0 : v ∉ stage b) (h1 : v ∈ stage (b+1))
    {r : ℕ} (hr : r ≤ m) :
    (∑ j ∈ range (b+1+(m-r)), ((stage j).toFinset.filter fun x =>
      (stage j).count x = v).card) ≠ r := by
  intro h
  have he := age_eq h0 h1 (m-r)
  rw [h,Nat.sub_add_cancel hr] at he
  have hout := edge (List.count_pos_iff.mp (hp.trans_eq he.symm))
  rw [he] at hout
  exact hm _ hout

theorem last_chance {m v b : ℕ} (hm : ∀ s, m ∉ stage s) (hp : 2 ≤ m)
    (h0 : v ∉ stage b) (h1 : v ∈ stage (b+1))
    (h2 : (∑ j ∈ range (b+m), ((stage j).toFinset.filter fun x =>
      (stage j).count x = v).card) ≤ 2) :
    ((stage (b+m-1)).toFinset.filter fun x => (stage (b+m-1)).count x = v).card = 1 := by
  have hn := delay_rule hm (by omega) h0 h1 (show 1 ≤ m by omega)
  have hn' := delay_rule hm (by omega) h0 h1 hp
  let j := b+1+(m-2)
  have hp' : b+1 ≤ j := by unfold j; omega
  have hv := List.count_pos_iff.mpr (still hp' h1)
  have hc : 0 < ∑ i ∈ range j, ((stage i).toFinset.filter fun x =>
      (stage i).count x = v).card := by
    have he : (stage (b+1)).count v = 0 +
        ∑ i ∈ range (b+1), ((stage i).toFinset.filter fun x =>
          (stage i).count x = v).card := age_eq h0 h1 0
    have hs := List.count_pos_iff.mpr h1
    rw [he,zero_add] at hs
    exact hs.trans_le (sum_le_sum_of_subset (range_mono hp'))
  rw [show b+1+(m-1) = j+1 by unfold j; omega,sum_range_succ] at hn
  rw [show b+m = j+1 by unfold j; omega,sum_range_succ] at h2
  rw [show b+m-1 = j by unfold j; omega]
  change (∑ i ∈ range j, ((stage i).toFinset.filter fun x =>
    (stage i).count x = v).card) ≠ 2 at hn'
  omega

private theorem restricted {u v : ℕ} (X : Finset ℕ)
    (hr : ∀ i < u, ∀ x ∈ stage i, (stage i).count x = v → x ∈ X) :
    (∑ i ∈ range u, ((stage i).toFinset.filter fun x => (stage i).count x = v).card)
      ≤ X.card := by
  calc
    _ = ∑ i ∈ range u, ∑ x ∈ X, if x ∈ stage i ∧ (stage i).count x = v then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_boole,Nat.cast_id]
      apply congrArg Finset.card
      ext x
      simp only [mem_filter,List.mem_toFinset]
      exact ⟨fun h => ⟨hr i (mem_range.mp hi) x h.1 h.2,h⟩,And.right⟩
    _ ≤ ∑ _x ∈ X, 1 := by
      rw [sum_comm]
      exact sum_le_sum (fun x _ => visits_once v x u)
    _ = _ := by simp

/- Only the other member of the pair can be responsible for the second report. -/
theorem two_sources {m t z w : ℕ} (hm : ∀ s, m ∉ stage s) (hp : 2 ≤ m)
    (hv2 : 2 < (stage t).count z)
    (h2 : (stage t).count w ≤ (stage t).count z)
    (h3 : ∀ x ∈ stage (t+m), x ≠ z → x ≠ w → (stage (t+m)).count x < (stage t).count z) :
    (stage (t+m-1)).count w = (stage t).count z := by
  let v := (stage t).count z
  have h1 := List.count_pos_iff.mp (Nat.zero_lt_of_lt hv2)
  have hr : ∀ i < t+m, ∀ x ∈ stage i, (stage i).count x = v → x ∈ ({z,w} : Finset ℕ) := by
    intro i hi x hx he
    simp only [mem_insert,mem_singleton]
    by_contra! h
    have hlt := h3 x (still hi.le hx) h.1 h.2
    have hg := grew hi.le hx
    unfold v at he
    omega
  have hn : v ∉ stage t := by
    intro hv
    obtain ⟨i,hi,x,hx,he⟩ := birth hv (by unfold v; omega)
    have hy := hr i (by omega) x hx he
    have hz := grew hi.le hx
    simp only [mem_insert,mem_singleton] at hy
    unfold v at he
    rcases hy with rfl|rfl <;> omega
  have hh := (restricted _ hr).trans (show ({z,w} : Finset ℕ).card ≤ 2 by
    simpa only [card_singleton] using card_insert_le z ({w} : Finset ℕ))
  have hj := last_chance hm hp hn (edge h1) hh
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hj]; exact Nat.zero_lt_succ 0)
  obtain ⟨hxi,hxe⟩ := mem_filter.mp hx
  have hxm := List.mem_toFinset.mp hxi
  have hsel := hr (t+m-1) (by omega) x hxm hxe
  simp only [mem_insert,mem_singleton] at hsel
  rcases hsel with rfl|rfl
  · have := unique_time hxm h1 hxe rfl
    omega
  exact hxe

private theorem count_mono {t u : ℕ} (h : t ≤ u) (w : ℕ) :
    (stage t).count w ≤ (stage u).count w := by
  by_cases hw : w ∈ stage t
  · have := grew h hw; omega
  rw [List.count_eq_zero_of_not_mem hw]
  exact Nat.zero_le _

/- Monotonicity keeps the same orientation throughout an isolated block. -/
theorem pair_run {m t z w K : ℕ} (hm : ∀ s, m ∉ stage s) (hp : 2 ≤ m)
    (hv2 : 2 < (stage t).count z)
    (h2 : (stage t).count w ≤ (stage t).count z)
    (h3 : ∀ x ∈ stage (t+(K+m)), x ≠ z → x ≠ w →
      (stage (t+(K+m))).count x < (stage t).count z) :
    ∀ i ≤ K, (stage (t+i+(m-1))).count w = (stage (t+i)).count z := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.add_zero,← Nat.add_sub_assoc (by omega : 1 ≤ m)]
    apply two_sources hm hp hv2 h2
    intro x hx hne hne'
    have hle : t+m ≤ t+(K+m) := by omega
    exact (count_mono hle x).trans_lt (h3 x (still hle hx) hne hne')
  | succ i ih =>
    intro hi
    have he := ih (by omega)
    have hw : (stage (t+(i+1))).count w ≤ (stage (t+(i+1))).count z := by
      apply (count_mono (by omega : t+(i+1) ≤ t+i+(m-1)) w).trans
      rw [he]
      exact count_mono (by omega) _
    have hz := count_mono (Nat.le_add_right t (i+1)) z
    rw [← Nat.add_sub_assoc (by omega : 1 ≤ m)]
    apply two_sources hm hp (hv2.trans_le hz) hw
    intro x hx hne hne'
    have hle : t+(i+1)+m ≤ t+(K+m) := by omega
    exact (count_mono hle x).trans_lt ((h3 x (still hle hx) hne hne').trans_le hz)

/- For a bounded delay, the sum of positive leads is controlled by a boundary term. -/
private theorem lag_area {A E : ℕ → ℕ} (he : Monotone E)
    (hb : ∀ t, E t ≤ 2+t+(stage t).toFinset.card) {L u : ℕ}
    (h : ∀ i < u, A i ≤ E (i+L)) :
    (∑ i ∈ range u, (A i-E i)) ≤ L*(2+(u+L)+(stage (u+L)).toFinset.card) := by
  have hsub : ∀ t, (if t < u then A t - E t else 0) + E t ≤ E (t+L) := by
    intro t
    have hle := he (Nat.le_add_right t L)
    split
    · rename_i ht
      have := h _ ht
      omega
    omega
  have hs := summed_lag (n := u) hsub
    (fun i hi => (he hi.le).trans (hb (u+L)))
  rw [sum_add_distrib] at hs
  have heq : (∑ i ∈ range u, if i < u then A i - E i else 0) =
      ∑ i ∈ range u, (A i - E i) :=
    sum_congr rfl (fun _ hi => if_pos (mem_range.mp hi))
  rw [heq] at hs
  omega

private theorem other_hi {i j : ℕ} (h : i ≤ j) :
    max 2 ((((stage i).toFinset.erase 1).erase 2).sup (fun y => (stage i).count y)) ≤
    max 2 ((((stage j).toFinset.erase 1).erase 2).sup (fun y => (stage j).count y)) := by
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro x hx
  obtain ⟨hx2,hx⟩ := mem_erase.mp hx
  obtain ⟨hx1,hx⟩ := mem_erase.mp hx
  have hj : x ∈ ((stage j).toFinset.erase 1).erase 2 :=
    mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,incl h hx⟩⟩
  exact (count_mono h x).trans (le_sup (f := fun y => (stage j).count y) hj)

private theorem other_bound (i : ℕ) :
    max 2 ((((stage i).toFinset.erase 1).erase 2).sup (fun y => (stage i).count y)) ≤
      2+i+(stage i).toFinset.card := by
  apply max_le (by omega)
  apply Finset.sup_le
  intro x _
  have := horizon_bound (le_refl i) x
  omega

private theorem over_other {m t K : ℕ} (hm : ∀ s, m ∉ stage s) (hp : 2 ≤ m)
    (hlt : max 2 ((((stage (t+(K+m))).toFinset.erase 1).erase 2).sup
        (fun y => (stage (t+(K+m))).count y)) <
      max ((stage t).count 1) ((stage t).count 2)) :
    (∀ i ≤ K, (stage (t+i+(m-1))).count 2 = (stage (t+i)).count 1) ∨
    (∀ i ≤ K, (stage (t+i+(m-1))).count 1 = (stage (t+i)).count 2) := by
  have hlow (x) (hx : x ∈ stage (t+(K+m))) (hx1 : x ≠ 1) (hx2 : x ≠ 2) :
      (stage (t+(K+m))).count x < max ((stage t).count 1) ((stage t).count 2) := by
    apply lt_of_le_of_lt _ hlt
    apply le_max_of_le_right
    exact le_sup (f := fun y => (stage (t+(K+m))).count y)
      (mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,List.mem_toFinset.mpr hx⟩⟩)
  have hbig := (le_max_left _ _).trans_lt hlt
  rcases le_total ((stage t).count 2) ((stage t).count 1) with h|h
  · rw [max_eq_left h] at hbig
    exact Or.inl (pair_run hm hp hbig h (fun x hx h1 h2 => (hlow x hx h1 h2).trans_le (max_le le_rfl h)))
  rw [max_eq_right h] at hbig
  exact Or.inr (pair_run hm hp hbig h (fun x hx h2 h1 => (hlow x hx h1 h2).trans_le (max_le h le_rfl)))

/- An identity for the second claim. Binary counts come from singleton counts with no new
report, and from newly reported values of multiplicity two. -/
theorem rates (t : ℕ) :
    let S := (stage t).toFinset
    let T := (stage (t+1)).toFinset
    let R := fun x => (S.filter fun p => (stage t).count p = x).card
    let B := S.filter fun x => (stage t).count x = 1
    let H := B.filter fun x => 0 < R x
    let D := (T \ S).filter fun x => R x = 2
    (T.filter fun x => (stage (t+1)).count x = 2).card + H.card = B.card + D.card := by
  intro S T R B H D
  let W := B.filter fun x => ¬0 < R x
  have hsplit : B.card = H.card + W.card := by
    exact (card_filter_add_card_filter_not (s := B) (p := fun x => 0 < R x)).symm
  have hdis : Disjoint W D := by
    apply disjoint_left.mpr
    intro x hw hd
    exact (mem_sdiff.mp (mem_filter.mp hd).1).2 ((mem_filter.mp (mem_filter.mp hw).1).1)
  have hdecomp : (T.filter fun x => (stage (t+1)).count x = 2) = W ∪ D := by
    ext x
    have hc : (stage (t+1)).count x =
        (stage t).count x + (if x ∈ stage t then 1 else 0) + R x := step_count t x
    by_cases h : x ∈ stage t
    · have hs : x ∈ S := List.mem_toFinset.mpr h
      have ht : x ∈ T := List.mem_toFinset.mpr (still (Nat.le_succ t) h)
      have hp := List.count_pos_iff.mpr h
      rw [if_pos h] at hc
      simp only [mem_filter,ht,true_and,mem_union,W,B,D,mem_sdiff,hs,not_true_eq_false,
        and_false,false_and,or_false]
      omega
    have hs : x ∉ S := mt List.mem_toFinset.mp h
    rw [if_neg h,List.count_eq_zero_of_not_mem h,zero_add,zero_add] at hc
    simp [W,B,D,hs,hc]
  rw [hdecomp,card_union_of_disjoint hdis,hsplit]
  omega

private theorem one_mem {t : ℕ} (ht : 0 < t) : 1 ∈ stage t :=
  still (show 1 ≤ t by omega) (by decide)

private theorem velocity {t x : ℕ} (h : x ∈ stage t) :
    (stage (t+1)).count x = (stage t).count x + 1 +
      ((stage t).toFinset.filter fun p => (stage t).count p = x).card := by
  rw [step_count,if_pos h]

private theorem crossing_rates {t d z w : ℕ} (hd : 1 ≤ d)
    (hz : z ∈ stage t) (hw : w ∈ stage t)
    (hzw : (stage t).count w ≤ (stage t).count z)
    (he : min ((stage (t+d)).count z) ((stage (t+d)).count w) =
      max ((stage t).count z) ((stage t).count w))
    (he' : min ((stage (t+1+d)).count z) ((stage (t+1+d)).count w) =
      max ((stage (t+1)).count z) ((stage (t+1)).count w)) :
    ((stage t).toFinset.filter fun p => (stage t).count p = z).card =
      ((stage (t+d)).toFinset.filter fun p => (stage (t+d)).count p = w).card := by
  have h1 := step_live hz
  have h2 := count_mono (show t+1 ≤ t+d by omega) z
  have h3 := count_mono (show t+1 ≤ t+d by omega) w
  have h4 := step_live (t := t+1) (still (Nat.le_succ t) hz)
  have h5 := count_mono (show t+1+1 ≤ t+1+d by omega) z
  have h6 := velocity hz
  have h7 := velocity (still (Nat.le_add_right t d) hw)
  rw [show t+1+d = t+d+1 by omega] at he' h5
  omega

/- Two successive matches force a corresponding equality of the numbers of unary and binary
counts. This gives a local test for matching blocks. -/
theorem adjacent_match {t d : ℕ} (ht : 0 < t) (hd : 1 ≤ d) :
    let A := fun s => max ((stage s).count 1) ((stage s).count 2)
    let B := fun s => min ((stage s).count 1) ((stage s).count 2)
    let U := fun s => ((stage s).toFinset.filter fun p => (stage s).count p = 1).card
    let V := fun s => ((stage s).toFinset.filter fun p => (stage s).count p = 2).card
    B (t+d) = A t → B (t+1+d) = A (t+1) →
      U t = V (t+d) ∨ V t = U (t+d) := by
  intro A B U V he he'
  rcases le_total ((stage t).count 2) ((stage t).count 1) with h|h
  · exact Or.inl (crossing_rates hd (one_mem ht) (two_mem t) h he he')
  unfold A B at he he'
  rw [max_comm,min_comm] at he he'
  exact Or.inr (crossing_rates hd (two_mem t) (one_mem ht) h he he')

/- Only the first two counters can have produced a label larger than the third maximum. Thus
at most two times t such labels are possible. -/
private theorem third_cover (t : ℕ) :
    let E := max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y))
    (stage t).toFinset.card ≤ E+1+2*t := by
  intro E
  let P := ({1,2} : Finset ℕ) ×ˢ range t
  let F := fun z : ℕ × ℕ => (stage z.2).count z.1
  have hs : (stage t).toFinset ⊆ range (E+1) ∪ P.image F := by
    intro x hx
    by_cases h : x ≤ E
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have h2 : 2 ≤ E := le_max_left _ _
    obtain ⟨i,hi,y,hy,hv⟩ := birth (List.mem_toFinset.mp hx) (by omega)
    have ha : y ∈ ({1,2} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]
      by_contra! hb
      have hty := List.mem_toFinset.mpr (still hi.le hy)
      have hye : (stage t).count y ≤ E :=
        le_max_of_le_right (le_sup (f := fun z => (stage t).count z)
          (mem_erase.mpr ⟨hb.2,mem_erase.mpr ⟨hb.1,hty⟩⟩))
      have := count_mono hi.le y
      omega
    exact mem_union_right _ (mem_image.mpr ⟨(y,i),mem_product.mpr ⟨ha,mem_range.mpr hi⟩,hv⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  have hr : (P.image F).card ≤ P.card := card_image_le
  unfold P at hr
  rw [card_product,card_range,show ({1,2} : Finset ℕ).card = 2 by decide] at hr
  exact Nat.add_le_add_left hr _

theorem gap_cap (t : ℕ) :
    let E := max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y))
    max ((stage t).count 1) ((stage t).count 2) - E ≤ 2+3*t := by
  intro E
  have hc : (stage t).toFinset.card ≤ E+1+2*t := third_cover t
  have h1 := horizon_bound (le_refl t) 1
  have h2 := horizon_bound (le_refl t) 2
  omega

/- Allow an exceptional set of starts. Even there the positive lead is at most linear in the
stage number. -/
private theorem except_area {A E : ℕ → ℕ} (he : Monotone E)
    (hb : ∀ t, E t ≤ 2+t+(stage t).toFinset.card)
    (hc : ∀ t, A t - E t ≤ 2+3*t) {L u : ℕ} (W : Finset ℕ)
    (h : ∀ i < u, i ∉ W → A i ≤ E (i+L)) :
    (∑ i ∈ range u, (A i-E i)) ≤ L*(2+(u+L)+(stage (u+L)).toFinset.card) + W.card*(2+3*u) := by
  have ht := lag_area (A := fun i => E (i+L)) he hb (u := u) (L := L) (fun _ _ => le_rfl)
  calc
    _ ≤ ∑ i ∈ range u, (E (i+L) - E i + (if i ∈ W then 2+3*u else 0)) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      split
      · have := hc i; omega
      · rename_i hn
        have := h i hi' hn
        omega
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
      apply Nat.add_le_add ht
      apply Nat.mul_le_mul_right
      apply card_le_card
      exact fun i hi => (mem_filter.mp hi).2

private theorem lag_unique {m r t z w K : ℕ}
    (hm : ∀ s, m ∉ stage s) (hr : ∀ s, r ∉ stage s) (hm2 : 2 ≤ m) (hr2 : 2 ≤ r)
    (hmK : m ≤ K) (hrK : r ≤ K)
    (hv2 : 2 < (stage t).count z)
    (h2 : (stage t).count w ≤ (stage t).count z)
    (h3 : ∀ x ∈ stage (t+K), x ≠ z → x ≠ w → (stage (t+K)).count x < (stage t).count z) :
    m = r := by
  have h (p : ℕ) (hp : ∀ s, p ∉ stage s) (hp2 : 2 ≤ p) (hpK : p ≤ K) :
      (stage (t+p-1)).count w = (stage t).count z := by
    apply two_sources hp hp2 hv2 h2
    intro x hx hxz hxw
    have hl := Nat.add_le_add_left hpK t
    exact (count_mono hl x).trans_lt (h3 x (still hl hx) hxz hxw)
  have hm' := h m hm hm2 hmK
  have hr' := h r hr hr2 hrK
  have he := unique_time (List.count_pos_iff.mp (by omega : 0 < (stage (t+m-1)).count w))
    (List.count_pos_iff.mp (by omega : 0 < (stage (t+r-1)).count w)) hm' hr'
  omega

private theorem single_gap {m r t K : ℕ}
    (hm : ∀ s, m ∉ stage s) (hr : ∀ s, r ∉ stage s) (hm2 : 2 ≤ m) (hr2 : 2 ≤ r)
    (hmK : m ≤ K) (hrK : r ≤ K)
    (hlt : max 2 ((((stage (t+K)).toFinset.erase 1).erase 2).sup
        (fun y => (stage (t+K)).count y)) <
      max ((stage t).count 1) ((stage t).count 2)) : m = r := by
  have hlow (x) (hx : x ∈ stage (t+K)) (hx1 : x ≠ 1) (hx2 : x ≠ 2) :
      (stage (t+K)).count x < max ((stage t).count 1) ((stage t).count 2) := by
    apply lt_of_le_of_lt _ hlt
    apply le_max_of_le_right
    exact le_sup (f := fun y => (stage (t+K)).count y)
      (mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,List.mem_toFinset.mpr hx⟩⟩)
  have hbig := (le_max_left _ _).trans_lt hlt
  rcases le_total ((stage t).count 2) ((stage t).count 1) with h|h
  · rw [max_eq_left h] at hbig
    exact lag_unique hm hr hm2 hr2 hmK hrK hbig h
      (fun x hx h1 h2 => (hlow x hx h1 h2).trans_le (max_le le_rfl h))
  rw [max_eq_right h] at hbig
  exact lag_unique hm hr hm2 hr2 hmK hrK hbig h
    (fun x hx h2 h1 => (hlow x hx h1 h2).trans_le (max_le h le_rfl))

private theorem rare_area {k L : ℕ} (hk : 1 ≤ k) (hl : L ≤ k)
    (A E : ℕ → ℕ) (he : Monotone E)
    (hb : ∀ t, E t ≤ 2+t+(stage t).toFinset.card)
    (hc : ∀ t, A t - E t ≤ 2+3*t) (W : Finset ℕ)
    (h : ∀ i < k*k, i ∉ W → A i ≤ E (i+L)) :
    (∑ i ∈ range (k*k), (A i-E i)) ≤ L*(64*k^3) + W.card*(5*k^2) := by
  have hu : k*k+L ≤ (k+1)*(k+1) := by nlinarith
  have hN := (card_le_card (incl hu)).trans (square_bound (k+1))
  have h12 : k ≤ k^2 := by nlinarith
  have h23 : k^2 ≤ k^3 := by nlinarith
  apply (except_area he hb hc W h).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left L (by nlinarith))
    (Nat.mul_le_mul_left _ (by nlinarith))

private theorem old_bound {s x : ℕ} (h : x ∈ stage s) :
    x ≤ 2+s+(stage s).toFinset.card := by
  by_cases hx : x = 2
  · omega
  obtain ⟨i,hi,y,hy,he⟩ := birth h hx
  have := horizon_bound hi.le y
  omega

private theorem young_bound {s n : ℕ} {J : ℕ}
    (hj : 2+s+(stage s).toFinset.card ≤ J)
    (hh : ((stage n).toFinset.filter fun x => J < (stage n).count x).card ≤ 2*(n-s))
    {v : ℕ} (hv : J < v) :
    (stage n).count v ≤ 3*(n-s) := by
  let H := (stage n).toFinset.filter fun x => J < (stage n).count x
  have hne : v ≠ 2 := by omega
  have hr : ∀ i < n, ∀ x ∈ stage i, (stage i).count x = v → x ∈ H := by
    intro i hi x hx he
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (still hi.le hx),?_⟩
    have := count_mono hi.le x
    omega
  have hR := (restricted H hr).trans hh
  have hN : (∑ i ∈ range n, if v ∈ stage i then 1 else 0) ≤ n-s := by
    rw [sum_boole,Nat.cast_id]
    have hsub : ((range n).filter fun i => v ∈ stage i) ⊆ Ico s n := by
      intro i hi
      obtain ⟨hi,hvi⟩ := mem_filter.mp hi
      refine mem_Ico.mpr ⟨?_,mem_range.mp hi⟩
      by_contra! h
      have := old_bound (still h.le hvi)
      omega
    exact (card_le_card hsub).trans (Nat.card_Ico _ _).le
  rw [cumulative,if_neg hne]
  omega

/- A large increase in population forces a small index for any competing counter. Large
labels are young and have few possible sources of reports. -/
private theorem small_sources {s n : ℕ} (hs : s ≤ n)
    (hd : (stage s).toFinset.card + 10*(n+1) ≤ (stage n).toFinset.card)
    (x : ℕ) (hx : 3*(n-s) < x) :
    (stage n).count x + (2*n+1) < (stage n).toFinset.card := by
  let D := (((stage n).toFinset \ (stage s).toFinset).card+1)/2
  let J := 1+n+(stage s).toFinset.card+D
  let H := (stage n).toFinset.filter fun u => J < (stage n).count u
  have hΔ := card_sdiff_add_card_eq_card (incl hs)
  have hD : 0 < D := by unfold D; omega
  have hH : H.card ≤ 2*(n-s) := by
    have hc := mass_bound hs D H (fun u hu => (mem_filter.mp hu).2)
    apply Nat.le_of_mul_le_mul_right _ hD
    apply hc.trans
    rw [show 2*(n-s)*D = 2*D*(n-s) by ring]
    apply Nat.mul_le_mul_right
    unfold D
    omega
  have hJ : 2+s+(stage s).toFinset.card ≤ J := by unfold J; omega
  have hr : ∀ i < n, ∀ y ∈ stage i, (stage i).count y = x → y ∈ range (J+1) := by
    intro i hi y hy he
    apply mem_range.mpr
    by_contra! h
    have hu := young_bound hJ hH (show J < y by omega)
    have := count_mono hi.le y
    omega
  have hc := restricted _ hr
  rw [card_range] at hc
  have hb : (∑ i ∈ range n, if x ∈ stage i then 1 else 0) ≤ n := by
    rw [sum_boole,Nat.cast_id]
    exact (card_filter_le _ _).trans (card_range _).le
  rw [cumulative]
  unfold J D at hc
  split_ifs <;> omega

private theorem positive (t : ℕ) : ∀ y ∈ stage t, 0 < y := by
  induction t with
  | zero => simp [stage]
  | succ t ih =>
    intro y hy
    rw [stage,List.mem_append] at hy
    rcases hy with h|h
    · exact ih _ h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    have hx' := List.mem_eraseDups.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact ih _ hx'
    exact List.count_pos_iff.mpr hx'

private theorem cutoff {t b : ℕ}
    (hb : ∀ x ∈ stage t, b < x → (stage t).count x + (2*t+1) < (stage t).toFinset.card) :
    max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y)) ≤
    max 2 ((Icc 3 b).sup (fun y => (stage t).count y)) := by
  let S := ((stage t).toFinset.erase 1).erase 2
  let E := max 2 (S.sup (fun y => (stage t).count y))
  let F := max 2 ((Icc 3 b).sup (fun y => (stage t).count y))
  have hE : (stage t).toFinset.card ≤ E+1+2*t := third_cover t
  have h2 : 2 ≤ E := le_max_left _ _
  have h2' : 2 ≤ F := le_max_left _ _
  have he : E ≤ max F (E-1) := by
    apply max_le (le_max_of_le_left h2')
    apply Finset.sup_le
    intro x hx
    obtain ⟨hx2,hx⟩ := mem_erase.mp hx
    obtain ⟨hx1,hx⟩ := mem_erase.mp hx
    have hx' := List.mem_toFinset.mp hx
    have hp := positive t x hx'
    by_cases h : b < x
    · apply le_max_of_le_right
      have := hb x hx' h
      omega
    apply le_max_of_le_left
    apply le_max_of_le_right
    exact le_sup (f := fun y => (stage t).count y) (mem_Icc.mpr ⟨by omega,by omega⟩)
  change E ≤ F
  omega

theorem latest_cut {s t : ℕ} (hs : s ≤ t)
    (hd : (stage s).toFinset.card + 10*(t+1) ≤ (stage t).toFinset.card) :
    max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y)) ≤
    max 2 ((Icc 3 (3*(t-s))).sup (fun y => (stage t).count y)) :=
  cutoff (fun x _ hx => small_sources hs hd x hx)

theorem linear_cut (t : ℕ) :
    max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y)) ≤
    max 2 ((Icc 3 (12*(t+1))).sup (fun y => (stage t).count y)) := by
  apply cutoff
  intro x hx hlarge
  by_cases h : (stage 0).toFinset.card + 10*(t+1) ≤ (stage t).toFinset.card
  · exact small_sources (Nat.zero_le t) h x (by omega)
  have h0 : (stage 0).toFinset.card = 1 := by decide
  have hb := old_bound hx
  omega

set_option maxRecDepth 2500 in
set_option maxHeartbeats 800000 in
private theorem initial_interval : ∀ m ∈ Icc 1 9, m ∈ stage 6 := by decide

private theorem boundary {J k L W : ℕ} (hw : W ≤ J*k) :
    L*(64*k^3) + W*(5*k^2) ≤ (64*L+5*J)*k^3 := by
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (5*k^2) hw) (L*(64*k^3))).trans
  exact le_of_eq (by ring)

private theorem missing_ge_ten {m : ℕ} (hp : 1 ≤ m) (hm : ∀ s, m ∉ stage s) :
    10 ≤ m := by
  by_contra! h
  exact hm 6 (initial_interval m (mem_Icc.mpr ⟨hp,by omega⟩))

private theorem forbid_run {m J k : ℕ} (hp : 2 ≤ m) (hm : ∀ s, m ∉ stage s) :
    let c := fun t x => (stage t).count x
    let A := fun t => max (c t 1) (c t 2)
    let E := fun t => max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => c t y))
    let B := fun t => min (c t 1) (c t 2)
    let W := (range (k*k)).filter fun t =>
      ((range (J+1)).filter fun i => B (t+i+(m-1)) ≠ A (t+i)) = ∅
    ∀ t < k*k, t ∉ W → A t ≤ E (t+(J+m)) := by
  intro c A E B W t ht hn
  by_contra! he
  apply hn
  refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro i him
  obtain ⟨hi,hne⟩ := mem_filter.mp him
  apply hne
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h1 := count_mono (Nat.le_add_right (t+i) (m-1)) 1
  have h2 := count_mono (Nat.le_add_right (t+i) (m-1)) 2
  unfold A B c
  rcases over_other (t := t) (K := J) hm hp he with h|h <;> specialize h i hi' <;> omega

/- The lead estimate alone leaves at most one possible omission. Two distinct missing values
would force the same reading at two different times. -/
theorem at_most_one (h : H1) {m r : ℕ}
    (hp : 1 ≤ m) (hq : 1 ≤ r)
    (hm : ∀ s, m ∉ stage s) (hr : ∀ s, r ∉ stage s) : m = r := by
  let L := max m r
  have hml : m ≤ L := le_max_left _ _
  have hrl : r ≤ L := le_max_right _ _
  have hm2 : 2 ≤ m := le_trans (by decide) (missing_ge_ten hp hm)
  have hr2 : 2 ≤ r := le_trans (by decide) (missing_ge_ten hq hr)
  obtain ⟨k,hk,hbig⟩ := h (64*L)
  have hl : L ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let A := fun t => max ((stage t).count 1) ((stage t).count 2)
  let E := fun t => max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => (stage t).count y))
  by_contra hne
  have hlow : ∀ i < k*k, i ∉ (∅ : Finset ℕ) → A i ≤ E (i+L) := by
    intro i _ _
    by_contra! hi
    exact hne (single_gap (t := i) hm hr hm2 hr2 hml hrl hi)
  have hsmall := rare_area hk1 hl A E (fun _ _ h => other_hi h) other_bound gap_cap ∅ hlow
  have hsum := hsmall.trans (boundary (J := 0) (by simp))
  apply (not_lt_of_ge _) hbig
  apply le_trans _ hsum
  apply sum_le_sum
  intro i _
  exact Nat.sub_le_sub_left (linear_cut i) _

/- A missing m forces a matched block at every start where the third maximum cannot catch
up. The two contributions to the total lead now contradict the first estimate. -/
theorem main : H1 → H2 → OMA.R_oeis_a055176_R1.H3 := by
  intro h1 h2 m hp
  suffices ∃ t, m ∈ stage t by
    obtain ⟨t,ht⟩ := this
    obtain ⟨i,hi,he⟩ := occurs ht
    exact ⟨i,hi,he⟩
  by_contra! hm
  have h10 := missing_ge_ten hp hm
  obtain ⟨J,hJ⟩ := h2 (m-1) (by omega)
  let L := J+m
  obtain ⟨k,hk,hbig⟩ := h1 (64*L+5*J)
  have hl : L ≤ k := by omega
  have hk1 : 1 ≤ k := by unfold L at hl; omega
  let c := fun t x => (stage t).count x
  let A := fun t => max (c t 1) (c t 2)
  let E := fun t => max 2 ((((stage t).toFinset.erase 1).erase 2).sup (fun y => c t y))
  let B := fun t => min (c t 1) (c t 2)
  let W := (range (k*k)).filter fun t =>
    ((range (J+1)).filter fun i => B (t+i+(m-1)) ≠ A (t+i)) = ∅
  have hlow : ∀ i < k*k, i ∉ W → A i ≤ E (i+L) :=
    forbid_run (k := k) (J := J) (by omega : 2 ≤ m) hm
  have hsmall := rare_area hk1 hl A E (fun _ _ h => other_hi h) other_bound gap_cap W hlow
  have hW : W.card ≤ J*k := hJ k
  have hsum := hsmall.trans (boundary hW)
  apply (not_lt_of_ge _) hbig
  apply le_trans _ hsum
  apply sum_le_sum
  intro i _
  exact Nat.sub_le_sub_left (linear_cut i) _

end OMA.R_oeis_a055176_R1_H3_R1
