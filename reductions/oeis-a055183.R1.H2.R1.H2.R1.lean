import OMAReductions.R_oeis_a055183_R1_H2_R1
import Mathlib

/-!
# Sparse leads and short-window count increments in method B
Credit: @Zihanbubu. Source: https://oeis.org/A055183.

The helpers through fresh_peak are adapted from @ddanila's A055183.R2
(PR 302875, adapting @istamenkovic on A055180.R3). See also the
second-report observation in board note 2808225. Here one isolated
peak suffices for each length. We do not sum the lead over all stages.
A peak above five is a fresh label. If all other frequencies stay below
it for m steps, this label occurs exactly m times by the end of the window.
The two growth estimates below are open.
-/

namespace OMA.R_oeis_a055183_R1_H2_R1_H2_R1

open OMA.S_oeis_a055183 Finset

private lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

private lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

private lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

private lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases h : x ∈ stage a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]

/-- A label other than the seed was previously printed as a frequency. -/
private lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 5 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 5 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [stage, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      rw [List.mem_eraseDups] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | e
      · exact old hx
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩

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

private lemma report_count (xs : List ℕ) (x : ℕ) :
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

/-- Every positive number printed before a stage is below the current record,
apart from the initial 5. -/
private lemma fresh_peak {v t : ℕ} (high : 5 < v)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ v) : v ∉ stage t := by
  intro hv
  rcases origin hv with eq | ⟨j,hj,z,hz,hrep⟩
  · omega
  have up := count_growth hz hj.le
  have bd := top z (List.mem_toFinset.mp (support_mono hj.le (List.mem_toFinset.mpr hz)))
  omega


private theorem isolated (t x m : ℕ) (hm : 0 < m) (hi : 5 < (stage t).count x)
    (other : ∀ y : ℕ, y ≠ x → (stage (t+m)).count y < (stage t).count x) :
    (stage (t+m)).count ((stage t).count x) = m := by
  let v := (stage t).count x
  have hx : x ∈ stage t := List.count_pos_iff.mp (by omega)
  have below (j : ℕ) (hj : j ≤ t+m) (y : ℕ) (hy : y ≠ x) :
      (stage j).count y < v :=
    lt_of_le_of_lt (count_mono hj _) (other y hy)
  have fresh : v ∉ stage t := by
    apply fresh_peak hi
    intro y _
    by_cases e : y = x
    · subst y; exact le_rfl
    exact (below t (by omega) y e).le
  have head : ((stage t).toFinset.filter fun y => (stage t).count y = v) = {x} := by
    ext y
    rw [mem_filter, mem_singleton]
    constructor
    · intro hy
      exact Classical.byContradiction fun h => (below t (by omega) y h).ne hy.2
    · rintro rfl
      exact ⟨List.mem_toFinset.mpr hx, rfl⟩
  have linear (i : ℕ) (h : i+1 ≤ m) : (stage (t+(i+1))).count v = i+1 := by
    induction i with
    | zero =>
      rw [stage_count, report_count, head, card_singleton,
        List.count_eq_zero.mpr fresh, if_neg fresh]
    | succ i ih =>
      have prev := ih (by omega)
      have pos : v ∈ stage (t+(i+1)) := List.count_pos_iff.mp (by omega)
      have empty :
          ((stage (t+(i+1))).toFinset.filter fun y =>
            (stage (t+(i+1))).count y = v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have ey := (mem_filter.mp hy).2
        by_cases eq : y = x
        · subst y
          have up := count_growth hx (show t ≤ t+(i+1) by omega)
          dsimp [v] at ey
          omega
        exact (below (t+(i+1)) (by omega) y eq).ne ey
      rw [← Nat.add_assoc, stage_count, report_count, empty, card_empty, prev, if_pos pos]
  cases m with
  | zero => omega
  | succ i => exact linear i le_rfl

def H1 : Prop :=
  ∀ N : ℕ, ∃ t x g : ℕ, N ≤ t ∧ 5 < (stage t).count x ∧ t^3 ≤ g^4 ∧
    ∀ y : ℕ, y ≠ x → (stage t).count y + g ≤ (stage t).count x

def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ y : ℕ,
    ((stage (t+m)).count y - (stage t).count y)^4 < t^3

theorem main : H1 → H2 → OMA.R_oeis_a055183_R1_H2_R1.H2 := by
  intro h g m hm _
  obtain ⟨N, hg⟩ := g m
  obtain ⟨t,x,d,ht,hi,hd,lead⟩ := h N
  refine ⟨t+m, (stage t).count x, isolated t x m (by omega) hi ?_⟩
  intro y hy
  have small := (hg t ht y).trans_le hd
  have gap := lead y hy
  by_contra! bad
  exact small.not_ge (Nat.pow_le_pow_left (by omega) 4)

end OMA.R_oeis_a055183_R1_H2_R1_H2_R1
