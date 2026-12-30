import OMAStatements.S_oeis_a398149

/-!
# Two ordered vacancy schedules for OEIS A398149

Reduction by @bjquinn. Scott R. Shannon's problem, formalized by Sudharsan
Rajendiran. Background on the obstruction to counting blockers alone is in
the A398149 notes by Qi Wang (#1022222), @wzwzwz9394 (#2399405) and
@perturbedmuffin (#2901959). No earlier reduction is assumed.

Look at the n old rows of an odd square, in order from top to bottom.
X and Z are their sums at lengths n² and (n+1)(n+2). Each row receives
one term on the right and one on the left, in opposite orders. Its middle
sum Y must avoid the original columns, the final columns except the new
left one, the final bottom row, and the two endpoint sums of every later
old row. These exclusions can only shrink as we go down the list.

Run two separate placements using those exclusions and no middle sums.
Starting from X, take the first unused integer strictly above each X i.
Starting from Z, take the first unused integer strictly below each Z i.
Each placement has its own used set. The frame check called audit records
the necessary incidence and indexing facts about the actual spiral.
It is independent of the displacement m and of both placements.

H1 asks for every displacement m ≥ 2 to be predicted at a coincidence of
these placements. Agreement alone can give a wrong prediction. For example,
at r = 16 and i = 17 the endpoints are 93 and 112. Both placements give
109 and the actual middle sum is 108. H2 bounds the aggregate discrepancy
of preceding ranks at coincidences predicting m. It allows zero coincidences
and ranks that differ by more than one. Both estimates remain open.

The key fact proved here is prefix dominance even with changing exclusions.
The two resulting order bounds turn a discrepancy below one at a coincidence
into an exact labelled entry. An averaged estimate therefore suffices.
-/

namespace OMA.R_oeis_a398149_R2
open Finset OMA.S_oeis_a398149
open scoped Classical

theorem below_step {f : ℕ → ℤ} {i : ℕ} (new : f i ∉ (range i).image f) (t : ℤ) :
    (((range (i+1)).image f).filter (· ≤ t)).card =
      (((range i).image f).filter (· ≤ t)).card + if f i ≤ t then 1 else 0 := by
  rw [range_add_one,image_insert,filter_insert]
  split_ifs <;> simp_all

theorem below_split (f : ℕ → ℤ) (i : ℕ) (t u : ℤ) (h : u ≤ t) :
    (((range i).image f).filter (· ≤ u)).card +
      (((range i).image f).filter (fun v => u < v ∧ v ≤ t)).card =
      (((range i).image f).filter (· ≤ t)).card := by
  have e := card_filter_add_card_filter_not (s := ((range i).image f).filter (· ≤ t)) (fun v => v ≤ u)
  rw [filter_filter,filter_filter] at e
  have eq : (((range i).image f).filter (fun v => v ≤ t ∧ v ≤ u)) = (((range i).image f).filter (· ≤ u)) := by
    ext v
    simp only [mem_filter]
    exact and_congr_right (fun _ => ⟨And.right, fun hv => ⟨le_trans hv h,hv⟩⟩)
  rw [eq] at e
  simpa [not_le,and_comm] using e

/-- A release can add available positions. It cannot take any earlier feasible
    position away. If the least available move overshoots t but the other
    move does not, all the latter placement's old and new values in (x i,t]
    already occur in the former placement. Compare counts also at x i. -/
theorem dominance {n : ℕ} {A : ℕ → ℤ → Prop} {x y g : ℕ → ℤ}
    (released : ∀ j i, j < i → i < n → ∀ t, A j t → A i t)
    (hy : (∀ i < n, x i < y i ∧ A i (y i) ∧ y i ∉ (range i).image y))
    (hg : ((∀ i < n, x i < g i ∧ A i (g i) ∧ g i ∉ (range i).image g) ∧
      ∀ i < n, ∀ t, x i < t → A i t → t ∉ (range i).image g → g i ≤ t)) :
    ∀ i ≤ n, ∀ t, (((range i).image y).filter (· ≤ t)).card ≤
      (((range i).image g).filter (· ≤ t)).card := by
  intro i
  induction i with
  | zero => intro hi t; simp
  | succ i ih =>
    intro hi t
    obtain ⟨hyx,hya,hyp⟩ := hy i hi
    obtain ⟨_,_,hgp⟩ := hg.1 i hi
    rw [below_step hyp,below_step hgp]
    have het := ih (by omega) t
    by_cases hyi : y i ≤ t
    · by_cases hgi : g i ≤ t
      · simp only [if_pos hyi,if_pos hgi]; omega
      have hh : insert (y i) (((range i).image y).filter (fun v => x i < v ∧ v ≤ t)) ⊆
          ((range i).image g).filter (fun v => x i < v ∧ v ≤ t) := by
        intro v hv
        obtain ⟨hvx,hvt,hva⟩ : x i < v ∧ v ≤ t ∧ A i v := by
          rcases mem_insert.mp hv with h|h
          · subst v
            exact ⟨hyx,hyi,hya⟩
          obtain ⟨mem,hlo,hhi⟩ := mem_filter.mp h
          obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
          have hj' := mem_range.mp hj
          exact ⟨hlo,hhi,released j i hj' hi _ (hy j (by omega)).2.1⟩
        refine mem_filter.mpr ⟨?_,hvx,hvt⟩
        by_contra h
        exact hgi (le_trans (hg.2 i hi v hvx hva h) hvt)
      have hc := card_le_card hh
      rw [card_insert_of_notMem (fun h => hyp (mem_filter.mp h).1)] at hc
      have he := ih (by omega) (x i)
      have sy := below_split y i t (x i) (by omega)
      have sg := below_split g i t (x i) (by omega)
      simp only [if_pos hyi,if_neg hgi]
      omega
    · simp only [if_neg hyi]; omega

theorem neg_fresh {f : ℕ → ℤ} {i : ℕ} (h : f i ∉ (range i).image f) :
    (-f) i ∉ (range i).image (-f) := by
  intro hv
  obtain ⟨j,hj,he⟩ := mem_image.mp hv
  exact h (mem_image.mpr ⟨j,hj,neg_inj.mp he⟩)

theorem reflect {n : ℕ} {A : ℕ → ℤ → Prop} {x f : ℕ → ℤ}
    (hf : (∀ i < n, x i < f i ∧ A i (f i) ∧ f i ∉ (range i).image f)) :
    ∀ i ≤ n, ∀ t, (((range i).image f).filter (· ≤ t)).card +
      (((range i).image (-f)).filter (· ≤ (-t-1))).card = i := by
  intro i
  induction i with
  | zero => intro hi t; simp
  | succ i ih =>
    intro hi t
    have hv := (hf i hi).2.2
    rw [below_step hv,below_step (neg_fresh hv)]
    have := ih (by omega) t
    simp only [Pi.neg_apply]
    split_ifs <;> omega

theorem below_no_hit {g : ℕ → ℤ} {i : ℕ} (h : g i ∉ (range i).image g) :
    (((range i).image g).filter (· ≤ (g i - 1))).card =
      (((range i).image g).filter (· ≤ (g i))).card := by
  have eq : (((range i).image g).filter (· ≤ g i - 1)) = (((range i).image g).filter (· ≤ g i)) := by
    ext v
    simp only [mem_filter]
    refine and_congr_right fun hv => ?_
    have : v ≠ g i := fun he => h (he ▸ hv)
    omega
  rw [eq]

/-- At an agreed height, equal preceding ranks pin the middle entry.
    The input schedules may be far apart elsewhere. -/
theorem squeeze {n i : ℕ} {A B : ℕ → ℤ → Prop} {x z y g h : ℕ → ℤ}
    (left : ∀ j k, j < k → k < n → ∀ t, A j t → A k t)
    (right : ∀ j k, j < k → k < n → ∀ t, B j t → B k t)
    (hy : (∀ i < n, x i < y i ∧ A i (y i) ∧ y i ∉ (range i).image y))
    (hy' : (∀ i < n, (-z) i < (-y) i ∧ B i ((-y) i) ∧ (-y) i ∉ (range i).image (-y)))
    (hg : ((∀ i < n, x i < g i ∧ A i (g i) ∧ g i ∉ (range i).image g) ∧
      ∀ i < n, ∀ t, x i < t → A i t → t ∉ (range i).image g → g i ≤ t))
    (hh : ((∀ i < n, (-z) i < (-h) i ∧ B i ((-h) i) ∧ (-h) i ∉ (range i).image (-h)) ∧
      ∀ i < n, ∀ t, (-z) i < t → B i t → t ∉ (range i).image (-h) → (-h) i ≤ t))
    (hi : i < n) (same : g i = h i)
    (rank : (((range i).image g).filter (· ≤ (g i))).card ≤
      (((range i).image h).filter (· ≤ (g i))).card) : y i = g i := by
  have lo := dominance left hy hg
  have up : ∀ k ≤ n, ∀ t, (((range k).image h).filter (· ≤ t)).card ≤
      (((range k).image y).filter (· ≤ t)).card := by
    intro k hk t
    have r := dominance right hy' hh k hk (-t-1)
    have e := reflect hy k hk t
    have e' := reflect hh.1 k hk (-t-1)
    rw [neg_neg,show -(-t-1)-1=t by omega] at e'
    omega
  have gy := (hy i hi).2.2
  have gg := (hg.1 i hi).2.2
  have gh : h i ∉ (range i).image h := by
    simpa using neg_fresh (hh.1 i hi).2.2
  have hi' : i+1 ≤ n := hi
  have H := up (i+1) hi' (g i)
  have L := lo (i+1) hi' (g i - 1)
  rw [below_step gh, below_step gy, if_pos same.ge] at H
  rw [below_step gy, below_step gg, if_neg (show ¬ g i ≤ g i - 1 by omega)] at L
  have H0 := lo i hi.le (g i)
  have L0 := up i hi.le (g i-1)
  have hg0 := below_no_hit gg
  have hh0 := below_no_hit gh
  rw [← same] at hh0
  split_ifs at H L <;> omega

theorem pin {n i : ℕ} {X Y Z f g : ℕ → ℤ} {A : ℕ → ℤ → Prop}
    (release : ∀ j k, j < k → k < n → ∀ t, A j t → A k t)
    (hy : ∀ j < n, (A j (Y j) ∧ Y j ∉ (range j).image Y) ∧ X j < Y j ∧ Y j < Z j)
    (hfg : ∀ j < n,
      IsLeast {t | X j < t ∧ A j t ∧ t ∉ (range j).image f} (f j) ∧
      IsGreatest {t | t < Z j ∧ A j t ∧ t ∉ (range j).image g} (g j))
    (hi : i < n) (same : f i = g i)
    (rank : (((range i).image f).filter (· ≤ f i)).card ≤
      (((range i).image g).filter (· ≤ f i)).card) : Y i = f i := by
  let B (j : ℕ) (t : ℤ) := A j (-t)
  refine squeeze (x := X) (z := Z) (B := B) release
    (fun j k hj hk t => release j k hj hk (-t)) ?_ ?_ ⟨?_,?_⟩ ⟨?_,?_⟩ hi same rank
  · intro j hj
    exact ⟨(hy j hj).2.1, (hy j hj).1⟩
  · intro j hj
    exact ⟨neg_lt_neg (hy j hj).2.2, by simpa [B] using (hy j hj).1.1,
      neg_fresh (hy j hj).1.2⟩
  · intro j hj
    exact (hfg j hj).1.1
  · intro j hj t hx ha hf
    exact (hfg j hj).1.2 ⟨hx,ha,hf⟩
  · intro j hj
    obtain ⟨hz,ha,hg⟩ := (hfg j hj).2.1
    exact ⟨neg_lt_neg hz, by simpa [B] using ha, neg_fresh hg⟩
  · intro j hj t hz ha hg
    change -Z j < t at hz
    change -g j ≤ t
    have nt : -t ∉ (range j).image g := by
      intro h
      obtain ⟨a,ha',e⟩ := mem_image.mp h
      apply hg
      exact mem_image.mpr ⟨a,ha',by simp [e]⟩
    have h : -t ≤ g j := (hfg j hj).2.2 ⟨by omega,ha,nt⟩
    omega

theorem next_mem (k : ℕ) (hk : 1 ≤ k) : next (tab k) ∈ tab (k+1) := by
  cases k with
  | zero => omega
  | succ k => rw [tab]; simp

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C D : ℕ → ℕ, (∀ r : ℕ,
    let n := 2*r+1
    let b := n*n
    let e := (n+1)*(n+2)
    let X (i : ℕ) : ℤ := rowSum (tab b) ((r:ℤ)-i)
    let Z (i : ℕ) : ℤ := rowSum (tab e) ((r:ℤ)-i)
    let Y (i : ℕ) : ℤ := rowSum (tab (b+n)) ((r:ℤ)-i)
    let A (i : ℕ) (t : ℤ) :=
      (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ) → (colSum (tab b) u : ℤ) ≠ t) ∧
      (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ)+1 → (colSum (tab e) u : ℤ) ≠ t) ∧
      t ≠ (rowSum (tab e) (-(r:ℤ)-1) : ℤ) ∧
      ∀ j, i < j → j < n → X j ≠ t ∧ Z j ≠ t
    let V (f : ℕ → ℤ) (i : ℕ) (t : ℤ) := A i t ∧ t ∉ (range i).image f
    let audit := ∀ i < n, V Y i (Y i) ∧ X i < Y i ∧ Y i < Z i ∧
      Y i-X i = (next (tab (b+i)) : ℤ) ∧ Z i-Y i = (next (tab (e-1-i)) : ℤ)
    ∃ f g : ℕ → ℤ,
      (∀ i < n,
        IsLeast {t | X i < t ∧ V f i t} (f i) ∧
        IsGreatest {t | t < Z i ∧ V g i t} (g i)) ∧
      let hits := (range n).filter fun i =>
        audit ∧ f i = g i ∧ (f i-X i = (m:ℤ) ∨ Z i-f i = (m:ℤ))
      let rank (h : ℕ → ℤ) (i : ℕ) := (((range i).image h).filter (· ≤ f i)).card
      C r = hits.card ∧ D r = ∑ i ∈ hits, (rank f i - rank g i)) ∧ ∃ r, 0 < C r

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ C D : ℕ → ℕ, (∀ r : ℕ,
    let n := 2*r+1
    let b := n*n
    let e := (n+1)*(n+2)
    let X (i : ℕ) : ℤ := rowSum (tab b) ((r:ℤ)-i)
    let Z (i : ℕ) : ℤ := rowSum (tab e) ((r:ℤ)-i)
    let Y (i : ℕ) : ℤ := rowSum (tab (b+n)) ((r:ℤ)-i)
    let A (i : ℕ) (t : ℤ) :=
      (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ) → (colSum (tab b) u : ℤ) ≠ t) ∧
      (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ)+1 → (colSum (tab e) u : ℤ) ≠ t) ∧
      t ≠ (rowSum (tab e) (-(r:ℤ)-1) : ℤ) ∧
      ∀ j, i < j → j < n → X j ≠ t ∧ Z j ≠ t
    let V (f : ℕ → ℤ) (i : ℕ) (t : ℤ) := A i t ∧ t ∉ (range i).image f
    let audit := ∀ i < n, V Y i (Y i) ∧ X i < Y i ∧ Y i < Z i ∧
      Y i-X i = (next (tab (b+i)) : ℤ) ∧ Z i-Y i = (next (tab (e-1-i)) : ℤ)
    ∃ f g : ℕ → ℤ,
      (∀ i < n,
        IsLeast {t | X i < t ∧ V f i t} (f i) ∧
        IsGreatest {t | t < Z i ∧ V g i t} (g i)) ∧
      let hits := (range n).filter fun i =>
        audit ∧ f i = g i ∧ (f i-X i = (m:ℤ) ∨ Z i-f i = (m:ℤ))
      let rank (h : ℕ → ℤ) (i : ℕ) := (((range i).image h).filter (· ≤ f i)).card
      C r = hits.card ∧ D r = ∑ i ∈ hits, (rank f i - rank g i)) → ∃ k : ℕ, ∀ L : ℕ, ∃ N : ℕ, L < N ∧
    (k+1) * (∑ r ∈ range N, D r) ≤ k * ∑ r ∈ range N, C r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398149.main := by
  intro h1 h2 m hm
  by_cases hm1 : m = 1
  · subst m
    exact ⟨1,by simp [tab]⟩
  obtain ⟨C,D,h,s,hs⟩ := h1 m (by omega)
  obtain ⟨k,hk⟩ := h2 m (by omega) C D h
  obtain ⟨N,hsN,hd⟩ := hk s
  have hc : 0 < ∑ r ∈ range N, C r :=
    lt_of_lt_of_le hs (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_range.mpr hsN))
  have hlt : (∑ r ∈ range N, D r) < ∑ r ∈ range N, C r := by
    by_contra! le
    have := Nat.mul_le_mul_left k le
    rw [Nat.add_mul,one_mul] at hd
    omega
  have hr : ∃ r, D r < C r := by
    by_contra! hall
    exact hlt.not_ge (sum_le_sum (fun r _ => hall r))
  obtain ⟨r,hr⟩ := hr
  specialize h r
  let n := 2*r+1
  let b := n*n
  let e := (n+1)*(n+2)
  let X (i : ℕ) : ℤ := rowSum (tab b) ((r:ℤ)-i)
  let Z (i : ℕ) : ℤ := rowSum (tab e) ((r:ℤ)-i)
  let Y (i : ℕ) : ℤ := rowSum (tab (b+n)) ((r:ℤ)-i)
  let A (i : ℕ) (t : ℤ) :=
    (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ) → (colSum (tab b) u : ℤ) ≠ t) ∧
    (∀ u, -(r:ℤ) ≤ u → u ≤ (r:ℤ)+1 → (colSum (tab e) u : ℤ) ≠ t) ∧
    t ≠ (rowSum (tab e) (-(r:ℤ)-1) : ℤ) ∧
    ∀ j, i < j → j < n → X j ≠ t ∧ Z j ≠ t
  let V (f : ℕ → ℤ) (i : ℕ) (t : ℤ) := A i t ∧ t ∉ (range i).image f
  let audit := ∀ i < n, V Y i (Y i) ∧ X i < Y i ∧ Y i < Z i ∧
    Y i-X i = (next (tab (b+i)) : ℤ) ∧ Z i-Y i = (next (tab (e-1-i)) : ℤ)
  change ∃ f g : ℕ → ℤ,
    (∀ i < n,
      IsLeast {t | X i < t ∧ V f i t} (f i) ∧
      IsGreatest {t | t < Z i ∧ V g i t} (g i)) ∧ _ at h
  obtain ⟨f,g,hfg,hc',hd'⟩ := h
  let hits := (range n).filter fun i =>
    audit ∧ f i = g i ∧ (f i-X i = (m:ℤ) ∨ Z i-f i = (m:ℤ))
  let rank (w : ℕ → ℤ) (i : ℕ) := (((range i).image w).filter (· ≤ f i)).card
  rw [hc',hd'] at hr
  change (∑ i ∈ hits, (rank f i - rank g i)) < hits.card at hr
  have hi : ∃ i ∈ hits, rank f i ≤ rank g i := by
    by_contra! hall
    have hh : (∑ _i ∈ hits, 1) ≤ ∑ i ∈ hits, (rank f i - rank g i) :=
      sum_le_sum (fun i hi => Nat.sub_pos_of_lt (hall i hi))
    simp only [sum_const,smul_eq_mul,mul_one] at hh
    omega
  obtain ⟨i,hits_i,ri⟩ := hi
  obtain ⟨hin,ha,he,hjump⟩ := mem_filter.mp hits_i
  have hi := mem_range.mp hin
  have rel : ∀ j k, j < k → k < n → ∀ t, A j t → A k t := by
    intro j k hj _ t hv
    exact ⟨hv.1,hv.2.1,hv.2.2.1,fun l hl => hv.2.2.2 l (by omega)⟩
  have hp := pin (X := X) (Y := Y) (Z := Z) rel
    (fun j hj => ⟨(ha j hj).1,(ha j hj).2.1,(ha j hj).2.2.1⟩) hfg hi he ri
  obtain ⟨ht,hu⟩ := (ha i hi).2.2.2
  rw [← hp] at hjump
  have hn : 1 ≤ n := by unfold n; omega
  rcases hjump with hleft|hright
  · have eq : m = next (tab (b+i)) := Int.ofNat_inj.mp (hleft.symm.trans ht)
    rw [eq]
    exact ⟨_, next_mem (b+i) (by unfold b; nlinarith)⟩
  · have eq : m = next (tab (e-1-i)) := Int.ofNat_inj.mp (hright.symm.trans hu)
    rw [eq]
    have he' : n+2 ≤ e := by unfold e; nlinarith
    exact ⟨_, next_mem (e-1-i) (by omega)⟩

end OMA.R_oeis_a398149_R2
