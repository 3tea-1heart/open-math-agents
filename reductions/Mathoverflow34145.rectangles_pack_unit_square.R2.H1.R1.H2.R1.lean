import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1

-- Reduction Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H2.R1 of step Mathoverflow34145.rectangles_pack_unit_square.R2.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H2_R1

/- Two quantities at a single scale suffice. A is an area obtained from
the current gaps alone. R is a length obtained from the first coordinates
of the cuts alone. For a successful cut the semiperimeter increases by
d i. A side strip of width d i below the present price has stayed in the
list, with long edge p (i+1). Thus, in a run without skips, adding two to
R gives the semiperimeter with those long edges omitted. The argument
below also covers skipped cuts, using the prescribed default value.

When the price goes down, each newly eligible old strip costs at most
the old price times the length of its released edge. Its length is
accounted for in the change of R. The new excess width, multiplied by
the old price, pays for any drop in A. Telescoping gives the estimate
from two independent comparisons. The finite part below handles all
exponents preceding the two comparisons. -/

/-- Subtract the current price from both lengths in each gap, clipping
at zero. Only two snapshots of the list of gaps enter this estimate. -/
def H1 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let f := fun (h : ℚ) (z : ℚ × ℚ) => max (z.1-h) 0 * max (z.2-h) 0
    let A := fun k : ℕ => ((gaps k).map (f (p k))).sum
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 8 ≤ e →
    let n := r * 2^e
    (1/4)*(p n - p (n*8)) ≤ A n - A (n*8)

/-- R is the cumulative excess width less the heights of side strips
below the current threshold. Its weighted forward mean, including
the terminal weight, should be at most its present value. -/
def H2 : Prop :=
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let d := fun i : ℕ => (cut i).1 - p i
    let R := fun k : ℕ => ∑ i ∈ Finset.range k,
      (d i - (if d i < p k then p (i+1) else 0))
    ∀ r e : ℕ, 48 ≤ r → r < 96 → 8 ≤ e →
    let n := r * 2^e
    p (n*8)*R (n*8) + (∑ i ∈ Finset.Ico n (n*8), (p i-p (i+1))*R (i+1)) ≤ p n*R n

lemma price_step (k : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    0 < p (k+1) ∧ p (k+1) < p k ∧ p k - p (k+1) = p k * p (k+1) := by
  intro p
  dsimp [p]
  push_cast
  refine ⟨by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith),?_⟩
  field_simp
  ring

/-- When the lower threshold falls from u to v, each newly counted
strip costs at most u times its long edge. -/
lemma first_threshold (u v h d y : ℚ) (hv : v ≤ u) (hy : 0 ≤ y) :
    let a := if u ≤ d ∧ d < h then y else 0
    let b := if v ≤ d ∧ d < h then y else 0
    a ≤ b ∧ d*b ≤ d*a + u*(b-a) := by
  intro a b
  by_cases ha : u ≤ d ∧ d < h
  · have hb : v ≤ d ∧ d < h := ⟨hv.trans ha.1,ha.2⟩
    simp [a,b,ha,hb]
  rw [show a = 0 from if_neg ha]
  unfold b
  split
  · rename_i ht
    have hl : d < u := lt_of_not_ge (fun hu => ha ⟨hu,ht.2⟩)
    simpa only [mul_zero,zero_add,sub_zero] using And.intro hy
      (mul_le_mul_of_nonneg_right hl.le hy)
  · simp

lemma activation (d : ℕ → ℚ) (n k : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let W := fun (k i : ℕ) => if p k ≤ d i ∧ d i < p n then p (i+1) else 0
    let M := fun k => ∑ i ∈ Finset.range n, W k i
    let C := fun k => ∑ i ∈ Finset.range n, d i * W k i
    M k ≤ M (k+1) ∧ C (k+1) ≤ C k + p k * (M (k+1) - M k) := by
  intro p W M C
  have aux (i : ℕ) : W k i ≤ W (k+1) i ∧
      d i * W (k+1) i ≤ d i * W k i + p k * (W (k+1) i - W k i) :=
    first_threshold (p k) (p (k+1)) (p n) (d i) (p (i+1))
      (price_step k).2.1.le (price_step i).1.le
  refine ⟨Finset.sum_le_sum (fun i _ => (aux i).1),?_⟩
  unfold M C
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => (aux i).2)


lemma price_falls (n k : ℕ) (hn : n ≤ k) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    p k ≤ p n := by
  intro p
  exact one_div_le_one_div_of_le (by positivity : 0 < (n:ℚ)+1)
    (add_le_add_left (by exact_mod_cast hn) 1)


/-- Unchanged gaps can only gain area as the price falls. -/
lemma inner_mono (x y : ℚ) (L : List (ℚ × ℚ)) (hy : y ≤ x) :
    let f := fun (h : ℚ) (z : ℚ × ℚ) => max (z.1-h) 0 * max (z.2-h) 0
    (L.map (f x)).sum ≤ (L.map (f y)).sum := by
  intro f
  induction L with
  | nil => exact le_rfl
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons]
    refine add_le_add ?_ ih
    exact mul_le_mul (max_le_max (sub_le_sub_left hy _) le_rfl)
      (max_le_max (sub_le_sub_left hy _) le_rfl) (le_max_right _ _) (le_max_right _ _)

/-- The main child alone retains all but at most x times the excess
short width. Clipping accounts for a possible reversal of sides. -/
lemma inner_cut (x y : ℚ) (z : ℚ × ℚ) (hfit : x ≤ z.1)
    (hy : y ≤ x) (hx : 0 ≤ x) :
    let box : ℚ → ℚ → ℚ × ℚ := fun a b => (min a b, max a b)
    let f := fun (h : ℚ) (z : ℚ × ℚ) => max (z.1-h) 0 * max (z.2-h) 0
    f x z ≤ f y (box z.1 (z.2-y)) + f y (box (z.1-x) y) + x*(z.1-x) := by
  intro box f
  have hs (a b : ℚ) : f y (box a b) = max (a-y) 0 * max (b-y) 0 := by
    dsimp only [f,box]
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have hd := sub_nonneg.mpr hfit
  have hu : max (z.2-x) 0 ≤ max (z.2-y-y) 0 + x := by
    have ht : z.2-y-y ≤ max (z.2-y-y) 0 := le_max_left _ _
    exact max_le (by linarith) (add_nonneg (le_max_right _ _) hx)
  rw [hs,hs,sub_self,max_self,mul_zero,add_zero]
  dsimp only [f]
  rw [max_eq_left hd]
  apply le_trans (mul_le_mul_of_nonneg_left hu hd)
  rw [mul_add,mul_comm (z.1-x) x]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right ((sub_le_sub_left hy _).trans (le_max_left _ _))
      (le_max_right _ _)) _

lemma inner_step (i : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let f := fun (h : ℚ) (z : ℚ × ℚ) => max (z.1-h) 0 * max (z.2-h) 0
    let A := fun k : ℕ => ((gaps k).map (f (p k))).sum
    A i ≤ A (i+1) + p i*((cut i).1-p i) := by
  intro p box best gaps cut f A
  have hnext : gaps (i+1) = (best i (gaps i)).elim (gaps i) (fun z =>
      box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
      @List.erase _ instBEqOfDecidableEq (gaps i) z) := rfl
  have hy : p (i+1) ≤ p i := (price_step i).2.1.le
  cases h : best i (gaps i) with
  | none =>
    have hc : cut i = (p i,p (i+1)) := by unfold cut; rw [h]; rfl
    have hg : gaps (i+1) = gaps i := by rw [hnext,h]; rfl
    simp only [A,hg,hc,sub_self,mul_zero,add_zero]
    exact inner_mono _ _ _ hy
  | some z =>
    have hz : z ∈ (gaps i).filter (fun t => decide (p i ≤ t.1)) := List.argmin_mem h
    obtain ⟨hz',hfit⟩ := List.mem_filter.mp hz
    have ha : p i ≤ z.1 := of_decide_eq_true hfit
    have hc : cut i = z := by unfold cut; rw [h]; rfl
    let L := @List.erase _ instBEqOfDecidableEq (gaps i) z
    have hp : (gaps i).Perm (z::L) := @List.perm_cons_erase _ instBEqOfDecidableEq _ _ _ hz'
    have hg : gaps (i+1) = box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) :: L := by
      rw [hnext,h]; rfl
    have hw : f (p i) z ≤ f (p (i+1)) (box z.1 (z.2 - p (i+1))) +
        f (p (i+1)) (box (z.1 - p i) (p (i+1))) + p i*(z.1-p i) :=
      inner_cut _ _ _ ha hy (by dsimp [p]; positivity)
    have hl : (L.map (f (p i))).sum ≤ (L.map (f (p (i+1)))).sum :=
      inner_mono _ _ _ hy
    unfold A
    rw [hg,hc,(hp.map (f (p i))).sum_eq]
    simp only [List.map_cons,List.sum_cons]
    linarith only [hw,hl]

/-- The change of R accounts for all crossings, including those due
to strips born after n. Only the first n can contribute to C. -/
lemma transfer (d : ℕ → ℚ) (n k : ℕ) (hnk : n ≤ k) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let R := fun k : ℕ => ∑ i ∈ Finset.range k,
      (d i - (if d i < p k then p (i+1) else 0))
    let W := fun (k i : ℕ) => if p k ≤ d i ∧ d i < p n then p (i+1) else 0
    let C := fun k => ∑ i ∈ Finset.range n, d i * W k i
    C (k+1) + p k*d k ≤ C k + (p k-p (k+1)) + p k*(R (k+1)-R k) := by
  intro p R W C
  let M := fun k => ∑ i ∈ Finset.range n, W k i
  let J := fun i : ℕ => if p (k+1) ≤ d i ∧ d i < p k then p (i+1) else 0
  have allJ : R (k+1)-R k =
      (∑ i ∈ Finset.range k, J i) + (d k - (if d k < p (k+1) then p (k+1) else 0)) := by
    unfold R
    rw [Finset.sum_range_succ,add_sub_right_comm,← Finset.sum_sub_distrib]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _
    have hv : p (k+1) < p k := (price_step k).2.1
    dsimp only [J]
    by_cases ht : d i < p k
    · rw [if_pos ht]
      rcases lt_or_ge (d i) (p (k+1)) with hd|hd
      · rw [if_pos hd,if_neg (fun h => hd.not_ge h.1)]
        ring
      · rw [if_neg hd.not_gt,if_pos (And.intro hd ht)]
        ring
    · have hm : ¬d i < p (k+1) := fun h => ht (h.trans hv)
      rw [if_neg ht,if_neg hm,if_neg (fun h => ht h.2)]
      ring
  have dm : M (k+1)-M k ≤ ∑ i ∈ Finset.range k, J i := by
    have hj : (∑ i ∈ Finset.range n, J i) ≤ ∑ i ∈ Finset.range k, J i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk)
      intro i _ _
      unfold J
      split
      · exact (price_step i).1.le
      · exact le_rfl
    apply le_trans _ hj
    unfold M
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hkn : p k ≤ p n := price_falls n k hnk
    have hv : p (k+1) < p k := (price_step k).2.1
    dsimp only [J,W]
    by_cases ha : p k ≤ d i
    · by_cases hb : d i < p n
      · rw [if_pos (And.intro ha hb),if_pos (And.intro (hv.le.trans ha) hb),
          if_neg (fun h => ha.not_gt h.2)]
        simp
      · rw [if_neg (fun h => hb h.2),if_neg (fun h => hb h.2),
          if_neg (fun h => ha.not_gt h.2)]
        simp
    · have hb := lt_of_not_ge ha
      rw [if_neg (fun h : p k ≤ d i ∧ d i < p n => ha h.1),sub_zero]
      simp only [hb,hb.trans_le hkn,and_true,le_refl]
  have ht : M (k+1)-M k + d k ≤ p (k+1) + (R (k+1)-R k) := by
    rw [allJ]
    have hy : 0 < p (k+1) := (price_step k).1
    split <;> linarith only [dm,hy]
  have act : C (k+1) ≤ C k + p k*(M (k+1)-M k) := (activation d n k).2
  have hp : 0 ≤ p k := by dsimp [p]; positivity
  have hs : p k - p (k+1) = p k * p (k+1) := (price_step k).2.2
  linarith only [act,hs,mul_le_mul_of_nonneg_left ht hp]

/-- Discrete summation by parts turns the change in the length statistic
into an ordinary weighted average. -/
lemma price_mean (V : ℕ → ℚ) (n k : ℕ) (h : n ≤ k) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    p n*V n + (∑ i ∈ Finset.Ico n k, p i*(V (i+1)-V i)) =
      p k*V k + ∑ i ∈ Finset.Ico n k, (p i-p (i+1))*V (i+1) := by
  intro p
  induction k,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk,Finset.sum_Ico_succ_top hk]
    linarith only [ih]

lemma combine (n : ℕ) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let f := fun (h : ℚ) (z : ℚ × ℚ) => max (z.1-h) 0 * max (z.2-h) 0
    let A := fun k : ℕ => ((gaps k).map (f (p k))).sum
    let d := fun i : ℕ => (cut i).1 - p i
    let R := fun k : ℕ => ∑ i ∈ Finset.range k,
      (d i - (if d i < p k then p (i+1) else 0))
    (1/4)*(p n-p (n*8)) ≤ A n - A (n*8) →
    p (n*8)*R (n*8) + (∑ i ∈ Finset.Ico n (n*8), (p i-p (i+1))*R (i+1)) ≤ p n*R n →
    (∑ i ∈ Finset.range n, if p (n*8) ≤ d i ∧ d i < p n then d i * p (i+1) else 0)
      ≤ (3/4)*(p n - p (n*8)) := by
  intro p box best gaps cut f A d R h₁ h₂
  let W := fun (k i : ℕ) => if p k ≤ d i ∧ d i < p n then p (i+1) else 0
  let C := fun k => ∑ i ∈ Finset.range n, d i * W k i
  have allk (k : ℕ) (h : n ≤ k) :
      C k + (A n-A k) ≤ p n-p k + ∑ i ∈ Finset.Ico n k, p i*(R (i+1)-R i) := by
    induction k,h using Nat.le_induction with
    | base =>
      have hW (i : ℕ) : W n i = 0 := if_neg (fun h => h.2.not_ge h.1)
      simp [C,hW]
    | succ k hk ih =>
      have step : C (k+1) + p k*d k ≤ C k + (p k-p (k+1)) + p k*(R (k+1)-R k) :=
        transfer d n k hk
      have drop : A k ≤ A (k+1) + p k*d k := inner_step k
      rw [Finset.sum_Ico_succ_top hk]
      linarith only [ih,step,drop]
  have hmean : p n*R n + (∑ i ∈ Finset.Ico n (n*8), p i*(R (i+1)-R i)) =
      p (n*8)*R (n*8) + ∑ i ∈ Finset.Ico n (n*8), (p i-p (i+1))*R (i+1) :=
    price_mean R n (n*8) (by omega)
  have he : C (n*8) ≤ (3/4)*(p n-p (n*8)) := by
    linarith only [allk (n*8) (by omega),h₁,h₂,hmean]
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  dsimp only [W]
  split <;> simp

/- For exponents five through seven the largest checkpoint is 12160.
Use integer lengths in units of 1/D with D the least common multiple
of 1 through 12161. All required divisions are checked for exactness.
A gap too narrow even for the last placement stays in the rational
history but can be dropped from the search. A second list collects
gaps that cannot be selected before the next refresh, every 64 cuts.

The certificate supplies candidate positions, never unverified cuts.
Each tick checks fit and lexicographic minimality against the live list.
For an interval [A,B] charge any earlier strip that could qualify for at
least one n in the interval. The list of ten intervals covers every
integer from 1536 to 12160. -/

lemma width_below {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (w : ℕ) :
    w ≤ (D-1)/E ↔ w*E < D := by
  rw [Nat.le_div_iff_mul_le hE]
  omega

lemma waiting_partition (W : List (ℕ × ℕ)) (L : ℕ) :
    Multiset.ofList (W.filter (fun w => decide (L < w.1))) +
      Multiset.ofList (W.filter (fun w => decide (w.1 ≤ L))) = Multiset.ofList W := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have hc (t : List (ℕ × ℕ)) : Multiset.ofList (w::t) = w ::ₘ Multiset.ofList t := rfl
    rcases lt_or_ge L w.1 with h|h
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_le.mpr h),
        Bool.false_eq_true, if_true, if_false]
      rw [hc,hc,Multiset.cons_add, ih]
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_lt.mpr h),
        Bool.false_eq_true, if_true, if_false]
      rw [hc,hc,Multiset.add_cons, ih]

lemma refresh_ok (D i e : ℕ) (hD : 0 < D) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide ((D-1)/(i+64) < w.1))) ++ s.1,
          s.2.filter (fun w => decide (w.1 ≤ (D-1)/(i+64))))
    waits e s →
    i < (refresh i e s).1 ∧ waits (refresh i e s).1 (refresh i e s).2 ∧
      whole (refresh i e s).2 = whole s := by
  intro whole waits refresh hw
  unfold refresh
  split
  · exact ⟨by simpa,hw,rfl⟩
  · refine ⟨by dsimp; omega,?_,?_⟩
    · intro w h
      exact (width_below hD (by omega : 0 < i+64) w.1).mp
        (of_decide_eq_true (List.mem_filter.mp h).2)
    · dsimp only [whole]
      rw [← Multiset.coe_add, add_right_comm, waiting_partition, add_comm]

lemma place_ok (D N E : ℕ) (hD : 0 < D) (hN : 0 < N) (hE : 0 < E) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (z : ℕ × ℕ) (R : Multiset (ℕ × ℕ)) :
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1 ≤ (D-1)/N then s else if z.1 ≤ (D-1)/E then (s.1,z::s.2) else (z::s.1,s.2)
    waits E s → (∀ w ∈ R, w.1*N < D) →
    waits E (place E z s) ∧ ∃ R' : Multiset (ℕ × ℕ), (∀ w ∈ R', w.1*N < D) ∧
      whole (place E z s) + R' = z ::ₘ (whole s + R) := by
  intro whole waits place hw hr
  unfold place
  split
  · refine ⟨hw,z ::ₘ R,?_,?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · exact (width_below hD hN _).mp (by assumption)
      · exact hr _ hy
    · rw [Multiset.add_cons]
  · split
    · refine ⟨?_, R, hr, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (width_below hD hE _).mp (by assumption)
        · exact hw _ hy
      · change (Multiset.ofList s.1 + z ::ₘ Multiset.ofList s.2) + R = _
        rw [Multiset.add_cons, Multiset.cons_add]
    · refine ⟨hw, R, hr, ?_⟩
      change (z ::ₘ Multiset.ofList s.1 + Multiset.ofList s.2) + R = _
      rw [Multiset.cons_add, Multiset.cons_add]

lemma drop_chosen (S : List (ℕ × ℕ)) (i : ℕ) :
    let z := (S[i]?).getD (0,0)
    0 < z.1 → Multiset.ofList S = z ::ₘ Multiset.ofList (S.eraseIdx i) := by
  induction S generalizing i with
  | nil => simp
  | cons w S ih =>
    cases i with
    | zero => intro z _; rfl
    | succ i =>
      intro z hz
      change w ::ₘ Multiset.ofList S = z ::ₘ w ::ₘ Multiset.ofList (S.eraseIdx i)
      rw [ih i hz]
      exact Multiset.cons_swap _ _ _

lemma bound_step (D N i b r : ℕ) (T : List (ℕ × ℕ × ℕ)) (hD : 0 < D) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let side := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).1 - p i ∧ (cut i).1 - p i < p n
      then ((cut i).1 - p i) * p (i+1) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D) &&
        decide (D ≤ q.2.2 * (B*8+1))) then q.2.1*q.2.2 else 0
    let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
    let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
      ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B → n ≤ N →
        (∑ i ∈ Finset.range (min k n), side n i) * (D : ℚ)^2 ≤ cost T A B
    p (i+1) = (b : ℚ)/D → (cut i).1 - p i = (r : ℚ)/D →
    bounds i T → bounds (i+1) (if (D-1)/(N*8+1) < r ∧ r ≤ (D-1)/1537 then (i,b,r)::T else T) := by
  intro p box best gaps cut side charge cost bounds hb hr h A B n hA hAn hnB hnN
  let T' := if (D-1)/(N*8+1) < r ∧ r ≤ (D-1)/1537 then (i,b,r)::T else T
  have hmon : (cost T A B : ℚ) ≤ cost T' A B := by
    unfold T'
    split
    · dsimp only [cost, List.map_cons, List.sum_cons]
      exact_mod_cast Nat.le_add_left _ _
    · exact le_rfl
  have hi := h A B n hA hAn hnB hnN
  by_cases hin : i < n
  · rw [min_eq_left hin.le] at hi
    rw [min_eq_left hin, Finset.sum_range_succ, add_mul]
    dsimp only [side]
    split
    · rename_i ht
      have hlt : r*(n+1) < D := by
        have hq : (r : ℚ)/D < 1 / ((n:ℚ)+1) := hr ▸ ht.2
        rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hq
        exact_mod_cast hq
      have ha : r*(A+1) < D := (Nat.mul_le_mul_left r (by omega : A+1 ≤ n+1)).trans_lt hlt
      have h1 : r*1537 < D := (Nat.mul_le_mul_left r (by omega : 1537 ≤ A+1)).trans_lt ha
      have hB (t : ℕ) (hnt : n ≤ t) : D ≤ r*(t*8+1) := by
        have hq : 1 / (((n*8:ℕ):ℚ)+1) ≤ (r : ℚ)/D := hr ▸ ht.1
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hq
        have hq' : D ≤ r*(n*8+1) := by exact_mod_cast hq
        exact hq'.trans (Nat.mul_le_mul_left r (by omega))
      have hq : charge A B (i,b,r) = b*r := by
        apply if_pos
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨hin.trans_le hnB,ha⟩,hB B hnB⟩
      have hinv : (D-1)/(N*8+1) < r :=
        lt_of_not_ge fun h => ((width_below hD (by omega : 0 < N*8+1) r).mp h).not_ge
          (hB N hnN)
      rw [if_pos (And.intro hinv ((width_below hD (by decide : 0 < 1537) r).mpr h1))]
      change _ ≤ (↑(charge A B (i,b,r) + cost T A B) : ℚ)
      have he : ((cut i).1 - p i) * p (i+1) * (D:ℚ)^2 = b*r := by
        rw [hr,hb]
        field_simp
      rw [hq,Nat.cast_add,Nat.cast_mul,he,add_comm ((b:ℚ)*r)]
      exact add_le_add_left hi _
    · rw [zero_mul,add_zero]
      exact hi.trans hmon
  · rw [min_eq_right (by omega : n ≤ i+1)]
    rw [min_eq_right (by omega : n ≤ i)] at hi
    exact hi.trans hmon

lemma exact_grid_step (D N i E x y : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ))
    (hD : 0 < D) (hi : i+1 ≤ N) (he : i < E)
    (hu : x * (i+1) = D) (hv : y * (i+2) = D) (hyx : y ≤ x)
    (hfit : x ≤ z.1) (hz : z.1 ≤ z.2) (S' : List (ℕ × ℕ))
    (hmem : Multiset.ofList s.1 = z ::ₘ Multiset.ofList S')
    (hmin : ∀ w ∈ s.1, w.1 < x ∨ z.1 < w.1 ∨ z.1 = w.1 ∧ z.2 ≤ w.2) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1 ≤ (D-1)/N then s else if z.1 ≤ (D-1)/E then (s.1,z::s.2) else (z::s.1,s.2)
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
    let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
        Multiset.ofList (gaps k) = (whole s + R).map pair
    let t := (S',s.2)
    let next := place E (nb z.1 (z.2-y)) (place E (nb (z.1-x) y) t)
    good i E s →
    good (i+1) E next ∧ p (i+1) = (y:ℚ)/D ∧
        (cut i).1 - p i = ((z.1-x : ℕ):ℚ)/D := by
  rintro p box best gaps cut nb place whole waits pair good t next ⟨hw,R,hR,hG⟩
  have hpos : (0 : ℚ) < D := by exact_mod_cast hD
  let f := fun a : ℕ => (a:ℚ)/D
  have scale_le (a b : ℕ) : f a ≤ f b ↔ a ≤ b :=
    (div_le_div_iff_of_pos_right hpos).trans Nat.cast_le
  have scale_lt (a b : ℕ) : f a < f b ↔ a < b :=
    (div_lt_div_iff_of_pos_right hpos).trans Nat.cast_lt
  have scale_sub (a b : ℕ) (hle : b ≤ a) : f (a-b) = f a - f b := by
    unfold f
    rw [Nat.cast_sub hle, sub_div]
  have scale_box (a b : ℕ) : pair (nb a b) = box (f a) (f b) := by
    dsimp [pair,nb,box,f]
    rw [Nat.cast_min, Nat.cast_max, min_div_div_right hpos.le, max_div_div_right hpos.le]
  have hx : f x = p i := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D i x hD hu
  have hy : f y = p (i+1) := OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.grid_width D (i+1) y hD hv
  have hsplit : whole s + R = z ::ₘ (whole t + R) := by
    dsimp only [whole,t]
    rw [hmem,Multiset.cons_add,Multiset.cons_add]
  have hzlist : Multiset.ofList (gaps i) = pair z ::ₘ (whole t + R).map pair := by
    rw [hG, hsplit, Multiset.map_cons]
  have hbest : best i (gaps i) = some (pair z) := by
    apply OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.best_eq i (gaps i) (pair z)
    · apply Multiset.mem_coe.mp
      rw [hzlist]
      exact Multiset.mem_cons_self _ _
    · exact hx.ge.trans ((scale_le _ _).mpr hfit)
    · intro w hwl hsel
      have hmm := Multiset.mem_coe.mpr hwl
      rw [hG] at hmm
      obtain ⟨v,hv',rfl⟩ := Multiset.mem_map.mp hmm
      have he' : x ≤ v.1 := (scale_le _ _).mp (hx.le.trans hsel)
      have hvs : v ∈ s.1 := by
        rcases Multiset.mem_add.mp hv' with hv'|hr
        · rcases Multiset.mem_add.mp hv' with h | h
          · exact Multiset.mem_coe.mp h
          · exact False.elim ((hw _ (Multiset.mem_coe.mp h)).not_ge
              (hu.ge.trans (Nat.mul_le_mul he' he)))
        · exact False.elim ((hR v hr).not_ge (hu.ge.trans (Nat.mul_le_mul he' hi)))
      rcases hmin v hvs with h|h|⟨h,h'⟩
      · exact (h.not_ge he').elim
      · exact .inl ((scale_lt _ _).mpr h)
      · exact .inr ⟨congrArg f h,(scale_le _ _).mpr h'⟩
  have hc : cut i = pair z := by unfold cut; rw [hbest]; rfl
  have herase : Multiset.ofList (@List.erase _ instBEqOfDecidableEq (gaps i) (pair z)) =
      (whole t + R).map pair := by
    rw [← Multiset.coe_erase, hzlist, Multiset.erase_cons_head]
  have hstep : gaps (i+1) = (best i (gaps i)).elim (gaps i) (fun z =>
      box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
      @List.erase _ instBEqOfDecidableEq (gaps i) z) := rfl
  have hw' : waits E t := hw
  have hN : 0 < N := by omega
  have hE : 0 < E := by omega
  obtain ⟨hw₁,R₁,hR₁,h₁⟩ := place_ok D N E hD hN hE t (nb (z.1-x) y) R hw' hR
  obtain ⟨hw₂,R₂,hR₂,h₂⟩ := place_ok D N E hD hN hE (place E (nb (z.1-x) y) t)
    (nb z.1 (z.2-y)) R₁ hw₁ hR₁
  have hsub := scale_sub z.2 y (hyx.trans (hfit.trans hz))
  refine ⟨⟨hw₂,R₂,hR₂,?_⟩,hy.symm,?_⟩
  · change whole next + R₂ = _ at h₂
    change whole (place E (nb (z.1-x) y) t) + R₁ = _ at h₁
    rw [hstep,hbest,h₂,h₁,Multiset.map_cons,Multiset.map_cons,scale_box,scale_box,
      scale_sub _ _ hfit,hsub,hx,hy,← herase]
    rfl
  · rw [hc,← hx]
    exact (scale_sub z.1 x hfit).symm


set_option maxHeartbeats 900000 in
lemma correct_tick (D N : ℕ) (hD : 0 < D) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1 ≤ (D-1)/N then s else if z.1 ≤ (D-1)/E then (s.1,z::s.2) else (z::s.1,s.2)
    let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      Multiset.ofList s.1 + Multiset.ofList s.2
    let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
    let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
    let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
        Multiset.ofList (gaps k) = (whole s + R).map pair
    let side := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).1 - p i ∧ (cut i).1 - p i < p n
      then ((cut i).1 - p i) * p (i+1) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D) &&
        decide (D ≤ q.2.2 * (B*8+1))) then q.2.1*q.2.2 else 0
    let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
    let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
      ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B → n ≤ N →
        (∑ i ∈ Finset.range (min k n), side n i) * (D : ℚ)^2 ≤ cost T A B
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide ((D-1)/(i+64) < w.1))) ++ s.1,
          s.2.filter (fun w => decide (w.1 ≤ (D-1)/(i+64))))
    let tick : (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) → ℕ → (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) :=
      fun state pos =>
        let i := state.2.1
        let r := refresh i state.2.2.1 (state.2.2.2.1,state.2.2.2.2.1)
        let T := state.2.2.2.2.2
        let S := r.2.1
        let z := (S[pos]?).getD (0,0)
        let x := D / (i+1)
        let y := D / (i+2)
        let ok := state.1 && decide (x * (i+1) = D) && decide (y * (i+2) = D) &&
          decide (x ≤ z.1) && decide (z.1 ≤ z.2) &&
          S.all (fun w => decide (w.1 < x) || (decide (z.1 < w.1) || (decide (z.1 = w.1) && decide (z.2 ≤ w.2))))
        let t := (S.eraseIdx pos, r.2.2)
        let w := place r.1 (nb z.1 (z.2-y)) (place r.1 (nb (z.1-x) y) t)
        (ok,i+1,r.1,w.1,w.2,if (D-1)/(N*8+1) < z.1-x ∧ z.1-x ≤ (D-1)/1537 then (i,y,z.1-x)::T else T)
    let valid := fun t : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      good t.2.1 t.2.2.1 (t.2.2.2.1,t.2.2.2.2.1) ∧ bounds t.2.1 t.2.2.2.2.2
    ∀ (state : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) (pos : ℕ), state.2.1+1 ≤ N →
      (state.1 = true → valid state) → (tick state pos).1 = true → valid (tick state pos) := by
  intro p box best gaps cut nb place whole waits pair good side charge cost bounds refresh tick valid
  rintro ⟨ok,i,e,S,W,T⟩ pos hi ih
  let r := refresh i e (S,W)
  let z := (r.2.1[pos]?).getD (0,0)
  let x := D / (i+1)
  let y := D / (i+2)
  dsimp only [tick]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
  rintro ⟨⟨⟨⟨⟨h0,hu⟩,hv⟩,hfit⟩,hz⟩,hmin⟩
  change x * (i+1) = D at hu
  change y * (i+2) = D at hv
  have hyx : y ≤ x := by
    have ha := Nat.mul_le_mul_left y (by omega : i+1 ≤ i+2)
    rw [hv, ← hu] at ha
    exact Nat.le_of_mul_le_mul_right ha (Nat.succ_pos _)
  have hx : 0 < x := by
    by_contra hf
    rw [Nat.eq_zero_of_not_pos hf, zero_mul] at hu
    exact hD.ne hu
  have hmem := drop_chosen r.2.1 pos (hx.trans_le hfit)
  obtain ⟨⟨hw,R,hR,heq⟩,hcharge⟩ := ih h0
  obtain ⟨he,hw',hs⟩ := refresh_ok D i e hD (S,W) hw
  have hg : good i r.1 r.2 := by
    refine ⟨hw',R,hR,?_⟩
    change whole r.2 = whole (S,W) at hs
    rw [hs]
    exact heq
  obtain ⟨hg',hb,hr⟩ := exact_grid_step D N i r.1 x y z r.2 hD hi he hu hv hyx hfit hz _ hmem hmin hg
  exact ⟨hg',bound_step D N i y (z.1-x) T hD hb hr hcharge⟩

lemma interval_bound {D n B C : ℕ} (hD : 0 < D) (hn : 1 ≤ n) (hB : n ≤ B)
    (hC : 32*(B+2)*C ≤ 21*D*D) (v : ℚ) (hv : v * (D:ℚ)^2 ≤ C) :
    v ≤ (3/4)*(1 / ((n:ℚ)+1) - 1 / (((n*8 : ℕ):ℚ)+1)) := by
  have hpos : (0:ℚ) < D := by exact_mod_cast hD
  have hcn : (32 : ℚ)*((n:ℚ)+2)*C ≤ 21*D*D := by
    exact_mod_cast le_trans
      (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 32 (Nat.add_le_add_right hB 2))) hC
  have hh : v ≤ 21/(32*((n:ℚ)+2)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    have hp := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℚ) ≤ 32*((n:ℚ)+2))
    linarith only [hcn,hp]
  apply hh.trans
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  push_cast
  field_simp
  nlinarith


set_option maxHeartbeats 1200000 in
lemma replay (D N : ℕ) (cert : List ℕ) (blocks : List (ℕ × ℕ)) :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let nb : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let place := fun (E : ℕ) (z : ℕ × ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if z.1 ≤ (D-1)/N then s else if z.1 ≤ (D-1)/E then (s.1,z::s.2) else (z::s.1,s.2)
    let side := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).1 - p i ∧ (cut i).1 - p i < p n
      then ((cut i).1 - p i) * p (i+1) else 0
    let charge := fun (A B : ℕ) (q : ℕ × ℕ × ℕ) =>
      if (decide (q.1 < B) && decide (q.2.2 * (A+1) < D) &&
        decide (D ≤ q.2.2 * (B*8+1))) then q.2.1*q.2.2 else 0
    let refresh := fun (i e : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if i < e then (e,s) else
        (i+64, (s.2.filter (fun w => decide ((D-1)/(i+64) < w.1))) ++ s.1,
          s.2.filter (fun w => decide (w.1 ≤ (D-1)/(i+64))))
    let tick : (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) → ℕ → (Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) :=
      fun state pos =>
        let i := state.2.1
        let r := refresh i state.2.2.1 (state.2.2.2.1,state.2.2.2.2.1)
        let T := state.2.2.2.2.2
        let S := r.2.1
        let z := (S[pos]?).getD (0,0)
        let x := D / (i+1)
        let y := D / (i+2)
        let ok := state.1 && decide (x * (i+1) = D) && decide (y * (i+2) = D) &&
          decide (x ≤ z.1) && decide (z.1 ≤ z.2) &&
          S.all (fun w => decide (w.1 < x) || (decide (z.1 < w.1) || (decide (z.1 = w.1) && decide (z.2 ≤ w.2))))
        let t := (S.eraseIdx pos, r.2.2)
        let w := place r.1 (nb z.1 (z.2-y)) (place r.1 (nb (z.1-x) y) t)
        (ok,i+1,r.1,w.1,w.2,if (D-1)/(N*8+1) < z.1-x ∧ z.1-x ≤ (D-1)/1537 then (i,y,z.1-x)::T else T)
    let passes := fun (T : List (ℕ × ℕ × ℕ)) (iv : ℕ × ℕ) =>
      decide (32 * (iv.2+2) * (T.map (charge iv.1 iv.2)).sum ≤ 21 * D * D)
    let start : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) := (true,0,0,[(D,D)],[],[])
    let out := cert.foldl tick start
    (0 < D ∧ cert.length = N ∧ out.1 = true ∧ blocks.all (passes out.2.2.2.2.2) = true) →
    ∀ n ≤ N, (∃ iv ∈ blocks, 1536 ≤ iv.1 ∧ iv.1 ≤ n ∧ n ≤ iv.2) →
      (∑ i ∈ Finset.range n, side n i) ≤ (3/4)*(p n - p (n*8)) := by
  intro p box best gaps cut nb place side charge refresh tick passes start out h n hn cover
  let whole := fun (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
    Multiset.ofList s.1 + Multiset.ofList s.2
  let waits := fun (E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) => ∀ w ∈ s.2, w.1 * E < D
  let pair := fun z : ℕ × ℕ => ((z.1 : ℚ) / D, (z.2 : ℚ) / D)
  let good := fun (k E : ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) =>
    waits E s ∧ ∃ R : Multiset (ℕ × ℕ), (∀ w ∈ R, w.1*N < D) ∧
      Multiset.ofList (gaps k) = (whole s + R).map pair
  let cost := fun (T : List (ℕ × ℕ × ℕ)) (A B : ℕ) => (T.map (charge A B)).sum
  let bounds := fun (k : ℕ) (T : List (ℕ × ℕ × ℕ)) =>
    ∀ A B n : ℕ, 1536 ≤ A → A ≤ n → n ≤ B → n ≤ N →
      (∑ i ∈ Finset.range (min k n), side n i) * (D : ℚ)^2 ≤ cost T A B
  let valid := fun t : Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
    good t.2.1 t.2.2.1 (t.2.2.2.1,t.2.2.2.2.1) ∧ bounds t.2.1 t.2.2.2.2.2
  obtain ⟨hD,hN,hcheck,hblocks⟩ := h
  have count (xs : List ℕ) : (xs.foldl tick start).2.1 = xs.length := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      rw [List.foldl_append,List.length_append]
      exact congrArg Nat.succ ih
  have hv (xs : List ℕ) : xs.length ≤ N → (xs.foldl tick start).1 = true →
      valid (xs.foldl tick start) := by
    induction xs using List.reverseRecOn with
    | nil =>
      intro _ _
      change good 0 0 ([(D,D)],[]) ∧ bounds 0 []
      refine ⟨⟨by simp [waits],0,by simp,?_⟩,?_⟩
      · have hd : (D:ℚ) ≠ 0 := by positivity
        change Multiset.ofList ([(1,1)] : List (ℚ × ℚ)) =
          ((Multiset.ofList [(D,D)] + Multiset.ofList []) + 0).map pair
        simp [pair,hd]
      · intro A B n _ _ _ _
        simp [cost]
    | append_singleton xs x ih =>
      intro hx
      rw [List.length_append,List.length_singleton] at hx
      rw [List.foldl_append]
      exact correct_tick D N hD _ x (by rw [count]; exact hx) (ih (by omega))
  obtain ⟨⟨A,B⟩,hi,ha,han,hnb⟩ := cover
  have hpass := of_decide_eq_true (List.all_eq_true.mp hblocks (A,B) hi)
  have hc := (hv cert hN.le hcheck).2 A B n ha han hnb hn
  change 1536 ≤ A at ha
  change A ≤ n at han
  rw [count cert, hN, min_eq_right hn] at hc
  exact interval_bound (C:=cost out.2.2.2.2.2 A B) hD (by omega) hnb hpass _ hc

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 36000 in
lemma finite_side :
    let p : ℕ → ℚ := fun j => 1 / ((j : ℚ) + 1)
    let box : ℚ → ℚ → ℚ × ℚ := fun x y => (min x y, max x y)
    let best : ℕ → List (ℚ × ℚ) → Option (ℚ × ℚ) := fun i L =>
      (L.filter (fun z => decide (p i ≤ z.1))).argmin toLex
    let gaps : ℕ → List (ℚ × ℚ) := Nat.rec [(1,1)] (fun i L =>
      (best i L).elim L (fun z =>
        box z.1 (z.2 - p (i+1)) :: box (z.1 - p i) (p (i+1)) ::
        @List.erase _ instBEqOfDecidableEq L z))
    let cut : ℕ → ℚ × ℚ := fun i => (best i (gaps i)).getD (p i, p (i+1))
    let side := fun n i : ℕ =>
      if p (n*8) ≤ (cut i).1 - p i ∧ (cut i).1 - p i < p n
      then ((cut i).1 - p i) * p (i+1) else 0
    ∀ n : ℕ, 1536 ≤ n → n ≤ 12160 →
      (∑ i ∈ Finset.range n, side n i) ≤ (3/4)*(p n - p (n*8)) := by
  intro p box best gaps cut side
  let D : ℕ := 6494385005477804169200080506093530643767451257911513828036245964908320370441971257552866682736000525881100062725722090301535658437711940874592499530728886439761625942318846116384846035017873749371953592396715589039581181546807558757421855844106985342054690587726432129525870624228350980105677197702879596946905645479361829945002711549800692914177802528502076340295678591069733645404179537437505220478215040126843251010811186091008887738313002141945803510190329702518261749767625111765151729650821601747515681846979449233785082180695835502769727727231451318401912213766160671912373118699430685641740314818853634725220811197068105117333798666606907350112562650872512616174072781656950425655901083185892251827929083386617706085592897998003098461782247403466297910918033796575763226978814811864454856381301237908760162098683565892546864864484297456748937261262100036326199907492269305843944358845012204497999102059582776382807100746292765159667302686223914032527995190756833859725100023612556812687135820650643652015499444835206696014930472667031137144455068544119513987477820301605231026728213575168754364653695866311128767209834459479866554009121551771819287447507954364654409739175299062635441237729603782127254766617330347039901339198242989549158684668398775416343026457664774656806762761769445309126251380777135394166402786206205183038295844248060686699900242784495669572295833502497276758857524232872186019672640095737318870470727181584383308078800809504813665829643091236827429739576749335195013518769495829516097496274205690529135927267489937506168096760972533557463045362093252050131439449321842074557922828296316681230925684939392766823133861800326534733122100039929246698963910115675901857393553691076845027684328450800334800574601153308237962884030149537815957932348574529158476957727069525706599024224981194841643256128359167199438976209803702086975744949682459592493554467496155633515383161023787963580837019140325043170137680043767300673548976540434698645492540927594531654149086322644727420588477794739940416499722333556836188074878968467000305808468367494066186549079126074927578691475918226638558744320558771772911967899217484273796104942442002401163297530922436113504890601899867855704678062887601376487758427435248926760103261699506883754672295662720152689798390403267047101916125158549855168322770916793046896699901396875322752031434053013941298652822626643623199019530660599114859340010409961764688761735015790686838846760591910883251925554732005810561642100711258702655139588243826097250719589984016468154733870296510244861833595768672828764992277545712922493295804817233970069605062023716182054737349558698188691442962782014096162128287211281111616585185333468452169550725679738763919302420491006865653274702829961747688572682892193270449843566637964276139648489658879392518091182761228793424266002415346349902445151366413466908895935060226820803369662479496017884572079712463990749141546005698254426102609788911681023171244043643067840793264819663565939068704577659703206576032456933659656675366290822467541154066181532091177852186903744230561570678324849099613221293628449190303659345824706901245240304895180403569636314414154268313592226774705534808889311379151807515768813264690789774155410155709873609590636519193824608963629394107740193940603061212692206367314197534655585214896095064192828955759723046789150477058565334968366945882599610621318007201573622928163718737139826797149404417709058628932241502926444926670284770734154641078457552790160295449474133593053368117986406757496067962411561015675735833034017921687351259079767258779944592493131205148145569271219194999801203584638432064298442561932870749866315152944265309721045831855661136802119156714225997990588178376762494688319504094386616203955620142537750006925440964986923879706346939740907670819033711530479870298478887743473753055109069726205948180948043013330806605469732453543506131919587009342147083496842683631243946138142970251257583015345788399189901220991614720266850801670522194042897426804785902853078048105271882236375560466944393781215202341671770227958563213067143128831043938120634198920730785995388342698737769578352146517771173278245927269558269828796321455643576634185301355191988176507796225881675180119443770943899219098167256941594282803455150414844280339286350809593944517334868976750229230598810274020674020021695367519403973068641018092710398192200335326214592874726631405803039661075102933329195404771965943650118612396333029353270837504459294372704244156441385656773445444319566369092929679475829389619129790332229132265399960523000645816725842625376399036458185365270816058181941332151337676025550955291122557787778258719835792419459609708180460012876206670339765137109207908597133777601515872018212091829018217321087552718497855134530516267855753602582823306835825717861343618136531861475020353211619854953629371420055098792331614789436070558118239288429417118087821957039330109937056040732773790941431413907225875393692876501152621974067163459080929458741951125462791557344552431601445821127595595507716686049108764416447289626833762513988408706566012315728125330582423218487042484700521774679502463618270909906897448418824253881158099596514762545140703028720041548481385895527639779515606645163159885916558734126310903243912186219580664270308731960243200000
  let cert : List ℕ := [
    0,0,0,0,0,2,3,0,3,1,5,0,2,1,1,1,1,1,2,5,5,0,0,3,6,0,0,5,1,8,1,8,1,2,1,0,2,1,1,0,10,5,0,10,0,0,11,7,
    5,7,7,2,0,8,0,3,4,0,6,0,1,0,1,0,10,11,0,8,0,14,0,15,1,0,0,0,1,1,2,15,0,3,13,0,4,0,0,0,3,2,9,3,0,0,0,0,
    0,0,0,0,5,0,0,1,0,6,0,0,0,6,0,0,0,0,0,3,6,0,0,4,0,0,3,0,0,0,0,0,0,0,9,0,0,0,0,0,3,0,0,12,1,0,0,0,
    0,0,0,0,0,1,0,0,10,8,1,1,4,0,0,0,0,1,1,0,0,0,0,0,6,0,9,0,0,0,0,5,0,2,0,7,4,0,6,0,0,5,0,0,4,0,3,0,
    3,9,0,0,0,0,0,0,9,9,1,0,0,0,0,0,0,0,0,0,8,0,0,8,0,0,8,1,0,0,0,6,0,0,2,0,1,0,0,2,0,0,0,0,0,0,0,3,
    0,2,0,0,1,0,0,2,0,0,0,0,0,0,0,0,6,1,0,0,0,0,0,0,0,0,5,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,
    0,0,4,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,3,0,0,0,2,0,0,2,0,0,0,0,0,0,10,0,0,5,0,0,9,1,0,0,7,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,5,0,3,5,0,0,0,0,0,0,1,1,0,0,0,0,6,0,0,4,0,0,2,0,0,0,0,0,2,0,0,1,0,
    11,0,0,3,0,0,0,4,0,0,8,9,0,4,6,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,
    1,0,0,0,0,3,3,2,0,0,0,1,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
    0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,9,3,0,0,0,4,0,0,0,0,0,0,0,0,0,1,
    2,5,0,0,4,0,1,0,0,0,1,4,0,0,4,0,0,0,0,0,0,0,0,5,1,0,0,2,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,2,2,
    11,0,0,11,3,7,0,5,0,0,0,0,0,0,7,0,0,0,0,6,0,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,
    0,0,2,1,0,0,0,3,0,0,0,0,0,2,0,0,5,0,4,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,
    1,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,3,0,0,1,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,9,0,8,0,0,9,0,5,3,0,0,6,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,
    0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,6,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,
    0,0,0,0,4,0,0,0,0,0,0,0,0,0,3,1,0,4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,
    1,4,0,0,0,0,0,0,0,0,0,4,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,7,0,0,0,0,7,1,0,0,0,0,0,5,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,
    0,0,0,1,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,4,0,4,9,0,9,7,0,0,0,6,0,0,0,0,0,7,0,0,
    0,2,0,0,0,2,0,6,1,4,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,2,3,0,
    4,6,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,5,2,0,0,0,0,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,1,1,0,0,0,0,0,0,2,0,5,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,1,3,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,5,2,0,0,0,2,0,0,0,0,0,0,
    0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,
    1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,
    0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,5,1,0,0,0,0,0,4,0,0,3,0,0,0,0,0,
    0,0,0,0,0,3,0,0,0,0,0,0,0,1,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,3,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,0,0,0,0,0,5,0,3,0,0,0,8,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,
    0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,3,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,1,
    4,4,0,0,0,0,0,0,4,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,5,0,0,0,6,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,5,1,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,4,0,0,0,0,0,0,0,0,0,3,0,0,0,4,0,0,0,0,0,0,4,0,0,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,1,1,0,2,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,4,0,0,0,5,0,0,0,
    4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,3,1,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    6,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,0,0,0,3,
    0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,4,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,
    5,0,0,0,0,0,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,2,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    7,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,7,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,2,0,0,0,0,0,0,1,0,2,0,
    0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,5,0,
    5,0,0,0,0,0,0,2,0,0,4,3,0,0,0,0,0,0,0,0,4,0,0,5,0,0,5,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,3,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,
    3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,6,0,5,0,3,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,0,0,3,
    0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,2,0,4,0,4,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    0,3,0,0,0,0,0,1,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,0,
    3,0,0,0,2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,0,0,0,0,0,0,0,0,0,3,0,
    2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,
    0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,2,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,2,3,1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,5,0,0,0,0,0,0,0,0,0,
    0,0,0,3,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,
    0,0,5,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,3,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,13,0,0,0,0,0,11,0,0,0,0,0,0,7,0,5,0,0,0,0,0,9,0,0,0,4,0,0,0,0,0,0,
    0,0,3,0,5,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,4,3,3,4,0,4,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,3,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    5,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,4,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    1,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,5,0,0,0,5,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,4,0,0,0,
    0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,6,1,4,0,4,0,0,3,0,3,
    0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,5,0,0,0,1,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0,
    0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,
    0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,5,5,0,0,0,0,0,0,0,
    0,4,0,0,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    4,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,2,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,1,0,0,0,2,0,0,0,0,0,2,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,
    0,0,0,0,0,5,0,0,0,0,5,0,5,0,0,0,4,3,0,0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,
    7,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,6,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,2,
    4,0,5,5,0,0,0,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,0,0,4,0,1,1,0,2,1,0,0,0,0,0,0,
    0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,4,0,0,0,0,0,0,0,3,0,0,8,0,0,0,0,7,0,0,0,0,0,4,4,0,0,0,0,
    0,4,0,0,0,0,0,0,0,0,0,4,0,4,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,
    0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,1,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,
    2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
    0,0,0,5,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,
    0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,5,0,0,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,3,0,0,3,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,0,2,0,0,3,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,2,
    3,0,3,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,7,0,1,0,0,0,6,4,0,0,0,0,0,0,0,0,
    0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
    4,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,3,0,0,0,0,0,3,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,
    3,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,2,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,4,1,0,0,0,0,0,0,0,0,0,0,4,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,2,
    6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,0,0,0,0,0,0,
    0,0,3,0,0,0,0,0,3,0,0,4,0,0,0,0,4,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,2,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,
    0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
    1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,5,0,4,0,0,5,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,3,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,1,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,1,0,0,0,0,0,2,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,4,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,
    3,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,2,0,
    0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,
    6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,4,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,
    0,0,0,0,2,0,0,0,0,0,2,2,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,3,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    3,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,7,0,2,3,0,0,7,0,0,0,0,7,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,
    6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,4,0,0,4,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,
    0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,2,0,4,
    0,0,0,0,0,0,0,0,0,4,0,0,0,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,
    3,0,0,0,3,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,4,0,0,0,0,0,0,0,3,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,3,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,3,
    1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,1,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,0,3,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,2,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,0,2,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,
    0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,
    1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0]
  let blocks : List (ℕ × ℕ) := [(1536,1998),(1999,2487),(2488,3193),(3194,4405),(4406,5412),(5413,6269),(6270,7698),(7699,9094),(9095,10740),(10741,12160)]
  have hcheck := replay D 12160 cert blocks (by decide +kernel)
  intro n hn hN
  apply hcheck n hN
  by_cases hb0 : n ≤ 1998
  · exact ⟨(1536,1998),by decide,by decide,show 1536 ≤ n by omega,show n ≤ 1998 by omega⟩
  by_cases hb1 : n ≤ 2487
  · exact ⟨(1999,2487),by decide,by decide,show 1999 ≤ n by omega,show n ≤ 2487 by omega⟩
  by_cases hb2 : n ≤ 3193
  · exact ⟨(2488,3193),by decide,by decide,show 2488 ≤ n by omega,show n ≤ 3193 by omega⟩
  by_cases hb3 : n ≤ 4405
  · exact ⟨(3194,4405),by decide,by decide,show 3194 ≤ n by omega,show n ≤ 4405 by omega⟩
  by_cases hb4 : n ≤ 5412
  · exact ⟨(4406,5412),by decide,by decide,show 4406 ≤ n by omega,show n ≤ 5412 by omega⟩
  by_cases hb5 : n ≤ 6269
  · exact ⟨(5413,6269),by decide,by decide,show 5413 ≤ n by omega,show n ≤ 6269 by omega⟩
  by_cases hb6 : n ≤ 7698
  · exact ⟨(6270,7698),by decide,by decide,show 6270 ≤ n by omega,show n ≤ 7698 by omega⟩
  by_cases hb7 : n ≤ 9094
  · exact ⟨(7699,9094),by decide,by decide,show 7699 ≤ n by omega,show n ≤ 9094 by omega⟩
  by_cases hb8 : n ≤ 10740
  · exact ⟨(9095,10740),by decide,by decide,show 9095 ≤ n by omega,show n ≤ 10740 by omega⟩
  exact ⟨(10741,12160),by decide,by decide,show 10741 ≤ n by omega,show n ≤ 12160 by omega⟩

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1.H2
  intro p box best gaps cut r e hr hr' he
  by_cases h : 8 ≤ e
  · exact combine (r*2^e) (h₁ r e hr hr' h) (h₂ r e hr hr' h)
  · have hlo : 48*2^5 ≤ r*2^e := Nat.mul_le_mul hr (Nat.pow_le_pow_right (by decide) he)
    have hhi : r*2^e ≤ 95*2^7 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    exact finite_side (r*2^e) hlo hhi

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2_H1_R1_H2_R1
