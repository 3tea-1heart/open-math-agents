import OMAReductions.R_oeis_a399908_R1

-- Reduction oeis-a399908.R1.H3.R1 of step oeis-a399908.R1.H3
-- Credit: @flash631

/-!
# The middle of the greedy quasi-barrycade

Write f for the first entry of row r, T(j) for j(j+1)/2, and z for the least
integer with z³ ≥ r². In the first half of the row we prove the parent's
avoidance claim once k ≥ 660 z². In the second half we prove it whenever
f-k ≥ 4096 r. The two remaining regions are disjoint and their total length
is o(f), since f ≥ T(r)+1. Neither region is claimed to be empty.

For the rank argument count sites still free after earlier rows. A step can
skip a free site only via a label it has used. For a local count, take the
gaps between hits of row i in the proposed blocking interval. These gaps are
future labels of row i. Test them at many earlier columns of that same row.
A smaller label needed a still earlier blocker, and the step intervals are
disjoint. The length of the proposed interval bounds the total cost of
exceptions. In the second half we first discard a low range of labels with
at most 8r unused entries. This substantially shortens the interval.

The parent is reductions/oeis-a399908.R1.lean. The free-site count uses the
sweep and rank observations in the desk discussion (notes 3183979 and
3184477). The settled rows use the triangular formula in the parent.
https://oeis.org/A399908
https://arxiv.org/abs/2609.18476
https://github.com/vavo/open-math-agents-submissions/tree/d958216be2d6fea70b0ab8db3b56f4f8541b1ea8/research/oeis-a399908-2816
-/

namespace OMA.R_oeis_a399908_R1_H3_R1

open Finset OMA.S_oeis_a399908
open OMA.R_oeis_a399908_R1 (sum_step triangle_step triangle_strict first_increasing
  injective_row sum_increasing zero_sum candidate_sum)

/-- The initial part of the first half. Here z is the least integer with r² ≤ z³. -/
def H1 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a → (∀ s j, a s j ≤ j+min (4^(s+1)) (s*((2*j).sqrt+2*s+2)+1)) →
  ∀ r, 32 ≤ r → a r 0 ≤ r*(2*r-2)+1 →
  (∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
    partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2) →
  ∀ k, 0 < k → k+2 < a r 0 → (∀ i, 0 < i → i < k → a r i+1 < a r 0) →
  2*k < a r 0 → ∀ z, (z-1)*(z-1)*(z-1) < r*r → r*r ≤ z*z*z → k < 660*(z*z) →
  ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
    ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j

/-- The final part of the second half. The parent already covers the last move. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a → (∀ s j, a s j ≤ j+min (4^(s+1)) (s*((2*j).sqrt+2*s+2)+1)) →
  ∀ r, 32 ≤ r → a r 0 ≤ r*(2*r-2)+1 →
  (∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
    partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2) →
  ∀ k, 0 < k → k+2 < a r 0 → (∀ i, 0 < i → i < k → a r i+1 < a r 0) →
  a r 0 ≤ 2*k → a r 0-k < 4096*r →
  ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
    ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j

/- n i X is the number of nonempty sums of row i through X.
F i X consists of positive sites through X still free before row i. -/
variable {a : ℕ → ℕ → ℕ} {n : ℕ → ℕ → ℕ} {F : ℕ → ℕ → Finset ℕ}

theorem twice_tri (j : ℕ) : 2 * (j+1).choose 2 = j*(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [triangle_step, Nat.mul_add, ih]
    ring

theorem positive_weight (u : Finset ℕ) (h : ∀ x ∈ u, 0 < x) :
    (u.card+1).choose 2 ≤ ∑ x ∈ u, x := by
  induction u using Finset.induction_on_max with
  | empty => simp
  | insert x t mx ih =>
    have h0 := h x (mem_insert_self _ _)
    have ht (y : ℕ) (hy : y ∈ t) := h y (mem_insert_of_mem hy)
    have he : x ∉ t := fun hx => (lt_irrefl x) (mx x hx)
    have le : t ⊆ Ico 1 x := fun y hy => mem_Ico.mpr ⟨ht y hy, mx y hy⟩
    have c := card_le_card le
    rw [Nat.card_Ico] at c
    rw [card_insert_of_notMem he, triangle_step, sum_insert he]
    have := ih ht
    omega

theorem sum_floor (g : greedy a) (i k : ℕ) :
    (k+1).choose 2 ≤ partialSum a i k := by
  have pos : ∀ x ∈ (range k).image (a i), 0 < x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact (g i j).1.1
  have h := positive_weight _ pos
  rw [card_image_of_injective _ (injective_row g i), card_range,
    sum_image (injective_row g i).injOn] at h
  exact h

theorem hit_indices (g : greedy a) :
    ∃ N : ℕ → ℕ → ℕ, ∀ i X j, j ≤ N i X ↔ partialSum a i j ≤ X := by
  refine ⟨fun i X => Nat.findGreatest (fun j => partialSum a i j ≤ X) X, ?_⟩
  intro i X j
  constructor
  · intro h
    apply ((sum_increasing g i).monotone h).trans
    exact Nat.findGreatest_spec (P := fun t => partialSum a i t ≤ X) (Nat.zero_le X) (by simp [partialSum])
  · intro h
    exact Nat.le_findGreatest (le_trans ((sum_increasing g i).id_le j) h) h

theorem hit_mono (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (i : ℕ) : Monotone (n i) := by
  intro X Y h
  exact (hn i Y _).mpr (((hn i X _).mp le_rfl).trans h)

theorem hit_fresh (g : greedy a) (i j : ℕ) (hj : 0 < j) :
    0 < partialSum a i j ∧ ∀ s < i, ∀ k, 0 < k → partialSum a i j ≠ partialSum a s k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [sum_step]
  exact ⟨Nat.add_pos_right _ (g i t).1.1, (g i t).1.2.2⟩

theorem split_free (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (i X : ℕ) : (F i X).card = (F (i+1) X).card + n i X := by
  let u := (Ioc 0 (n i X)).image (partialSum a i)
  have hu (p : ℕ) : p ∈ u ↔ ∃ j, 0 < j ∧ partialSum a i j ≤ X ∧ partialSum a i j = p := by
    simp only [u, mem_image, mem_Ioc, hn, and_assoc]
  have decomp : F i X = F (i+1) X ∪ u := by
    ext p
    rw [hf, mem_union, hf, hu]
    constructor
    · rintro ⟨hp, hX, ho⟩
      by_cases e : ∃ j, 0 < j ∧ partialSum a i j = p
      · obtain ⟨j, hj, rfl⟩ := e
        exact Or.inr ⟨j, hj, hX, rfl⟩
      · left
        refine ⟨hp, hX, ?_⟩
        intro s hs j hj
        rcases Nat.lt_succ_iff.mp hs |>.eq_or_lt with rfl|lt
        · exact fun h => e ⟨j, hj, h.symm⟩
        · exact ho s lt j hj
    · rintro (⟨hp,hX,ho⟩|⟨j,hj,le,rfl⟩)
      · exact ⟨hp, hX, fun s hs => ho s (by omega)⟩
      · exact ⟨(hit_fresh g i j hj).1, le, (hit_fresh g i j hj).2⟩
  have dis : Disjoint (F (i+1) X) u := by
    rw [Finset.disjoint_left]
    intro p hp hu'
    obtain ⟨j, hj, _, e⟩ := (hu p).mp hu'
    exact ((hf _ _ _).mp hp).2.2 i (by omega) j hj e.symm
  rw [decomp, card_union_of_disjoint dis]
  simp only [u, card_image_of_injective _ (sum_increasing g i).injective, Nat.card_Ioc, tsub_zero]

/-- Partition surviving sites by the step crossing them in row i.
During step j each surviving site corresponds to one of the j old labels. -/
theorem packing (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (u : Finset ℕ) (i A B : ℕ)
    (h : ∀ p ∈ u, A < p ∧ p ≤ B ∧ ∀ s ≤ i, ∀ j, 0 < j → p ≠ partialSum a s j) :
    u.card ≤ ∑ j ∈ Ico (n i A) (n i B+1), j := by
  let old := fun j => (range j).image (fun x => partialSum a i j + a i x)
  have sub : u ⊆ (Ico (n i A) (n i B+1)).biUnion old := by
    intro p hp
    obtain ⟨l, b, free⟩ := h p hp
    let j := n i (p-1)
    have hj : partialSum a i j ≤ p-1 := (hn i _ _).mp le_rfl
    have next : p < partialSum a i (j+1) := by
      have ne := free i le_rfl (j+1) (by omega)
      have c : ¬ partialSum a i (j+1) ≤ p-1 :=
        fun t => Nat.not_succ_le_self j ((hn i _ _).mpr t)
      omega
    have used : ∃ x < j, a i x = p - partialSum a i j := by
      by_contra! miss
      have legal : allowed a i j (p - partialSum a i j) := by
        refine ⟨by omega, miss, ?_⟩
        rw [Nat.add_sub_of_le (by omega : partialSum a i j ≤ p)]
        exact fun s hs => free s hs.le
      have := (g i j).2 legal
      rw [sum_step] at next
      omega
    obtain ⟨x,hx,ex⟩ := used
    refine mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨hit_mono hn i (by omega : A ≤ p-1),
      Nat.lt_succ_of_le (hit_mono hn i (by omega : p-1 ≤ B))⟩,
      mem_image.mpr ⟨x, mem_range.mpr hx, ?_⟩⟩
    rw [ex]
    omega
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact sum_le_sum fun j _ => card_image_le.trans (card_range j).le

theorem sum_stairs (k : ℕ) : ∑ j ∈ range (k+1), j = (k+1).choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ih, triangle_step]

theorem free_cap (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (i X : ℕ) : (F (i+1) X).card ≤ (n i X+1).choose 2 := by
  have b := packing g hn (F (i+1) X) i 0 X (by
    intro p hp
    obtain ⟨pos, le, av⟩ := (hf _ _ _).mp hp
    exact ⟨pos, le, fun s hs => av s (Nat.lt_succ_of_le hs)⟩)
  rw [← sum_stairs]
  apply b.trans
  exact sum_le_sum_of_subset fun j hj => mem_range.mpr (mem_Ico.mp hj).2

theorem rank_spacing (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {i r : ℕ} (hi : i ≤ r) : (r-i+1).choose 2 + 1 ≤ (F i (a r 0)).card := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have inc : a r 0 ∈ F r (a r 0) := by
      rw [hf]
      refine ⟨(g r 0).1.1, le_rfl, ?_⟩
      simpa [partialSum] using (g r 0).1.2.2
    have := card_pos.mpr ⟨_, inc⟩
    simpa using this
  | of_succ i hi ih =>
    have b := free_cap g hn hf i (a r 0)
    have h : r-(i+1) < n i (a r 0) :=
      triangle_strict.lt_iff_lt.mp (ih.trans b)
    rw [split_free g hn hf, show r-i+1 = r-(i+1)+2 by omega, triangle_step]
    omega

theorem first_free (g : greedy a) (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {i X p : ℕ} (hp : p ∈ F i X) : a i 0 ≤ p := by
  obtain ⟨pos, _, av⟩ := (hf _ _ _).mp hp
  apply (g i 0).2
  exact ⟨pos, by simp, by simpa [partialSum] using av⟩

theorem start_spacing (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {i r : ℕ} (hi : i ≤ r) : a i 0 + (r-i+1).choose 2 ≤ a r 0 := by
  have s : F i (a r 0) ⊆ Icc (a i 0) (a r 0) := by
    intro p hp
    exact mem_Icc.mpr ⟨first_free g hf hp, ((hf _ _ _).mp hp).2.1⟩
  have c := (rank_spacing g hn hf hi).trans (card_le_card s)
  rw [Nat.card_Icc] at c
  omega

/-- Before row m, the unoccupied sites and the earlier hits partition [1,X]. -/
theorem balance (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (m X : ℕ) : (F m X).card + (∑ i ∈ range m, n i X) = X := by
  induction m with
  | zero =>
    have e : F 0 X = Icc 1 X := by
      ext p
      simp [hf, mem_Icc]
      omega
    rw [e, Nat.card_Icc, range_zero, sum_empty]
    omega
  | succ m ih =>
    rw [split_free g hn hf] at ih
    rw [sum_range_succ]
    omega

theorem count_top (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    {X j : ℕ} (h : X ≤ (j+1).choose 2) (i : ℕ) : n i X ≤ j :=
  triangle_strict.le_iff_le.mp
    ((sum_floor g i _).trans (((hn i X _).mp le_rfl).trans h))

theorem triangle_free (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (i k : ℕ) : (k+1).choose 2 + i + k*i ≤ (F i ((k+2*i+1).choose 2)).card := by
  let X := (k+2*i+1).choose 2
  have c := balance g hn hf i X
  have b : (∑ s ∈ range i, n s X) ≤ i * (k+2*i) := by
    calc
      _ ≤ ∑ _s ∈ range i, (k+2*i) := sum_le_sum fun s _ => count_top g hn le_rfl s
      _ = _ := by simp
  have e : X = (k+1).choose 2 + i + k*i + i*(k+2*i) := by
    have t : 2 * X = 2*((k+1).choose 2 + i + k*i + i*(k+2*i)) := by
      unfold X
      rw [twice_tri, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, twice_tri]
      ring
    omega
  change _ ≤ (F i X).card
  omega

theorem first_top (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {i : ℕ} (hi : 0 < i) : a i 0 ≤ (2*i+1).choose 2 := by
  have low := triangle_free g hn hf i 0
  simp only [zero_add, zero_mul, add_zero] at low
  obtain ⟨p, hp⟩ := card_pos.mp (lt_of_lt_of_le (by omega) low)
  exact (first_free g hf hp).trans ((hf _ _ _).mp hp).2.1

theorem sum_top (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (i k : ℕ) : partialSum a i k ≤ (k+2*i+1).choose 2 := by
  let X := (k+2*i+1).choose 2
  apply (hn i X k).mp
  by_contra! h
  have c := triangle_free g hn hf i k
  change _ ≤ (F i X).card at c
  rw [split_free g hn hf] at c
  have b := free_cap g hn hf i X
  have d : (n i X+2).choose 2 ≤ (k+1).choose 2 :=
    triangle_strict.monotone (show n i X+1 ≤ k from h)
  rw [triangle_step] at d
  omega

theorem counted (u : Finset ℕ) (c : ℕ) : (∑ _i ∈ u, c) = u.card * c := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, ih, Nat.add_mul, one_mul, Nat.add_comm]

/-- The first m rows also consume space above H. Every remaining free site
lies in one of their intervening gaps, with at most U such sites per gap. -/
theorem local_gain (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m r H U : ℕ} (mr : m ≤ r) (hm : H < a m 0)
    (ht : a r 0 ≤ (U+1).choose 2) :
    (U+m) * ((r-m+1).choose 2 + 1) ≤ U * (a r 0-H+m) := by
  let f := a r 0
  let A := (F m f).card
  have Hf : H < f := lt_of_lt_of_le hm ((first_increasing g).monotone mr)
  have cut : F m H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h1 := first_free g hf hp
    have h2 := ((hf _ _ _).mp hp).2.1
    omega
  have each (i : ℕ) (hi : i < m) : A + U*n i H ≤ U*n i f + U := by
    have d := packing g hn (F m f) i H f (by
      intro p hp
      obtain ⟨_, hle, hav⟩ := (hf _ _ _).mp hp
      exact ⟨lt_of_lt_of_le hm (first_free g hf hp), hle, fun s hs => hav s (hs.trans_lt hi)⟩)
    have b : A ≤ ∑ _j ∈ Ico (n i H) (n i f+1), U := by
      apply d.trans
      exact sum_le_sum fun j hj =>
        (Nat.le_of_lt_succ (mem_Ico.mp hj).2).trans (count_top g hn ht i)
    rw [counted, Nat.card_Ico, Nat.mul_comm] at b
    have lower := hit_mono hn i Hf.le
    have e := congrArg (fun x => U*x)
      (Nat.sub_add_cancel (show n i H ≤ n i f + 1 by omega))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at e
    omega
  have total := sum_le_sum (s := range m) (fun i hi => each i (mem_range.mp hi))
  rw [sum_add_distrib, sum_add_distrib, counted, counted, card_range, ← mul_sum, ← mul_sum] at total
  have high : A + (∑ i ∈ range m, n i f) = f := balance g hn hf m f
  have low := balance g hn hf m H
  rw [cut, card_empty, zero_add] at low
  rw [low] at total
  have c : (r-m+1).choose 2 + 1 ≤ A := rank_spacing g hn hf mr
  apply (Nat.mul_le_mul_left (U+m) c).trans
  change _ ≤ U * (f-H+m)
  rw [Nat.add_mul, Nat.mul_add]
  have one := congrArg (fun x => U*x) high
  have two := congrArg (fun x => U*x) (Nat.sub_add_cancel Hf.le)
  rw [Nat.mul_add] at one two
  rw [Nat.mul_comm m U] at total
  omega

/-- For a first entry at most H, every hit above T(H) and below T(f)
is already in the triangular part. Row zero uses an unshifted index. -/
theorem tail_form (g : greedy a) {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {i j : ℕ} (hi : i < m) (h : (H+1).choose 2 < partialSum a i j)
    (b : partialSum a i j < (a r 0+1).choose 2) :
    (if i = 0 then 0 else if i = 2 then 2 else a i 0-1) ≤ H ∧
    partialSum a i j + (if i = 0 then 0 else if i = 2 then 2 else a i 0-1) =
      (j + (if i = 0 then 0 else 1) + 1).choose 2 := by
  have small := lo i hi
  constructor
  · split_ifs <;> omega
  by_cases iz : i = 0
  · subst i
    simp [zero_sum g]
  have jl : j < a r 0 := triangle_strict.lt_iff_lt.mp ((sum_floor g i j).trans_lt b)
  have hj : a i 0 - 1 ≤ j := by
    by_contra! lt
    have ap := (g i 0).1.1
    have e := tails i (hi.trans_le mr) (by omega) (a i 0-1) le_rfl
      (by have := (first_increasing g) (hi.trans_le mr); change a i 0 < a r 0 at this; omega)
    have h1 := sum_increasing g i lt
    have h2 : (a i 0-1+2).choose 2 ≤ (H+1).choose 2 :=
      triangle_strict.monotone (show a i 0-1+1 ≤ H by omega)
    omega
  rw [if_neg iz, if_neg iz]
  exact tails i (hi.trans_le mr) (by omega) j hj jl

theorem tri_sep {p q u : ℕ} (up : u ≤ p) (pq : p ≤ q) :
    (p+1).choose 2 + (q-p)*u ≤ (q+1).choose 2 := by
  induction q, pq using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [triangle_step, show q+1-p = q-p+1 by omega, Nat.add_mul, one_mul]
    omega

theorem spread_tail (g : greedy a) {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {i x y k : ℕ} (hi : i < m) (hk : H ≤ k) (hxy : x ≤ y)
    (h : (k+1).choose 2 < partialSum a i x)
    (b : partialSum a i y < (a r 0+1).choose 2) :
    partialSum a i x + (y-x)*k ≤ partialSum a i y := by
  have hit := (sum_increasing g i).monotone hxy
  have low : (H+1).choose 2 < partialSum a i x :=
    lt_of_le_of_lt (triangle_strict.monotone hk) h
  have hx := (tail_form g tails mr lo hH hi low (hit.trans_lt b)).2
  have hy := (tail_form g tails mr lo hH hi (low.trans_le hit) b).2
  let d := (if i = 0 then 0 else 1)
  have l : k ≤ x+d := by
    apply triangle_strict.le_iff_le.mp
    change _ ≤ (x+(if i = 0 then 0 else 1)+1).choose 2
    omega
  have t := tri_sep l (Nat.add_le_add_right hxy d)
  rw [show y+d-(x+d) = y-x by omega] at t
  unfold d at t
  omega

theorem first_over (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (i X : ℕ) : X < partialSum a i (n i X+1) := by
  exact lt_of_not_ge fun e => Nat.not_succ_le_self _ ((hn i X _).mpr e)

theorem old_count (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {i k P Y : ℕ} (hi : i < m) (hk : H ≤ k)
    (h : (k+1).choose 2 ≤ P) (b : Y < (a r 0+1).choose 2) :
    n i Y - n i P ≤ 1 + (Y-P)/k := by
  by_cases e : n i P+1 ≤ n i Y
  · have hx := first_over hn i P
    have hy : partialSum a i (n i Y) ≤ Y := (hn _ _ _).mp le_rfl
    have s := spread_tail g tails mr lo hH hi hk e (h.trans_lt hx) (hy.trans_lt b)
    have c : n i Y - (n i P+1) ≤ (Y-P)/k :=
      (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by omega)
    omega
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt e)]
    exact Nat.zero_le _

/-- On a short interval the triangular levels of all settled blockers agree. -/
theorem level_unique {P R H u v w : ℕ}
    (base : (u+1).choose 2 ≤ P) (room : R+H ≤ u)
    (hv : P < (v+1).choose 2 ∧ (v+1).choose 2 ≤ P+R+H)
    (hw : P < (w+1).choose 2 ∧ (w+1).choose 2 ≤ P+R+H) : v = w := by
  have vu : u < v := triangle_strict.lt_iff_lt.mp (base.trans_lt hv.1)
  have wu : u < w := triangle_strict.lt_iff_lt.mp (base.trans_lt hw.1)
  rcases lt_trichotomy v w with h|h|h
  · have c : (v+2).choose 2 ≤ (w+1).choose 2 := triangle_strict.monotone h
    rw [triangle_step] at c
    omega
  · exact h
  · have c : (w+2).choose 2 ≤ (v+1).choose 2 := triangle_strict.monotone h
    rw [triangle_step] at c
    omega

theorem close_starts (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {P R G m b : ℕ} (big : R ≤ (b+1).choose 2) :
    ((range m).filter (fun i => P + a i 0 ≤ G ∧ G < P + R + a i 0)).card ≤ b+1 := by
  let t := (range m).filter (fun i => P + a i 0 ≤ G ∧ G < P + R + a i 0)
  change t.card ≤ b+1
  by_cases h : t.Nonempty
  · let j := t.min' h
    have hj : P + a j 0 ≤ G ∧ G < P + R + a j 0 := (mem_filter.mp (min'_mem _ h)).2
    have sub : t ⊆ Icc j (j+b) := by
      intro i hi
      have ji : j ≤ i := min'_le _ _ hi
      have h1 : P + a i 0 ≤ G := (mem_filter.mp hi).2.1
      have h2 := start_spacing g hn hf ji
      have e : i-j ≤ b := triangle_strict.le_iff_le.mp
        (show (i-j+1).choose 2 ≤ (b+1).choose 2 by omega)
      exact mem_Icc.mpr ⟨ji, by omega⟩
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

theorem short_old (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {P u R b : ℕ} (base : (u+1).choose 2 ≤ P) (room : R+H ≤ u)
    (big : R ≤ (b+1).choose 2) (t : Finset ℕ)
    (hit : ∀ x ∈ t, 0 < x ∧ x ≤ R ∧ P+x < (a r 0+1).choose 2 ∧
      ∃ i < m, ∃ j, P+x = partialSum a i j) :
    t.card ≤ b+3 := by
  have cast (x : ℕ) (hx : x ∈ t) : ∃ v, P < (v+1).choose 2 ∧ (v+1).choose 2 ≤ P+R+H ∧
      ((v+1).choose 2 = P+x ∨ (v+1).choose 2 = P+x+2 ∨
       ∃ i < m, (v+1).choose 2 + 1 = P+x+a i 0) := by
    obtain ⟨pos, le, cut, i, hi, j, e⟩ := hit x hx
    have up : (H+1).choose 2 ≤ P :=
      (triangle_strict.monotone (show H ≤ u by omega)).trans base
    obtain ⟨hd, he⟩ := tail_form g tails mr lo hH hi
      (show (H+1).choose 2 < partialSum a i j by omega) (by omega)
    refine ⟨j+(if i = 0 then 0 else 1), by omega, by omega, ?_⟩
    by_cases iz : i = 0
    · exact Or.inl (by rw [if_pos iz] at he; omega)
    by_cases it : i = 2
    · rw [if_neg iz, if_pos it] at he
      exact Or.inr (Or.inl (by omega))
    rw [if_neg iz, if_neg it] at he
    have ap := (g i 0).1.1
    exact Or.inr (Or.inr ⟨i, hi, by omega⟩)
  by_cases ht : t.Nonempty
  · obtain ⟨x, hx⟩ := ht
    obtain ⟨v, hv, lv, _⟩ := cast x hx
    let G := (v+1).choose 2
    let z := (range m).filter (fun i => P + a i 0 ≤ G ∧ G < P + R + a i 0)
    let w := z.image (fun i => G + 1 - (P+a i 0))
    have sub : t ⊆ insert (G-P) (insert (G-(P+2)) w) := by
      intro y hy
      obtain ⟨q, hq, lq, alt⟩ := cast y hy
      have eq := level_unique base room ⟨hv,lv⟩ ⟨hq,lq⟩
      subst q
      have pos := (hit y hy).1
      have le := (hit y hy).2.1
      rw [mem_insert, mem_insert]
      rcases alt with h|h|⟨i, hi, h⟩
      · exact Or.inl (by unfold G; omega)
      · exact Or.inr (Or.inl (by unfold G; omega))
      · right
        right
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, by unfold G; omega⟩,
          by unfold G; omega⟩
    have c : z.card ≤ b+1 := close_starts g hn hf big
    have d : w.card ≤ z.card := card_image_le
    have e := card_insert_le (G-P) (insert (G-(P+2)) w)
    have f := card_insert_le (G-(P+2)) w
    have l := card_le_card sub
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    omega

/-- Count blocked offsets by the number of earlier hits in their interval. -/
theorem count_offsets (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (s t : Finset ℕ) (P Y : ℕ)
    (hit : ∀ x ∈ t, 0 < x ∧ P+x ≤ Y ∧ ∃ i ∈ s, ∃ j, P+x = partialSum a i j) :
    t.card ≤ ∑ i ∈ s, (n i Y - n i P) := by
  let z := fun i => (Ioc (n i P) (n i Y)).image (fun j => partialSum a i j - P)
  have sub : t ⊆ s.biUnion z := by
    intro x hx
    obtain ⟨pos, le, i, hi, j, e⟩ := hit x hx
    have lo : n i P < j := by
      by_contra! h
      have := (hn i P j).mp h
      omega
    have top : j ≤ n i Y := (hn i _ _).mpr (by omega)
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, mem_Ioc.mpr ⟨lo, top⟩, by omega⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact sum_le_sum fun i _ => card_image_le.trans (Nat.card_Ioc _ _).le

/-- Consecutive hits give distinct future labels of total length at most Y-P. -/
theorem gaps (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (i P Y : ℕ) : ∃ t : Finset ℕ, t.card = n i Y - (n i P+1) ∧
      (∑ x ∈ t, x) ≤ Y-P ∧ ∀ x ∈ t, 0 < x ∧ (∀ j ≤ n i P, a i j ≠ x) := by
  let l := n i P + 1
  let d := n i Y
  refine ⟨(Ico l d).image (a i), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (injective_row g i), Nat.card_Ico]
  · rw [sum_image (injective_row g i).injOn]
    by_cases hd : l ≤ d
    · have low := first_over hn i P
      have high : partialSum a i d ≤ Y := (hn i _ _).mp le_rfl
      have e : partialSum a i l + (∑ j ∈ Ico l d, a i j) = partialSum a i d := by
        unfold partialSum
        rw [sum_range_add_sum_Ico _ hd]
      change P < partialSum a i l at low
      omega
    · rw [Ico_eq_empty_of_le (le_of_not_ge hd), sum_empty]
      exact Nat.zero_le _
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have lo : n i P < j := (mem_Ico.mp hj).1
    exact ⟨(g i j).1.1, fun k hk => (g i j).1.2.1 k (by omega)⟩

theorem long_count (t : Finset ℕ) {L R : ℕ} (pos : 0 < R)
    (budget : (∑ x ∈ t, x) ≤ L) : (t.filter (fun x => R < x)).card ≤ L/R := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [← counted]
  apply le_trans _ ((sum_le_sum_of_subset (filter_subset (fun x => R < x) t)).trans budget)
  exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le

/-- For a future gap x there are at most x steps with current label ≤ x. -/
theorem misses (g : greedy a) (i : ℕ) (s t : Finset ℕ) :
    (∑ j ∈ s, (t.filter fun x => a i j ≤ x).card) ≤ ∑ x ∈ t, x := by
  have count (x : ℕ) : (s.filter fun j => a i j ≤ x).card ≤ x := by
    have sub : ((s.filter fun j => a i j ≤ x).image (a i)) ⊆ Icc 1 x := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr ⟨(g i j).1.1, (mem_filter.mp hj).2⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ (injective_row g i), Nat.card_Icc] at c
    omega
  have switch : (∑ j ∈ s, (t.filter fun x => a i j ≤ x).card) =
      ∑ x ∈ t, (s.filter fun j => a i j ≤ x).card := by
    have aux (u : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
        (u.filter p).card = ∑ z ∈ u, if p z then 1 else 0 := by
      rw [← sum_filter, counted, Nat.mul_one]
    simp only [aux]
    exact sum_comm
  rw [switch]
  exact sum_le_sum fun x _ => count x

/-- A positive unused label smaller than the chosen label was blocked. -/
theorem forced (g : greedy a) {i j x : ℕ}
    (pos : 0 < x) (free : ∀ l < j, a i l ≠ x) (lt : x < a i j) :
    ∃ h < i, ∃ v, partialSum a i j + x = partialSum a h v := by
  by_contra! none
  have legal : allowed a i j x := ⟨pos, free, fun s hs k _ => none s hs k⟩
  exact (not_le_of_gt lt) ((g i j).2 legal)

/-- At one test step, split future gaps into missed comparisons, large gaps,
short settled hits and blockers from the remaining rows. -/
theorem witness_step (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {i u R b j P : ℕ} (room : R+H ≤ u) (big : R ≤ (b+1).choose 2)
    (t : Finset ℕ) (fresh : ∀ x ∈ t, 0 < x ∧ ∀ j ≤ n i P, a i j ≠ x)
    (loJ : u ≤ j) (hj : j ≤ n i P) (hiJ : partialSum a i (j+1) < (a r 0+1).choose 2) :
    t.card ≤ (t.filter fun x => a i j ≤ x).card + (t.filter fun x => R < x).card +
      (b+3) + ∑ h ∈ Ico m i, (n h (partialSum a i (j+1)) - n h (partialSum a i j)) := by
  classical
  let p := partialSum a i j
  let z := a i j
  let old := fun x => ∃ h < m, ∃ q, p+x = partialSum a h q
  let skip := t.filter fun x => z ≤ x
  let far := t.filter fun x => R < x
  let close := t.filter fun x => x < z ∧ x ≤ R ∧ old x
  let rest := t.filter fun x => x < z ∧ ¬ old x
  have step : partialSum a i (j+1) = p+z := sum_step a i j
  have base : (u+1).choose 2 ≤ p := (triangle_strict.monotone loJ).trans (sum_floor g i j)
  have c : close.card ≤ b+3 := by
    apply short_old g hn hf tails mr lo hH base room big
    intro x hx
    obtain ⟨hx, l, le, hit⟩ := mem_filter.mp hx
    exact ⟨(fresh x hx).1, le, by omega, hit⟩
  have d := count_offsets hn (Ico m i) rest p (partialSum a i (j+1)) (by
    intro x hx
    obtain ⟨hx, l, no⟩ := mem_filter.mp hx
    obtain ⟨pos, free⟩ := fresh x hx
    obtain ⟨h, hi, v, e⟩ := forced g pos (fun y hy => free y (hy.le.trans hj)) l
    have mh : m ≤ h := le_of_not_gt (fun lt => no ⟨h,lt,v,e⟩)
    exact ⟨pos, by omega, h, mem_Ico.mpr ⟨mh, hi⟩, v, e⟩)
  have cover : t ⊆ skip ∪ far ∪ close ∪ rest := by
    intro x hx
    by_cases h : z ≤ x
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))))))
    by_cases l : R < x
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,l⟩))))))
    by_cases e : old x
    · exact mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_filter.mpr ⟨hx, by omega, by omega, e⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx, by omega, e⟩))
  have coverCount := (card_le_card cover).trans (card_union_le _ _)
  have left := card_union_le (skip ∪ far) close
  have left' := card_union_le skip far
  change t.card ≤ skip.card + far.card + (b+3) +
    ∑ h ∈ Ico m i, (n h (partialSum a i (j+1)) - n h p)
  omega

/-- Summing differences of counts over the test steps charges no hit twice. -/
theorem nat_telescope (f : ℕ → ℕ) (h : Monotone f) (u A : ℕ) :
    (∑ j ∈ Ico u (u+A), (f (j+1) - f j)) + f u = f (u+A) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega : u ≤ u+A)]
    have := h (show u+A ≤ u+A+1 by omega)
    omega

theorem count_bottom (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {X j : ℕ} (h : (j+1).choose 2 ≤ X) (i : ℕ) : j ≤ n i X + 2*i := by
  by_cases e : 2*i ≤ j
  · have t : j-2*i ≤ n i X := by
      apply (hn i X _).mpr
      have b := sum_top g hn hf i (j-2*i)
      rw [Nat.sub_add_cancel e] at b
      exact b.trans h
    omega
  · omega

theorem cross_count (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    (u A m i r : ℕ) (hi : i < r) :
    (∑ j ∈ Ico u (u+A), ∑ h ∈ Ico m i,
      (n h (partialSum a i (j+1)) - n h (partialSum a i j))) ≤ (i-m)*(A+4*r) := by
  rw [sum_comm]
  have each (h : ℕ) (hh : h ∈ Ico m i) :
      (∑ j ∈ Ico u (u+A), (n h (partialSum a i (j+1)) -
        n h (partialSum a i j))) ≤ A+4*r := by
    let f := fun j => n h (partialSum a i j)
    have hh' := (mem_Ico.mp hh).2
    have inc : Monotone f := (hit_mono hn h).comp (sum_increasing g i).monotone
    have t := nat_telescope f inc u A
    have high := count_top g hn (sum_top g hn hf i (u+A)) h
    have low := count_bottom g hn hf (sum_floor g i u) h
    unfold f at t
    omega
  have c := sum_le_sum each
  rw [counted, Nat.card_Ico] at c
  exact c

/-- Average over A steps of row i. A later window cannot contain many
hits of this row without forcing many rejections in the test interval. -/
theorem future_count (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {i u R b A P Y k : ℕ} (ir : i < r)
    (room : R+H ≤ u) (big : R ≤ (b+1).choose 2) (pos : 0 < R)
    (enough : u+A+2*r ≤ k) (kf : k < a r 0) (low : (k+1).choose 2 ≤ P) :
    A * (n i Y - n i P) ≤ (Y-P) + A*((Y-P)/R) + A*(b+4) + (i-m)*(A+4*r) := by
  obtain ⟨t, card, budget, fresh⟩ := gaps g hn i P Y
  have top : partialSum a i (u+A) ≤ (k+1).choose 2 :=
    (sum_top g hn hf i _).trans (triangle_strict.monotone (show u+A+2*i ≤ k by omega))
  have step (j : ℕ) (hj : j ∈ Ico u (u+A)) :
      t.card ≤ (t.filter fun x => a i j ≤ x).card + (t.filter fun x => R < x).card +
        (b+3) + ∑ h ∈ Ico m i, (n h (partialSum a i (j+1)) - n h (partialSum a i j)) := by
    obtain ⟨loJ, ht⟩ := mem_Ico.mp hj
    have h1 : partialSum a i (j+1) ≤ (k+1).choose 2 :=
      ((sum_increasing g i).monotone ht).trans top
    have h2 : j ≤ n i P := (hn i P _).mpr
      (((sum_increasing g i).monotone ht.le).trans (top.trans low))
    have h3 : partialSum a i (j+1) < (a r 0+1).choose 2 :=
      h1.trans_lt (triangle_strict kf)
    exact witness_step g hn hf tails mr lo hH room big t fresh loJ h2 h3
  have total := sum_le_sum step
  rw [counted, sum_add_distrib, sum_add_distrib, sum_add_distrib, counted, counted,
    Nat.card_Ico, Nat.add_sub_cancel_left] at total
  have b1 := (misses g i (Ico u (u+A)) t).trans budget
  have b2 := Nat.mul_le_mul_left A (long_count t pos budget)
  have b3 := cross_count g hn hf u A m i r ir
  have c : n i Y - n i P ≤ t.card + 1 := by omega
  have c' := Nat.mul_le_mul_left A c
  rw [Nat.mul_add, Nat.mul_one] at c'
  rw [show b+4 = b+3+1 by omega, Nat.mul_add A (b+3) 1, Nat.mul_one]
  omega

/-- Each pair of unsettled rows contributes once to the last term. -/
theorem stairs {m r : ℕ} (mr : m ≤ r) :
    (∑ i ∈ Ico m r, (i-m)) = (r-m).choose 2 := by
  induction r, mr using Nat.le_induction with
  | base => simp
  | succ r le ih =>
    rw [sum_Ico_succ_top le, ih, show r+1-m = (r-m)+1 by omega,
      Nat.choose_succ_succ' (r-m) 1, Nat.choose_one_right, Nat.add_comm]

/-- A bound with free parameters. Only the second group of rows needs
the rejection argument. Summing over these rows yields a binomial term. -/
theorem all_hits (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m r H : ℕ} (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (mr : m ≤ r) (lo : ∀ i < m, a i 0 ≤ H) (hH : 2 ≤ H)
    {u R b A P Y k : ℕ} (room : R+H ≤ u) (big : R ≤ (b+1).choose 2) (pos : 0 < R)
    (enough : u+A+2*r ≤ k) (kf : k < a r 0) (low : (k+1).choose 2 ≤ P)
    (top : Y < (a r 0+1).choose 2) :
    A * (∑ i ∈ range r, (n i Y - n i P)) ≤
      A * (m * (1 + (Y-P)/k)) +
      (r-m) * ((Y-P) + A*((Y-P)/R) + A*(b+4)) + (r-m).choose 2 * (A+4*r) := by
  have small := sum_le_sum (s := range m) (fun i hi =>
    old_count g hn tails mr lo hH (mem_range.mp hi) (show H ≤ k by omega) low top)
  rw [counted, card_range] at small
  have large := sum_le_sum (s := Ico m r) (fun i hi =>
    future_count g hn hf tails mr lo hH (Y := Y) (mem_Ico.mp hi).2 room big pos enough kf low)
  rw [← mul_sum, sum_add_distrib, counted, Nat.card_Ico, ← sum_mul, stairs mr] at large
  rw [← sum_range_add_sum_Ico _ mr, Nat.mul_add, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left A small) large

/-- Failure needs at least f-k-1 blockers. The entire window lies below T(f). -/
theorem failure_count (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    {r k : ℕ} (kp : 0 < k) (kf : k+2 < a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0)
    (bad : ¬ (∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
      ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j)) :
    partialSum a r k + (a r 0-2) < (a r 0+1).choose 2 ∧
    a r 0 ≤ k+1 + ∑ i ∈ range r,
      (n i (partialSum a r k + (a r 0-2)) - n i (partialSum a r k)) := by
  let f := a r 0
  let P := partialSum a r k
  let w := (Ico 1 k).image (a r)
  let t := Icc 1 (f-2) \ w
  have hw : w ⊆ Icc 1 (f-2) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨ip, ik⟩ := mem_Ico.mp hi
    have h := old i ip ik
    exact mem_Icc.mpr ⟨(g r i).1.1, by unfold f; omega⟩
  have size : t.card + (k-1) = f-2 := by
    have c := card_sdiff_add_card_eq_card hw
    rw [Nat.card_Icc] at c
    have e : w.card = k-1 := by
      unfold w
      rw [card_image_of_injective _ (injective_row g r), Nat.card_Ico]
    change t.card + w.card = _ at c
    omega
  change k+2 < f at kf
  have legal (v : ℕ) (hv : v ∈ t) : 0 < v ∧ v+1 < f ∧ ∀ i < k, a r i ≠ v := by
    obtain ⟨b, miss⟩ := mem_sdiff.mp hv
    obtain ⟨vp, small⟩ := mem_Icc.mp b
    refine ⟨vp, by omega, ?_⟩
    intro i hi e
    by_cases iz : i = 0
    · subst i
      change f = v at e
      omega
    · exact miss (mem_image.mpr ⟨i, mem_Ico.mpr ⟨by omega, hi⟩, e⟩)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨vp, small, fresh⟩ := legal v hv
  have cap := (candidate_sum g kp (show k+1 < a r 0 from Nat.lt_of_succ_lt kf)
    old vp small fresh).1
  constructor
  · change partialSum a r k + (f-2) < (f+1).choose 2
    change partialSum a r k + v + (f-1) ≤ (f+1).choose 2 at cap
    omega
  have bound := count_offsets hn (range r) t P (P+(f-2)) (by
    intro x hx
    obtain ⟨pos, sm, unused⟩ := legal x hx
    refine ⟨pos, by omega, ?_⟩
    by_contra! no
    exact bad ⟨x, pos, sm, unused, fun s hs j _ _ => no s (mem_range.mpr hs) j⟩)
  change f ≤ k+1 + ∑ i ∈ range r, (n i (P+(f-2)) - n i P)
  omega

/- Integer scales for the first half. -/
theorem scale_exists {r : ℕ} (hr : 32 ≤ r) :
    ∃ z : ℕ, (z-1)*(z-1)*(z-1) < r*r ∧ r*r ≤ z*z*z := by
  have ex : ∃ z : ℕ, r*r ≤ z*z*z := ⟨r, Nat.le_mul_of_pos_right _ (by omega)⟩
  let z := Nat.find ex
  have h : r*r ≤ z*z*z := Nat.find_spec ex
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  have h0 : 0 < z := by
    by_contra! t
    rw [show z = 0 by omega, zero_mul, zero_mul] at h
    omega
  refine ⟨z, ?_, h⟩
  exact Nat.lt_of_not_ge (Nat.find_min ex (show z-1 < z by omega))

theorem scale_bounds {r z : ℕ} (hr : 32 ≤ r) (zr : r*r ≤ z*z*z) :
    4 ≤ z ∧ r ≤ z*z := by
  have hz : 4 ≤ z := by
    by_contra! l
    have t : z ≤ 3 := by omega
    have a := Nat.mul_le_mul (Nat.mul_le_mul t t) t
    have b := Nat.mul_le_mul hr hr
    omega
  refine ⟨hz, ?_⟩
  have d := zr.trans (Nat.mul_le_mul_left (z*z) (Nat.le_mul_of_pos_right z (by omega : 0 < z)))
  by_contra! l
  exact (not_lt_of_ge d) (Nat.mul_lt_mul_of_lt_of_lt l l)

theorem cut_rows {r H : ℕ} (hf : H < a r 0) :
    ∃ m, m ≤ r ∧ H < a m 0 ∧ ∀ i < m, a i 0 ≤ H := by
  have e : ∃ i, H < a i 0 := ⟨r, hf⟩
  exact ⟨Nat.find e, Nat.find_min' e hf, Nat.find_spec e,
    fun i hi => le_of_not_gt (Nat.find_min e hi)⟩

/-- At the first triangular level U reaching f, U² is at most 49(f-k)/12
in the first half. This keeps the rank estimate effective when f is small. -/
theorem height_choice (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r k m : ℕ} (hr : 32 ≤ r) (mr : m ≤ r) (hm : 49 ≤ m) (early : 2*k ≤ a r 0) :
    ∃ U, r ≤ U ∧ U ≤ 2*r ∧ a r 0 ≤ (U+1).choose 2 ∧
      12*(U*U) ≤ 49*(a r 0-k) := by
  have e : ∃ j : ℕ, a r 0 ≤ (j+1).choose 2 := ⟨2*r, first_top g hn hf (by omega)⟩
  let U := Nat.find e
  have b : a r 0 ≤ (U+1).choose 2 := Nat.find_spec e
  have top : U ≤ 2*r := Nat.find_min' e (first_top g hn hf (by omega))
  have lower := start_spacing g hn hf (Nat.zero_le r)
  rw [Nat.sub_zero] at lower
  have ru : r ≤ U := triangle_strict.le_iff_le.mp (show (r+1).choose 2 ≤ (U+1).choose 2 by omega)
  refine ⟨U, ru, top, b, ?_⟩
  have d : (U-1+1).choose 2 < a r 0 := Nat.lt_of_not_ge (Nat.find_min e (show U-1 < U by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ U)] at d
  have q := twice_tri U
  rw [Nat.choose_succ_succ' U 1, Nat.choose_one_right] at q
  change 2*(U + U.choose 2) = U*(U+1) at q
  have sq : U*U ≤ 4*(a r 0-k)+U := by
    have f : a r 0 ≤ 2*(a r 0-k) := by omega
    linarith only [d,q,f]
  have a1 := Nat.mul_le_mul_right U (show 49 ≤ U by omega)
  linarith only [a1,sq]

theorem bulk (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {m H z : ℕ} (hz : 4 ≤ z) (high : 648*(z*z) ≤ H)
    (hm : H < a m 0) : 18*z ≤ m := by
  have pos : 0 < m := by
    by_contra! l
    have one := OMA.R_oeis_a399908_R1.zero_row g 0
    have zp := Nat.mul_le_mul hz hz
    rw [show m = 0 by omega, one] at hm
    omega
  have b := first_top g hn hf pos
  by_contra! lt
  have e : (2*m+1) * (2*m+1) ≤ (36*z)*(36*z) :=
    Nat.mul_le_mul (by omega) (by omega)
  linarith only [e, high, hm, b, twice_tri (2*m), Nat.zero_le m]

/- We use A = 8 z² tests and a short-gap cutoff R = 2 z². -/
theorem bulk_cost {s r z : ℕ} (sr : s ≤ r) (zr : r*r ≤ z*z*z) :
    2*(s.choose 2 * (8*(z*z)+4*r)) ≤ 8*(z*z)*(2*(s+1).choose 2) + 4*(z*z)*(s*z) := by
  have e : (s+1).choose 2 = s + s.choose 2 := by
    rw [Nat.choose_succ_succ' s 1, Nat.choose_one_right]
  have d : 2*s.choose 2 ≤ s*r := by
    have t := twice_tri s
    rw [e] at t
    nlinarith only [t, Nat.mul_le_mul_left s sr, Nat.zero_le s]
  have k : s.choose 2 * (4*r) ≤ z*z*(2*s*z) := by
    linarith only [Nat.mul_le_mul_right r d, Nat.mul_le_mul_left s zr]
  linarith only [k, Nat.mul_le_mul_left (z*z) (show s.choose 2 ≤ (s+1).choose 2 by omega)]

theorem dense_count {W k L s r z m B : ℕ} (hp : 0 < k) (hz : 4 ≤ z)
    (zr : r*r ≤ z*z*z) (sr : s ≤ r) (f : L ≤ 2*(r*r)) (lf : L ≤ W+k)
    (bad : W ≤ 1 + B)
    (all : 8*(z*z)*B ≤ 8*(z*z)*(m*(1+L/k)) +
        s*(L + 8*(z*z)*(L/(2*(z*z))) + 8*(z*z)*(2*z+4)) + s.choose 2 * (8*(z*z)+4*r)) :
    2*W ≤ 2*(s+1).choose 2 + 7*s*z + (4*m+8*s+2) + 2*m*(W/k) := by
  have positive : 0 < z*z := by positivity
  have q : L/k ≤ W/k+1 := by
    have t : L/k ≤ (W+k)/k := Nat.div_le_div_right lf
    rwa [Nat.add_div_right _ hp] at t
  have cost : L + 8*(z*z)*(L/(2*(z*z))) + 8*(z*z)*(2*z+4) ≤ z*z*(26*z+32) := by
    linarith only [f, zr, Nat.mul_div_le L (2*(z*z))]
  have b : 2*B ≤ 2*(s+1).choose 2 + 7*s*z + (4*m+8*s) + 2*m*(W/k) := by
    apply Nat.le_of_mul_le_mul_left _ positive
    linarith only [all, bulk_cost sr zr, Nat.mul_le_mul_left s cost,
      Nat.mul_le_mul_left (z*z*m) q]
  omega

/-- The rank saving exceeds the cost of the witnesses when m ≥ 18z. -/
theorem settle_contra {U m s k W z : ℕ} (hz : 200 ≤ z) (hm : 18*z ≤ m)
    (span : m+s ≤ U) (sq : 12*(U*U) ≤ 49*W)
    (wp : 0 < W) (enough : 100*(U+m) ≤ k)
    (gain' : (U+m)*((s+1).choose 2 + 1) ≤ U*(W+13*(z*z)))
    (cover : 2*W ≤ 2*(s+1).choose 2 + 7*s*z + (4*m+8*s+2) + 2*m*(W/k)) :
    False := by
  have div : 100*(U+m)*(m*(W/k)) ≤ m*W := by
    have d := (Nat.mul_le_mul_right (W/k) enough).trans (Nat.mul_div_le W k)
    linarith only [Nat.mul_le_mul_left m d]
  have p : (U+m)*s ≤ U*U := by
    linarith only [Nat.mul_le_mul_left (U+m) span, Nat.zero_le (m*m)]
  have c : (U+m)*(4*m+8*s+2) ≤ 2*U*(10*U) := Nat.mul_le_mul (by omega) (by omega)
  have bound : 198*m*W ≤ 860*(U*U)*z := by
    have hu : 52*z ≤ 3*U := by omega
    linarith only [div, Nat.mul_le_mul_right z p, c, gain',
      Nat.mul_le_mul_left (U+m) cover, Nat.mul_le_mul_left (U*U) hz,
      Nat.mul_le_mul_right (U*z) hu, Nat.zero_le U, Nat.zero_le m]
  have pos : 0 < z*W := Nat.mul_pos (by omega) wp
  linarith only [Nat.mul_le_mul_right W hm, bound, Nat.mul_le_mul_right z sq, pos]

/-- No first failure in the first half once k reaches 660 z². -/
theorem tight_early (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r : ℕ} (hr : 32 ≤ r) (f : a r 0 ≤ r*(2*r-2)+1)
    (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    {k : ℕ} (kp : 0 < k) (kf : k+2 < a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0)
    {z : ℕ} (zr : r*r ≤ z*z*z)
    (large : 660*(z*z) ≤ k) (early : 2*k ≤ a r 0) :
    ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
      ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j := by
  by_contra bad
  obtain ⟨top, blockedTotal⟩ := failure_count g hn kp kf old bad
  obtain ⟨hz, rz⟩ := scale_bounds hr zr
  let H := k - (2*r+10*(z*z))
  let u := H + 2*(z*z)
  have zp : 0 < z*z := Nat.mul_pos (by omega) (by omega)
  have high : 648*(z*z) ≤ H := by unfold H; omega
  obtain ⟨m, mr, hm, lo⟩ := cut_rows (show H < a r 0 by unfold H; omega)
  have mz := bulk g hn hf hz high hm
  obtain ⟨U, ru, ur, hu, sq⟩ := height_choice g hn hf hr mr (by omega : 49 ≤ m) early
  have gain' := local_gain g hn hf mr hm hu
  have big : 2*(z*z) ≤ (2*z+1).choose 2 := by
    linarith only [twice_tri (2*z), Nat.zero_le z]
  have enough : u+8*(z*z)+2*r ≤ k := by unfold u H; omega
  have total := all_hits g hn hf tails mr lo (by omega)
    (show 2*(z*z)+H ≤ u by unfold u; omega) big (by omega) enough (by omega : k < a r 0)
    (sum_floor g r k) top
  rw [Nat.add_sub_cancel_left] at total
  have cap : a r 0 ≤ 2 * (r*r) + 1 := by
    have e := Nat.mul_le_mul_left r (show 2*r-2 ≤ 2*r by omega)
    linarith only [f, e]
  have zlarge : 200 ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ zp
    omega
  have simple := dense_count (W := a r 0-k) kp hz zr (by omega : r-m ≤ r)
    (by omega : a r 0-2 ≤ 2*(r*r)) (by omega) (by omega) total
  apply settle_contra zlarge mz (by omega : m+(r-m) ≤ U) sq (by omega)
    (by omega : 100*(U+m) ≤ k) _ simple
  apply gain'.trans
  apply Nat.mul_le_mul_left
  unfold H
  omega

/-- If each selected step rejected C labels, it used at least C distinct
earlier hits. Count the available hits over the interval of steps. -/
theorem supply (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r u d C : ℕ} (q : Finset ℕ) (sub : q ⊆ Ico u (u+d))
    (sq : ∀ j ∈ q, ∃ t : Finset ℕ, C ≤ t.card ∧
      ∀ x ∈ t, 0 < x ∧ x < a r j ∧ ∀ l < j, a r l ≠ x) :
    q.card*C ≤ r*(d+4*(r+1)) := by
  let w := fun j => ∑ h ∈ Ico 0 r, (n h (partialSum a r (j+1)) - n h (partialSum a r j))
  have e (j : ℕ) (hj : j ∈ q) : C ≤ w j := by
    obtain ⟨t, low, good⟩ := sq j hj
    apply low.trans
    apply count_offsets hn (Ico 0 r) t (partialSum a r j) (partialSum a r (j+1))
    intro x hx
    obtain ⟨pos, lt, free⟩ := good x hx
    obtain ⟨i, hi, l, eq⟩ := forced g pos free lt
    exact ⟨pos, by rw [sum_step]; omega, i, mem_Ico.mpr ⟨Nat.zero_le _, hi⟩, l, eq⟩
  have a1 := sum_le_sum e
  rw [counted] at a1
  have a2 := cross_count g hn hf u d 0 r (r+1) (by omega)
  rw [Nat.sub_zero] at a2
  exact a1.trans ((sum_le_sum_of_subset sub).trans a2)

theorem holes (a : ℕ → ℕ → ℕ) (r j B : ℕ) :
    B ≤ (Icc 1 B \ (range j).image (a r)).card + j := by
  let t := Icc 1 B
  let v := (range j).image (a r)
  have sub : t ⊆ (t \ v) ∪ v := by
    intro x hx
    by_cases e : x ∈ v
    · exact mem_union.mpr (Or.inr e)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, e⟩))
  have c := (card_le_card sub).trans (card_union_le _ _)
  have e : t.card = B := by unfold t; rw [Nat.card_Icc]; omega
  have b : v.card ≤ j := card_image_le.trans (card_range j).le
  change B ≤ (t \ v).card + j
  omega

/- A row must use at least k-B labels above B by column k. -/
theorem many_tall (g : greedy a) (r k B : ℕ) :
    k ≤ B + ((range k).filter fun j => B < a r j).card := by
  let v := (range k).filter fun j => a r j ≤ B
  let w := (range k).filter fun j => B < a r j
  have sub : v.image (a r) ⊆ Icc 1 B := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(g r j).1.1, (mem_filter.mp hj).2⟩
  have lo := card_le_card sub
  rw [card_image_of_injective _ (injective_row g r), Nat.card_Icc] at lo
  have span : range k ⊆ v ∪ w := by
    intro j hj
    rcases le_or_gt (a r j) B with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj, h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj, h⟩))
  have total := (card_le_card span).trans (card_union_le _ _)
  rw [card_range] at total
  change k ≤ B + w.card
  omega

/-- Of the steps above k-D, at most D/2 can occur before k-2D. Each of
those would require at least D blockers. The remaining tall steps in the
last 2D positions each reject every still missing label through k-D. -/
theorem small_left (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r k D : ℕ} (dp : 0 < D) (de : 4*(r+1) ≤ 2*D)
    (en : 2*r*(k+4*(r+1)) ≤ D*D) :
    (Icc 1 (k-D) \ (range k).image (a r)).card ≤ 8*r := by
  let B := k-D
  let u := k-2*D
  let low := Icc 1 B \ (range k).image (a r)
  change low.card ≤ 8*r
  by_cases kd : k ≤ D
  · have sub : low ⊆ Icc 1 B := sdiff_subset
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    unfold B at c
    omega
  let e := (range u).filter fun j => B < a r j
  let v := (Ico u k).filter fun j => B < a r j
  have early : 2*e.card ≤ D := by
    have s : e ⊆ Ico 0 (0+k) := by
      intro j hj
      have l : j < k-2*D := mem_range.mp (mem_filter.mp hj).1
      exact mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    have c := supply g hn hf (r := r) (C := D) e s (by
      intro j hj
      obtain ⟨l, big⟩ := mem_filter.mp hj
      have l' : j < k-2*D := mem_range.mp l
      have h : D+j ≤ B := by unfold B; omega
      refine ⟨Icc 1 B \ (range j).image (a r), ?_, ?_⟩
      · have := holes a r j B
        omega
      intro x hx
      obtain ⟨b, no⟩ := mem_sdiff.mp hx
      obtain ⟨pos,le⟩ := mem_Icc.mp b
      exact ⟨pos, le.trans_lt big, fun l hl eq =>
        no (mem_image.mpr ⟨l, mem_range.mpr hl, eq⟩)⟩)
    apply Nat.le_of_mul_le_mul_right _ dp
    linarith only [c,en]
  have late : D ≤ 2*v.card := by
    have sub : ((range k).filter fun j => B < a r j) ⊆ e ∪ v := by
      intro j hj
      obtain ⟨l, h⟩ := mem_filter.mp hj
      rcases lt_or_ge j u with l'|l'
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr l', h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨l', mem_range.mp l⟩, h⟩))
    have high := many_tall g r k B
    have sz := (card_le_card sub).trans (card_union_le _ _)
    have eB : B+D = k := Nat.sub_add_cancel (by omega)
    omega

  have sub : v ⊆ Ico u (u+2*D) := by
    intro j hj
    obtain ⟨l,t⟩ := mem_Ico.mp (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨l, by unfold u; omega⟩
  have c := supply g hn hf (r := r) (C := low.card) v sub (by
    intro j hj
    obtain ⟨ij,big⟩ := mem_filter.mp hj
    have jk := (mem_Ico.mp ij).2
    refine ⟨low, le_rfl, ?_⟩
    intro x hx
    obtain ⟨b,no⟩ := mem_sdiff.mp hx
    obtain ⟨pos,le⟩ := mem_Icc.mp b
    exact ⟨pos, le.trans_lt big, fun l hl eq =>
      no (mem_image.mpr ⟨l, mem_range.mpr (hl.trans jk), eq⟩)⟩)
  apply Nat.le_of_mul_le_mul_left _ dp
  linarith only [Nat.mul_le_mul_right low.card late, c, Nat.mul_le_mul_left r de]

/-- Translate the candidate window past B and pay only for unused low labels. -/
theorem thin_failure (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    {r k B : ℕ} (kf : k+2 < a r 0)
    (bad : ¬ (∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
      ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j))
    (few : (Icc 1 B \ (range k).image (a r)).card ≤ 8*r) :
    a r 0 - k ≤ 8*r + 2 + ∑ i ∈ range r,
      (n i (partialSum a r k + (a r 0-2)) - n i (partialSum a r k+B)) := by
  let f := a r 0
  let P := partialSum a r k
  let v := (range k).image (a r)
  let t := Icc 1 (f-2) \ v
  let small := Icc 1 B \ v
  let high := t.filter fun x => B < x
  let u := high.image fun x => x-B
  have sub : t ⊆ small ∪ high := by
    intro x hx
    rcases le_or_gt x B with l|l
    · obtain ⟨b, no⟩ := mem_sdiff.mp hx
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp b).1, l⟩, no⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,l⟩))
  have inj : high.card ≤ u.card := by
    apply card_le_card_of_injOn (fun x => x-B)
    · exact fun x hx => mem_image_of_mem _ hx
    · intro x hx y hy eq
      have l : B < x := (mem_filter.mp hx).2
      have d : B < y := (mem_filter.mp hy).2
      change x-B = y-B at eq
      omega
  have bound := count_offsets hn (range r) u (P+B) (P+(f-2)) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, gt⟩ := mem_filter.mp hx
    obtain ⟨b,no⟩ := mem_sdiff.mp hx
    obtain ⟨pos,le⟩ := mem_Icc.mp b
    refine ⟨by omega, by omega, ?_⟩
    by_contra! nowhere
    have sm : x+1 < a r 0 := by unfold f at le; omega
    refine bad ⟨x,pos,sm,fun j hj e => no (mem_image.mpr ⟨j, mem_range.mpr hj, e⟩), ?_⟩
    intro s hs j _ _ e
    apply nowhere s (mem_range.mpr hs) j
    change P+x = _ at e
    omega)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have d : f-2 ≤ t.card+k := holes a r k (f-2)
  change small.card ≤ 8*r at few
  change f-k ≤ 8*r+2 + ∑ i ∈ range r, (n i (P+(f-2)) - n i (P+B))
  omega

/-- In the second half, a cutoff just before k has f ≤ T(3m). -/
theorem late_height (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r k H m : ℕ} (hr : 32 ≤ r) (late : a r 0 ≤ 2*k)
    (high : 4096*r ≤ k) (cut : H+158*r = k) (hm : H < a m 0) :
    0 < m ∧ a r 0 ≤ (3*m+1).choose 2 := by
  have pos : 0 < m := by
    by_contra! l
    rw [show m = 0 by omega, OMA.R_oeis_a399908_R1.zero_row g 0] at hm
    omega
  refine ⟨pos, ?_⟩
  have e := first_top g hn hf pos
  have q : 6*a r 0 ≤ 13*H := by omega
  have d : 4*m ≤ m*m+4 := by
    linarith only [sq_nonneg ((m : ℤ) - 2)]
  linarith only [d, q, hm, e, twice_tri (2*m), twice_tri (3*m)]

theorem ceiling_small {r : ℕ} (hr : 4096 ≤ r) :
    ∃ t : ℕ, 64 ≤ t ∧ r ≤ t*t ∧ 32*(t*t) ≤ 33*r := by
  have e : ∃ t : ℕ, r ≤ t*t := ⟨r, Nat.le_mul_of_pos_right _ (by omega)⟩
  let t := Nat.find e
  have low : r ≤ t*t := Nat.find_spec e
  have hi : 64 ≤ t := by
    by_contra! l
    have c := Nat.mul_le_mul (show t ≤ 63 by omega) (show t ≤ 63 by omega)
    omega
  refine ⟨t, hi, low, ?_⟩
  by_cases t0 : t = 64
  · rw [t0]
    omega
  have prev : (t-1)*(t-1) < r := Nat.lt_of_not_ge (Nat.find_min e (show t-1 < t by omega))
  have ht : 64 ≤ t-1 := by omega
  have bound := Nat.mul_le_mul_left (t-1) ht
  have sum := Nat.sub_add_cancel (show 1 ≤ t by omega)
  calc
    _ = 32*((t-1+1)*(t-1+1)) := by rw [sum]
    _ ≤ 33*r := by linarith only [prev,bound]

theorem tight_supply {r t k : ℕ} (hr : 32 ≤ r) (lo : r ≤ t*t)
    (kt : k ≤ 2*(r*r)) :
    2*r*(k+4*(r+1)) ≤ (3*r*t)*(3*r*t) := by
  have e : k+4*(r+1) ≤ 4*(r*r) := by
    linarith only [kt, hr, Nat.mul_le_mul_right r hr]
  linarith only [Nat.mul_le_mul_left (2*r) e, Nat.mul_le_mul_left (r*r) lo, Nat.zero_le (r*r*r)]

theorem cancel_gain {m s D W : ℕ} (mp : 0 < m)
    (h : (3*m+m)*((s+1).choose 2+1) ≤ 3*m*D) (cap : D ≤ W) :
    4*(s+1).choose 2 ≤ 3*W := by
  apply Nat.le_of_mul_le_mul_left _ mp
  linarith only [h, Nat.mul_le_mul_left m cap, Nat.zero_le m]

/- Use 144 r test steps, a cutoff of 12 r and t the least integer with r ≤ t². -/
theorem tight_cost {r L t W k s m B : ℕ} (hr : 32 ≤ r)
    (sr : s ≤ r) (mr : m ≤ r) (ht : 64 ≤ t)
    (kp : 0 < k) (lk : L ≤ 2*k) (lw : L ≤ W+3*r*t)
    (bd : W ≤ 8*r + 2 + B)
    (c : 144*r*B ≤
      144*r*(m*(1+L/k)) + s*(L + 144*r*(L/(12*r)) + 144*r*(5*t+4)) +
      s.choose 2*(144*r+4*r)) :
    144*W ≤ 144*(11*r+2) + 13*W + 768*s*t + 148*(s+1).choose 2 := by
  have d : L/k ≤ 2 := by
    have e := Nat.div_mul_le_self L k
    exact Nat.le_of_mul_le_mul_right (e.trans lk) kp
  have old : m*(1+L/k) ≤ 3*r := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) mr
  have cost : L + 144*r*(L/(12*r)) + 144*r*(5*t+4) ≤ 13*W + 768*r*t := by
    linarith only [lw, Nat.mul_div_le L (12*r), Nat.mul_le_mul_left r ht, Nat.zero_le r]
  have up : s.choose 2 ≤ (s+1).choose 2 := by
    rw [Nat.choose_succ_succ' s 1]
    exact Nat.le_add_left _ _
  have row : 144*B ≤ 144*(3*r) + 13*W + 768*s*t + 148*(s+1).choose 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    linarith only [c, Nat.mul_le_mul_left (144*r) old, Nat.mul_le_mul_left s cost,
      Nat.mul_le_mul_right W sr, Nat.mul_le_mul_left r up]
  omega

theorem close_late {s W r t : ℕ} (hr : 32 ≤ r) (ht : 32*(t*t) ≤ 33*r)
    (gain' : 4*(s+1).choose 2 ≤ 3*(W+159*r))
    (cost : 144*W ≤ 144*(11*r+2) + 13*W + 768*s*t + 148*(s+1).choose 2)
    (far : 4096*r ≤ W) : False := by
  have sq : 5*768*s*t ≤ 25*(s*s) + (384*384)*(t*t) := by
    linarith only [sq_nonneg (5*(s : ℤ) - 384*(t : ℤ))]
  linarith only [sq, ht, gain', cost, far, hr, twice_tri s, Nat.zero_le s]

/-- In the second half a first failure is confined to f-k < 4096r. -/
theorem tight_late (g : greedy a) (hn : ∀ i X j, j ≤ n i X ↔ partialSum a i j ≤ X)
    (hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
    {r : ℕ} (hr : 32 ≤ r) (f : a r 0 ≤ r*(2*r-2)+1)
    (tails : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    {k : ℕ} (kp : 0 < k) (kf : k+2 < a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0)
    (late : a r 0 ≤ 2*k) (wide : 4096*r ≤ a r 0-k) :
    ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
      ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j := by
  by_contra bad
  have high : 4096*r ≤ k := by omega
  have top := (failure_count g hn kp kf old bad).1
  have h4 : 4096 ≤ r := by
    have e := Nat.mul_le_mul_left r (show 2*r-2 ≤ 2*r by omega)
    have w : 4096*r+k ≤ a r 0 := by omega
    have d : 4096*r ≤ r*r := by linarith only [e, f, high, w]
    exact Nat.le_of_mul_le_mul_right d (by omega)
  obtain ⟨t, ht, low, up⟩ := ceiling_small h4
  let H := k-158*r
  let u := H+12*r
  let B := k-3*r*t
  let P := partialSum a r k
  let Y := P+(a r 0-2)
  have kr : k ≤ 2*(r*r) := by
    have e := Nat.mul_le_mul_left r (show 2*r-2 ≤ 2*r by omega)
    linarith only [e, f, kf]
  have en := tight_supply hr low kr
  have d := Nat.mul_le_mul_left (3*r) ht
  have few := small_left g hn hf (by omega) (by omega) en
  have thin := thin_failure hn kf bad few
  have cut : H+158*r = k := by unfold H; omega
  obtain ⟨m, mr, hm, lo⟩ := cut_rows (show H < a r 0 by omega)
  obtain ⟨mp, he⟩ := late_height g hn hf hr late high cut hm
  have gd := local_gain g hn hf mr hm he
  have gain' : 4*(r-m+1).choose 2 ≤ 3*(a r 0-k+159*r) :=
    cancel_gain mp gd (by omega)
  have big : 12*r ≤ (5*t+1).choose 2 := by
    linarith only [low, twice_tri (5*t), Nat.zero_le t, Nat.zero_le (t*t)]
  have enough : u+144*r+2*r ≤ k := by unfold u; omega
  have base : (k+1).choose 2 ≤ P+B := le_trans (sum_floor g r k) (Nat.le_add_right _ _)
  have total := all_hits g hn hf tails mr lo (by omega) (show 12*r+H ≤ u by unfold u; omega)
    big (by omega) enough (by omega : k < a r 0) base top
  have l1 : Y-(P+B) ≤ 2*k := by unfold Y; omega
  have l2 : Y-(P+B) ≤ a r 0-k+3*r*t := by unfold Y B; omega
  have cost := tight_cost hr (by omega : r-m ≤ r) mr ht kp l1 l2 thin total
  exact close_late hr up gain' cost wide

theorem main : H1 → H2 → OMA.R_oeis_a399908_R1.H3 := by
  classical
  intro start finish a g col r hr f tails k kp kf old
  obtain ⟨n, hn⟩ := hit_indices g
  let F := fun i X => (Icc 1 X).filter
    (fun p => ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j)
  have hf : ∀ i X p, p ∈ F i X ↔
      0 < p ∧ p ≤ X ∧ ∀ s < i, ∀ j, 0 < j → p ≠ partialSum a s j := by
    intro i X p
    unfold F
    rw [mem_filter, mem_Icc]
    exact and_assoc
  rcases lt_or_ge (2*k) (a r 0) with early|late
  · obtain ⟨z, minZ, cap⟩ := scale_exists hr
    rcases lt_or_ge k (660*(z*z)) with left|bulk'
    · exact start a g col r hr f tails k kp kf old early z minZ cap left
    · exact tight_early g hn hf hr f tails kp kf old cap bulk' early.le
  · rcases lt_or_ge (a r 0-k) (4096*r) with right|wide
    · exact finish a g col r hr f tails k kp kf old late right
    · exact tight_late g hn hf hr f tails kp kf old late wide

end OMA.R_oeis_a399908_R1_H3_R1
